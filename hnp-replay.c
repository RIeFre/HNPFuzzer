/* Replay one saved HNPFuzzer session through the sock2shm transport,
   without AFL instrumentation or a forkserver. Coverage drivers invoke this
   once per replayable-queue entry so each target session starts from an
   independent process, exactly like the native coverage replay does.

   Like the delivery audit, replay enables M2 response handling at the
   first request. Responses are drained to preserve the transport handshake. */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/shm.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "alloc-inl.h"
#include "sock2shm_utils.h"

#define HR_MAX_MESSAGES 1024

static msg *hr_session;
static int *hr_netport, *hr_sign;
static int hr_waiting_ms = WAITING_TIME;
static uint64_t hr_deadline;
static int hr_timed_out;
static volatile sig_atomic_t hr_interrupted;
static pid_t hr_child = -1;
static bool hr_subreaper, hr_segments_removed;
static int hr_msg_id, hr_netport_id, hr_check_id;
static int hr_socket = -1;

static void hr_fail(const char *message) {
  fprintf(stderr, "hnp-replay: %s\n", message);
  exit(1);
}

static void hr_signal(int number) { hr_interrupted = number; }

/* Session end: every fuzzer's coverage replay sends a server SIGTERM when
   the session is over and SIGKILL HR_STOP_BOUND_MS later. sock2shm (with
   ENV_REPLAY_STOP) stops the target at the session end and is inert once
   continued; SIGTERM follows when every thread sleeps in a real wait, or
   HR_IDLE_CAP_MS after the continue. */
#define HR_STOP_BOUND_MS 1000
#define HR_IDLE_CAP_MS 200

/* pid ignores signal_number (SIG_IGN): the stop would run nothing. */
static bool hr_process_ignores(pid_t pid, int signal_number) {
  char path[64], line[256];
  snprintf(path, sizeof(path), "/proc/%d/status", (int)pid);
  FILE *status = fopen(path, "r");
  if (!status) return false;
  bool ignored = false;
  while (fgets(line, sizeof(line), status)) {
    unsigned long long mask;
    if (sscanf(line, "SigIgn: %llx", &mask) == 1) {
      ignored = (mask >> (signal_number - 1)) & 1ULL;
      break;
    }
  }
  fclose(status);
  return ignored;
}

/* Every thread of pid sleeps interruptibly. */
static bool hr_process_idle(pid_t pid) {
  char path[64];
  snprintf(path, sizeof(path), "/proc/%d/task", (int)pid);
  DIR *tasks = opendir(path);
  if (!tasks) return true;
  bool idle = true, any = false;
  struct dirent *entry;
  while (idle && (entry = readdir(tasks))) {
    if (entry->d_name[0] == '.') continue;
    char stat_path[sizeof(path) + 280], line[512];
    snprintf(stat_path, sizeof(stat_path), "%s/%s/stat", path, entry->d_name);
    FILE *stat = fopen(stat_path, "r");
    if (!stat) continue;
    size_t length = fread(line, 1, sizeof(line) - 1, stat);
    fclose(stat);
    line[length] = 0;
    char *state = strrchr(line, ')');
    if (!state || state[1] != ' ') continue;
    any = true;
    if (state[2] != 'S' && state[2] != 'Z') idle = false;
  }
  closedir(tasks);
  return idle || !any;
}

static uint64_t hr_now_ms(void) {
  struct timespec now;
  if (clock_gettime(CLOCK_MONOTONIC, &now)) hr_fail("clock_gettime failed");
  return (uint64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static unsigned hr_number(const char *text) {
  char *end;
  errno = 0;
  unsigned long value = strtoul(text, &end, 10);
  if (errno || end == text || *end || !value || value > INT_MAX)
    hr_fail("invalid positive integer");
  return (unsigned)value;
}

static void hr_cleanup(void) {
  if (hr_socket >= 0) close(hr_socket);
  if (hr_session) {
    /* Tell a still-running target the session is over, as the fuzzer does. */
    hr_session->is_end = 2;
    shm_notify(&hr_session->state, SERVER);
  }
  if (hr_child > 0) {
    kill(-hr_child, SIGKILL);
    kill(hr_child, SIGKILL);
    while (waitpid(hr_child, NULL, 0) < 0 && errno == EINTR) {}
  }
  if (hr_subreaper) {
    uint64_t deadline = hr_now_ms() + 1000;
    char path[96];
    snprintf(path, sizeof(path), "/proc/self/task/%d/children", getpid());
    do {
      FILE *children = fopen(path, "r");
      if (!children) break;
      int pid;
      while (fscanf(children, "%d", &pid) == 1)
        if (pid > 0) kill(pid, SIGKILL);
      fclose(children);
      pid_t done;
      do { done = waitpid(-1, NULL, WNOHANG); } while (done > 0);
      if (done < 0 && errno == ECHILD) break;
      struct timespec pause = { .tv_nsec = 1000000 };
      nanosleep(&pause, NULL);
    } while (hr_now_ms() < deadline);
  }
  if (!hr_segments_removed) {
    if (hr_msg_id >= 0) shmctl(hr_msg_id, IPC_RMID, NULL);
    if (hr_netport_id >= 0) shmctl(hr_netport_id, IPC_RMID, NULL);
    if (hr_check_id >= 0) shmctl(hr_check_id, IPC_RMID, NULL);
  }
}

static int hr_remaining_ms(uint64_t deadline) {
  uint64_t now = hr_now_ms();
  return now < deadline && !hr_interrupted ? (int)(deadline - now) : 0;
}

static bool hr_wait_for_turn(void) {
  uint64_t deadline = hr_now_ms() + hr_waiting_ms;
  if (deadline > hr_deadline) deadline = hr_deadline;
  for (;;) {
    if (atomic_load(&hr_session->state) != SERVER) return true;
    if (!hr_remaining_ms(deadline)) return false;
  }
}

static bool hr_shm_read(void) {
  if (!hr_wait_for_turn()) return false;
  if (!hr_sign[8]) return true;

  while (hr_session->len2 > MAX_MSG_SIZE) {
    hr_session->len2 -= MAX_MSG_SIZE;
    shm_notify(&hr_session->state, SERVER);
    if (!hr_wait_for_turn()) return false;
  }
  hr_session->len2 = 0;
  return true;
}

/* afl-fuzz.c shm_write(): len on full delivery, 0 on a timed-out first
   wait, -1 once the target ended the session. */
static int hr_shm_write(const char *mem, unsigned len) {
  int remain, p;
  if (!hr_wait_for_turn()) return 0;
  if (hr_session->is_end) return -1;
  hr_session->len1 = len;
  for (remain = len, p = 0; remain > 0; ) {
    if (remain < MAX_MSG_SIZE) {
      memcpy(hr_session->data1, mem + p, remain);
      hr_session->buf_size = remain;
      remain = 0;
    } else {
      memcpy(hr_session->data1, mem + p, MAX_MSG_SIZE);
      remain -= MAX_MSG_SIZE;
      hr_session->buf_size = MAX_MSG_SIZE;
      p += MAX_MSG_SIZE;
    }
    do {
      shm_notify(&hr_session->state, SERVER);
      if (!hr_wait_for_turn()) {
        hr_session->is_end = 8;
        shm_notify(&hr_session->state, SERVER);
        return -1;
      }
      if (hr_session->is_end) return -1;
    } while (hr_session->buf_size > 0);
  }
  return len;
}

struct hr_message { unsigned char *data; unsigned len; };

static unsigned hr_load_input(const char *path, struct hr_message *messages) {
  FILE *file = fopen(path, "rb");
  struct stat st;
  if (!file || fstat(fileno(file), &st) || !S_ISREG(st.st_mode) ||
      st.st_size <= 0) hr_fail("missing, empty or invalid input");
  size_t size = st.st_size;
  unsigned char *data = malloc(size);
  if (!data || fread(data, 1, size, file) != size) hr_fail("cannot read input");
  fclose(file);
  unsigned count = 0;
  size_t source = 0;
  while (source < size) {
    uint32_t length;
    if (size - source < sizeof(length)) hr_fail("truncated message length");
    memcpy(&length, data + source, sizeof(length));
    source += sizeof(length);
    if (count == HR_MAX_MESSAGES || !length || length > size - source)
      hr_fail("invalid structured message length or count");
    messages[count].data = data + source;
    messages[count].len = length;
    count++;
    source += length;
  }
  if (!count) hr_fail("input has no messages");
  return count;
}

static void hr_set_number(const char *name, int value) {
  char text[32];
  snprintf(text, sizeof(text), "%d", value);
  if (setenv(name, text, 1)) hr_fail("setenv failed");
}

static bool hr_check_child_exited(int *status, bool *reaped) {
  if (*reaped) return true;
  pid_t done = waitpid(hr_child, status, WNOHANG);
  if (done == hr_child) {
    *reaped = true;
    return true;
  }
  if (done < 0 && errno != EINTR) hr_fail("waitpid failed");
  return false;
}

/* UDP connect() returns 0 immediately without checking whether the server has
   bound the port or even finished execvp(), so wait until sock2shm's bind()
   runs session_init() (setting is_init = 1) before entering the short
   hr_waiting_ms turn wait. */
static bool hr_wait_udp_ready(int *status, bool *reaped) {
  while (hr_remaining_ms(hr_deadline)) {
    if (__atomic_load_n(&hr_session->is_init, __ATOMIC_ACQUIRE))
      return true;
    if (hr_check_child_exited(status, reaped))
      return false;
    struct timespec pause = { .tv_nsec = 1000000 };
    nanosleep(&pause, NULL);
  }
  return __atomic_load_n(&hr_session->is_init, __ATOMIC_ACQUIRE) != 0;
}

static int hr_connect(int type, unsigned port, int *status, bool *reaped) {
  struct sockaddr_in address = {
    .sin_family = AF_INET,
    .sin_port = htons(port),
    .sin_addr.s_addr = htonl(INADDR_LOOPBACK),
  };
  while (hr_remaining_ms(hr_deadline)) {
    if (hr_check_child_exited(status, reaped))
      return 1;
    hr_socket = socket(AF_INET, type | SOCK_NONBLOCK, 0);
    if (hr_socket < 0) hr_fail("cannot create socket");
    if (connect(hr_socket, (struct sockaddr *)&address, sizeof(address)) == 0)
      return 0;
    if (errno == EINPROGRESS) {
      struct pollfd ready = { .fd = hr_socket, .events = POLLOUT };
      int error;
      socklen_t size = sizeof(error);
      if (poll(&ready, 1, hr_remaining_ms(hr_deadline)) > 0 &&
          getsockopt(hr_socket, SOL_SOCKET, SO_ERROR, &error, &size) == 0 &&
          error == 0)
        return 0;
    }
    close(hr_socket);
    hr_socket = -1;
    struct timespec pause = { .tv_nsec = 1000000 };
    nanosleep(&pause, NULL);
  }
  return 1;
}

int main(int argc, char **argv) {
  const char *input = NULL, *metadata = NULL, *library = NULL, *protocol = "TCP";
  unsigned port = 0, timeout_ms = 10000;
  int option;
  while ((option = getopt(argc, argv, "+i:N:L:t:m:w:h")) != -1) {
    switch (option) {
      case 'i': input = optarg; break;
      case 'N':
        if (!strncmp(optarg, "tcp:", 4)) protocol = "TCP";
        else if (!strncmp(optarg, "udp:", 4)) protocol = "UDP";
        else hr_fail("-N must be tcp:PORT or udp:PORT");
        port = hr_number(optarg + 4);
        break;
      case 'L': library = optarg; break;
      case 't': timeout_ms = hr_number(optarg); break;
      case 'm': metadata = optarg; break;
      case 'w': hr_waiting_ms = (int)hr_number(optarg); break;
      default:
        fprintf(stderr, "Usage: hnp-replay -i input -N tcp:PORT|udp:PORT\n"
                        "  [-L sock2shm.so] [-w futex-wait-ms] [-t timeout-ms]\n"
                        "  [-m metadata.json] -- target [args...]\n");
        return option == 'h' ? 0 : 1;
    }
  }
  if (!input || !port || optind == argc)
    hr_fail("missing arguments; use -h");
  if (getenv(SHM_ENV_MSG_VAR)) hr_fail("nested transport invocation");

  char *preload_library;
  if (library) {
    preload_library = realpath(library, NULL);
  } else {
    char self[PATH_MAX];
    ssize_t length = readlink("/proc/self/exe", self, sizeof(self) - 1);
    if (length <= 0) hr_fail("cannot locate sock2shm.so");
    self[length] = 0;
    char *slash = strrchr(self, '/');
    if (!slash) hr_fail("cannot locate sock2shm.so");
    *slash = 0;
    if (asprintf(&preload_library, "%s/sock2shm.so", self) < 0)
      hr_fail("cannot allocate library path");
  }
  if (!preload_library || access(preload_library, R_OK))
    hr_fail("cannot resolve sock2shm.so; pass -L");

  struct hr_message messages[HR_MAX_MESSAGES];
  unsigned count = hr_load_input(input, messages);
  FILE *metadata_file = NULL;
  if (metadata) {
    metadata_file = fopen(metadata, "wx");
    if (!metadata_file) hr_fail("cannot create metadata output");
  }

  atexit(hr_cleanup);
  hr_msg_id = shmget(IPC_PRIVATE, sizeof(msg), IPC_CREAT | IPC_EXCL | 0600);
  hr_netport_id = shmget(IPC_PRIVATE, sizeof(int), IPC_CREAT | IPC_EXCL | 0600);
  hr_check_id = shmget(IPC_PRIVATE, sizeof(int) * 9, IPC_CREAT | IPC_EXCL | 0600);
  if (hr_msg_id < 0 || hr_netport_id < 0 || hr_check_id < 0)
    hr_fail("shmget failed");
  hr_session = shmat(hr_msg_id, NULL, 0);
  hr_netport = shmat(hr_netport_id, NULL, 0);
  hr_sign = shmat(hr_check_id, NULL, 0);
  if (hr_session == (void *)-1 || !hr_netport || hr_netport == (void *)-1 ||
      !hr_sign || hr_sign == (void *)-1) hr_fail("shmat failed");
  /* Marked for removal while attached: no leak if the driver is killed. */
  shmctl(hr_msg_id, IPC_RMID, NULL);
  shmctl(hr_netport_id, IPC_RMID, NULL);
  shmctl(hr_check_id, IPC_RMID, NULL);
  hr_segments_removed = true;
  memset(hr_session, 0, sizeof(msg));
  memset(hr_sign, 0, sizeof(int) * 9);
  *hr_netport = (int)port;
  /* The zeroed shared flags select shm transport and keep M2 off until the
     first request, so unsolicited responses follow the audit's behavior. */
  hr_set_number(SHM_ENV_MSG_VAR, hr_msg_id);
  hr_set_number(SHM_ENV_NETPORT_VAR, hr_netport_id);
  hr_set_number(SHM_ENV_CHECK_VAR, hr_check_id);
  if (setenv(ENV_PROTOCOL_TYPE, protocol, 1)) hr_fail("setenv failed");
  unsetenv(ENV_IS_KILL);
  if (setenv(ENV_REPLAY_STOP, "1", 1)) hr_fail("setenv failed");
  unsetenv("__AFL_SHM_ID");

  const char *previous_preload = getenv("LD_PRELOAD");
  char *preload;
  if (asprintf(&preload, "%s%s%s", preload_library,
               previous_preload && *previous_preload ? ":" : "",
               previous_preload ? previous_preload : "") < 0)
    hr_fail("cannot allocate LD_PRELOAD");
  if (setenv("LD_PRELOAD", preload, 1)) hr_fail("setenv failed");
  free(preload);
  free(preload_library);

  struct sigaction action = { .sa_handler = hr_signal };
  sigemptyset(&action.sa_mask);
  sigaction(SIGINT, &action, NULL);
  sigaction(SIGTERM, &action, NULL);
  if (prctl(PR_SET_CHILD_SUBREAPER, 1)) hr_fail("cannot become child subreaper");
  hr_subreaper = true;

  uint64_t start = hr_now_ms();
  hr_deadline = start + timeout_ms;
  hr_child = fork();
  if (hr_child < 0) hr_fail("fork failed");
  if (!hr_child) {
    if (setpgid(0, 0)) _exit(125);
    if (metadata_file) close(fileno(metadata_file));
    int null_fd = open("/dev/null", O_RDONLY);
    if (null_fd < 0 || dup2(null_fd, STDIN_FILENO) < 0) _exit(125);
    if (null_fd != STDIN_FILENO) close(null_fd);
    execvp(argv[optind], argv + optind);
    perror("hnp-replay: exec");
    _exit(127);
  }
  setpgid(hr_child, hr_child);

  /* For TCP, connect() succeeding proves the target bound and listened.
     For UDP, connect() always returns 0 immediately, so wait for sock2shm's
     session_init() first. */
  bool is_udp = !strcmp(protocol, "UDP");
  bool reaped = false;
  bool stopped_cleanly = false;
  bool stop_sent = false, stop_bound = false, stop_ignored = false;
  uint64_t stop_sent_ms = 0, stop_end_ms = 0;
  int status = 0;
  int connected = 1;
  if (!is_udp || hr_wait_udp_ready(&status, &reaped)) {
    connected = hr_connect(is_udp ? SOCK_DGRAM : SOCK_STREAM, port,
                           &status, &reaped);
  }
  unsigned delivered = 0;
  if (!connected && hr_shm_read()) {
    hr_sign[8] = 1;
    for (unsigned i = 0; i < count; i++) {
      int written = hr_shm_write((const char *)messages[i].data, messages[i].len);
      if (written != (int)messages[i].len) break;
      delivered++;
      if (!hr_shm_read()) break;
    }
  }
  if (hr_session) {
    hr_session->is_end = 2;
    shm_notify(&hr_session->state, SERVER);
  }
  if (hr_socket >= 0) { close(hr_socket); hr_socket = -1; }

  while (!reaped) {
    pid_t done = waitpid(hr_child, &status, WNOHANG | WUNTRACED);
    /* A reaped child's own exit/stop status wins even at the deadline; the
       timeout may only classify an execution that never finished. */
    if (done == hr_child) {
      if (WIFSTOPPED(status)) {
        if (WSTOPSIG(status) == SIGSTOP) {
          /* sock2shm raises SIGSTOP once the target finishes the session
             (TCP: back at its accept/poll; UDP: at the read after the last
             datagram). Continue it, send SIGTERM once it blocks again, and
             SIGKILL it after the bound instead of waiting out hr_deadline. */
          stopped_cleanly = true;
          kill(-hr_child, SIGCONT);
          kill(hr_child, SIGCONT);
          uint64_t continued_ms = hr_now_ms();
          bool ended = false;
          for (;;) {
            pid_t again = waitpid(hr_child, &status, WNOHANG);
            if (again == hr_child) { ended = true; break; }
            if (again < 0 && errno != EINTR) hr_fail("waitpid failed");
            if (hr_interrupted) break;
            uint64_t now_ms = hr_now_ms();
            if (!stop_sent &&
                (hr_process_idle(hr_child) ||
                 now_ms - continued_ms >= HR_IDLE_CAP_MS)) {
              stop_sent = true;
              stop_sent_ms = now_ms;
              if (hr_process_ignores(hr_child, SIGTERM)) {
                stop_ignored = true;
                break;
              }
              kill(-hr_child, SIGTERM);
              kill(hr_child, SIGTERM);
              /* A target that stopped again must run its handler. */
              kill(-hr_child, SIGCONT);
              kill(hr_child, SIGCONT);
            }
            if (stop_sent && now_ms - stop_sent_ms >= HR_STOP_BOUND_MS) break;
            struct timespec pause = { .tv_nsec = 1000000 };
            nanosleep(&pause, NULL);
          }
          if (!ended) {
            stop_bound = !hr_interrupted && !stop_ignored;
            kill(-hr_child, SIGKILL);
            kill(hr_child, SIGKILL);
            while (waitpid(hr_child, &status, 0) < 0 && errno == EINTR) {}
          }
          stop_end_ms = hr_now_ms();
          reaped = true;
          break;
        }
        kill(hr_child, SIGCONT);
      } else {
        reaped = true;
        break;
      }
    }
    if (done < 0 && errno != EINTR) hr_fail("waitpid failed");
    if (!hr_remaining_ms(hr_deadline)) {
      hr_timed_out = !hr_interrupted;
      kill(-hr_child, SIGKILL);
      kill(hr_child, SIGKILL);
      while (waitpid(hr_child, &status, 0) < 0 && errno == EINTR) {}
      reaped = true;
      break;
    }
    struct timespec pause = { .tv_nsec = 1000000 };
    nanosleep(&pause, NULL);
  }
  kill(-hr_child, SIGKILL);
  hr_child = -1;
  /* Same adopted-children pass as the engine driver: descendants must not
     keep the coverage profiles or the port for the next input. */
  uint64_t deadline = hr_now_ms() + 1000;
  char path[96];
  snprintf(path, sizeof(path), "/proc/self/task/%d/children", getpid());
  bool cleanup_complete = false;
  for (;;) {
    FILE *children = fopen(path, "r");
    if (!children) { cleanup_complete = true; break; }
    int pid;
    while (fscanf(children, "%d", &pid) == 1)
      if (pid > 0) kill(pid, SIGKILL);
    fclose(children);
    pid_t adopted;
    do { adopted = waitpid(-1, NULL, WNOHANG); } while (adopted > 0);
    if (adopted < 0 && errno == ECHILD) { cleanup_complete = true; break; }
    if (hr_now_ms() >= deadline) break;
    struct timespec pause = { .tv_nsec = 1000000 };
    nanosleep(&pause, NULL);
  }
  /* After the stop signal, an exit, death by SIGTERM or the bound's SIGKILL
     is the session's normal end; another signal (a crash in shutdown code)
     still counts. */
  int raw_signal = WIFSIGNALED(status) ? WTERMSIG(status) : 0;
  bool stop_crash = stopped_cleanly && raw_signal && raw_signal != SIGTERM &&
                    raw_signal != SIGKILL;
  int sig = stopped_cleanly ? (stop_crash ? raw_signal : 0) : raw_signal;
  int target_exit = stopped_cleanly ? (stop_crash ? -1 : 0) :
                    (WIFEXITED(status) ? WEXITSTATUS(status) : -1);
  int result = hr_interrupted ? 128 + hr_interrupted : hr_timed_out ? 124 :
               sig ? 128 + sig : target_exit >= 0 ? target_exit : 1;
  bool started = hr_session && hr_session->is_init;
  if (metadata_file) {
    fprintf(metadata_file,
            "{\"started\":%s,\"messages\":%u,\"messages_delivered\":%u,"
            "\"timed_out\":%s,\"signal\":%d,\"target_exit\":%d,"
            "\"interrupted_signal\":%d,\"cleanup_complete\":%s,"
            "\"stop\":\"%s\",\"stop_ms\":%lld,\"stop_bound\":%s,"
            "\"elapsed_ms\":%llu,\"result\":%d}\n",
            started ? "true" : "false", count, delivered,
            hr_timed_out ? "true" : "false", sig, target_exit,
            (int)hr_interrupted, cleanup_complete ? "true" : "false",
            stop_ignored ? "ignored" : stop_sent ? "sent" : "none",
            stop_sent ? (long long)(stop_end_ms - stop_sent_ms) : -1LL,
            stop_bound ? "true" : "false",
            (unsigned long long)(hr_now_ms() - start), result);
    if (fclose(metadata_file)) hr_fail("cannot write metadata");
  }
  fprintf(stderr, "hnp-replay: messages=%u delivered=%u result=%d\n",
          count, delivered, result);
  return result;
}
