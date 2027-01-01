/* Harness for src/native/rt_dev.c (decision 390). Run by tests/rt_dev.rs once per backend:
 * uring and epoll on Linux, kqueue on macOS. Prints `backend <name>` first, then `ok`. */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include "../../src/native/rt_dev.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int failures;

#define CHECK(c, ...)                                  \
  do {                                                 \
    if (!(c)) {                                        \
      failures++;                                      \
      fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__); \
      fprintf(stderr, __VA_ARGS__);                    \
      fputc('\n', stderr);                             \
    }                                                  \
  } while (0)

/* Completions that arrived while waiting for another key. */
static WeirDevCqe stash[64];
static int nstash;

/* Waits on `worker` until the completion for `key` arrives; other completions are stashed. */
static void stash_put(WeirDevCqe c) {
  CHECK(nstash < 64, "completion stash full");
  if (nstash < 64) stash[nstash++] = c;
}

static WeirDevCqe wait_key(int worker, uint64_t key) {
  const int64_t deadline = weir_dev_now() + INT64_C(15000000000);
  for (;;) {
    for (int i = 0; i < nstash; i++) {
      if (stash[i].key == key) {
        WeirDevCqe c = stash[i];
        stash[i] = stash[--nstash];
        return c;
      }
    }
    WeirDevCqe buf[16];
    /* An op submitted to a worker is entered by that worker's next reap: reap the other one too,
     * so ops this thread submitted to it run while it waits. */
    int m = weir_dev_reap(1 - worker, buf, 16, 0);
    for (int i = 0; i < m; i++) stash_put(buf[i]);
    weir_dev_sleep(worker, 1);
    int n = weir_dev_reap_until(worker, buf, 16, deadline);
    weir_dev_sleep(worker, 0);
    if (n == 0 && weir_dev_now() >= deadline) {
      fprintf(stderr, "no completion after 15s: worker %d key %llu\n", worker, (unsigned long long)key);
      exit(1);
    }
    for (int i = 0; i < n; i++) stash_put(buf[i]);
  }
}

static void submit(int worker, uint64_t key, const WeirDevOp *op) {
  weir_dev_submit(worker, key, op);
}

static WeirDevOp op_of(int64_t code) {
  WeirDevOp o;
  memset(&o, 0, sizeof o);
  o.op = code;
  o.fd = -1;
  /* What std passes where it has nothing to say: no deadline, and the usual permissions. */
  if (code == WEIR_DEV_RECV || code == WEIR_DEV_SEND || code == WEIR_DEV_ACCEPT ||
      code == WEIR_DEV_CONNECT)
    o.x = INT64_MAX;
  if (code == WEIR_DEV_POLL) o.y = INT64_MAX;
  if (code == WEIR_DEV_OPENAT) o.y = 0644;
  if (code == WEIR_DEV_MKDIRAT) o.x = 0755;
  return o;
}

/* The IPv4 address `ip` (127.0.0.1 is 0x7f000001) at `port`. */
static WeirDevAddr v4(uint32_t ip, uint16_t port) {
  WeirDevAddr a = {.port = port, .family = WEIR_DEV_ADDR_IPV4};
  for (int i = 0; i < 4; i++) a.ip[i] = (uint8_t)(ip >> (24 - 8 * i));
  return a;
}

/* Gives `o` the address `a` as its record, which stays for the whole test. */
static void at_addr(WeirDevOp *o, WeirDevAddr a) {
  static uint8_t recs[64][WEIR_DEV_ADDR_LEN_V6];
  static int next;
  o->buf = recs[next++ % 64];
  o->len = weir_dev_addr_len(&a);
  weir_dev_addr_write(o->buf, o->len, &a);
}

/* Closes an op's fd as a program does, through the device: a close that bypasses it leaves a
 * worker's epoll registration of the number looking current (decision 604). */
static void dev_close_fd(int64_t fd) {
  WeirDevOp o = op_of(WEIR_DEV_CLOSE);
  o.fd = fd;
  int64_t v = 0;
  CHECK(weir_dev_run(&o, &v) == 1, "close %ld: errno %ld", (long)fd, (long)v);
}

static void *wake_later(void *arg) {
  struct timespec ts = {.tv_nsec = 20 * 1000 * 1000};
  nanosleep(&ts, NULL);
  weir_dev_wake(*(int *)arg);
  return NULL;
}

/* A path op through worker 0 (the file pool): `p`, `q` its paths, `fd` its directory or file. */
static WeirDevCqe fs_op(uint64_t key, int64_t code, int64_t fd, const char *p, const char *q,
                        int64_t x) {
  WeirDevOp o = op_of(code);
  o.fd = fd;
  o.buf = (void *)p;
  o.len = p ? strlen(p) : 0;
  o.buf2 = (void *)q;
  o.len2 = q ? strlen(q) : 0;
  o.x = x;
  submit(0, key, &o);
  return wait_key(0, key);
}

/* Each evaluates its completion `c` once. */
#define FS_ERR(c, e, what)                                                                        \
  do {                                                                                            \
    WeirDevCqe c_ = (c);                                                                          \
    CHECK(c_.ok == 0 && c_.val == (e), "%s: ok=%ld val=%ld, want errno %d", what, (long)c_.ok,     \
          (long)c_.val, e);                                                                       \
  } while (0)
#define FS_OK(c, what)                                                                            \
  do {                                                                                            \
    WeirDevCqe c_ = (c);                                                                          \
    CHECK(c_.ok == 1, "%s: errno %ld", what, (long)c_.val);                                       \
  } while (0)

/* A record's field (systems.md §27.3), little-endian at `WEIR_DEV_STAT_<f>`. */
static uint64_t rec_field(const uint8_t *rec, int at, int w) {
  uint64_t v = 0;
  for (int i = w; i-- > 0;) v = v << 8 | rec[at + i];
  return v;
}
#define REC(rec, f) rec_field(rec, WEIR_DEV_STAT_##f, WEIR_DEV_STAT_##f##_W)

/* STATAT, FSTAT, READLINKAT and SYMLINKAT (systems.md §27.3, §27.4) through worker 0's file pool
 * beneath `dfd`, which holds file `f`, and one STATAT as a blocking call: the record's length
 * and fields, a link's own record and its target's, each errno, and each operand's domain. `ffd`
 * is an open file whose name was renamed over (link count 0), `sock` a connected socket. */
static void link_checks(int dfd, int64_t ffd, int64_t sock) {
  uint8_t rec[WEIR_DEV_STAT_LEN], ino[8];
  char back[8] = "xxxxxxx"; /* `fs_op` passes it as `buf2` of strlen's 7 bytes */
  WeirDevOp sa = op_of(WEIR_DEV_STATAT);
  sa.fd = dfd;
  sa.buf = "f";
  sa.len = 1;
  sa.buf2 = rec;
  sa.len2 = sizeof rec;
  sa.x = 1;
  submit(0, 60, &sa);
  WeirDevCqe c = wait_key(0, 60);
  CHECK(c.ok == 1 && c.val == WEIR_DEV_STAT_LEN && (REC(rec, MODE) & S_IFMT) == S_IFREG &&
            (REC(rec, MASK) & 0x7ff) == 0x7ff && REC(rec, NLINK) == 1,
        "statat f: ok=%ld val=%ld mode %lo", (long)c.ok, (long)c.val, (unsigned long)REC(rec, MODE));
  memcpy(ino, rec + WEIR_DEV_STAT_INO, sizeof ino);
  FS_OK(fs_op(61, WEIR_DEV_SYMLINKAT, dfd, "f", "lnk", 0), "symlinkat lnk to f");
  sa.buf = "lnk";
  sa.len = 3;
  sa.x = 0;
  submit(0, 62, &sa);
  c = wait_key(0, 62);
  struct stat link_stat;
  CHECK(fstatat(dfd, "lnk", &link_stat, AT_SYMLINK_NOFOLLOW) == 0 &&
            S_ISLNK(link_stat.st_mode) && c.ok == 1 && REC(rec, MODE) == link_stat.st_mode && REC(rec, SIZE) == 1,
        "statat lnk: ok=%ld mode %lo", (long)c.ok, (unsigned long)REC(rec, MODE));
  sa.x = 1;
  submit(0, 63, &sa);
  c = wait_key(0, 63);
  CHECK(c.ok == 1 && memcmp(rec + WEIR_DEV_STAT_INO, ino, sizeof ino) == 0, "statat lnk followed");
  sa.x = 2;
  submit(0, 64, &sa);
  FS_ERR(wait_key(0, 64), EINVAL, "statat follow 2");
  sa.x = 1;
  sa.len2 = WEIR_DEV_STAT_LEN - 1;
  submit(0, 65, &sa);
  FS_ERR(wait_key(0, 65), ERANGE, "statat into 127 bytes");
  sa.len2 = sizeof rec;
  int64_t v = 0;
  CHECK(weir_dev_run(&sa, &v) == 1 && v == WEIR_DEV_STAT_LEN, "run statat lnk: errno %ld", (long)v);
  WeirDevOp rl = op_of(WEIR_DEV_READLINKAT);
  rl.fd = dfd;
  rl.buf = "lnk";
  rl.len = 3;
  rl.buf2 = back;
  rl.len2 = sizeof back;
  submit(0, 66, &rl);
  c = wait_key(0, 66);
  CHECK(c.ok == 1 && c.val == 1 && back[0] == 'f', "readlinkat lnk: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);
  rl.len2 = 1;
  submit(0, 67, &rl);
  FS_ERR(wait_key(0, 67), ERANGE, "readlinkat with no byte to spare");
  rl.len2 = 0;
  submit(0, 68, &rl);
  FS_ERR(wait_key(0, 68), ERANGE, "readlinkat into no byte");
  FS_ERR(fs_op(69, WEIR_DEV_READLINKAT, dfd, "f", back, 0), EINVAL, "readlinkat a file");
  FS_ERR(fs_op(69, WEIR_DEV_READLINKAT, dfd, ".", back, 0), EINVAL, "readlinkat .");
  FS_ERR(fs_op(69, WEIR_DEV_READLINKAT, dfd, "..", back, 0), EXDEV, "readlinkat ..");
  FS_ERR(fs_op(69, WEIR_DEV_READLINKAT, dfd, "lnk/", back, 0), ENOTDIR, "readlinkat lnk/");
  FS_ERR(fs_op(69, WEIR_DEV_READLINKAT, dfd, "none/", back, 0), ENOENT, "readlinkat none/");
  FS_ERR(fs_op(70, WEIR_DEV_SYMLINKAT, dfd, "f", "lnk", 0), EEXIST, "symlinkat a taken name");
  FS_ERR(fs_op(70, WEIR_DEV_SYMLINKAT, dfd, "/f", "abs", 0), EXDEV, "symlinkat an absolute target");
  FS_ERR(fs_op(70, WEIR_DEV_SYMLINKAT, dfd, "", "e", 0), ENOENT, "symlinkat an empty target");
  FS_ERR(fs_op(70, WEIR_DEV_SYMLINKAT, dfd, "f", "..", 0), EINVAL, "symlinkat ..");
  WeirDevOp fs = op_of(WEIR_DEV_FSTAT);
  fs.fd = sock;
  fs.buf = rec;
  fs.len = sizeof rec;
  submit(0, 71, &fs);
  c = wait_key(0, 71);
  CHECK(c.ok == 1 && (REC(rec, MODE) & S_IFMT) == S_IFSOCK, "fstat a socket: ok=%ld", (long)c.ok);
  fs.fd = ffd;
  submit(0, 72, &fs);
  c = wait_key(0, 72);
  CHECK(c.ok == 1 && (REC(rec, MODE) & S_IFMT) == S_IFREG, "fstat a file: ok=%ld mode %lo",
        (long)c.ok, (unsigned long)REC(rec, MODE));
  fs.len = WEIR_DEV_STAT_LEN - 1;
  submit(0, 73, &fs);
  FS_ERR(wait_key(0, 73), ERANGE, "fstat into 127 bytes");
  FS_OK(fs_op(74, WEIR_DEV_REMOVEAT, dfd, "lnk", NULL, 0), "removeat lnk");
  /* What no file is has neither a length to set nor a lock, whatever the kernel's calls say. */
  FS_ERR(fs_op(75, WEIR_DEV_LOCK, sock, NULL, NULL, 1), EINVAL, "lock a socket");
  FS_ERR(fs_op(76, WEIR_DEV_SET_SIZE, sock, NULL, NULL, 1), EINVAL, "set_size of a socket");
  WeirDevOp sz = op_of(WEIR_DEV_SET_SIZE);
  sz.fd = sock;
  sz.x = sz.y = 1;
  submit(0, 77, &sz);
  FS_ERR(wait_key(0, 77), EINVAL, "reserve for a socket");
  /* SHUTDOWN and SOCKNAME (systems.md §27.2, §27.7) as blocking calls: their operand domain, the
   * record of a connected socket's own address, ERANGE, ENOTSOCK on a directory. */
  WeirDevOp sh = op_of(WEIR_DEV_SHUTDOWN);
  sh.fd = sock;
  sh.x = 3;
  CHECK(weir_dev_run(&sh, &v) == 0 && v == EINVAL, "shutdown how 3: errno %ld", (long)v);
  sh.fd = dfd;
  sh.x = 1;
  CHECK(weir_dev_run(&sh, &v) == 0 && v == ENOTSOCK, "shutdown a directory: errno %ld", (long)v);
  WeirDevOp sn = op_of(WEIR_DEV_SOCKNAME);
  sn.fd = sock;
  sn.buf = rec;
  sn.len = WEIR_DEV_ADDR_LEN;
  sn.x = 2;
  CHECK(weir_dev_run(&sn, &v) == 0 && v == EINVAL, "sockname peer 2: errno %ld", (long)v);
  sn.x = 0;
  CHECK(weir_dev_run(&sn, &v) == 1 && v == WEIR_DEV_ADDR_LEN && rec[WEIR_DEV_ADDR_FAMILY] == 4 &&
            rec[1] == 0 && rec[WEIR_DEV_ADDR_IP] == 127 && rec[WEIR_DEV_ADDR_IP + 3] == 1,
        "sockname: errno %ld", (long)v);
  sn.len = WEIR_DEV_ADDR_LEN - 1;
  CHECK(weir_dev_run(&sn, &v) == 0 && v == ERANGE, "sockname into 7 bytes: errno %ld", (long)v);
  sn.fd = dfd;
  sn.len = WEIR_DEV_ADDR_LEN;
  CHECK(weir_dev_run(&sn, &v) == 0 && v == ENOTSOCK, "sockname a directory: errno %ld", (long)v);
}

/* The file system's ops (R-Path, decision 4134) beneath directory `dfd`, which holds file `f`
 * (open as `ffd`, "abc"); `sock` is a connected socket. Each op goes through worker 0's file
 * pool, and a few as blocking calls with no worker (`weir_dev_run`). Leaves `dfd` holding `f`. */
static void fs_checks(int dfd, int64_t ffd, int64_t sock) {
  const int64_t rd = WEIR_DEV_O_READ, dirf = WEIR_DEV_O_DIR;
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "/etc/passwd", NULL, rd), EXDEV, "openat absolute");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "", NULL, rd), ENOENT, "openat empty");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "..", NULL, rd), EXDEV, "openat ..");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "f", NULL, 0), EINVAL, "openat no access");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "f", NULL, 128), EINVAL, "openat unknown flag");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "f", NULL, dirf), ENOTDIR, "openat DIR of a file");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "f/", NULL, rd), ENOTDIR, "openat f/");
  FS_ERR(fs_op(40, WEIR_DEV_OPENAT, dfd, "missing", NULL, rd), ENOENT, "openat missing");
  {
    WeirDevOp nul = op_of(WEIR_DEV_OPENAT);
    nul.fd = dfd;
    nul.buf = "f\0g";
    nul.len = 3;
    nul.x = rd;
    submit(0, 41, &nul);
    FS_ERR(wait_key(0, 41), EINVAL, "openat with a NUL byte");
  }
  /* The same path must work with and without a leading dot once it exceeds Darwin's PATH_MAX. */
  {
    const char part[] = "nest0123456789012345678901234567890123456789/";
    enum { depth = 26, width = sizeof part - 1 };
    char path[2 + depth * width] = "./";
    for (int i = 0; i < depth; i++) {
      memcpy(path + 2 + i * width, part, width);
      path[1 + (i + 1) * width] = 0;
      FS_OK(fs_op(41, WEIR_DEV_MKDIRAT, dfd, path + 2, NULL, 0755), "nested mkdir");
      path[1 + (i + 1) * width] = '/';
    }
    path[sizeof path - 1] = 0;
    for (int i = 0; i <= 2; i += 2) {
      WeirDevCqe nested = fs_op(41, WEIR_DEV_OPENAT, dfd, path + i, NULL, dirf);
      FS_OK(nested, "open long directory path");
      if (nested.ok) dev_close_fd(nested.val);
    }
    for (int i = depth; i > 0; i--) {
      path[1 + i * width] = 0;
      FS_OK(fs_op(41, WEIR_DEV_REMOVEAT, dfd, path + 2, NULL, 0), "nested rmdir");
    }
  }
  FS_OK(fs_op(42, WEIR_DEV_MKDIRAT, dfd, "d", NULL, 0755), "mkdirat d");
  FS_ERR(fs_op(42, WEIR_DEV_MKDIRAT, dfd, "d", NULL, 0755), EEXIST, "mkdirat d again");
  FS_ERR(fs_op(42, WEIR_DEV_MKDIRAT, dfd, "x/y", NULL, 0755), ENOENT, "mkdirat x/y");
  FS_ERR(fs_op(42, WEIR_DEV_MKDIRAT, dfd, "d/..", NULL, 0755), EINVAL, "mkdirat d/..");
  FS_ERR(fs_op(42, WEIR_DEV_MKDIRAT, dfd, "f/z", NULL, 0755), ENOTDIR, "mkdirat through a file");
  FS_OK(fs_op(43, WEIR_DEV_RENAMEAT, dfd, "f", "d/g", 0), "renameat f d/g");
  FS_ERR(fs_op(43, WEIR_DEV_RENAMEAT, dfd, "f", "d/g", 0), ENOENT, "renameat a missing file");
  FS_ERR(fs_op(43, WEIR_DEV_RENAMEAT, dfd, "d", "d/e", 0), EINVAL, "renameat into itself");
  FS_ERR(fs_op(43, WEIR_DEV_RENAMEAT, dfd, "d/g", "/g", 0), EXDEV, "renameat absolute");
  WeirDevCqe c = fs_op(44, WEIR_DEV_SIZE, ffd, NULL, NULL, 0);
  CHECK(c.ok == 1 && c.val == 3, "size of the renamed file: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  c = fs_op(45, WEIR_DEV_OPENAT, dfd, "d", NULL, rd);
  FS_OK(c, "openat d READ");
  int64_t dd = c.val;
  FS_ERR(fs_op(46, WEIR_DEV_SIZE, dd, NULL, NULL, 0), EISDIR, "size of a directory");
  FS_ERR(fs_op(46, WEIR_DEV_SIZE, sock, NULL, NULL, 0), ESPIPE, "size of a socket");
  char names[16];
  WeirDevOp ls = op_of(WEIR_DEV_LIST);
  ls.fd = dd;
  ls.buf = names;
  ls.len = sizeof names;
  submit(0, 47, &ls);
  c = wait_key(0, 47);
  CHECK(c.ok == 1 && c.val == 1 && memcmp(names, "\x08" "g\0", 3) == 0, "list d: ok=%ld val=%ld",
        (long)c.ok, (long)c.val);
  CHECK(symlinkat("/", dfd, "esc") == 0 && symlinkat("..", dfd, "up") == 0, "symlinks: errno %d",
        errno);
  ls.fd = dfd;
  ls.len = 8; /* a directory "d" and a link "esc", each after its kind byte, fit; "up" does not */
  submit(0, 48, &ls);
  c = wait_key(0, 48);
  CHECK(c.ok == 1 && c.val == 2 && memcmp(names, "\x04" "d\0" "\x0a" "esc\0", 8) == 0,
        "list a page: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  ls.x = 2;
  ls.len = 3;
  submit(0, 49, &ls);
  FS_ERR(wait_key(0, 49), ERANGE, "list a name that does not fit");
  ls.x = 3;
  submit(0, 50, &ls);
  c = wait_key(0, 50);
  CHECK(c.ok == 1 && c.val == 0, "list past the last name: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  ls.fd = ffd;
  ls.x = 0;
  submit(0, 51, &ls);
  FS_ERR(wait_key(0, 51), ENOTDIR, "list of a file");
  FS_ERR(fs_op(52, WEIR_DEV_OPENAT, dfd, "esc", NULL, dirf), EXDEV, "openat a link to /");
  FS_ERR(fs_op(52, WEIR_DEV_OPENAT, dfd, "esc/etc/passwd", NULL, rd), EXDEV, "openat through a link to /");
  FS_ERR(fs_op(52, WEIR_DEV_OPENAT, dfd, "up", NULL, dirf), EXDEV, "openat a link to ..");
  FS_ERR(fs_op(52, WEIR_DEV_MKDIRAT, dfd, "up/x", NULL, 0755), EXDEV, "mkdirat through a link to ..");
  FS_ERR(fs_op(53, WEIR_DEV_REMOVEAT, dfd, "d", NULL, 0), ENOTEMPTY, "removeat a full directory");
  FS_ERR(fs_op(53, WEIR_DEV_REMOVEAT, dfd, "d/g/", NULL, 0), ENOTDIR, "removeat d/g/");
  FS_OK(fs_op(54, WEIR_DEV_RENAMEAT, dfd, "d/g", "f", 0), "renameat d/g f");
  FS_OK(fs_op(55, WEIR_DEV_REMOVEAT, dfd, "d/", NULL, 0), "removeat d/");
  FS_OK(fs_op(55, WEIR_DEV_REMOVEAT, dfd, "esc", NULL, 0), "removeat the link esc");
  FS_OK(fs_op(55, WEIR_DEV_REMOVEAT, dfd, "up", NULL, 0), "removeat the link up");
  link_checks(dfd, ffd, sock);
  c = fs_op(56, WEIR_DEV_CLOSE, dd, NULL, NULL, 0);
  CHECK(c.ok == 1 && c.val == 0, "close a directory: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  c = fs_op(57, WEIR_DEV_CWD, -1, NULL, NULL, 0);
  FS_OK(c, "cwd");
  if (c.ok) dev_close_fd(c.val);
  /* No worker: the same calls on this thread. */
  int64_t v = 0;
  WeirDevOp mk = op_of(WEIR_DEV_MKDIRAT);
  mk.fd = dfd;
  mk.buf = "r";
  mk.len = 1;
  CHECK(weir_dev_run(&mk, &v) == 1, "run mkdirat r: errno %ld", (long)v);
  WeirDevOp ab = op_of(WEIR_DEV_OPENAT);
  ab.fd = dfd;
  ab.buf = "/r";
  ab.len = 2;
  ab.x = dirf;
  CHECK(weir_dev_run(&ab, &v) == 0 && v == EXDEV, "run openat /r: errno %ld", (long)v);
  WeirDevOp rm = op_of(WEIR_DEV_REMOVEAT);
  rm.fd = dfd;
  rm.buf = "r";
  rm.len = 1;
  CHECK(weir_dev_run(&rm, &v) == 1, "run removeat r: errno %ld", (long)v);
  CHECK(weir_dev_run(&rm, &v) == 0 && v == ENOENT, "run removeat r again: errno %ld", (long)v);
}

#ifndef __APPLE__
/* A SIGBUS past the end of a file truncated under a mapping whose lease was released by hand:
 * the device's backstop gives the page zeros (`weir_dev_map_fault`); any other takes the default
 * action when its instruction runs again. */
static void on_bus(int sig, siginfo_t *si, void *ctx) {
  (void)ctx;
  if (!weir_dev_map_fault(si->si_addr)) signal(sig, SIG_DFL);
}

/* A MAP descriptor's close: its result, or its errno negated. */
static int64_t map_close(int64_t fd) {
  WeirDevOp o = op_of(WEIR_DEV_CLOSE);
  o.fd = fd;
  int64_t v = 0;
  return weir_dev_run(&o, &v) == 1 ? 0 : -v;
}

/* MAP (R-Path clause 6): a mapping descriptor's view is its file at the open. A writer in another
 * process truncates and rewrites the file; its open waits on the lease, whose break the device's
 * handler answers by copying the mapping aside, so the view keeps the old bytes. A mapping whose
 * lease is released by hand (an expired lease's stand-in) and whose file is then truncated reads
 * zeros past the new end and its close answers EIO. MAP with WRITE is EINVAL, on a directory
 * EISDIR; the view of a descriptor opened without MAP is empty. */
static void map_checks(int dfd) {
  const char old[] = "old bytes, kept\n";
  int f = openat(dfd, "m", O_CREAT | O_WRONLY | O_TRUNC | O_CLOEXEC, 0644);
  CHECK(f >= 0 && write(f, old, sizeof old - 1) == (ssize_t)(sizeof old - 1), "write m: errno %d",
        errno);
  close(f);
  const int64_t map = WEIR_DEV_O_READ | WEIR_DEV_O_MAP;
  WeirDevCqe c = fs_op(60, WEIR_DEV_OPENAT, dfd, "m", NULL, map);
  CHECK(c.ok == 1, "map m: errno %ld", (long)c.val);
  uint64_t n = 0;
  const volatile uint8_t *b = weir_dev_map_bytes(c.val, &n);
  CHECK(n == sizeof old - 1 && memcmp((const void *)b, old, n) == 0, "m's view: %lu bytes",
        (unsigned long)n);
  pid_t child = fork();
  if (child == 0) {
    int w = openat(dfd, "m", O_WRONLY | O_TRUNC | O_CLOEXEC);
    _exit(w >= 0 && write(w, "new\n", 4) == 4 ? 0 : 1);
  }
  int st = 0;
  while (waitpid(child, &st, 0) < 0 && errno == EINTR) {
  }
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "the writer: status %d", st);
  CHECK(memcmp((const void *)b, old, n) == 0, "m's view after the rewrite");
  CHECK(map_close(c.val) == 0, "close m");

  char page[4096];
  memset(page, 'x', sizeof page);
  f = openat(dfd, "t", O_CREAT | O_WRONLY | O_TRUNC | O_CLOEXEC, 0644);
  for (int i = 0; i < 3; i++) CHECK(write(f, page, sizeof page) == sizeof page, "write t");
  close(f);
  c = fs_op(61, WEIR_DEV_OPENAT, dfd, "t", NULL, map);
  CHECK(c.ok == 1, "map t: errno %ld", (long)c.val);
  b = weir_dev_map_bytes(c.val, &n);
  CHECK(n == 3 * sizeof page, "t's view: %lu bytes", (unsigned long)n);
  struct sigaction sa, was;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_bus;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGBUS, &sa, &was);
  CHECK(fcntl((int)c.val, F_SETLEASE, F_UNLCK) == 0, "release t's lease: errno %d", errno);
  f = openat(dfd, "t", O_WRONLY | O_CLOEXEC);
  CHECK(f >= 0 && ftruncate(f, 100) == 0, "truncate t: errno %d", errno);
  close(f);
  CHECK(b[0] == 'x' && b[2 * sizeof page] == 0, "t's view past its new end: %d", b[2 * sizeof page]);
  CHECK(map_close(c.val) == -EIO, "close a torn mapping: EIO");
  sigaction(SIGBUS, &was, NULL);

  FS_ERR(fs_op(62, WEIR_DEV_OPENAT, dfd, "m", NULL, map | WEIR_DEV_O_WRITE), EINVAL, "map with write");
  FS_ERR(fs_op(62, WEIR_DEV_OPENAT, dfd, ".", NULL, map), EISDIR, "map a directory");
  CHECK(mkfifoat(dfd, "q", 0644) == 0, "mkfifo q: errno %d", errno);
  FS_ERR(fs_op(62, WEIR_DEV_OPENAT, dfd, "q", NULL, map), EOPNOTSUPP, "map a FIFO, not waiting");
  unlinkat(dfd, "q", 0);
  c = fs_op(63, WEIR_DEV_OPENAT, dfd, "m", NULL, WEIR_DEV_O_READ);
  CHECK(c.ok == 1 && weir_dev_map_bytes(c.val, &n) != NULL && n == 0, "a plain descriptor's view");
  dev_close_fd(c.val);
  unlinkat(dfd, "m", 0);
  unlinkat(dfd, "t", 0);
  CHECK(weir_dev_map_owed() == 0, "copies owed after every mapping closed: %zu",
        weir_dev_map_owed());
}

/* A MAP open through `weir_dev_run`, as a thread with no worker makes it: the descriptor, or the
 * errno negated. */
static int64_t map_open_run(int dfd, const char *path) {
  WeirDevOp o = op_of(WEIR_DEV_OPENAT);
  o.fd = dfd;
  o.buf = (void *)path;
  o.len = strlen(path);
  o.x = WEIR_DEV_O_READ | WEIR_DEV_O_MAP;
  int64_t v = 0;
  return weir_dev_run(&o, &v) == 1 ? v : -v;
}

/* The process's address space in bytes (`VmSize`). */
static uint64_t vm_bytes(void) {
  char b[4096];
  int f = open("/proc/self/status", O_RDONLY | O_CLOEXEC);
  ssize_t n = f >= 0 ? read(f, b, sizeof b - 1) : -1;
  if (f >= 0) close(f);
  if (n <= 0) return 0;
  b[n] = '\0';
  const char *at = strstr(b, "VmSize:");
  return at ? strtoull(at + 7, NULL, 10) * 1024 : 0;
}

/* Sets the soft `RLIMIT_AS` to `bytes`. */
static void cap_as(uint64_t bytes) {
  struct rlimit rl;
  getrlimit(RLIMIT_AS, &rl);
  rl.rlim_cur = bytes;
  CHECK(setrlimit(RLIMIT_AS, &rl) == 0, "setrlimit RLIMIT_AS: errno %d", errno);
}

enum { HELD_BYTES = 1 << 20 };

/* A MAP open must be able to pay for the copy a writer's break makes (rt_dev.c `map_affordable`):
 * below an `RLIMIT_AS` with room for the mapping but not for its copy it is ENOMEM, and with room
 * for both it maps. */
static void map_unaffordable(int dfd) {
  cap_as(vm_bytes() + HELD_BYTES + HELD_BYTES / 2);
  int64_t fd = map_open_run(dfd, "h");
  CHECK(fd == -ENOMEM, "map h under a tight RLIMIT_AS: %ld, want -ENOMEM", (long)fd);
  if (fd >= 0) map_close(fd);
  cap_as(vm_bytes() + 4 * HELD_BYTES);
  fd = map_open_run(dfd, "h");
  CHECK(fd >= 0, "map h with room for its copy: errno %ld", (long)-fd);
  if (fd >= 0) CHECK(map_close(fd) == 0, "close h");
  CHECK(weir_dev_map_owed() == 0, "copies owed after a refusal and a close: %zu",
        weir_dev_map_owed());
}

/* Two mappings owe two copies (rt_dev.c `map_owe`): with the address space above the first
 * mapping holding 2.5 times a file, the second map needs three (its mapping, its copy and the
 * first's) and is ENOMEM, until a writer's break has copied the first, when it needs two and
 * maps. The sum owed follows each step. */
static void map_owed(int dfd) {
  int f = openat(dfd, "g", O_CREAT | O_WRONLY | O_TRUNC | O_CLOEXEC, 0644);
  static char page[4096];
  memset(page, 'y', sizeof page);
  for (int k = 0; k < HELD_BYTES / (int)sizeof page; k++)
    CHECK(write(f, page, sizeof page) == sizeof page, "write g");
  close(f);
  int64_t a = map_open_run(dfd, "h");
  CHECK(a >= 0, "map h: errno %ld", (long)-a);
  if (a < 0) return;
  CHECK(weir_dev_map_owed() == HELD_BYTES, "owed after one map: %zu", weir_dev_map_owed());
  cap_as(vm_bytes() + 2 * HELD_BYTES + HELD_BYTES / 2);
  int64_t b = map_open_run(dfd, "g");
  CHECK(b == -ENOMEM, "map g while h's copy is owed: %ld, want -ENOMEM", (long)b);
  if (b >= 0) map_close(b);
  CHECK(weir_dev_map_owed() == HELD_BYTES, "owed after a refused map: %zu", weir_dev_map_owed());
  pid_t writer = fork();
  if (writer == 0) {
    int w = openat(dfd, "h", O_WRONLY | O_TRUNC | O_CLOEXEC);
    _exit(w >= 0 && write(w, "new\n", 4) == 4 ? 0 : 1);
  }
  int st = 0;
  while (waitpid(writer, &st, 0) < 0 && errno == EINTR) {
  }
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "the writer: status %d", st);
  CHECK(weir_dev_map_owed() == 0, "owed after h's copy: %zu", weir_dev_map_owed());
  b = map_open_run(dfd, "g");
  CHECK(b >= 0, "map g once h is copied: errno %ld", (long)-b);
  CHECK(weir_dev_map_owed() == HELD_BYTES, "owed after g's map: %zu", weir_dev_map_owed());
  uint64_t n = 0;
  const volatile uint8_t *v = weir_dev_map_bytes(a, &n);
  CHECK(n == HELD_BYTES && v[0] == 'x' && v[n - 1] == 'x', "h's view after its copy");
  CHECK(map_close(a) == 0, "close h");
  if (b >= 0) CHECK(map_close(b) == 0, "close g");
  CHECK(weir_dev_map_owed() == 0, "owed after both closed: %zu", weir_dev_map_owed());
  unlinkat(dfd, "g", 0);
}

/* A copy that finds no memory keeps the lease (decision 14231): the address space taken away
 * after the map, a writer's non-blocking open breaks the lease and is refused, and still is a
 * while after the break's handler ran, the view unchanged; once the mapping closes it opens. */
static void map_held(int dfd) {
  int64_t fd = map_open_run(dfd, "h");
  CHECK(fd >= 0, "map h: errno %ld", (long)-fd);
  if (fd < 0) return;
  uint64_t n = 0;
  const volatile uint8_t *b = weir_dev_map_bytes(fd, &n);
  cap_as(vm_bytes());
  int w = openat(dfd, "h", O_WRONLY | O_NONBLOCK | O_CLOEXEC);
  CHECK(w < 0 && errno == EWOULDBLOCK, "a writer while mapped: %d errno %d", w, errno);
  struct timespec ts = {.tv_nsec = 100 * 1000 * 1000};
  nanosleep(&ts, NULL);
  w = openat(dfd, "h", O_WRONLY | O_NONBLOCK | O_CLOEXEC);
  CHECK(w < 0 && errno == EWOULDBLOCK, "a writer after a copy found no memory: %d errno %d", w,
        errno);
  CHECK(n == HELD_BYTES && b[0] == 'x' && b[n - 1] == 'x', "h's view while held");
  CHECK(weir_dev_map_owed() == HELD_BYTES, "a held mapping still owes its copy: %zu",
        weir_dev_map_owed());
  CHECK(map_close(fd) == 0, "close a held mapping");
  CHECK(weir_dev_map_owed() == 0, "owed after a held mapping's close: %zu", weir_dev_map_owed());
  w = openat(dfd, "h", O_WRONLY | O_CLOEXEC);
  CHECK(w >= 0, "a writer after the close: errno %d", errno);
  if (w >= 0) close(w);
}

/* When the lease's realtime signal cannot be queued (RLIMIT_SIGPENDING 0) the kernel sends SIGIO,
 * with no descriptor; the runtime breaks every slot on it, so a writer in another process goes on
 * once the mapping is copied, and the view keeps its bytes (decision 14233). */
static void map_sigio(int dfd) {
  struct rlimit none = {0, 0};
  CHECK(setrlimit(RLIMIT_SIGPENDING, &none) == 0, "setrlimit RLIMIT_SIGPENDING: errno %d", errno);
  int64_t fd = map_open_run(dfd, "h");
  CHECK(fd >= 0, "map h: errno %ld", (long)-fd);
  if (fd < 0) return;
  uint64_t n = 0;
  const volatile uint8_t *b = weir_dev_map_bytes(fd, &n);
  pid_t writer = fork();
  if (writer == 0) {
    int w = openat(dfd, "h", O_WRONLY | O_TRUNC | O_CLOEXEC);
    _exit(w >= 0 && write(w, "new\n", 4) == 4 ? 0 : 1);
  }
  int st = 0;
  while (waitpid(writer, &st, 0) < 0 && errno == EINTR) {
  }
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "the writer: status %d", st);
  CHECK(n == HELD_BYTES && b[0] == 'x' && b[n - 1] == 'x', "h's view after a SIGIO break");
  CHECK(weir_dev_map_owed() == 0, "owed after a SIGIO break's copy: %zu", weir_dev_map_owed());
  CHECK(map_close(fd) == 0, "close h");
}

/* A room that cannot be read is no room (rt_dev.c `map_room`): with one descriptor left, which
 * the open takes, the room's reads find none and the map is ENOMEM; with none left, a mapping
 * made before keeps its lease when a writer arrives, its handler unable to read the room, and
 * still owes its copy until the close. */
static void map_unread(int dfd) {
  int64_t fd = map_open_run(dfd, "h");
  CHECK(fd >= 0, "map h: errno %ld", (long)-fd);
  if (fd < 0) return;
  struct rlimit was, low;
  getrlimit(RLIMIT_NOFILE, &was);
  low = was;
  int free_fd = open("/dev/null", O_RDONLY | O_CLOEXEC);
  CHECK(free_fd >= 0, "open /dev/null: errno %d", errno);
  close(free_fd);
  low.rlim_cur = (rlim_t)free_fd + 1;
  CHECK(setrlimit(RLIMIT_NOFILE, &low) == 0, "setrlimit RLIMIT_NOFILE: errno %d", errno);
  int64_t again = map_open_run(dfd, "h");
  CHECK(again == -ENOMEM, "map h with no descriptor for the room: %ld, want -ENOMEM", (long)again);
  if (again >= 0) map_close(again);
  low.rlim_cur = (rlim_t)free_fd;
  CHECK(setrlimit(RLIMIT_NOFILE, &low) == 0, "setrlimit RLIMIT_NOFILE: errno %d", errno);
  pid_t writer = fork();
  if (writer == 0) {
    setrlimit(RLIMIT_NOFILE, &was);
    int w = openat(dfd, "h", O_WRONLY | O_NONBLOCK | O_CLOEXEC);
    if (w >= 0 || errno != EWOULDBLOCK) _exit(1);
    struct timespec ts = {.tv_nsec = 100 * 1000 * 1000};
    nanosleep(&ts, NULL);
    w = openat(dfd, "h", O_WRONLY | O_NONBLOCK | O_CLOEXEC);
    _exit(w < 0 && errno == EWOULDBLOCK ? 0 : 2);
  }
  int st = 0;
  while (waitpid(writer, &st, 0) < 0 && errno == EINTR) {
  }
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "a writer while the room cannot be read: status %d",
        st);
  CHECK(setrlimit(RLIMIT_NOFILE, &was) == 0, "setrlimit RLIMIT_NOFILE back: errno %d", errno);
  uint64_t n = 0;
  const volatile uint8_t *b = weir_dev_map_bytes(fd, &n);
  CHECK(n == HELD_BYTES && b[0] == 'x' && b[n - 1] == 'x', "h's view while held");
  CHECK(weir_dev_map_owed() == HELD_BYTES, "a held mapping still owes its copy: %zu",
        weir_dev_map_owed());
  CHECK(map_close(fd) == 0, "close a held mapping");
  CHECK(weir_dev_map_owed() == 0, "owed after the close: %zu", weir_dev_map_owed());
}

/* Runs `check` in a child process, whose limits are its own; it passes when the child's checks
 * held. */
static void in_child(const char *what, void (*check)(int), int dfd) {
  fflush(stderr);
  pid_t p = fork();
  if (p == 0) {
    failures = 0;
    check(dfd);
    _exit(failures ? 1 : 0);
  }
  int st = 0;
  while (waitpid(p, &st, 0) < 0 && errno == EINTR) {
  }
  CHECK(WIFEXITED(st) && WEXITSTATUS(st) == 0, "%s: status %d", what, st);
}

/* The checks of a mapping's limits, each in a child: a file `h` of HELD_BYTES `x`s, written
 * afresh for each. */
static void map_limit_checks(int dfd) {
  static char page[4096];
  memset(page, 'x', sizeof page);
  void (*checks[])(int) = {map_unaffordable, map_held, map_sigio, map_owed, map_unread};
  const char *names[] = {"map_unaffordable", "map_held", "map_sigio", "map_owed", "map_unread"};
  for (int i = 0; i < 5; i++) {
    int f = openat(dfd, "h", O_CREAT | O_WRONLY | O_TRUNC | O_CLOEXEC, 0644);
    for (int k = 0; k < HELD_BYTES / (int)sizeof page; k++)
      CHECK(write(f, page, sizeof page) == sizeof page, "write h");
    close(f);
    in_child(names[i], checks[i], dfd);
  }
  unlinkat(dfd, "h", 0);
}
#endif

/* LIST's kind byte where the file system gives DT_UNKNOWN, which this host's do not: forced here,
 * `weir_dev_list_kind` stats a file, a directory and a link, takes a known `d_type` without one,
 * and answers 0 for an entry removed between `readdir` and the stat, which `fs_list` skips. */
static void list_kind_checks(int dfd) {
  int f = openat(dfd, "k", O_CREAT | O_WRONLY | O_CLOEXEC, 0644);
  CHECK(f >= 0, "create k: errno %d", errno);
  CHECK(mkdirat(dfd, "kd", 0755) == 0, "mkdir kd: errno %d", errno);
  CHECK(symlinkat("k", dfd, "kl") == 0, "symlink kl: errno %d", errno);
  CHECK(weir_dev_list_kind(dfd, "k", DT_UNKNOWN) == 8, "kind of a file");
  CHECK(weir_dev_list_kind(dfd, "kd", DT_UNKNOWN) == 4, "kind of a directory");
  CHECK(weir_dev_list_kind(dfd, "kl", DT_UNKNOWN) == 10, "kind of a link, not followed");
  CHECK(unlinkat(dfd, "k", 0) == 0, "unlink k: errno %d", errno);
  CHECK(weir_dev_list_kind(dfd, "k", DT_UNKNOWN) == 0, "kind of a removed entry");
  CHECK(weir_dev_list_kind(dfd, "k", DT_REG) == 8, "a known d_type, no stat");
  CHECK(weir_dev_list_kind(f, "x", DT_UNKNOWN) == -ENOTDIR, "kind beneath a file");
  close(f);
  CHECK(unlinkat(dfd, "kl", 0) == 0, "unlink kl: errno %d", errno);
  CHECK(unlinkat(dfd, "kd", AT_REMOVEDIR) == 0, "rmdir kd: errno %d", errno);
}

/* LIST of one descriptor from several threads at once (decision 14136): a listing rewinds the
 * descriptor and reads it to its end under that descriptor's lock, so each listing holds every
 * entry once, in order. Without the lock a rewind in the middle of another thread's read hands
 * that read the entries again. */
enum { SHARED_NAMES = 300, SHARED_THREADS = 4, SHARED_ROUNDS = 200, SHARED_BUF = 16384 };

typedef struct {
  int64_t fd;
  int short_lists;
} ListJob;

static void *list_again(void *arg) {
  ListJob *j = arg;
  char *buf = malloc(SHARED_BUF);
  for (int r = 0; r < SHARED_ROUNDS; r++) {
    WeirDevOp ls = op_of(WEIR_DEV_LIST);
    ls.fd = j->fd;
    ls.buf = buf;
    ls.len = SHARED_BUF;
    int64_t v;
    if (weir_dev_run(&ls, &v) != 1 || v != SHARED_NAMES || memcmp(buf, "\x08" "n000", 6) != 0 ||
        memcmp(buf + 6 * (SHARED_NAMES - 1), "\x08" "n299", 6) != 0)
      j->short_lists++;
  }
  free(buf);
  return NULL;
}

static void list_shared_checks(int dfd) {
  CHECK(mkdirat(dfd, "many", 0755) == 0, "mkdir many: errno %d", errno);
  int m = openat(dfd, "many", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  CHECK(m >= 0, "open many: errno %d", errno);
  char name[8];
  for (int i = 0; i < SHARED_NAMES; i++) {
    snprintf(name, sizeof name, "n%03d", i);
    int f = openat(m, name, O_CREAT | O_WRONLY | O_CLOEXEC, 0644);
    CHECK(f >= 0, "create %s: errno %d", name, errno);
    close(f);
  }
  ListJob jobs[SHARED_THREADS];
  pthread_t t[SHARED_THREADS];
  for (int i = 0; i < SHARED_THREADS; i++) {
    jobs[i] = (ListJob){m, 0};
    CHECK(pthread_create(&t[i], NULL, list_again, &jobs[i]) == 0, "pthread_create");
  }
  for (int i = 0; i < SHARED_THREADS; i++) {
    pthread_join(t[i], NULL);
    CHECK(jobs[i].short_lists == 0, "thread %d: %d of %d listings not whole", i,
          jobs[i].short_lists, SHARED_ROUNDS);
  }
  for (int i = 0; i < SHARED_NAMES; i++) {
    snprintf(name, sizeof name, "n%03d", i);
    CHECK(unlinkat(m, name, 0) == 0, "unlink %s: errno %d", name, errno);
  }
  close(m);
  CHECK(unlinkat(dfd, "many", AT_REMOVEDIR) == 0, "rmdir many: errno %d", errno);
}

/* LIST of a directory past the caller's buffer (fs_list's `g_list_kept`): the call that comes for
 * the rest answers from the snapshot the first call read, so a name another process makes between
 * the two is not in it, and the call after the whole listing reads the directory again. A name
 * the program makes through the device between the two is in the rest, as the interpreter has it.
 * A descriptor closed after a partial listing and a new directory opened under its number list
 * the new one. */
static int64_t list_into(int64_t fd, char *buf, uint64_t len, int64_t at) {
  WeirDevOp ls = op_of(WEIR_DEV_LIST);
  ls.fd = fd;
  ls.buf = buf;
  ls.len = len;
  ls.x = at;
  int64_t v;
  CHECK(weir_dev_run(&ls, &v) == 1, "list from %ld: errno %ld", (long)at, (long)v);
  return v;
}

static void list_kept_checks(int dfd) {
  CHECK(mkdirat(dfd, "kept", 0755) == 0, "mkdir kept: errno %d", errno);
  int m = openat(dfd, "kept", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  CHECK(m >= 0, "open kept: errno %d", errno);
  char name[16];
  for (int i = 0; i < SHARED_NAMES; i++) {
    snprintf(name, sizeof name, "n%03d", i);
    int f = openat(m, name, O_CREAT | O_WRONLY | O_CLOEXEC, 0644);
    CHECK(f >= 0, "create %s: errno %d", name, errno);
    close(f);
  }
  char *buf = malloc(SHARED_BUF);
  CHECK(list_into(m, buf, 64, 0) == 10 && memcmp(buf + 54, "\x08" "n009", 6) == 0,
        "the first ten names into 64 bytes");
  int f = openat(m, "n300", O_CREAT | O_WRONLY | O_CLOEXEC, 0644);
  CHECK(f >= 0, "create n300: errno %d", errno);
  close(f);
  CHECK(list_into(m, buf, SHARED_BUF, 10) == SHARED_NAMES - 10 &&
            memcmp(buf, "\x08" "n010", 6) == 0,
        "the rest from the first call's snapshot, n300 not in it");
  CHECK(list_into(m, buf, SHARED_BUF, 0) == SHARED_NAMES + 1, "the next listing reads n300");
  CHECK(list_into(m, buf, 64, 0) == 10, "a partial listing kept again");
  WeirDevOp mk = op_of(WEIR_DEV_MKDIRAT);
  mk.fd = m;
  mk.buf = "n301";
  mk.len = 4;
  int64_t v = 0;
  CHECK(weir_dev_run(&mk, &v) == 1, "mkdirat n301: errno %ld", (long)v);
  CHECK(list_into(m, buf, SHARED_BUF, 10) == SHARED_NAMES - 8 &&
            memcmp(buf + 6 * (SHARED_NAMES - 9), "\x04" "n301", 6) == 0,
        "the rest read again after the program made n301");
  CHECK(list_into(m, buf, 64, 0) == 10, "a partial listing kept once more");
  dev_close_fd(m);
  CHECK(mkdirat(dfd, "kept2", 0755) == 0, "mkdir kept2: errno %d", errno);
  int o = openat(dfd, "kept2", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  CHECK(o == m, "kept2 opened under kept's number %d, not %d", m, o);
  CHECK(list_into(o, buf, SHARED_BUF, 0) == 0, "the new directory's listing, empty");
  close(o);
  free(buf);
  CHECK(unlinkat(dfd, "kept2", AT_REMOVEDIR) == 0, "rmdir kept2: errno %d", errno);
  CHECK(unlinkat(dfd, "kept/n301", AT_REMOVEDIR) == 0, "rmdir kept/n301: errno %d", errno);
  for (int i = 0; i <= SHARED_NAMES; i++) {
    snprintf(name, sizeof name, "kept/n%03d", i);
    CHECK(unlinkat(dfd, name, 0) == 0, "unlink %s: errno %d", name, errno);
  }
  CHECK(unlinkat(dfd, "kept", AT_REMOVEDIR) == 0, "rmdir kept: errno %d", errno);
}

/* GETRANDOM (decision 4336): weir_dev_getrandom fills a buffer past getrandom(2)'s 256-byte
 * single-call guarantee and two draws differ; the simulated stream is SplitMix64's from counter 0,
 * least significant byte first, whatever the split, as the interpreter's `sim_entropy` gives it. */
static void getrandom_checks(void) {
  static uint8_t big[1 << 20];
  uint8_t a[32], b[32];
  memset(big, 0, sizeof big);
  int e = weir_dev_getrandom(big, sizeof big);
  CHECK(e == 0, "getrandom of 1 MiB: errno %d", e);
  size_t zeros = 0;
  for (size_t i = 0; i < sizeof big; i++) zeros += big[i] == 0;
  /* About 4096 zero bytes are expected; a buffer left unfilled past a short read has more. */
  CHECK(zeros < 8192, "getrandom of 1 MiB left %zu zero bytes", zeros);
  e = weir_dev_getrandom(a, sizeof a);
  if (e == 0) e = weir_dev_getrandom(b, sizeof b);
  CHECK(e == 0, "getrandom of 32 bytes: errno %d", e);
  CHECK(memcmp(a, b, sizeof a) != 0, "two getrandom draws are equal");
  CHECK(weir_dev_getrandom(a, 0) == 0, "getrandom of no bytes");
  const uint8_t want[16] = {0xaf, 0xcd, 0x1d, 0x7b, 0x39, 0xa8, 0x20, 0xe2,
                            0xf4, 0x65, 0xb9, 0xa1, 0x6a, 0x9e, 0x78, 0x6e};
  uint8_t s[16];
  weir_dev_sim_entropy(0, s, 3);
  weir_dev_sim_entropy(3, s + 3, 13);
  CHECK(memcmp(s, want, sizeof want) == 0, "the simulated stream's first 16 bytes");
}

/* REALTIME (systems.md §27.5): weir_dev_realtime is CLOCK_REALTIME in nanoseconds, within a second
 * of time(2) read around it. */
static void realtime_checks(void) {
  int64_t before = (int64_t)time(NULL);
  int64_t a = weir_dev_realtime();
  int64_t after = (int64_t)time(NULL);
  CHECK(a / 1000000000 >= before - 1 && a / 1000000000 <= after + 1,
        "realtime %ld s, time(2) %ld to %ld s", (long)(a / 1000000000), (long)before, (long)after);
}

/* ---- deadlines ---- */

/* The ways an op runs: on worker 0, as a blocking call, and as one a cancel descriptor ends. */
enum { ON_WORKER, RUN, RUN_IN, WAYS };
static const char *const way_name[WAYS] = {"worker", "run", "run_in"};

/* `o` run to its end by `way`: 1 done, 0 failed, `*v` its value or errno. */
static int run_way(int way, const WeirDevOp *o, int64_t *v) {
  static int never = -1;
  static uint64_t key = 5000;
  /* `sys_run_in` takes what waits alone. */
  if (way == RUN || (way == RUN_IN && weir_dev_file_op(o->op))) return (int)weir_dev_run(o, v);
  if (way == RUN_IN) {
    if (never < 0) never = weir_dev_cancel_fd();
    return weir_dev_run_in(o, v, never);
  }
  submit(0, ++key, o);
  WeirDevCqe c = wait_key(0, key);
  *v = c.val;
  return (int)c.ok;
}

static int64_t must(const WeirDevOp *o, const char *what) {
  int64_t v = 0;
  if (weir_dev_run(o, &v) != 1) {
    fprintf(stderr, "%s: errno %ld\n", what, (long)v);
    exit(1);
  }
  return v;
}

/* A listener on a free loopback port with room for `backlog`; its address in `*con`, a CONNECT. */
static int64_t listener(int64_t backlog, WeirDevOp *con) {
  static uint8_t rec[WEIR_DEV_ADDR_LEN];
  WeirDevOp l = op_of(WEIR_DEV_LISTEN);
  at_addr(&l, v4(INADDR_LOOPBACK, 0));
  l.x = backlog;
  int64_t fd = must(&l, "listen");
  WeirDevOp name = op_of(WEIR_DEV_SOCKNAME);
  name.fd = fd;
  name.buf = rec;
  name.len = sizeof rec;
  must(&name, "sockname");
  WeirDevAddr at;
  weir_dev_addr_read(rec, sizeof rec, &at);
  *con = op_of(WEIR_DEV_CONNECT);
  at_addr(con, at);
  return fd;
}

/* A connection's two ends. */
static void ends(int64_t lfd, const WeirDevOp *con, int64_t fd[2]) {
  WeirDevOp a = op_of(WEIR_DEV_ACCEPT);
  a.fd = lfd;
  fd[0] = must(con, "connect");
  fd[1] = must(&a, "accept");
}

/* `o` with nothing to complete it ends ETIMEDOUT, once its deadline is there and not long after. */
static void times_out(int way, WeirDevOp o, const char *what) {
  const int64_t ms = 1000 * 1000;
  int64_t *until = o.op == WEIR_DEV_POLL ? &o.y : &o.x;
  for (int64_t in = 0; in <= 8 * ms; in += 4 * ms) {
    int64_t v = 0, start = weir_dev_now();
    *until = in ? start + in : 0;
    int ok = run_way(way, &o, &v);
    int64_t took = weir_dev_now() - start;
    CHECK(ok == 0 && v == ETIMEDOUT, "%s, %s until +%ld: ok=%d val=%ld", way_name[way], what,
          (long)in, ok, (long)v);
    CHECK(took >= in && took < in + 2000 * ms, "%s, %s until +%ld took %ld ns", way_name[way], what,
          (long)in, (long)took);
  }
}

/* Waits until `fd` has something to read: macOS hands a loopback packet over on a thread of its own, so what
 * was sent or connected is there a little after. */
static void arrived(int64_t fd) {
  WeirDevOp p = op_of(WEIR_DEV_POLL);
  p.fd = fd;
  p.x = 1;
  p.y = weir_dev_now() + INT64_C(5000000000);
  must(&p, "arrival");
}

static void deadline_checks(void) {
  WeirDevOp con;
  int64_t lfd = listener(16, &con), fd[2];
  uint8_t b[64];
  for (int way = 0; way < WAYS; way++) {
    ends(lfd, &con, fd);
    WeirDevOp r = op_of(WEIR_DEV_RECV), s = op_of(WEIR_DEV_SEND), a = op_of(WEIR_DEV_ACCEPT);
    WeirDevOp p = op_of(WEIR_DEV_POLL);
    r.fd = p.fd = fd[0];
    s.fd = fd[1];
    a.fd = lfd;
    r.buf = s.buf = b;
    r.len = sizeof b;
    s.len = 5;
    p.x = 1;
    times_out(way, r, "recv");
    times_out(way, a, "accept");
    times_out(way, p, "poll");
    int64_t v = 0;
    /* What is there wins, however long the deadline is past, and a poll and a send too. */
    must(&s, "send");
    arrived(fd[0]);
    p.y = r.x = 0;
    int ok = run_way(way, &p, &v);
    CHECK(ok == 1 && v == 1, "%s, poll of bytes until 0: ok=%d val=%ld", way_name[way], ok, (long)v);
    ok = run_way(way, &r, &v);
    CHECK(ok == 1 && v == 5, "%s, recv of bytes until 0: ok=%d val=%ld", way_name[way], ok, (long)v);
    s.x = r.x = weir_dev_now() + INT64_C(5000000000);
    ok = run_way(way, &s, &v);
    CHECK(ok == 1 && v == 5, "%s, send with a deadline: ok=%d val=%ld", way_name[way], ok, (long)v);
    ok = run_way(way, &r, &v);
    CHECK(ok == 1 && v == 5, "%s, recv with a deadline: ok=%d val=%ld", way_name[way], ok, (long)v);
    WeirDevOp c = con;
#ifdef __APPLE__
    c.x = weir_dev_now() + INT64_C(5000000000); /* its handshake takes that thread too */
#else
    c.x = 0;
#endif
    ok = run_way(way, &c, &v);
    CHECK(ok == 1, "%s, connect until %ld: errno %ld", way_name[way], (long)c.x, (long)v);
    if (ok == 1) dev_close_fd(v);
    arrived(lfd);
    a.x = 0;
    ok = run_way(way, &a, &v);
    CHECK(ok == 1, "%s, accept until 0: errno %ld", way_name[way], (long)v);
    if (ok == 1) dev_close_fd(v);
    /* A peer that reads nothing: once its buffers are full a send waits. */
    static uint8_t big[1 << 16];
    s.buf = big;
    s.len = sizeof big;
    /* Each with time for what was sent to move on into the peer's. */
    do {
      s.x = weir_dev_now() + 50 * 1000 * 1000;
    } while (run_way(way, &s, &v) == 1);
    CHECK(v == ETIMEDOUT, "%s, send into full buffers: errno %ld", way_name[way], (long)v);
    s.len = 1 << 16;
    times_out(way, s, "send");
    dev_close_fd(fd[0]);
    dev_close_fd(fd[1]);
  }
#ifndef __APPLE__
  /* Linux drops the handshake of a listener whose queue is full, so a connect to it waits. */
  WeirDevOp full;
  int64_t none = listener(1, &full);
  int64_t held[8];
  int n = 0;
  for (; n < 8; n++) {
    WeirDevOp c = full;
    c.x = weir_dev_now() + 20 * 1000 * 1000;
    if (weir_dev_run(&c, &held[n]) != 1) break;
  }
  CHECK(n < 8, "a listener with room for 1 took %d", n);
  for (int way = 0; way < WAYS; way++) times_out(way, full, "connect");
  while (n > 0) dev_close_fd(held[--n]);
  dev_close_fd(none);
#endif

  /* A cancel that comes long before the deadline is a cancel. */
  ends(lfd, &con, fd);
  WeirDevOp r = op_of(WEIR_DEV_RECV);
  r.fd = fd[0];
  r.buf = b;
  r.len = sizeof b;
  r.x = weir_dev_now() + INT64_C(5000000000);
  submit(0, 4000, &r);
  weir_dev_cancel(0, 4000);
  WeirDevCqe c = wait_key(0, 4000);
  CHECK(c.ok == 0 && c.val == ECANCELED, "cancel before a deadline: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);
  int stop = weir_dev_cancel_fd();
  weir_dev_cancel_fd_signal(stop);
  int64_t v = 0;
  int got = weir_dev_run_in(&r, &v, stop);
  CHECK(got == -1, "run_in cancelled before its deadline: %d, val %ld", got, (long)v);
  weir_dev_cancel_fd_close(stop);

  /* More deadlines at once than the ring has places for ops. */
  enum { MANY = 1500 };
  int64_t until = weir_dev_now() + 5 * 1000 * 1000;
  for (int i = 0; i < MANY; i++) {
    r.x = until + i;
    submit(0, 20000 + (uint64_t)i, &r);
  }
  int seen = 0;
  while (seen < MANY) {
    WeirDevCqe batch[64];
    int m = weir_dev_reap(0, batch, 64, 1);
    for (int i = 0; i < m; i++) {
      seen++;
      CHECK(batch[i].ok == 0 && batch[i].val == ETIMEDOUT, "one of many deadlines: ok=%ld val=%ld",
            (long)batch[i].ok, (long)batch[i].val);
    }
  }
  dev_close_fd(fd[0]);
  dev_close_fd(fd[1]);
  dev_close_fd(lfd);
}

/* A thread that acts at the instant a wait ends: sends a byte, connects, or cancels. */
enum { RACES = 1500, NOTHING = -1 };
typedef struct {
  int64_t at;    /* atomic: the next instant to act at, NOTHING between two, 0 at the end */
  int64_t fd;    /* to send on, or below 0 */
  WeirDevOp con; /* to connect with */
  int64_t made[RACES];
  int nmade;
} Racer;

static void *racer(void *arg) {
  Racer *x = arg;
  for (;;) {
    int64_t at = __atomic_load_n(&x->at, __ATOMIC_ACQUIRE);
    if (at == 0) return NULL;
    if (at == NOTHING) continue;
    while (weir_dev_now() < at) {
    }
    if (x->fd >= 0) {
      if (send((int)x->fd, "x", 1, 0) != 1) abort();
    } else {
      x->made[x->nmade++] = must(&x->con, "a racing connect");
    }
    __atomic_store_n(&x->at, NOTHING, __ATOMIC_RELEASE);
  }
}

/* A byte sent, or a connection made, at the instant a wait for it ends is that wait's or the next
 * one's: whatever the races say, none is lost and none comes twice. */
static void deadline_races(int accepts) {
  Racer x = {.at = NOTHING, .fd = -1};
  int64_t lfd = listener(128, &x.con), fd[2] = {-1, -1};
  if (!accepts) ends(lfd, &x.con, fd);
  x.fd = fd[1];
  pthread_t th;
  pthread_create(&th, NULL, racer, &x);
  int came = 0, late = 0;
  uint8_t b[8];
  for (int i = 0; i < RACES; i++) {
    WeirDevOp o = op_of(accepts ? WEIR_DEV_ACCEPT : WEIR_DEV_RECV);
    o.fd = accepts ? lfd : fd[0];
    o.buf = b;
    o.len = sizeof b;
    /* The act falls from 8 us before the deadline to 8 us after it. */
    int64_t until = weir_dev_now() + 60 * 1000;
    o.x = until;
    __atomic_store_n(&x.at, until + (i % 17 - 8) * 1000, __ATOMIC_RELEASE);
    for (;;) {
      int64_t v = 0;
      if (run_way(i % WAYS, &o, &v) == 1) {
        came += accepts ? 1 : (int)v;
        if (accepts) dev_close_fd(v);
        break;
      }
      CHECK(v == ETIMEDOUT, "a race: errno %ld", (long)v);
      if (v != ETIMEDOUT) break;
      late++;
      o.x = weir_dev_now() + INT64_C(5000000000);
    }
    while (__atomic_load_n(&x.at, __ATOMIC_ACQUIRE) != NOTHING) {
    }
  }
  __atomic_store_n(&x.at, 0, __ATOMIC_RELEASE);
  pthread_join(th, NULL);
  CHECK(came == RACES, "%s: %d came of %d (%d late)", accepts ? "accept" : "recv", came, RACES, late);
  if (getenv("WEIR_RT_DEV_SAY")) fprintf(stderr, "accepts %d: %d late of %d\n", accepts, late, RACES);
  while (x.nmade > 0) dev_close_fd(x.made[--x.nmade]);
  if (!accepts) {
    dev_close_fd(fd[0]);
    dev_close_fd(fd[1]);
  }
  dev_close_fd(lfd);
}

#ifdef __APPLE__
/* Darwin does not permit a second bind alongside the socket reserving a Linux test's port. */
static uint16_t bound_port(int fd) {
  struct sockaddr_in addr;
  socklen_t len = sizeof addr;
  if (getsockname(fd, (struct sockaddr *)&addr, &len) < 0) abort();
  return ntohs(addr.sin_port);
}
#endif

/* ---- children ---- */

#ifdef __linux__
static int open_fds(void) {
  int n = 0;
  DIR *d = opendir("/proc/self/fd");
  while (d && readdir(d)) n++;
  if (d) closedir(d);
  return n;
}

static int child_dir = -1; /* `/` */

/* A SPAWN of the program of `prog` in `/`: `streams` the input's, output's and errors'
 * dispositions, `argv` its arguments, `input` a STREAM_BYTES input's. */
static int spawn(int way, int prog, const char *streams, const char *const *argv, const char *input,
                 int64_t *v) {
  static uint8_t b[4096];
  size_t n = WEIR_DEV_SPEC_HEAD;
  uint32_t args = 0;
  memset(b, 0, n);
  b[0] = streams[3] == 'g';
  for (int i = 0; i < 3; i++) b[1 + i] = (uint8_t)(streams[i] - '0');
  for (; argv[args]; args++) {
    memcpy(b + n, argv[args], strlen(argv[args]) + 1);
    n += strlen(argv[args]) + 1;
  }
  memcpy(b + n, "A=b c", 6);
  n += 6;
  weir_dev_put_le(b, 4, 4, args);
  weir_dev_put_le(b, 8, 4, 1);
  if (input) {
    memcpy(b + n, input, strlen(input));
    n += strlen(input);
  }
  WeirDevOp o = op_of(WEIR_DEV_SPAWN);
  o.fd = prog;
  o.x = child_dir;
  o.buf = b;
  o.len = n;
  return run_way(way, &o, v);
}

static int64_t child_recv(int way, int64_t c, void *b, size_t n, int64_t until) {
  WeirDevOp o = op_of(WEIR_DEV_RECV);
  int64_t v = 0;
  o.fd = c;
  o.buf = b;
  o.len = n;
  o.x = until;
  return run_way(way, &o, &v) ? v : -v;
}

/* ---- signals ---- */

static int64_t signals_of(int way, int64_t set, int64_t *fd) {
  WeirDevOp o = op_of(WEIR_DEV_SIGNALS);
  o.x = set;
  return run_way(way, &o, fd) ? 0 : *fd;
}

static void *kill_later(void *arg) {
  struct timespec ts = {.tv_nsec = 20 * 1000 * 1000};
  nanosleep(&ts, NULL);
  kill(getpid(), *(int *)arg);
  return NULL;
}

/* A signal descriptor tells of what came, by number and once, wakes who waits, and gives each signal back
 * what it did. */
static void signal_checks(int way) {
  const char *w = way_name[way];
  const int64_t asked = 1 << SIGINT | 1 << SIGTERM | 1 << SIGWINCH;
  struct sigaction was;
  int64_t f = -1, g = -1, v = 0;
  uint8_t b[4];
  signal(SIGHUP, SIG_IGN);
  /* A shell starts a job in the background ignoring these, as `just land` does its suites. */
  signal(SIGINT, SIG_DFL);
  signal(SIGQUIT, SIG_DFL);
  int before = open_fds();
  for (int round = 0; round < 3; round++) {
    CHECK(signals_of(way, 0, &v) == EINVAL, "%s: no signal", w);
    CHECK(signals_of(way, asked | 1 << SIGKILL, &v) == EINVAL, "%s: KILL", w);
    CHECK(signals_of(way, asked, &f) == 0, "%s: signals: %ld", w, (long)f);
    CHECK(signals_of(way, 1 << SIGTERM, &v) == EBUSY, "%s: TERM twice", w);
    CHECK(signals_of(way, 1 << SIGHUP | 1 << SIGUSR1, &g) == 0, "%s: others: %ld", w, (long)g);
    CHECK(child_recv(way, f, b, sizeof b, 0) == -ETIMEDOUT, "%s: none", w);
    kill(getpid(), SIGWINCH);
    kill(getpid(), SIGTERM);
    kill(getpid(), SIGINT);
    kill(getpid(), SIGINT);
    CHECK(child_recv(way, g, b, sizeof b, 0) == -ETIMEDOUT, "%s: the other's", w);
    CHECK(child_recv(way, f, b, 2, INT64_MAX) == 2 && b[0] == SIGINT && b[1] == SIGTERM, "%s: two: %d %d", w, b[0], b[1]);
    CHECK(child_recv(way, f, b, sizeof b, INT64_MAX) == 1 && b[0] == SIGWINCH, "%s: the third", w);
    CHECK(child_recv(way, f, b, sizeof b, 0) == -ETIMEDOUT, "%s: no more", w);
    pthread_t t;
    int sig = SIGTERM;
    pthread_create(&t, NULL, kill_later, &sig);
    CHECK(child_recv(way, f, b, sizeof b, INT64_MAX) == 1 && b[0] == SIGTERM, "%s: waited for", w);
    pthread_join(t, NULL);
    WeirDevOp k = op_of(WEIR_DEV_KILL);
    k.fd = g;
    k.x = SIGUSR1;
    CHECK(run_way(way, &k, &v), "%s: kill: %ld", w, (long)v);
    CHECK(child_recv(way, g, b, sizeof b, INT64_MAX) == 1 && b[0] == SIGUSR1, "%s: its own", w);
    k.x = SIGHUP; /* ignored since the start */
    CHECK(run_way(way, &k, &v), "%s: HUP: %ld", w, (long)v);
    CHECK(child_recv(way, g, b, sizeof b, weir_dev_now() + 2000000) == -ETIMEDOUT, "%s: HUP comes", w);
    k.x = SIGINT;
    CHECK(!run_way(way, &k, &v) && v == EINVAL, "%s: the other's: %ld", w, (long)v);
    WeirDevOp p = op_of(WEIR_DEV_POLL);
    p.fd = f;
    p.x = WEIR_DEV_POLLIN;
    p.y = 0;
    CHECK(!run_way(way, &p, &v) && v == ETIMEDOUT, "%s: poll of none: %ld", w, (long)v);
    kill(getpid(), SIGINT);
    p.y = INT64_MAX;
    CHECK(run_way(way, &p, &v) && v == WEIR_DEV_POLLIN, "%s: poll: %ld", w, (long)v);
    dev_close_fd(f);
    dev_close_fd(g);
    sigaction(SIGINT, NULL, &was);
    CHECK(was.sa_handler == SIG_DFL, "%s: INT is not given back", w);
    sigaction(SIGHUP, NULL, &was);
    CHECK(was.sa_handler == SIG_IGN, "%s: HUP is not ignored", w);
  }
  /* The two eventfds stay for the next. */
  CHECK(open_fds() <= before + 2, "%s: %d descriptors left", w, open_fds() - before);
  signal(SIGHUP, SIG_DFL);
}

/* All the child writes, each output's bytes in its `out`, up to `cap`; how it ended, -1 for a
 * failure. */
static int child_drain(int way, int64_t c, char out[2][64], size_t got[2]) {
  static uint8_t b[65536];
  got[0] = got[1] = 0;
  for (;;) {
    int64_t n = child_recv(way, c, b, sizeof b, INT64_MAX);
    if (n < 1 || (b[0] == 0 && n != 3)) return -1;
    if (b[0] == 0) return b[1] | b[2] << 8;
    int i = b[0] - 1;
    for (int64_t k = 1; k < n; k++, got[i]++) {
      if (out && got[i] < 63) out[i][got[i]] = (char)b[k], out[i][got[i] + 1] = 0;
    }
  }
}

static void child_checks(int way) {
  /* The directories of the search path stay open for the run. */
  WeirDevOp first = op_of(WEIR_DEV_SEARCH_PATH);
  int64_t opened;
  if (weir_dev_run(&first, &opened) == 1) dev_close_fd(opened);
  const char *w = way_name[way];
  int64_t c = 0, v = 0;
  char out[2][64] = {"", ""};
  size_t got[2];
  int sh = open("/bin/sh", O_RDONLY | O_CLOEXEC);
  CHECK(sh >= 0, "/bin/sh: %d", errno);
  if (child_dir < 0) child_dir = open("/", O_PATH | O_DIRECTORY | O_CLOEXEC);
  int before = open_fds();
#define SH(streams, text, input)                                                                  \
  CHECK(spawn(way, sh, streams, (const char *const[]){"sh", "-c", text, "x y", NULL}, input, &c), \
        "%s: spawn: errno %ld", w, (long)c)

  SH("122", "echo \"$0 $A\"; echo no >&2; exit 7", NULL);
  int end = child_drain(way, c, out, got);
  CHECK(end == 7 && !strcmp(out[0], "x y b c\n") && !strcmp(out[1], "no\n"), "%s: %d '%s' '%s'", w, end, out[0], out[1]);
  CHECK(child_drain(way, c, NULL, got) == 7, "%s: the end is told again", w);
  dev_close_fd(c);

  /* What is open here is not there but the three streams and the directory `ls` reads. */
  int leak = open("/", O_RDONLY);
  SH("122", "ls /proc/self/fd | tr '\\n' ' '", NULL);
  end = child_drain(way, c, out, got);
  CHECK(end == 0 && !strcmp(out[0], "0 1 2 3 "), "%s: descriptors %d '%s'", w, end, out[0]);
  dev_close_fd(c);
  close(leak);

  /* Default signals, and none blocked. */
  signal(SIGPIPE, SIG_IGN);
  SH("122", "grep -E 'Sig(Blk|Ign)' /proc/self/status | tr -d '\\n\\t'", NULL);
  end = child_drain(way, c, out, got);
  CHECK(!strcmp(out[0], "SigBlk:0000000000000000SigIgn:0000000000000000"), "%s: signals '%s'", w, out[0]);
  dev_close_fd(c);

  /* Both by one pipe, in the order they were written; there is no second. */
  SH("124", "echo one; echo two >&2; echo three", NULL);
  WeirDevOp second = op_of(WEIR_DEV_CHILD_PIPE);
  second.fd = c;
  second.x = 2;
  CHECK(!run_way(way, &second, &v) && v == EINVAL, "%s: a pipe of joined errors: %ld", w, (long)v);
  end = child_drain(way, c, out, got);
  CHECK(end == 0 && !strcmp(out[0], "one\ntwo\nthree\n") && got[1] == 0, "%s: joined %d '%s'", w, end, out[0]);
  dev_close_fd(c);
  /* The output's own place in this process is not closed by it. */
  SH("104", "test /proc/self/fd/1 -ef /proc/self/fd/2", NULL);
  CHECK(child_drain(way, c, out, got) == 0, "%s: errors where this process's output goes", w);
  dev_close_fd(c);
  CHECK(fcntl(1, F_GETFD) >= 0, "%s: this process's output is open", w);

  SH("322", "cat; cat", "some input");
  end = child_drain(way, c, out, got);
  CHECK(end == 0 && !strcmp(out[0], "some input"), "%s: input %d '%s'", w, end, out[0]);
  dev_close_fd(c);

  /* Ten megabytes on both at once. */
  SH("122", "head -c 10000000 /dev/zero & head -c 10000000 /dev/zero >&2; wait", NULL);
  end = child_drain(way, c, NULL, got);
  CHECK(end == 0 && got[0] == 10000000 && got[1] == 10000000, "%s: much %d %zu %zu", w, end, got[0], got[1]);
  dev_close_fd(c);

  /* One it leaves behind holds both pipes; the end does not wait for it, and in a group of its own
   * it goes with the descriptor. */
  int64_t start = weir_dev_now();
  SH("122g", "echo $$; sleep 1000 & exit 3", NULL);
  end = child_drain(way, c, out, got);
  CHECK(end == 3 && got[0] > 1, "%s: left behind %d '%s'", w, end, out[0]);
  CHECK(weir_dev_now() - start < INT64_C(20000000000), "%s: its end waited", w);
  pid_t group = (pid_t)atoi(out[0]);
  CHECK(kill(-group, 0) == 0, "%s: the group is there", w);
  dev_close_fd(c);
  for (int i = 0; i < 1000 && kill(-group, 0) == 0; i++) nanosleep(&(struct timespec){0, 1000000}, NULL);
  CHECK(kill(-group, 0) < 0, "%s: the group outlived its descriptor", w);

  /* The end of its pipes is nothing to read of it; its own end is. */
  SH("122", "exec >&- 2>&-; exec sleep 0.05", NULL);
  start = weir_dev_now();
  WeirDevOp poll_in = op_of(WEIR_DEV_POLL);
  poll_in.fd = c;
  poll_in.x = WEIR_DEV_POLLIN;
  poll_in.y = start + 10000000;
  CHECK(!run_way(way, &poll_in, &v) && v == ETIMEDOUT, "%s: polled closed pipes: %ld", w, (long)v);
  poll_in.y = INT64_MAX;
  CHECK(run_way(way, &poll_in, &v) && v == WEIR_DEV_POLLIN, "%s: polled its end: %ld", w, (long)v);
  uint8_t b[16];
  CHECK(child_recv(way, c, b, sizeof b, 0) == 3 && b[0] == 0, "%s: polled, then none", w);
  dev_close_fd(c);

  /* One that writes on and on is late all the same, and what it wrote is there for who looks. */
  SH("122", "exec yes", NULL);
  start = weir_dev_now();
  static uint8_t much[65536];
  do {
    v = child_recv(way, c, much, sizeof much, start + 20000000);
  } while (v > 0);
  CHECK(v == -ETIMEDOUT && weir_dev_now() - start < INT64_C(5000000000), "%s: a writer's deadline %ld", w, (long)v);
  WeirDevOp look = op_of(WEIR_DEV_RECV);
  look.fd = c;
  look.buf = much;
  look.len = sizeof much;
  look.x = start;
  int looked = 0;
  for (int i = 0; i < 2000 && !looked; i++) {
    looked = weir_dev_try(&look, &v);
    if (!looked) nanosleep(&(struct timespec){0, 1000000}, NULL);
  }
  CHECK(looked == 1 && much[0] == 1, "%s: a try past the deadline: %d", w, looked);
  dev_close_fd(c);

  /* One that left the group it was to lead dies with its descriptor. */
  int self = open("/proc/self/exe", O_RDONLY | O_CLOEXEC);
  char into[16];
  snprintf(into, sizeof into, "%d", (int)getpgrp());
  CHECK(spawn(way, self, "122g", (const char *const[]){"test", "leave-group", into, NULL}, NULL, &c), "%s: itself: errno %ld", w, (long)c);
  close(self);
  CHECK(child_recv(way, c, much, sizeof much, INT64_MAX) == 2 && much[1] == 'l', "%s: it left its group", w);
  start = weir_dev_now();
  dev_close_fd(c);
  CHECK(weir_dev_now() - start < INT64_C(5000000000), "%s: its close waited for it", w);

  /* What finds programs does nothing else, and what it finds is run and not read. */
  WeirDevOp o = op_of(WEIR_DEV_SEARCH_PATH);
  int64_t search = -1, found = -1;
  CHECK(run_way(way, &o, &search), "%s: the search path: errno %ld", w, (long)search);
  o = op_of(WEIR_DEV_FIND_PROGRAM);
  o.fd = search;
  const char *const names[] = {"sh", "../sh", "", "..", "no-such-program"};
  const int64_t says[] = {0, EINVAL, EINVAL, EINVAL, ENOENT};
  for (int i = 4; i >= 0; i--) {
    o.buf = (void *)names[i];
    o.len = strlen(names[i]);
    int ok = run_way(way, &o, &v);
    CHECK(ok ? says[i] == 0 : v == says[i], "%s: find \"%s\": %ld", w, names[i], (long)v);
    if (ok) found = v;
  }
  CHECK(spawn(way, (int)found, "122", (const char *const[]){"sh", "-c", "exit 6", NULL}, NULL, &c), "%s: the sh found: errno %ld", w, (long)c);
  CHECK(child_drain(way, c, NULL, got) == 6, "%s: the sh found ran", w);
  dev_close_fd(c);
  for (int k = 0; k < 2; k++) {
    int64_t fd = k ? found : search;
    WeirDevOp r = op_of(WEIR_DEV_READ_AT);
    r.fd = fd;
    r.buf = much;
    r.len = 8;
    CHECK(!run_way(way, &r, &v), "%s: read of %d", w, k);
    r.op = WEIR_DEV_WRITE_AT;
    CHECK(!run_way(way, &r, &v), "%s: write of %d", w, k);
    r.op = WEIR_DEV_LIST;
    r.x = 0;
    CHECK(!run_way(way, &r, &v), "%s: list of %d", w, k);
    r.op = WEIR_DEV_SIZE;
    CHECK(!run_way(way, &r, &v) && v == EBADF, "%s: size of %d: %ld", w, k, (long)v);
    r.op = WEIR_DEV_FSTAT;
    r.len = WEIR_DEV_STAT_LEN;
    CHECK(!run_way(way, &r, &v) && v == EBADF, "%s: stat of %d: %ld", w, k, (long)v);
    r = op_of(WEIR_DEV_OPENAT);
    r.fd = fd;
    r.buf = (void *)"sh";
    r.len = 2;
    r.x = WEIR_DEV_O_READ;
    CHECK(!run_way(way, &r, &v), "%s: open in %d", w, k);
    r.op = WEIR_DEV_FIND_PROGRAM;
    CHECK(k ? !run_way(way, &r, &v) && v == EINVAL : 1, "%s: find in a program: %ld", w, (long)v);
    dev_close_fd(fd);
  }

  /* A deadline, a signal, and no signal once it ended. */
  SH("122", "exec sleep 1000", NULL);
  start = weir_dev_now();
  v = child_recv(way, c, b, sizeof b, start + 5000000);
  CHECK(v == -ETIMEDOUT && weir_dev_now() - start >= 5000000, "%s: deadline %ld", w, (long)v);
  CHECK(child_recv(way, c, b, sizeof b, 0) == -ETIMEDOUT, "%s: a deadline passed", w);
  CHECK(child_recv(way, c, b, 2, 0) == -EINVAL, "%s: no room", w);
  WeirDevOp k = op_of(WEIR_DEV_KILL);
  k.fd = c;
  k.x = 65;
  CHECK(!run_way(way, &k, &v) && v == EINVAL, "%s: signal 65: %ld", w, (long)v);
  k.x = SIGTERM;
  CHECK(run_way(way, &k, &v), "%s: kill: %ld", w, (long)v);
  end = child_drain(way, c, NULL, got);
  CHECK(end == 256 + SIGTERM, "%s: killed %d", w, end);
  CHECK(!run_way(way, &k, &v) && v == ESRCH, "%s: kill of one that ended: %ld", w, (long)v);
  dev_close_fd(c);

  /* A close ends one that runs. */
  SH("122", "echo $$; exec sleep 1000", NULL);
  v = child_recv(way, c, b, sizeof b, INT64_MAX);
  b[v > 0 ? v : 0] = 0;
  group = (pid_t)atoi((char *)b + 1);
  CHECK(group > 1 && kill(group, 0) == 0, "%s: runs %d", w, group);
  dev_close_fd(c);
  CHECK(kill(group, 0) < 0 && errno == ESRCH, "%s: %d outlived its descriptor", w, group);

  /* Pipes taken: both ways at once, and the end alone on the child. */
  SH("222", "read a; echo \"<$a>\"; cat >&2", NULL);
  WeirDevOp p = op_of(WEIR_DEV_CHILD_PIPE);
  int64_t pipe[3];
  p.fd = c;
  for (p.x = 0; p.x < 3; p.x++) CHECK(run_way(way, &p, &pipe[p.x]), "%s: pipe %ld", w, (long)p.x);
  p.x = 1;
  CHECK(!run_way(way, &p, &v) && v == EINVAL, "%s: a pipe taken twice: %ld", w, (long)v);
  CHECK(child_recv(way, pipe[1], b, sizeof b, weir_dev_now() + 2000000) == -ETIMEDOUT, "%s: an empty pipe", w);
  WeirDevOp s = op_of(WEIR_DEV_SEND);
  s.fd = pipe[0];
  s.buf = (void *)"ab\nrest";
  s.len = 7;
  CHECK(run_way(way, &s, &v) && v == 7, "%s: send: %ld", w, (long)v);
  v = child_recv(way, pipe[1], b, sizeof b, INT64_MAX);
  CHECK(v == 5 && !memcmp(b, "<ab>\n", 5), "%s: a pipe: %ld", w, (long)v);
  dev_close_fd(pipe[0]);
  v = child_recv(way, pipe[2], b, sizeof b, INT64_MAX);
  CHECK(v == 4 && !memcmp(b, "rest", 4), "%s: the other: %ld", w, (long)v);
  CHECK(child_drain(way, c, NULL, got) == 0 && !got[0] && !got[1], "%s: its end alone", w);
  dev_close_fd(c);
  CHECK(child_recv(way, pipe[1], b, sizeof b, INT64_MAX) == 0, "%s: a pipe's end", w);
  dev_close_fd(pipe[1]);
  dev_close_fd(pipe[2]);

  /* A pipe nobody reads any more. */
  SH("211", "exec <&-; exec sleep 1000", NULL);
  p.x = 0;
  p.fd = c;
  CHECK(run_way(way, &p, &pipe[0]), "%s: its input", w);
  s.fd = pipe[0];
  for (int i = 0; i < 2000 && run_way(way, &s, &v); i++) nanosleep(&(struct timespec){0, 1000000}, NULL);
  CHECK(v == EPIPE, "%s: a broken pipe: %ld", w, (long)v);
  dev_close_fd(pipe[0]);
  dev_close_fd(c);

  /* What cannot run, and a record that is none. */
  char path[] = "/tmp/weir_rt_child_XXXXXX";
  int fd = mkstemp(path);
  const char *const args[] = {"p", "arg", NULL};
  CHECK(write(fd, "echo", 4) == 4 && fchmod(fd, 0600) == 0, "make a program");
  close(fd);
  fd = open(path, O_RDONLY | O_CLOEXEC);
  CHECK(!spawn(way, fd, "122", args, NULL, &v) && v == EACCES, "%s: no permission: %ld", w, (long)v);
  chmod(path, 0700);
  CHECK(!spawn(way, fd, "122", args, NULL, &v) && v == ENOEXEC, "%s: no program: %ld", w, (long)v);
  CHECK(!spawn(way, sh, "422", args, NULL, &v) && v == EINVAL, "%s: a stream of no kind: %ld", w, (long)v);
  CHECK(!spawn(way, sh, "142", args, NULL, &v) && v == EINVAL, "%s: an output that goes to itself: %ld", w, (long)v);
  CHECK(!spawn(way, sh, "123", args, NULL, &v) && v == EINVAL, "%s: errors of the input's kind: %ld", w, (long)v);
  CHECK(!spawn(way, sh, "122", args, "input", &v) && v == EINVAL, "%s: input nobody reads: %ld", w, (long)v);
  CHECK(!spawn(way, sh, "122", (const char *const[]){NULL}, NULL, &v) && v == EINVAL, "%s: no arguments: %ld", w, (long)v);
  close(fd);
  /* A script, just written: another process between its clone and its exec may hold the writer. */
  fd = open(path, O_WRONLY | O_TRUNC | O_CLOEXEC);
  CHECK(write(fd, "#!/bin/sh\necho \"$1\"\n", 20) == 20, "make a script");
  close(fd);
  fd = open(path, O_RDONLY | O_CLOEXEC);
  CHECK(spawn(way, fd, "122", args, NULL, &c), "%s: a script: %ld", w, (long)c);
  end = child_drain(way, c, out, got);
  CHECK(end == 0 && !strcmp(out[0], "arg\n"), "%s: a script: %d '%s' '%s'", w, end, out[0], out[1]);
  dev_close_fd(c);
  close(fd);
  unlink(path);

  for (int i = 0; i < (way == ON_WORKER ? 1000 : 100); i++) {
    SH("122", ":", NULL);
    if (i % 2) CHECK(child_drain(way, c, NULL, got) == 0, "%s: child %d", w, i);
    dev_close_fd(c);
  }
#undef SH
  CHECK(open_fds() == before, "%s: %d descriptors, before %d", w, open_fds(), before);
  CHECK(waitpid(-1, NULL, WNOHANG) < 0 && errno == ECHILD, "%s: a child is left", w);
  close(sh);
}
#endif

#ifdef __linux__
/* Out of descriptors no search path opens, and none is taken for an empty one later; nor is a program
 * that cannot be looked for taken for one that is not there. */
static void search_checks(void) {
  struct rlimit was, few = {16, 16};
  static int held[64];
  WeirDevOp search = op_of(WEIR_DEV_SEARCH_PATH), find = op_of(WEIR_DEV_FIND_PROGRAM);
  int64_t path = -1, v = 0;
  getrlimit(RLIMIT_NOFILE, &was);
  few.rlim_max = was.rlim_max;
  for (int round = 0; round < 2; round++) {
    size_t n = 0;
    setrlimit(RLIMIT_NOFILE, &few);
    while (n < 64 && (held[n] = open("/dev/null", O_RDONLY | O_CLOEXEC)) >= 0) n++;
    /* The first round has room for some of the directories alone. */
    if (round == 0 && n > 1) close(held[--n]);
    int ok = weir_dev_run(round ? &find : &search, &v) == 1;
    CHECK(!ok && v == EMFILE, "round %d out of descriptors: %ld", round, (long)v);
    while (n > 0) close(held[--n]);
    setrlimit(RLIMIT_NOFILE, &was);
    if (round) break;
    CHECK(weir_dev_run(&search, &path) == 1, "the search path after: errno %ld", (long)path);
    find.fd = path;
    find.buf = (void *)"sh";
    find.len = 2;
  }
  CHECK(weir_dev_run(&find, &v) == 1, "sh on the PATH of the start: errno %ld", (long)v);
  dev_close_fd(v);
  dev_close_fd(path);
}
#endif

/* The system's resolver, the harness's own: `hang` answers once `resolver_ends`, `two` has two
 * addresses, any other name none. */
static int resolver_ends, resolver_asked, resolver_back;

int getaddrinfo(const char *name, const char *service, const struct addrinfo *want, struct addrinfo **out) {
  (void)service;
  (void)want;
  __atomic_fetch_add(&resolver_asked, 1, __ATOMIC_SEQ_CST);
  if (strcmp(name, "hang") == 0) {
    while (!__atomic_load_n(&resolver_ends, __ATOMIC_SEQ_CST)) nanosleep(&(struct timespec){.tv_nsec = 1000000}, NULL);
    __atomic_fetch_add(&resolver_back, 1, __ATOMIC_SEQ_CST);
  } else if (strcmp(name, "two") != 0) {
    return EAI_NONAME;
  }
  struct {
    struct addrinfo info;
    struct sockaddr_in at;
  } *all = calloc(2, sizeof *all);
  for (int i = 0; i < 2; i++) {
    all[i].at.sin_family = AF_INET;
    all[i].at.sin_addr.s_addr = htonl(0x0a000001 + (uint32_t)i);
    all[i].info.ai_family = AF_INET;
    all[i].info.ai_addr = (struct sockaddr *)&all[i].at;
    all[i].info.ai_next = i ? NULL : &all[1].info;
  }
  *out = &all[0].info;
  return 0;
}

void freeaddrinfo(struct addrinfo *all) { free(all); }

static WeirDevOp look_of(const char *name, uint8_t *to, uint64_t cap) {
  WeirDevOp o = op_of(WEIR_DEV_RESOLVE);
  o.buf = (void *)name;
  o.len = strlen(name);
  o.buf2 = to;
  o.len2 = cap;
  o.x = INT64_MAX;
  return o;
}

static void look_is(const char *name, uint64_t cap, int ok, int64_t val, int first) {
  uint8_t to[48];
  memset(to, 0x5a, sizeof to);
  WeirDevOp o = look_of(name, to, cap);
  int64_t v = 0;
  int r = (int)weir_dev_run(&o, &v);
  CHECK(r == ok && v == val, "look-up of %s: ok=%d val=%ld", name, r, (long)v);
  CHECK(to[0] == first, "look-up of %s wrote %d first", name, to[0]);
}

/* A look-up ends when it is said to, whatever the resolver does; a file op waits for none; and a
 * resolver that comes back late writes to nobody. */
static void test_look_ups(void) {
  static uint8_t to[8][48];
  memset(to, 0x5a, sizeof to);
  int64_t began = weir_dev_now();
  for (int i = 0; i < 8; i++) {
    WeirDevOp o = look_of("hang", to[i], 48);
    submit(0, 700 + (uint64_t)i, &o);
  }
  WeirDevOp cwd = op_of(WEIR_DEV_CWD);
  submit(0, 710, &cwd);
  WeirDevCqe c = wait_key(0, 710);
  CHECK(c.ok == 1 && weir_dev_now() - began < WEIR_DEV_LOOK_NS / 2, "a file op beside look-ups took %ld ns",
        (long)(weir_dev_now() - began));
  if (c.ok) dev_close_fd(c.val);
  for (int i = 0; i < 8; i++) {
    c = wait_key(0, 700 + (uint64_t)i);
    CHECK(c.ok == 0 && c.val == EAGAIN, "a look-up that hangs: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  }
  int64_t took = weir_dev_now() - began;
  CHECK(took >= WEIR_DEV_LOOK_NS && took < 5 * WEIR_DEV_LOOK_NS, "eight look-ups that hang took %ld ns", (long)took);
  /* A deadline before that ends one, whether a thread had it or, with four at work, none. */
  for (int i = 0; i < 6; i++) {
    WeirDevOp o = look_of("hang", to[i], 48);
    if (i > 3) o.x = weir_dev_now() + WEIR_DEV_LOOK_NS / 4;
    submit(0, 730 + (uint64_t)i, &o);
  }
  began = weir_dev_now();
  for (int i = 4; i < 6; i++) {
    c = wait_key(0, 730 + (uint64_t)i);
    CHECK(c.ok == 0 && c.val == ETIMEDOUT, "a look-up with a deadline: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  }
  CHECK(weir_dev_now() - began < WEIR_DEV_LOOK_NS * 3 / 4, "a look-up went past its deadline");
  for (int i = 0; i < 4; i++) wait_key(0, 730 + (uint64_t)i);
  /* The threads that hang are not waited for. */
  look_is("two", 48, 1, 2, 4);
  look_is("hang", 48, 0, EAGAIN, 0x5a);
  int back = resolver_asked - 1;
  __atomic_store_n(&resolver_ends, 1, __ATOMIC_SEQ_CST);
  while (__atomic_load_n(&resolver_back, __ATOMIC_SEQ_CST) < back) nanosleep(&(struct timespec){.tv_nsec = 1000000}, NULL);
  look_is("two", 48, 1, 2, 4);
  for (int i = 0; i < 8; i++) CHECK(to[i][0] == 0x5a, "a late resolver wrote to look-up %d", i);
  look_is("two", 47, 0, ERANGE, 0x5a);
  look_is("none", 48, 0, ENOENT, 0x5a);
  int asked = __atomic_load_n(&resolver_asked, __ATOMIC_SEQ_CST);
  look_is("localhost", 48, 1, 2, 6);
  look_is("a.LocalHost.", 48, 1, 2, 6);
  look_is("localhost..", 48, 0, ENOENT, 0x5a);
  look_is("127.0.0.1", 24, 1, 1, 4);
  look_is("0X7f000001", 48, 0, ENOENT, 0x5a);
  look_is("127.1", 48, 0, ENOENT, 0x5a);
  CHECK(__atomic_load_n(&resolver_asked, __ATOMIC_SEQ_CST) == asked, "a name of the host's own was asked for");
}

/* RECV_FROM of a connection takes nothing of it, and RECV of a socket of datagrams leaves the next
 * one to be found. */
static void test_kinds(void) {
  uint8_t got[8] = {0}, by[WEIR_DEV_ADDR_LEN_V6], at[WEIR_DEV_ADDR_LEN_V6];
  int64_t v = 0;
  WeirDevOp l = op_of(WEIR_DEV_LISTEN);
  at_addr(&l, v4(0x7f000001, 0));
  l.x = 4;
  CHECK(weir_dev_run(&l, &v) == 1, "listen: errno %ld", (long)v);
  int64_t lfd = v;
  WeirDevOp n = op_of(WEIR_DEV_SOCKNAME);
  n.fd = lfd;
  n.buf = at;
  n.len = sizeof at;
  CHECK(weir_dev_run(&n, &v) == 1, "sockname: errno %ld", (long)v);
  WeirDevOp o = op_of(WEIR_DEV_CONNECT);
  o.buf = at;
  o.len = WEIR_DEV_ADDR_LEN;
  CHECK(weir_dev_run(&o, &v) == 1, "connect: errno %ld", (long)v);
  int64_t cfd = v;
  o = op_of(WEIR_DEV_ACCEPT);
  o.fd = lfd;
  CHECK(weir_dev_run(&o, &v) == 1, "accept: errno %ld", (long)v);
  int64_t sfd = v;
  CHECK(write((int)cfd, "abcdef", 6) == 6, "write: errno %d", errno);
  o = op_of(WEIR_DEV_RECV_FROM);
  o.fd = sfd;
  o.x = INT64_MAX;
  o.buf = got;
  o.len = 3;
  o.buf2 = by;
  o.len2 = sizeof by;
  CHECK(weir_dev_run(&o, &v) == 0 && v == EINVAL, "recv_from of a connection: %ld", (long)v);
  o = op_of(WEIR_DEV_RECV);
  o.fd = sfd;
  o.buf = got;
  o.len = sizeof got;
  CHECK(weir_dev_run(&o, &v) == 1 && v == 6 && memcmp(got, "abcdef", 6) == 0, "its bytes after: %ld", (long)v);
  dev_close_fd(cfd);
  dev_close_fd(sfd);
  dev_close_fd(lfd);

  WeirDevOp b = op_of(WEIR_DEV_BIND);
  at_addr(&b, v4(0x7f000001, 0));
  CHECK(weir_dev_run(&b, &v) == 1, "bind: errno %ld", (long)v);
  int64_t ufd = v;
  n.fd = ufd;
  CHECK(weir_dev_run(&n, &v) == 1, "sockname: errno %ld", (long)v);
  o.fd = ufd;
  o.len = 4;
  submit(0, 720, &o);
  weir_dev_reap(0, stash, 0, 0); /* waits: the socket is registered */
  for (int i = 0; i < 2; i++) {
    WeirDevOp s = op_of(WEIR_DEV_SEND_TO);
    s.fd = ufd;
    s.x = INT64_MAX;
    s.buf = (void *)"xy";
    s.len = 2;
    s.buf2 = at;
    s.len2 = WEIR_DEV_ADDR_LEN;
    CHECK(weir_dev_run(&s, &v) == 1, "send_to: errno %ld", (long)v);
  }
  WeirDevCqe c = wait_key(0, 720);
  CHECK(c.ok == 1 && c.val == 2, "the first datagram: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  int64_t due = weir_dev_now() + 2000000000; /* at which it would be found all the same */
  o.x = due;
  submit(0, 721, &o);
  c = wait_key(0, 721);
  CHECK(c.ok == 1 && c.val == 2, "the second datagram: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  CHECK(weir_dev_now() < due, "the second datagram was found at its deadline alone");
  dev_close_fd(ufd);
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "leave-group")) { /* a child of `child_checks` */
    setpgid(0, (pid_t)atoi(argv[2]));
    if (write(1, "l", 1) == 1) sleep(30);
    return 0;
  }
  /* Workers 0 and 1 serve the ops below (`wait_key` reaps both); worker 2 starts only to attach. */
  if (weir_dev_init(3, getenv("WEIR_DEVICE")) != 0) {
    fprintf(stderr, "weir_dev_init failed\n");
    return 1;
  }
  printf("backend %s\n", weir_dev_backend());
#ifdef __linux__
  /* PATH is the one the runtime handed over at the start. */
  weir_dev_args(NULL, getenv("PATH"));
  setenv("PATH", "/nowhere", 1);
  search_checks();
#endif
  getrandom_checks();
  realtime_checks();
  deadline_checks();
  deadline_races(0);
  deadline_races(1);
#ifdef __linux__
  for (int way = 0; way < WAYS; way++) child_checks(way);
  for (int way = 0; way < WAYS; way++) signal_checks(way);
#endif

  /* TIMEOUT: completes after the delay. */
  WeirDevOp t = op_of(WEIR_DEV_TIMEOUT);
  t.x = 5 * 1000 * 1000;
  submit(0, 1, &t);
  WeirDevCqe c = wait_key(0, 1);
  CHECK(c.ok == 1 && c.val == 0, "timeout: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  /* TIMEOUTs complete in deadline order, not submission order, and none before its delay. With
   * no descriptor left (RLIMIT_NOFILE 0, so any new fd fails EMFILE) a timer still waits: it
   * needs no fd. Worker 2, not started yet, cannot attach then; the failure is not kept, so it
   * attaches once the limit is restored (decision 576). */
  {
    struct rlimit nofile;
    CHECK(getrlimit(RLIMIT_NOFILE, &nofile) == 0, "getrlimit: %d", errno);
    struct rlimit zero = {.rlim_cur = 0, .rlim_max = nofile.rlim_max};
    CHECK(setrlimit(RLIMIT_NOFILE, &zero) == 0, "setrlimit: %d", errno);
    CHECK(open("/dev/null", O_RDONLY) < 0 && errno == EMFILE, "open under RLIMIT_NOFILE 0");
    CHECK(weir_dev_attach(2) == -EMFILE, "attach under RLIMIT_NOFILE 0");
    CHECK(weir_dev_attach(2) == -EMFILE, "a second attach under RLIMIT_NOFILE 0");
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    int64_t delays[3] = {30, 10, 20}; /* ms, keys 30, 31, 32 */
    for (int i = 0; i < 3; i++) {
      WeirDevOp d = op_of(WEIR_DEV_TIMEOUT);
      d.x = delays[i] * 1000 * 1000;
      submit(0, 30 + (uint64_t)i, &d);
    }
    uint64_t order[3];
    int fired = 0;
    while (fired < 3) {
      WeirDevCqe buf[4];
      int n = weir_dev_reap(0, buf, 4, 1);
      for (int i = 0; i < n && fired < 3; i++) {
        CHECK(buf[i].ok == 1 && buf[i].val == 0, "timer %lu under EMFILE: ok=%ld val=%ld",
              (unsigned long)buf[i].key, (long)buf[i].ok, (long)buf[i].val);
        order[fired++] = buf[i].key;
      }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    int64_t ms = (t1.tv_sec - t0.tv_sec) * 1000 + (t1.tv_nsec - t0.tv_nsec) / 1000000;
    CHECK(order[0] == 31 && order[1] == 32 && order[2] == 30, "timer order %lu %lu %lu",
          (unsigned long)order[0], (unsigned long)order[1], (unsigned long)order[2]);
    CHECK(ms >= 30, "timers done after %ld ms, before the longest delay", (long)ms);
    CHECK(setrlimit(RLIMIT_NOFILE, &nofile) == 0, "restore RLIMIT_NOFILE: %d", errno);
    CHECK(weir_dev_attach(2) == 0, "attach once descriptors are free");
  }

  /* Linux can reserve the port for the later wildcard bind with a non-listening socket. */
#ifndef __APPLE__
  int one = 1;
  struct sockaddr_in held = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
  socklen_t heldlen = sizeof held;
  int hold = socket(AF_INET, SOCK_STREAM, 0);
  CHECK(hold >= 0 && setsockopt(hold, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) == 0 &&
            bind(hold, (struct sockaddr *)&held, sizeof held) == 0 &&
            getsockname(hold, (struct sockaddr *)&held, &heldlen) == 0,
        "hold a loopback port: errno %d", errno);
  int port = ntohs(held.sin_port);
#else
  int port = 0;
#endif
  WeirDevAddr lo = v4(INADDR_LOOPBACK, (uint16_t)port);
  WeirDevOp l = op_of(WEIR_DEV_LISTEN);
  at_addr(&l, lo);
  l.x = 8;
  submit(0, 2, &l);
  c = wait_key(0, 2);
  CHECK(c.ok == 1, "listen: errno %ld", (long)c.val);
  int64_t lfd = c.val;
#ifdef __APPLE__
  lo = v4(INADDR_LOOPBACK, bound_port((int)lfd));
#endif

  WeirDevOp acc = op_of(WEIR_DEV_ACCEPT);
  acc.fd = lfd;
  submit(0, 3, &acc);
  WeirDevOp con = op_of(WEIR_DEV_CONNECT);
  at_addr(&con, lo);
  submit(1, 4, &con);
  c = wait_key(1, 4);
  CHECK(c.ok == 1, "connect: errno %ld", (long)c.val);
  int64_t cfd = c.val;
  c = wait_key(0, 3);
  CHECK(c.ok == 1, "accept: errno %ld", (long)c.val);
  int64_t sfd = c.val;

  /* SEND on the client, RECV on the accepted socket. */
  char msg[] = "hello";
  WeirDevOp snd = op_of(WEIR_DEV_SEND);
  snd.fd = cfd;
  snd.buf = msg;
  snd.len = 5;
  submit(1, 5, &snd);
  c = wait_key(1, 5);
  CHECK(c.ok == 1 && c.val == 5, "send: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  char got[8] = {0};
  WeirDevOp rcv = op_of(WEIR_DEV_RECV);
  rcv.fd = sfd;
  rcv.buf = got;
  rcv.len = 8;
  submit(0, 6, &rcv);
  c = wait_key(0, 6);
  CHECK(c.ok == 1 && c.val == 5 && memcmp(got, "hello", 5) == 0, "recv: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);

  /* RECV blocks until the next byte arrives. */
  submit(0, 7, &rcv);
  char more[] = "x";
  WeirDevOp snd2 = op_of(WEIR_DEV_SEND);
  snd2.fd = cfd;
  snd2.buf = more;
  snd2.len = 1;
  submit(1, 8, &snd2);
  c = wait_key(0, 7);
  CHECK(c.ok == 1 && c.val == 1 && got[0] == 'x', "recv after second send: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);
  (void)wait_key(1, 8);

  WeirDevOp pl = op_of(WEIR_DEV_POLL);
  pl.fd = sfd;
  pl.x = 0x1 /* POLLIN */;
  submit(0, 9, &pl);
  WeirDevOp snd3 = op_of(WEIR_DEV_SEND);
  snd3.fd = cfd;
  snd3.buf = more;
  snd3.len = 1;
  submit(1, 10, &snd3);
  c = wait_key(0, 9);
  CHECK(c.ok == 1 && (c.val & 0x1), "poll POLLIN: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  (void)wait_key(1, 10);
  WeirDevOp rcv2 = op_of(WEIR_DEV_RECV);
  rcv2.fd = sfd;
  rcv2.buf = got;
  rcv2.len = 8;
  submit(0, 11, &rcv2);
  c = wait_key(0, 11);
  CHECK(c.ok == 1 && c.val == 1, "drain: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  /* Cancel: a RECV with nothing to read, and a long TIMEOUT. Each completes ECANCELED. */
  WeirDevOp blocked = op_of(WEIR_DEV_RECV);
  blocked.fd = sfd;
  blocked.buf = got;
  blocked.len = 8;
  submit(0, 12, &blocked);
  weir_dev_cancel(0, 12);
  c = wait_key(0, 12);
  CHECK(c.ok == 0 && c.val == ECANCELED, "cancel recv: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  WeirDevOp longt = op_of(WEIR_DEV_TIMEOUT);
  longt.x = 60LL * 1000 * 1000 * 1000;
  submit(0, 13, &longt);
  weir_dev_cancel(0, 13);
  c = wait_key(0, 13);
  CHECK(c.ok == 0 && c.val == ECANCELED, "cancel timeout: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  /* PARK_TIMEOUT is a timer: it expires as a TIMEOUT and a cancel (a wake's removal of it)
   * completes it ECANCELED, which rt.c answers `true` for a woken slot. */
  WeirDevOp park = op_of(WEIR_DEV_PARK_TIMEOUT);
  park.x = 1000 * 1000;
  submit(0, 14, &park);
  c = wait_key(0, 14);
  CHECK(c.ok == 1 && c.val == 0, "park expiry: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  park.x = 60LL * 1000 * 1000 * 1000;
  submit(0, 15, &park);
  weir_dev_cancel(0, 15);
  c = wait_key(0, 15);
  CHECK(c.ok == 0 && c.val == ECANCELED, "cancel park: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  /* An fd closed by one worker and its number reused still works on a worker that had registered
   * the old fd (decision 601): the close dropped that registration, and the epoll backend keeps
   * registrations between ops. Worker 0 waits on s3 (registering it), worker 1 closes it, a new
   * connection takes its number, and worker 0's recv on that number completes. */
  {
    WeirDevOp con3 = op_of(WEIR_DEV_CONNECT);
    at_addr(&con3, lo);
    submit(1, 70, &con3);
    submit(0, 71, &acc);
    c = wait_key(1, 70);
    int64_t c3 = c.val;
    c = wait_key(0, 71);
    int64_t s3 = c.val;
    char buf3[4] = {0};
    WeirDevOp r3 = op_of(WEIR_DEV_RECV);
    r3.fd = s3;
    r3.buf = buf3;
    r3.len = 4;
    submit(0, 72, &r3);
    WeirDevOp s3op = op_of(WEIR_DEV_SEND);
    s3op.fd = c3;
    s3op.buf = msg;
    s3op.len = 2;
    submit(1, 73, &s3op);
    (void)wait_key(1, 73);
    c = wait_key(0, 72);
    CHECK(c.ok == 1 && c.val == 2, "recv before the reuse: ok=%ld val=%ld", (long)c.ok, (long)c.val);
    WeirDevOp cl3 = op_of(WEIR_DEV_CLOSE);
    cl3.fd = s3;
    submit(1, 74, &cl3);
    c = wait_key(1, 74);
    CHECK(c.ok == 1, "close on worker 1: errno %ld", (long)c.val);
    submit(1, 75, &con3);
    submit(1, 76, &acc);
    c = wait_key(1, 75);
    int64_t c4 = c.val;
    c = wait_key(1, 76);
    int64_t s4 = c.val;
    int64_t reused = c4 == s3 ? c4 : s4 == s3 ? s4 : -1;
    CHECK(reused >= 0, "no new socket took fd %ld (got %ld, %ld)", (long)s3, (long)c4, (long)s4);
    if (reused >= 0) {
      r3.fd = reused;
      submit(0, 77, &r3);
      s3op.fd = reused == c4 ? s4 : c4;
      submit(1, 78, &s3op);
      (void)wait_key(1, 78);
      c = wait_key(0, 77);
      CHECK(c.ok == 1 && c.val == 2, "recv on a reused fd number: ok=%ld val=%ld", (long)c.ok, (long)c.val);
    }
    dev_close_fd(c3);
    dev_close_fd(c4);
    dev_close_fd(s4);
  }

  /* A peer's last bytes and its FIN in one batch (decision 604): the recv that takes the bytes
   * reads short, which on epoll clears the fd's recorded EPOLLIN, and the recv after it must still
   * read the end of stream, for which no new edge comes. */
  {
    WeirDevOp con5 = op_of(WEIR_DEV_CONNECT);
    at_addr(&con5, lo);
    submit(1, 80, &con5);
    submit(0, 81, &acc);
    c = wait_key(1, 80);
    int64_t c5 = c.val;
    c = wait_key(0, 81);
    int64_t s5 = c.val;
    char buf5[8] = {0};
    WeirDevOp r5 = op_of(WEIR_DEV_RECV);
    r5.fd = s5;
    r5.buf = buf5;
    r5.len = 8;
    submit(0, 82, &r5);
    CHECK(send((int)c5, "ab", 2, MSG_NOSIGNAL) == 2, "raw send: %s", strerror(errno));
    CHECK(shutdown((int)c5, SHUT_WR) == 0, "shutdown: %s", strerror(errno));
    c = wait_key(0, 82);
    CHECK(c.ok == 1 && c.val == 2, "recv before the end of stream: ok=%ld val=%ld", (long)c.ok, (long)c.val);
    submit(0, 83, &r5);
    c = wait_key(0, 83);
    CHECK(c.ok == 1 && c.val == 0, "recv at the end of stream: ok=%ld val=%ld", (long)c.ok, (long)c.val);
    dev_close_fd(c5);
    dev_close_fd(s5);
  }

  /* Regular file: OPENAT beneath a scratch directory, WRITE_AT, READ_AT, then the file system's
   * ops (`fs_checks`) and CLOSE with `y` set, which brings the written file to the device first
   * (rt.c sets it for a write no sync covers, decision 4508). */
  char dir[] = "/tmp/weir_rt_dev_XXXXXX";
  CHECK(mkdtemp(dir) != NULL, "mkdtemp: errno %d", errno);
  int dfd = open(dir, O_DIRECTORY | O_RDONLY | O_CLOEXEC);
  CHECK(dfd >= 0, "open the scratch directory: errno %d", errno);
  WeirDevOp of = op_of(WEIR_DEV_OPENAT);
  of.fd = dfd;
  of.buf = "f";
  of.len = 1;
  of.x = WEIR_DEV_O_READ | WEIR_DEV_O_WRITE | WEIR_DEV_O_CREATE | WEIR_DEV_O_TRUNC;
  submit(0, 14, &of);
  c = wait_key(0, 14);
  CHECK(c.ok == 1, "openat: errno %ld", (long)c.val);
  int64_t ffd = c.val;
  char data[] = "abc";
  WeirDevOp wr = op_of(WEIR_DEV_WRITE_AT);
  wr.fd = ffd;
  wr.buf = data;
  wr.len = 3;
  wr.x = 0;
  submit(0, 15, &wr);
  c = wait_key(0, 15);
  CHECK(c.ok == 1 && c.val == 3, "write_at: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  char back[4] = {0};
  WeirDevOp rd = op_of(WEIR_DEV_READ_AT);
  rd.fd = ffd;
  rd.buf = back;
  rd.len = 3;
  rd.x = 0;
  submit(0, 16, &rd);
  c = wait_key(0, 16);
  CHECK(c.ok == 1 && c.val == 3 && memcmp(back, "abc", 3) == 0, "read_at: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);

  /* Offsets pread refuses (decision 560): past INT64_MAX (io_uring would take -1 as the
   * file position), and an end past INT64_MAX. Each fails EINVAL and leaves the file as it was. */
  char zed[] = "Z";
  const int64_t bad_offs[] = {-1, INT64_MIN, INT64_MAX};
  for (int i = 0; i < 3; i++) {
    WeirDevOp bw = op_of(WEIR_DEV_WRITE_AT);
    bw.fd = ffd;
    bw.buf = zed;
    bw.len = 1;
    bw.x = bad_offs[i];
    submit(0, 30, &bw);
    c = wait_key(0, 30);
    CHECK(c.ok == 0 && c.val == EINVAL, "write_at %lld: ok=%ld val=%ld", (long long)bad_offs[i],
          (long)c.ok, (long)c.val);
    WeirDevOp br = op_of(WEIR_DEV_READ_AT);
    br.fd = ffd;
    br.buf = back;
    br.len = 1;
    br.x = bad_offs[i];
    submit(0, 31, &br);
    c = wait_key(0, 31);
    CHECK(c.ok == 0 && c.val == EINVAL, "read_at %lld: ok=%ld val=%ld", (long long)bad_offs[i],
          (long)c.ok, (long)c.val);
    int64_t rv = 0;
    int64_t rok = weir_dev_run(&bw, &rv);
    CHECK(rok == 0 && rv == EINVAL, "run write_at %lld: ok=%ld val=%ld", (long long)bad_offs[i],
          (long)rok, (long)rv);
  }
  memset(back, 0, sizeof back);
  CHECK(pread((int)ffd, back, 4, 0) == 3 && memcmp(back, "abc", 3) == 0,
        "file after refused writes: %.3s", back);

  /* Positional ops on fds that cannot seek fail ESPIPE, as pread and pwrite do: io_uring would move
   * bytes ignoring the offset. A pipe with its reader open, and a connected socket. */
  int pp[2];
  CHECK(pipe(pp) == 0 && fcntl(pp[0], F_SETFL, O_NONBLOCK) == 0 &&
            fcntl(pp[1], F_SETFL, O_NONBLOCK) == 0, "pipe: errno %d", errno);
  const int64_t unseekable[] = {pp[0], pp[1], sfd, cfd};
  for (int i = 0; i < 4; i++) {
    WeirDevOp sw = op_of(WEIR_DEV_WRITE_AT);
    sw.fd = unseekable[i];
    sw.buf = data;
    sw.len = 3;
    sw.x = 0;
    submit(0, 32, &sw);
    c = wait_key(0, 32);
    CHECK(c.ok == 0 && c.val == ESPIPE, "write_at unseekable %d: ok=%ld val=%ld", i, (long)c.ok,
          (long)c.val);
    WeirDevOp sr = op_of(WEIR_DEV_READ_AT);
    sr.fd = unseekable[i];
    sr.buf = back;
    sr.len = 3;
    sr.x = 0;
    submit(0, 33, &sr);
    c = wait_key(0, 33);
    CHECK(c.ok == 0 && c.val == ESPIPE, "read_at unseekable %d: ok=%ld val=%ld", i, (long)c.ok,
          (long)c.val);
    int64_t val;
    CHECK(weir_dev_run(&sw, &val) == 0 && val == ESPIPE, "run write_at unseekable %d", i);
    CHECK(weir_dev_run(&sr, &val) == 0 && val == ESPIPE, "run read_at unseekable %d", i);
  }
  char none_read[4];
  CHECK(read(pp[0], none_read, sizeof none_read) < 0 && errno == EAGAIN,
        "the pipe received bytes from a refused write_at");
  close(pp[0]);
  close(pp[1]);

  /* A wrong access mode on a seekable file remains EBADF, not ESPIPE. */
  WeirDevOp denied = wr;
  denied.fd = openat(dfd, "f", O_RDONLY | O_CLOEXEC);
  CHECK(denied.fd >= 0, "open read-only: errno %d", errno);
  int64_t denied_val;
  CHECK(weir_dev_run(&denied, &denied_val) == 0 && denied_val == EBADF, "write_at read-only");
  submit(0, 32, &denied);
  c = wait_key(0, 32);
  CHECK(c.ok == 0 && c.val == EBADF, "submitted write_at read-only: %ld", (long)c.val);
  dev_close_fd(denied.fd);

  /* A CONNECT address with port 0, a LISTEN or CONNECT record of another family, with a byte
   * after the family or cut short, and a LISTEN backlog below 1 or with an unknown flag fail
   * EINVAL; a LISTEN on port 0 binds a port the kernel picks (systems.md §27.7). */
  static const uint8_t bad_addrs[][WEIR_DEV_ADDR_LEN] = {{4, 0, 0, 0, 127, 0, 0, 1},
                                                         {2, 0, 1, 2, 127, 0, 0, 1},
                                                         {4, 1, 1, 2, 127, 0, 0, 1},
                                                         {6, 0, 1, 2, 127, 0, 0, 1},
                                                         {4, 0, 1, 2, 127, 0, 0, 1}};
  for (int i = 0; i < 5; i++) {
    uint64_t len = i == 4 ? WEIR_DEV_ADDR_LEN - 1 : WEIR_DEV_ADDR_LEN;
    if (i > 0) {
      WeirDevOp bl = op_of(WEIR_DEV_LISTEN);
      bl.buf = (void *)bad_addrs[i];
      bl.len = len;
      bl.x = 4;
      submit(0, 34, &bl);
      c = wait_key(0, 34);
      CHECK(c.ok == 0 && c.val == EINVAL, "listen address %d: ok=%ld val=%ld", i, (long)c.ok,
            (long)c.val);
    }
    WeirDevOp bc = op_of(WEIR_DEV_CONNECT);
    bc.buf = (void *)bad_addrs[i];
    bc.len = len;
    submit(1, 35, &bc);
    c = wait_key(1, 35);
    CHECK(c.ok == 0 && c.val == EINVAL, "connect address %d: ok=%ld val=%ld", i, (long)c.ok,
          (long)c.val);
  }
  const int64_t bad_backlogs[][2] = {{0, 0}, {-1, 0}, {4, 2}};
  for (int i = 0; i < 3; i++) {
    WeirDevOp bl = op_of(WEIR_DEV_LISTEN);
    at_addr(&bl, lo);
    bl.x = bad_backlogs[i][0];
    bl.y = bad_backlogs[i][1];
    submit(0, 36, &bl);
    c = wait_key(0, 36);
    CHECK(c.ok == 0 && c.val == EINVAL, "listen backlog %lld flags %lld: ok=%ld val=%ld",
          (long long)bad_backlogs[i][0], (long long)bad_backlogs[i][1], (long)c.ok, (long)c.val);
  }

  /* POLL asks for POLLIN and POLLOUT only: an empty mask (it would wait forever) or one with
   * EPOLLONESHOT, EPOLLET or EPOLLEXCLUSIVE (they would change the fd's shared registration) fails
   * EINVAL. A POLL on an fd that is not open fails EBADF on both backends. */
  const int64_t bad_masks[] = {0, 0x4 | (1 << 30), 0x4 | (INT64_C(1) << 31), 0x4 | (1 << 28), 0x2};
  for (int i = 0; i < 5; i++) {
    WeirDevOp bp = op_of(WEIR_DEV_POLL);
    bp.fd = cfd;
    bp.x = bad_masks[i];
    submit(0, 37, &bp);
    c = wait_key(0, 37);
    CHECK(c.ok == 0 && c.val == EINVAL, "poll mask %#llx: ok=%ld val=%ld",
          (long long)bad_masks[i], (long)c.ok, (long)c.val);
  }
  WeirDevOp po = op_of(WEIR_DEV_POLL);
  po.fd = cfd;
  po.x = 0x4 /* POLLOUT */;
  submit(0, 38, &po);
  c = wait_key(0, 38);
  CHECK(c.ok == 1 && (c.val & 0x4), "poll POLLOUT: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  int closed = dup((int)cfd);
  close(closed);
  WeirDevOp pb = op_of(WEIR_DEV_POLL);
  pb.fd = closed;
  pb.x = 0x1;
  submit(0, 39, &pb);
  c = wait_key(0, 39);
  CHECK(c.ok == 0 && c.val == EBADF, "poll closed fd: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  fs_checks(dfd, ffd, cfd);
  list_kind_checks(dfd);
  list_shared_checks(dfd);
  list_kept_checks(dfd);
#ifdef __APPLE__
  FS_ERR(fs_op(75, WEIR_DEV_OPENAT, dfd, "f", NULL, WEIR_DEV_O_READ | WEIR_DEV_O_MAP),
         EOPNOTSUPP, "no snapshot lease on macOS");
#else
  map_checks(dfd);
  map_limit_checks(dfd);
#endif
  WeirDevOp cl = op_of(WEIR_DEV_CLOSE);
  cl.fd = ffd;
  cl.y = 1;
  submit(0, 17, &cl);
  c = wait_key(0, 17);
  CHECK(c.ok == 1 && c.val == 0, "close a written file: ok=%ld val=%ld", (long)c.ok, (long)c.val);
  CHECK(unlinkat(dfd, "f", 0) == 0, "unlink f: errno %d", errno);
  close(dfd);
  CHECK(rmdir(dir) == 0, "rmdir the scratch directory: errno %d", errno);

  /* Blocking form, no worker: CONNECT, then ACCEPT on the pending connection. */
  int64_t v = 0;
  WeirDevOp rc = op_of(WEIR_DEV_CONNECT);
  at_addr(&rc, lo);
  int64_t rok = weir_dev_run(&rc, &v);
  CHECK(rok == 1 && v > 0, "run connect: ok=%ld val=%ld", (long)rok, (long)v);
  WeirDevOp ra = op_of(WEIR_DEV_ACCEPT);
  ra.fd = lfd;
  rok = weir_dev_run(&ra, &v);
  CHECK(rok == 1 && v > 0, "run accept: ok=%ld val=%ld", (long)rok, (long)v);
  WeirDevOp rt = op_of(WEIR_DEV_TIMEOUT);
  rt.x = 1000000;
  rok = weir_dev_run(&rt, &v);
  CHECK(rok == 1 && v == 0, "run timeout");

  /* The cancellation signal predates both waits and is not consumed by either. */
  int cancel_fd = weir_dev_cancel_fd();
  CHECK(cancel_fd >= 0, "make cancel descriptor: %d", cancel_fd);
  if (cancel_fd >= 0) {
    weir_dev_cancel_fd_signal(cancel_fd);
    rt.x = INT64_MAX;
    for (int i = 0; i < 2; i++) {
      CHECK(weir_dev_run_in(&rt, &v, cancel_fd) == -1, "sticky cancel %d", i);
    }
    weir_dev_cancel_fd_close(cancel_fd);
  }

  /* Refused connect, both submitted and blocking, then address conflict on a wildcard listener. */
  WeirDevOp far = op_of(WEIR_DEV_CONNECT);
#ifdef __APPLE__
  /* XNU silently drops SYNs to bound but unconnected sockets. The connected client's local
   * port is reserved, but a SYN from a fresh peer matches no connection and gets a reset. */
  at_addr(&far, v4(INADDR_LOOPBACK, bound_port((int)cfd)));
#else
  at_addr(&far, v4(INADDR_LOOPBACK + 1, (uint16_t)port));
#endif
  submit(1, 90, &far);
  c = wait_key(1, 90);
  CHECK(c.ok == 0 && c.val == ECONNREFUSED, "connect to a non-listener: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);
  rok = weir_dev_run(&far, &v);
  CHECK(rok == 0 && v == ECONNREFUSED, "run connect to a non-listener: ok=%ld val=%ld", (long)rok,
        (long)v);
  WeirDevOp lc = op_of(WEIR_DEV_CLOSE);
  lc.fd = lfd;
  submit(0, 91, &lc);
  c = wait_key(0, 91);
  CHECK(c.ok == 1, "close the loopback listener: errno %ld", (long)c.val);
  WeirDevOp la = op_of(WEIR_DEV_LISTEN);
#ifdef __APPLE__
  at_addr(&la, v4(INADDR_ANY, 0));
#else
  at_addr(&la, v4(INADDR_ANY, (uint16_t)port));
#endif
  la.x = 8;
  submit(0, 92, &la);
  c = wait_key(0, 92);
  CHECK(c.ok == 1, "listen on 0.0.0.0: errno %ld", (long)c.val);
  int64_t afd = c.val;
#ifdef __APPLE__
  /* BSD permits more specific binds with SO_REUSEADDR, but not two identical listeners. */
  at_addr(&l, v4(INADDR_ANY, bound_port((int)afd)));
  at_addr(&con, v4(INADDR_LOOPBACK, bound_port((int)afd)));
#endif
  submit(0, 93, &l);
  c = wait_key(0, 93);
  CHECK(c.ok == 0 && c.val == EADDRINUSE, "listen on 127.0.0.1 beside 0.0.0.0: ok=%ld val=%ld",
        (long)c.ok, (long)c.val);
  WeirDevOp aa = op_of(WEIR_DEV_ACCEPT);
  aa.fd = afd;
  submit(0, 94, &aa);
  submit(1, 95, &con);
  c = wait_key(1, 95);
  CHECK(c.ok == 1, "connect 127.0.0.1 to a 0.0.0.0 listener: errno %ld", (long)c.val);
  if (c.ok == 1) close((int)c.val);
  c = wait_key(0, 94);
  CHECK(c.ok == 1, "accept on a 0.0.0.0 listener: errno %ld", (long)c.val);
  if (c.ok == 1) close((int)c.val);
  close((int)afd);

  /* Wake: a reap with nothing pending returns 0 once woken. */
  int w0 = 0;
  pthread_t th;
  pthread_create(&th, NULL, wake_later, &w0);
  WeirDevCqe none[4];
  weir_dev_sleep(0, 1);
  int n = weir_dev_reap(0, none, 4, 1);
  weir_dev_sleep(0, 0);
  pthread_join(th, NULL);
  CHECK(n == 0, "wake: reap returned %d", n);

  /* A reserved key is refused with EINVAL. */
  WeirDevOp rsv = op_of(WEIR_DEV_TIMEOUT);
  rsv.x = 0;
  uint64_t rkey = (UINT64_C(1) << 63) | 5;
  submit(0, rkey, &rsv);
  c = wait_key(0, rkey);
  CHECK(c.ok == 0 && c.val == EINVAL, "reserved key: ok=%ld val=%ld", (long)c.ok, (long)c.val);

  /* Closing an fd fails the ops waiting on it with ECANCELED. io_uring keeps a pending op's file
   * open, so there the op is cancelled first. */
  int sp[2];
  CHECK(socketpair(AF_UNIX, SOCK_STREAM, 0, sp) == 0 && fcntl(sp[0], F_SETFL, O_NONBLOCK) == 0,
        "socketpair: errno %d", errno);
  WeirDevOp pr = op_of(WEIR_DEV_RECV);
  pr.fd = sp[0];
  pr.buf = got;
  pr.len = 8;
  submit(0, 20, &pr);
  if (strcmp(weir_dev_backend(), "io_uring") == 0) weir_dev_cancel(0, 20);
  WeirDevOp pc = op_of(WEIR_DEV_CLOSE);
  pc.fd = sp[0];
  submit(0, 21, &pc);
  c = wait_key(0, 20);
  CHECK(c.ok == 0 && c.val == ECANCELED, "close drops recv: ok=%ld val=%ld", (long)c.ok,
        (long)c.val);
  c = wait_key(0, 21);
  CHECK(c.ok == 1, "close socket: errno %ld", (long)c.val);
  close(sp[1]);

  /* More completions than the ring holds, none reaped in between: the kernel keeps the overflow
   * until an enter with GETEVENTS flushes it. Every completion must still arrive. */
  char opath[64];
  snprintf(opath, sizeof opath, "/tmp/weir_rt_dev_ovf_%d", (int)getpid());
  int ofd = open(opath, O_RDWR | O_CREAT | O_TRUNC, 0600);
  CHECK(ofd >= 0, "overflow file: errno %d", errno);
  enum { OVF = 3000 };
  for (int i = 0; i < OVF; i++) {
    WeirDevOp ow = op_of(WEIR_DEV_WRITE_AT);
    ow.fd = ofd;
    ow.buf = data;
    ow.len = 1;
    ow.x = i;
    submit(0, 1000 + (uint64_t)i, &ow);
  }
  int seen = 0, bad = 0;
  WeirDevCqe batch[256];
  for (long spins = 0; seen < OVF && spins < 1000000L; spins++) {
    int n = weir_dev_reap(0, batch, 256, 0);
    for (int i = 0; i < n; i++) {
      if (batch[i].key < 1000 || batch[i].key >= 1000 + OVF) continue;
      seen++;
      if (batch[i].ok != 1 || batch[i].val != 1) bad++;
    }
  }
  CHECK(seen == OVF && bad == 0, "overflow: seen %d of %d, %d bad", seen, OVF, bad);
  close(ofd);
  unlink(opath);

  test_kinds();
  test_look_ups();

  if (failures) printf("FAILED %d\n", failures);
  else printf("ok\n");
  return failures ? 1 : 0;
}
