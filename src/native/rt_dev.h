/* rt_dev.h — real I/O backend for the native runtime (decision 390).
 * Design and rejected alternatives: docs/systems.md §11.12. Included by rt.c. */
#ifndef WEIR_RT_DEV_H
#define WEIR_RT_DEV_H

#include <arpa/inet.h>
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>

/* Workers in the pool. A thread takes one (weir_dev_attach) before it first submits or waits. */
#define WEIR_DEV_MAX_WORKERS 256

/* Op codes: `DeviceOp::code` (src/syntax/builtin.rs) assigns them and the lowering passes them; rt.c's
 * simulated device reads the same codes. */
enum {
  WEIR_DEV_RECV = 0,
  WEIR_DEV_SEND = 1,
  WEIR_DEV_READ_AT = 2,
  WEIR_DEV_WRITE_AT = 3,
  WEIR_DEV_ACCEPT = 4,
  WEIR_DEV_LISTEN = 5,
  WEIR_DEV_OPENAT = 6,
  WEIR_DEV_CLOSE = 7,
  WEIR_DEV_POLL = 8,
  WEIR_DEV_TIMEOUT = 9,
  WEIR_DEV_CONNECT = 10,
  WEIR_DEV_NOW = 11,
  WEIR_DEV_CWD = 12,
  WEIR_DEV_MKDIRAT = 13,
  WEIR_DEV_REMOVEAT = 14,
  WEIR_DEV_RENAMEAT = 15,
  WEIR_DEV_SIZE = 16,
  WEIR_DEV_LIST = 17,
  WEIR_DEV_PREOPEN = 18,
  WEIR_DEV_GETRANDOM = 19,
  WEIR_DEV_SYNC = 20,
  WEIR_DEV_REALTIME = 21,
  WEIR_DEV_STATAT = 22,
  WEIR_DEV_FSTAT = 23,
  WEIR_DEV_READLINKAT = 24,
  WEIR_DEV_SYMLINKAT = 25,
  WEIR_DEV_SHUTDOWN = 26,
  WEIR_DEV_SOCKNAME = 27,
  WEIR_DEV_PARK_TIMEOUT = 28,
  WEIR_DEV_LINKAT = 29,
  WEIR_DEV_SET_SIZE = 30,
  WEIR_DEV_LOCK = 31,
  WEIR_DEV_BIND = 32,
  WEIR_DEV_SEND_TO = 33,
  WEIR_DEV_RECV_FROM = 34,
  WEIR_DEV_SET_OPTION = 35,
  WEIR_DEV_GET_OPTION = 36,
  WEIR_DEV_RESOLVE = 37,
  WEIR_DEV_SPAWN = 38,
  WEIR_DEV_CHILD_PIPE = 39,
  WEIR_DEV_KILL = 40,
  WEIR_DEV_SEARCH_PATH = 41,
  WEIR_DEV_FIND_PROGRAM = 42,
  WEIR_DEV_SIGNALS = 43,
};

/* The metadata record STATAT and FSTAT write (systems.md §27.3): each field's name, byte offset
 * and width, little-endian. `syntax::StatField` is the one statement of the layout; mir.rs's
 * `device_records_are_rt_dev_hs` reads these rows and fails on any difference. */
#define WEIR_DEV_STAT_FIELDS(F)                                                                    \
  F(MASK, 0, 4)                                                                                    \
  F(MODE, 4, 4)                                                                                    \
  F(NLINK, 8, 4)                                                                                   \
  F(UID, 12, 4)                                                                                    \
  F(GID, 16, 4)                                                                                    \
  F(BLKSIZE, 20, 4)                                                                                \
  F(INO, 24, 8)                                                                                    \
  F(SIZE, 32, 8)                                                                                   \
  F(BLOCKS, 40, 8)                                                                                 \
  F(DEV, 48, 8)                                                                                    \
  F(RDEV, 56, 8)                                                                                   \
  F(ATIME_SEC, 64, 8)                                                                              \
  F(ATIME_NSEC, 72, 4)                                                                             \
  F(MTIME_SEC, 80, 8)                                                                              \
  F(MTIME_NSEC, 88, 4)                                                                             \
  F(CTIME_SEC, 96, 8)                                                                              \
  F(CTIME_NSEC, 104, 4)                                                                            \
  F(BTIME_SEC, 112, 8)                                                                             \
  F(BTIME_NSEC, 120, 4)
#define WEIR_DEV_STAT_LEN 128
/* statx's mask bits the record carries, every one (`syntax::STAT_MASK_ALL`). */
#define WEIR_DEV_STAT_MASK_ALL 0xfff

/* The address record, every address operand and what SOCKNAME writes (systems.md §27.2;
 * `syntax::AddrField`): the family byte, a zero byte, the port little-endian, IPv4's four octets
 * or IPv6's sixteen in order, then IPv6's scope id, little-endian. */
#define WEIR_DEV_ADDR_FIELDS(F)                                                                    \
  F(FAMILY, 0, 1)                                                                                  \
  F(PORT, 2, 2)                                                                                    \
  F(IP, 4, 4)                                                                                      \
  F(SCOPE, 20, 4)
#define WEIR_DEV_ADDR_LEN 8
#define WEIR_DEV_ADDR_LEN_V6 24
#define WEIR_DEV_ADDR_IPV4 4
#define WEIR_DEV_ADDR_IPV6 6

/* Each field's offset (`WEIR_DEV_STAT_MODE`) and width (`WEIR_DEV_STAT_MODE_W`). */
#define WEIR_DEV_FIELD_AT(name, at, width) WEIR_DEV_STAT_##name = at, WEIR_DEV_STAT_##name##_W = width,
enum { WEIR_DEV_STAT_FIELDS(WEIR_DEV_FIELD_AT) };
#undef WEIR_DEV_FIELD_AT
#define WEIR_DEV_FIELD_AT(name, at, width) WEIR_DEV_ADDR_##name = at, WEIR_DEV_ADDR_##name##_W = width,
enum { WEIR_DEV_ADDR_FIELDS(WEIR_DEV_FIELD_AT) };
#undef WEIR_DEV_FIELD_AT
_Static_assert(WEIR_DEV_STAT_BTIME_NSEC + WEIR_DEV_STAT_BTIME_NSEC_W <= WEIR_DEV_STAT_LEN,
               "the metadata record holds its last field");
_Static_assert(WEIR_DEV_ADDR_IP + WEIR_DEV_ADDR_IP_W <= WEIR_DEV_ADDR_LEN &&
                   WEIR_DEV_ADDR_SCOPE + WEIR_DEV_ADDR_SCOPE_W <= WEIR_DEV_ADDR_LEN_V6,
               "each address record holds its last field");

/* Writes the low `w` bytes of `v` little-endian at `b + at`: a record's field. */
static inline void weir_dev_put_le(uint8_t *b, int at, int w, uint64_t v) {
  for (int i = 0; i < w; i++) b[at + i] = (uint8_t)(v >> (8 * i));
}

/* The simulated wall clock's reading at device clock 0 (`syntax::SIM_WALL_EPOCH_NS`,
 * systems.md §27.5): 1 000 000 000 s since 1970. */
#define WEIR_DEV_SIM_WALL_EPOCH_NS INT64_C(1000000000000000000)

/* Operands by op. Result on success is `val` with ok=1.
 *   RECV, SEND          fd, buf, len, x=until bytes transferred (RECV 0 = EOF); may be short. RECV of
 *                                             a child descriptor: its next record's length
 *   READ_AT, WRITE_AT   fd, buf, len, x=off   bytes transferred; an fd that cannot seek: ESPIPE
 *   ACCEPT              fd=listener, x=until  new fd (nonblocking, cloexec)
 *   CWD                 (none)                the working directory, opened as a directory
 *   PREOPEN             buf/len=name          a new descriptor of the directory handed under
 *                                             `name` (`weir_dev_preopen`, `weir_dev_args`);
 *                                             EACCES for another
 *   OPENAT              fd=dir, buf/len=path, x=flags (WEIR_DEV_O_*), y=mode  fd (cloexec); with
 *                                             WEIR_DEV_O_MAP a mapping descriptor (`fs_map`); a
 *                                             file it creates has permissions `mode`
 *   MKDIRAT             fd=dir, buf/len=path, x=mode  0
 *   REMOVEAT            fd=dir, buf/len=path  0
 *   RENAMEAT            fd=dir, buf/len=from, buf2/len2=to, x=how (WEIR_DEV_RENAME_*)  0
 *   LINKAT              fd=dir, buf/len=from, buf2/len2=to  0
 *   SET_SIZE            fd, x=length, y=reserve (1 the blocks below it allocated first)  0
 *   LOCK                fd, x=how (WEIR_DEV_LOCK_*)  0, or EAGAIN: it never waits
 *   SIZE                fd                    the file's length
 *   SYNC                fd                    0 once fdatasync brought the file's data to the
 *                                             device (systems.md §21.14)
 *   LIST                fd=dir, buf, len, x=at  names written (NUL-terminated, sorted)
 *   CLOSE               fd, y=sync            0, or the first error of fdatasync (when `y` is
 *                                             nonzero: a write no sync covers) and close
 *   POLL                fd, x=poll mask, y=until  revents
 *   TIMEOUT             x=nanoseconds         0 after the delay
 *   NOW                 (none)                CLOCK_MONOTONIC in ns (weir_dev_now; never submitted)
 *   GETRANDOM           buf, len              (none) all of buf from getrandom(2)
 *                                             (weir_dev_getrandom; never submitted)
 *   LISTEN              buf/len=address, x=backlog, y=flags (WEIR_DEV_SHARE_PORT)  listening fd,
 *                                             bound to the address
 *   CONNECT             buf/len=address, x=until  connected fd, to the address
 *   BIND                buf/len=address, x=flags  a UDP socket bound to the address
 *   SEND_TO             fd, buf/len, buf2/len2=address, x=until  the datagram's length
 *   RECV_FROM           fd, buf/len, buf2/len2=record, x=until  the datagram's length, its
 *                                             sender's record in `buf2`
 *   SET_OPTION          fd, x=option, y=value  0
 *   GET_OPTION          fd, x=option          its value
 *   RESOLVE             buf/len=name, buf2/len2=out, x=until  how many WEIR_DEV_ADDR_LEN_V6-byte records
 *                                             it wrote
 *   SPAWN               fd=program, x=directory, buf/len=record (below)  a child descriptor, once
 *                                             the program runs
 *   CHILD_PIPE          fd=child, x=stream    this side's end of its pipe, once; EINVAL
 *   KILL                fd=child, x=signal    0, or ESRCH once it ended
 *   SEARCH_PATH         (none)                a descriptor of the directories PATH named
 *   FIND_PROGRAM        fd=search path, buf/len=name  the first program of that name there, open to
 *                                             be run alone; ENOENT, EACCES, EINVAL for a path
 *   SIGNALS             x=set                 a signal descriptor: RECV answers the numbers of those
 *                                             that came, KILL sends one; EINVAL, EBUSY
 *   REALTIME            (none)                CLOCK_REALTIME in ns, saturating (weir_dev_realtime;
 *                                             never submitted)
 *   STATAT              fd=dir, buf/len=path, buf2/len2=record, x=follow (1 the last link
 *                                             followed, 0 not)  WEIR_DEV_STAT_LEN, the record
 *   FSTAT               fd, buf/len=record    WEIR_DEV_STAT_LEN, the record of what fd names
 *   READLINKAT          fd=dir, buf/len=path, buf2/len2=out  the target's length; ERANGE without
 *                                             a byte to spare, EINVAL for a non-link
 *   SYMLINKAT           fd=dir, buf/len=target, buf2/len2=path  0
 *   SHUTDOWN            fd, x=how (0 read, 1 write, 2 both)  0; ENOTCONN on a listener
 *   SOCKNAME            fd, buf/len=record, x=peer  the length of the address record of its own end
 *                                             (peer 0) or its peer's (1)
 *   PARK_TIMEOUT        x=nanoseconds         0 after the delay, as TIMEOUT; rt.c completes a
 *                                             woken one `true` whatever the timer answers
 * An address is a record (WEIR_DEV_ADDR_FIELDS) of its family's length or longer, read by
 * `weir_dev_addr_read`. `until` is the instant of NOW's clock a wait ends at with ETIMEDOUT,
 * INT64_MAX for none (`weir_dev_until`). An op that can complete when it is submitted, or when its
 * deadline is seen, does: it is tried once more before it answers ETIMEDOUT, and then it moved
 * nothing. A cancel that comes first answers ECANCELED.
 * A path is bytes, resolved beneath `fd` (R-Path, systems.md §11.13): NUL is EINVAL, empty ENOENT,
 * absolute EXDEV, a final `.` or `..` of MKDIRAT, REMOVEAT, RENAMEAT, LINKAT or SYMLINKAT EINVAL, checked
 * lexically before any call. A record (STATAT, FSTAT, SOCKNAME) is written into a buffer shorter
 * than its length nowhere: ERANGE. Operands outside `weir_dev_operand_err`'s domain fail EINVAL
 * before the op acts.
 * Failure: ok=0, val=positive host errno. rt.c translates it to the program's errno. */
typedef struct {
  int64_t op;
  int64_t fd;
  void *buf;
  uint64_t len;
  int64_t x;
  int64_t y;
  void *buf2;
  uint64_t len2;
} WeirDevOp;

/* OPENAT's flags (decision 4131), Weir's on every device. */
enum {
  WEIR_DEV_O_READ = 1,
  WEIR_DEV_O_WRITE = 2,
  WEIR_DEV_O_CREATE = 4,
  WEIR_DEV_O_TRUNC = 8,
  WEIR_DEV_O_EXCL = 16,
  WEIR_DEV_O_DIR = 32,
  /* A snapshot of the file's bytes the descriptor holds, which `weir_dev_map_bytes` views
   * (R-Path clause 6); with READ alone. */
  WEIR_DEV_O_MAP = 64,
  /* Every write through the descriptor goes at the file's end; with WRITE. */
  WEIR_DEV_O_APPEND = 128,
  /* A last link is not followed: ELOOP. */
  WEIR_DEV_O_NOFOLLOW = 256,
  /* The descriptor's CLOSE brings nothing to the device; with WRITE. */
  WEIR_DEV_O_UNSYNCED = 512,
};

/* SPAWN's record: a byte of flags, a byte for each standard stream, how many arguments and how many
 * variables as little-endian u32s (WEIR_DEV_SPEC_HEAD bytes), each of them ended by a NUL, then the
 * bytes of a STREAM_BYTES input. */
#define WEIR_DEV_SPEC_HEAD 12
/* Its flag: the child leads a process group of its own. */
#define WEIR_DEV_SPAWN_GROUP 1
/* A stream: this process's, /dev/null, a pipe, of the input the record's bytes, and of the errors
 * what the output is. */
enum {
  WEIR_DEV_STREAM_INHERIT = 0,
  WEIR_DEV_STREAM_NULL = 1,
  WEIR_DEV_STREAM_PIPE = 2,
  WEIR_DEV_STREAM_BYTES = 3,
  WEIR_DEV_STREAM_OUTPUT = 4,
};

/* RECV of a child descriptor answers a record: a byte, 1 or 2, and that output's next bytes, or 0
 * and how the child ended, a little-endian u16: what it exited with, or 256 and its signal, and 128
 * more with a core. The least a RECV's buffer holds, and the length of the last: */
#define WEIR_DEV_CHILD_RECORD 3

/* RENAMEAT's `how`: replaces a taken `to`, refuses it (EEXIST), or swaps the two names. */
enum { WEIR_DEV_RENAME_REPLACE = 0, WEIR_DEV_RENAME_NOREPLACE = 1, WEIR_DEV_RENAME_EXCHANGE = 2 };

/* LOCK's `how`. */
enum { WEIR_DEV_LOCK_NONE = 0, WEIR_DEV_LOCK_SHARED = 1, WEIR_DEV_LOCK_EXCLUSIVE = 2 };

/* LISTEN's and BIND's flag: other sockets with it may bind the same port. */
#define WEIR_DEV_SHARE_PORT 1

/* The permissions a creation may ask for. */
#define WEIR_DEV_MODES 0777

/* Whether OPENAT's flags `f` lie in their domain (R-Path clause 2): no unknown bit, an access,
 * DIR with no write or MAP, CREATE, TRUNC, APPEND or UNSYNCED only with WRITE, EXCL only with CREATE,
 * MAP never with WRITE; else EINVAL. */
static inline int weir_dev_open_flags_ok(int64_t f) {
  int64_t all = WEIR_DEV_O_READ | WEIR_DEV_O_WRITE | WEIR_DEV_O_CREATE | WEIR_DEV_O_TRUNC |
                WEIR_DEV_O_EXCL | WEIR_DEV_O_DIR | WEIR_DEV_O_MAP | WEIR_DEV_O_APPEND |
                WEIR_DEV_O_NOFOLLOW | WEIR_DEV_O_UNSYNCED;
  if (f & ~all) return 0;
  if (f & WEIR_DEV_O_DIR) {
    return !(f & (WEIR_DEV_O_WRITE | WEIR_DEV_O_CREATE | WEIR_DEV_O_TRUNC | WEIR_DEV_O_EXCL |
                  WEIR_DEV_O_MAP | WEIR_DEV_O_APPEND | WEIR_DEV_O_UNSYNCED));
  }
  if (!(f & (WEIR_DEV_O_READ | WEIR_DEV_O_WRITE))) return 0;
  if ((f & (WEIR_DEV_O_CREATE | WEIR_DEV_O_TRUNC | WEIR_DEV_O_APPEND | WEIR_DEV_O_UNSYNCED)) &&
      !(f & WEIR_DEV_O_WRITE))
    return 0;
  if ((f & WEIR_DEV_O_MAP) && (f & WEIR_DEV_O_WRITE)) return 0;
  return !(f & WEIR_DEV_O_EXCL) || (f & WEIR_DEV_O_CREATE);
}

/* The file systems whose files a MAP open takes, by `statfs`'s `f_type`: ext2/3/4, btrfs, XFS,
 * tmpfs, F2FS and bcachefs, local ones whose every writer opens the file through the kernel that
 * breaks the lease (`fs_map`); any other is EOPNOTSUPP. The interpreter's `files::lease::LOCAL_FS`
 * lists the same (`local_file_systems_match_rt_dev`). */
#define WEIR_DEV_MAP_FS(F) F(0xEF53) F(0x9123683E) F(0x58465342) F(0x01021994) F(0xF2F52010) F(0xCA451A4E)

/* The mappings alive at once (`fs_map`'s slots); the next MAP open is EMFILE. The interpreter
 * counts its host snapshots against the same (`files::lease::MAP_SLOTS`). */
#define WEIR_DEV_MAP_SLOTS 256

/* A MAP open needs the address space of its mapping and of the copy a writer's break makes, this
 * many times its length, below `RLIMIT_AS`, besides the copies the live mappings still owe
 * (`map_affordable`; the interpreter's `files::lease::AS_COPIES`, whose earlier copies are made
 * and so in its address space already). */
#define WEIR_DEV_MAP_AS_COPIES 2

/* The file system's ops, which the real backends run on their file pool (decision 4134) and a
 * thread with no worker runs as a blocking call. A CLOSE joins them when it brings a file's data
 * to the device first (rt_dev.c `pooled`). */
static inline int weir_dev_file_op(int64_t op) {
  return op == WEIR_DEV_CWD || op == WEIR_DEV_OPENAT || op == WEIR_DEV_MKDIRAT ||
         op == WEIR_DEV_REMOVEAT || op == WEIR_DEV_RENAMEAT || op == WEIR_DEV_SIZE ||
         op == WEIR_DEV_LIST || op == WEIR_DEV_PREOPEN || op == WEIR_DEV_SYNC ||
         op == WEIR_DEV_STATAT || op == WEIR_DEV_FSTAT || op == WEIR_DEV_READLINKAT ||
         op == WEIR_DEV_SYMLINKAT || op == WEIR_DEV_LINKAT || op == WEIR_DEV_SET_SIZE ||
         op == WEIR_DEV_LOCK || op == WEIR_DEV_RESOLVE || op == WEIR_DEV_SPAWN ||
         op == WEIR_DEV_CHILD_PIPE || op == WEIR_DEV_KILL || op == WEIR_DEV_SEARCH_PATH ||
         op == WEIR_DEV_FIND_PROGRAM || op == WEIR_DEV_SIGNALS;
}

/* The signals SIGNALS may ask for, a bit each by Linux's numbers: HUP, INT, USR1, USR2, TERM and
 * WINCH. */
enum { WEIR_DEV_SIGNAL_LAST = 28 };
#define WEIR_DEV_SIGNAL_ALL INT64_C(0x10009406)

/* Whether `set` is one SIGNALS takes. */
static inline int weir_dev_signal_set(int64_t set) { return set != 0 && (set & ~WEIR_DEV_SIGNAL_ALL) == 0; }

/* Takes signals of `*came` into the `n` bytes at `b`, a byte each, the lowest number first: how many. */
static inline int64_t weir_dev_signal_take(uint32_t *came, uint8_t *b, uint64_t n) {
  int64_t k = 0;
  for (int sig = 1; sig <= WEIR_DEV_SIGNAL_LAST && (uint64_t)k < n; sig++) {
    if (!(*came >> sig & 1)) continue;
    *came &= ~(UINT32_C(1) << sig);
    b[k++] = (uint8_t)sig;
  }
  return k;
}

/* Which of a file op's buffers are paths, which a pool job copies (rt_dev.c `pool_post`): 1 for
 * `buf`, 2 for `buf2`; the others are the op's device loan, written in place. */
static inline int weir_dev_paths(int64_t op) {
  switch (op) {
  case WEIR_DEV_OPENAT:
  case WEIR_DEV_MKDIRAT:
  case WEIR_DEV_REMOVEAT:
  case WEIR_DEV_PREOPEN:
  case WEIR_DEV_STATAT:
  case WEIR_DEV_READLINKAT:
  case WEIR_DEV_RESOLVE:
    return 1;
  case WEIR_DEV_RENAMEAT:
  case WEIR_DEV_LINKAT:
  case WEIR_DEV_SYMLINKAT:
    return 1 | 2;
  default:
    return 0;
  }
}

/* The poll events a POLL may ask for: POLLIN (1) and POLLOUT (4), as poll.h and epoll number
 * them. */
#define WEIR_DEV_POLL_EVENTS 0x5

/* POLLIN, POLLOUT, POLLERR and POLLHUP, and the two of them a POLL answers unasked. */
enum { WEIR_DEV_POLLIN = 1, WEIR_DEV_POLLOUT = 4, WEIR_DEV_POLLERR = 8, WEIR_DEV_POLLHUP = 16 };
#define WEIR_DEV_POLL_UNASKED (WEIR_DEV_POLLERR | WEIR_DEV_POLLHUP)

/* The instant of NOW's clock at which the wait of `op` ends with ETIMEDOUT, its `until` operand:
 * INT64_MAX for none, and for an op that has no such operand. One before the clock's start has
 * passed as the start has. */
static inline int64_t weir_dev_until(int64_t op, int64_t x, int64_t y) {
  int64_t until = INT64_MAX;
  switch (op) {
  case WEIR_DEV_RECV:
  case WEIR_DEV_SEND:
  case WEIR_DEV_ACCEPT:
  case WEIR_DEV_CONNECT:
  case WEIR_DEV_SEND_TO:
  case WEIR_DEV_RECV_FROM:
  case WEIR_DEV_RESOLVE:
    until = x;
    break;
  case WEIR_DEV_POLL:
    until = y;
    break;
  }
  return until < 0 ? 0 : until;
}

/* A socket address: its family (WEIR_DEV_ADDR_IPV4 or _IPV6), its octets in order, IPv4's four
 * first and zeros after, its port and an IPv6 link-local address's scope id, 0 for any other,
 * whose scope the kernel does not look at either. */
typedef struct {
  uint8_t ip[16];
  uint32_t scope;
  uint16_t port;
  uint8_t family;
} WeirDevAddr;

/* The bytes of `a`'s record. */
static inline uint64_t weir_dev_addr_len(const WeirDevAddr *a) {
  return a->family == WEIR_DEV_ADDR_IPV6 ? WEIR_DEV_ADDR_LEN_V6 : WEIR_DEV_ADDR_LEN;
}

/* The bytes of `a`'s address. */
static inline size_t weir_dev_addr_octets(const WeirDevAddr *a) {
  return a->family == WEIR_DEV_ADDR_IPV6 ? 16 : WEIR_DEV_ADDR_IP_W;
}

/* The address record in `buf`'s `len` bytes, into `*a`: 0, or EINVAL for a family that is none or
 * a record cut short of its family's length. */
static inline int weir_dev_addr_read(const void *buf, uint64_t len, WeirDevAddr *a) {
  const uint8_t *b = (const uint8_t *)buf;
  *a = (WeirDevAddr){0};
  if (len < WEIR_DEV_ADDR_LEN || b[1] != 0) return EINVAL;
  a->family = b[0];
  if (b[0] != WEIR_DEV_ADDR_IPV4 && b[0] != WEIR_DEV_ADDR_IPV6) return EINVAL;
  if (len < weir_dev_addr_len(a)) return EINVAL;
  a->port = (uint16_t)(b[WEIR_DEV_ADDR_PORT] | b[WEIR_DEV_ADDR_PORT + 1] << 8);
  memcpy(a->ip, b + WEIR_DEV_ADDR_IP, weir_dev_addr_octets(a));
  if (a->ip[0] == 0xfe && (a->ip[1] & 0xc0) == 0x80 && b[0] == WEIR_DEV_ADDR_IPV6) {
    for (int i = 0; i < WEIR_DEV_ADDR_SCOPE_W; i++)
      a->scope |= (uint32_t)b[WEIR_DEV_ADDR_SCOPE + i] << (8 * i);
  }
  return 0;
}

/* Writes `a`'s record into `buf`: 0, or ERANGE when its `cap` bytes are short of it. */
static inline int weir_dev_addr_write(void *buf, uint64_t cap, const WeirDevAddr *a) {
  uint8_t *b = (uint8_t *)buf;
  uint64_t n = weir_dev_addr_len(a);
  if (cap < n) return ERANGE;
  memset(b, 0, n);
  weir_dev_put_le(b, WEIR_DEV_ADDR_FAMILY, WEIR_DEV_ADDR_FAMILY_W, a->family);
  weir_dev_put_le(b, WEIR_DEV_ADDR_PORT, WEIR_DEV_ADDR_PORT_W, a->port);
  memcpy(b + WEIR_DEV_ADDR_IP, a->ip, weir_dev_addr_octets(a));
  if (a->family == WEIR_DEV_ADDR_IPV6)
    weir_dev_put_le(b, WEIR_DEV_ADDR_SCOPE, WEIR_DEV_ADDR_SCOPE_W, a->scope);
  return 0;
}

/* Writes the `n` addresses at `a` into `buf`, WEIR_DEV_ADDR_LEN_V6 bytes each, zeros after a shorter
 * record: 0, or ERANGE when `cap` bytes are short of them. */
static inline int weir_dev_addrs_write(void *buf, uint64_t cap, const WeirDevAddr *a, int n) {
  if (cap / WEIR_DEV_ADDR_LEN_V6 < (uint64_t)n) return ERANGE;
  memset(buf, 0, (uint64_t)n * WEIR_DEV_ADDR_LEN_V6);
  for (int i = 0; i < n; i++)
    weir_dev_addr_write((uint8_t *)buf + i * WEIR_DEV_ADDR_LEN_V6, WEIR_DEV_ADDR_LEN_V6, &a[i]);
  return 0;
}

/* RESOLVE of a `name` that no table and no server is asked for: 1 for an address as text, now `*a`,
 * port 0; -EINVAL for one with a NUL in it; -ENOENT for one that is no such text and yet looks like
 * one, by a colon or a number at its end, or that has nothing between two dots or before the first;
 * and 0 for a name to look up. */
static inline int weir_dev_numeric(const char *name, uint64_t len, WeirDevAddr *a) {
  if (memchr(name, 0, len)) return -EINVAL;
  memset(a, 0, sizeof *a);
  char text[46]; /* the longest address and its NUL */
  if (len < sizeof text) {
    memcpy(text, name, len);
    text[len] = 0;
    a->family = WEIR_DEV_ADDR_IPV4;
    if (inet_pton(AF_INET, text, a->ip) == 1) return 1;
    a->family = WEIR_DEV_ADDR_IPV6;
    if (inet_pton(AF_INET6, text, a->ip) == 1) return 1;
  }
  uint64_t end = len && name[len - 1] == '.' ? len - 1 : len, at = end;
  while (at && name[at - 1] != '.') at--;
  int empty = 0;
  for (uint64_t i = 0; i < end; i++) empty |= name[i] == '.' && (i == 0 || i + 1 == end || name[i - 1] == '.');
  int hex = end - at >= 2 && name[at] == '0' && (name[at + 1] | 0x20) == 'x';
  int number = at < end;
  for (uint64_t i = at + (hex ? 2 : 0); i < end; i++) {
    char c = name[i], l = (char)(c | 0x20);
    number &= (c >= '0' && c <= '9') || (hex && l >= 'a' && l <= 'f');
  }
  return !end || empty || number || memchr(name, ':', len) ? -ENOENT : 0;
}

/* The addresses `a` of a `name` that is the host's own, `localhost` or one under it, which no server
 * is asked for (RFC 6761 6.3): how many, 0 for any other name. */
static inline int weir_dev_localhost(const char *name, uint64_t len, WeirDevAddr a[2]) {
  static const char own[] = "localhost";
  const uint64_t n = sizeof own - 1;
  if (len && name[len - 1] == '.') len--;
  if (len < n || strncasecmp(name + len - n, own, n) != 0 || (len > n && name[len - n - 1] != '.')) return 0;
  a[0] = (WeirDevAddr){.family = WEIR_DEV_ADDR_IPV6, .ip = {[15] = 1}};
  a[1] = (WeirDevAddr){.family = WEIR_DEV_ADDR_IPV4, .ip = {127, 0, 0, 1}};
  return 2;
}

/* Whether `a` is its family's address of no host, `0.0.0.0` or `::`: every address of the host to
 * a socket bound there, the host itself to what is sent there. */
static inline int weir_dev_addr_any(const WeirDevAddr *a) {
  static const uint8_t none[16];
  return memcmp(a->ip, none, sizeof none) == 0;
}

/* The host's own address of family `family` at `port`: `127.0.0.1` or `::1`. */
static inline WeirDevAddr weir_dev_addr_loopback(uint8_t family, uint16_t port) {
  WeirDevAddr a = {{0}, 0, port, family};
  if (family == WEIR_DEV_ADDR_IPV6) {
    a.ip[15] = 1;
  } else {
    a.ip[0] = 127;
    a.ip[3] = 1;
  }
  return a;
}

/* What SET_OPTION and GET_OPTION name (std/device.weir OPTION_…), the numbers and meanings of no
 * kernel: NO_DELAY and BROADCAST are 0 or 1, KEEP_ALIVE the seconds of silence before the first probe,
 * 0 for none, the buffers bytes. */
enum {
  WEIR_DEV_OPTION_NO_DELAY = 1,
  WEIR_DEV_OPTION_KEEP_ALIVE,
  WEIR_DEV_OPTION_RECV_BUFFER,
  WEIR_DEV_OPTION_SEND_BUFFER,
  WEIR_DEV_OPTION_BROADCAST
};

/* Whether `v` is a value of option `opt`; a keep-alive's most is Linux's (MAX_TCP_KEEPIDLE). */
static inline int weir_dev_option_ok(int64_t opt, int64_t v) {
  switch (opt) {
  case WEIR_DEV_OPTION_NO_DELAY:
  case WEIR_DEV_OPTION_BROADCAST:
    return v == 0 || v == 1;
  case WEIR_DEV_OPTION_KEEP_ALIVE:
    return v >= 0 && v <= INT16_MAX;
  case WEIR_DEV_OPTION_RECV_BUFFER:
  case WEIR_DEV_OPTION_SEND_BUFFER:
    return v >= 1 && v <= INT32_MAX;
  default:
    return 0;
  }
}

/* Whether a socket has option `opt`: one of datagrams, or a listener or connection. */
static inline int weir_dev_option_has(int64_t opt, int datagrams) {
  return datagrams ? opt >= WEIR_DEV_OPTION_RECV_BUFFER : opt <= WEIR_DEV_OPTION_SEND_BUFFER;
}

/* The operand domain of op `op` with operands `x`, `y` and its buffers, the same on every device, the simulator included (decision 560): `weir_dev_addr_read`'s EINVAL for a LISTEN, BIND, SEND_TO or
 * CONNECT address, a CONNECT to port 0 (a LISTEN on port 0 binds a port the device picks,
 * systems.md §27.7), a LISTEN backlog below 1, a creation mode past WEIR_DEV_MODES, a READ_AT or WRITE_AT offset past INT64_MAX (negative here: pread's EINVAL,
 * where io_uring would read -1 as the file position), a POLL mask that asks for nothing or for
 * anything but WEIR_DEV_POLL_EVENTS (an EPOLLONESHOT, EPOLLET or EPOLLEXCLUSIVE bit would change
 * the fd's shared registration), an option or a value it has not (`weir_dev_option_ok`), a STATAT `follow` or a SOCKNAME `peer` other than 0 or 1, and a
 * SHUTDOWN `how` other than 0, 1 or 2 (systems.md §27.2); else 0. */
static inline int weir_dev_operand_err(int64_t op, int64_t x, int64_t y, const void *buf,
                                       uint64_t len, const void *buf2, uint64_t len2) {
  WeirDevAddr addr;
  int err;
  switch (op) {
  case WEIR_DEV_LISTEN:
    err = weir_dev_addr_read(buf, len, &addr);
    return err || x < 1 || (y & ~(int64_t)WEIR_DEV_SHARE_PORT) ? EINVAL : 0;
  case WEIR_DEV_CONNECT:
    err = weir_dev_addr_read(buf, len, &addr);
    return err || addr.port == 0 ? EINVAL : 0;
  case WEIR_DEV_OPENAT:
    return !weir_dev_open_flags_ok(x) || (y & ~(int64_t)WEIR_DEV_MODES) ? EINVAL : 0;
  case WEIR_DEV_MKDIRAT:
    return x & ~(int64_t)WEIR_DEV_MODES ? EINVAL : 0;
  case WEIR_DEV_RENAMEAT:
    return x < WEIR_DEV_RENAME_REPLACE || x > WEIR_DEV_RENAME_EXCHANGE ? EINVAL : 0;
  case WEIR_DEV_SET_SIZE:
    return x < 0 || y < 0 || y > 1 ? EINVAL : 0;
  case WEIR_DEV_LOCK:
    return x < WEIR_DEV_LOCK_NONE || x > WEIR_DEV_LOCK_EXCLUSIVE ? EINVAL : 0;
  case WEIR_DEV_BIND:
    err = weir_dev_addr_read(buf, len, &addr);
    return err || (x & ~(int64_t)WEIR_DEV_SHARE_PORT) ? EINVAL : 0;
  case WEIR_DEV_SEND_TO:
    err = weir_dev_addr_read(buf2, len2, &addr);
    return err || addr.port == 0 ? EINVAL : 0;
  case WEIR_DEV_RECV_FROM:
    /* Room for the longest record, before anything is received. */
    return len2 < WEIR_DEV_ADDR_LEN_V6 ? ERANGE : 0;
  case WEIR_DEV_SET_OPTION:
    return weir_dev_option_ok(x, y) ? 0 : EINVAL;
  case WEIR_DEV_GET_OPTION:
    return x < WEIR_DEV_OPTION_NO_DELAY || x > WEIR_DEV_OPTION_BROADCAST ? EINVAL : 0;
  case WEIR_DEV_READ_AT:
  case WEIR_DEV_WRITE_AT:
    return x < 0 ? EINVAL : 0;
  case WEIR_DEV_POLL:
    return x == 0 || (x & ~(int64_t)WEIR_DEV_POLL_EVENTS) != 0 ? EINVAL : 0;
  case WEIR_DEV_STATAT:
  case WEIR_DEV_SOCKNAME:
    return x != 0 && x != 1 ? EINVAL : 0;
  case WEIR_DEV_SHUTDOWN:
    return x < 0 || x > 2 ? EINVAL : 0;
  default:
    return 0;
  }
}

typedef struct {
  uint64_t key;
  int64_t ok;
  int64_t val;
} WeirDevCqe;

/* Keys with the top bit set are reserved. A key may be reused once its completion is reaped. */

/* `force` is WEIR_DEVICE's value, NULL when it is unset: kqueue on macOS; on Linux uring or epoll
 * forces that backend, otherwise the first worker to start chooses io_uring, or epoll when
 * io_uring is refused. No kernel queue exists before a thread needs one. Returns 0, or -errno.
 * Worker indices are 0..nworkers-1. */
int weir_dev_init(int nworkers, const char *force);

/* Attaches worker `worker` to the calling thread, which then alone submits to and reaps from it.
 * Creates the worker's wake source and kernel queue on first use. Returns 0, or
 * -errno. An exhaustion error (weir_dev_exhausted) is not kept, so a later attach tries again;
 * the worker keeps any other error and returns it at every later attach (decision 576). */
int weir_dev_attach(int worker);

/* Whether a failed attach's errno `err` is resource exhaustion that may pass: descriptors
 * (EMFILE, ENFILE) or memory (ENOMEM, EAGAIN), freed when a descriptor, ring or process ends. */
static inline int weir_dev_exhausted(int err) {
  return err == EMFILE || err == ENFILE || err == ENOMEM || err == EAGAIN;
}

/* Releases worker `worker`, after its owner has reaped every key on it. Any thread may attach it
 * again. */
void weir_dev_detach(int worker);

/* Submits an op to worker `worker`. Each worker is owned by the thread that first uses it. */
void weir_dev_submit(int worker, uint64_t key, const WeirDevOp *op);

/* Harvests up to `max` completions. With wait=1, blocks until one completion or a wake arrives;
 * a wake alone returns 0. Returns the count. */
int weir_dev_reap(int worker, WeirDevCqe *out, int max, int wait);

/* weir_dev_reap waiting at most until `until` on the monotonic clock (weir_dev_now's ns): 0 does
 * not wait, INT64_MAX waits as wait=1 does; a deadline reached returns as a wake does. */
int weir_dev_reap_until(int worker, WeirDevCqe *out, int max, int64_t until);

/* Cancels a pending op. If the op completed first, its completion stands. */
void weir_dev_cancel(int worker, uint64_t key);

/* Wakes a blocked weir_dev_reap(worker, _, _, 1), if the owner marked it sleeping; callable from any
 * thread, after it published what the owner re-reads (decision 1240). */
void weir_dev_wake(int worker);

/* Marks worker `worker` as in or out of a reap wait (owner only). */
void weir_dev_sleep(int worker, int on);

/* Blocking form of one op, usable from any thread without a worker. Returns ok; *val is the
 * result or errno. */
int64_t weir_dev_run(const WeirDevOp *op, int64_t *val);

/* A cancel descriptor for `weir_dev_run_in`, or -errno. */
int weir_dev_cancel_fd(void);

/* Requests the cancel of every `weir_dev_run_in` waiting, or to wait, on `fd`: it stays readable. */
void weir_dev_cancel_fd_signal(int fd);

/* Closes a cancel descriptor no call waits on any more. */
void weir_dev_cancel_fd_close(int fd);

/* `weir_dev_run` that also ends once `cancel_fd` is readable (R-Sys clause 7): 1 done (*val the
 * result), 0 failed (*val the errno), -1 cancelled. The op is tried before each wait and once
 * after a request, so a completion ready by then wins; a TIMEOUT waits on `cancel_fd` alone. */
int weir_dev_run_in(const WeirDevOp *op, int64_t *val, int cancel_fd);

/* One non-blocking attempt at RECV, SEND or ACCEPT, from any thread, with no worker, whatever its
 * `until`. Returns 1 done (*val the result), -1 failed (*val the errno), 0 would block (EAGAIN). */
int weir_dev_try(const WeirDevOp *op, int64_t *val);

/* NOW: the CLOCK_MONOTONIC time in nanoseconds, from any thread, with no worker. */
int64_t weir_dev_now(void);

/* REALTIME: the CLOCK_REALTIME time in nanoseconds since 1970, saturating at the ends of int64_t
 * (systems.md §27.5), from any thread, with no worker. */
int64_t weir_dev_realtime(void);

/* GETRANDOM: fills all of `b` (`len` bytes) from the OS random source, from any thread, with
 * no worker; EINTR and short reads retried. Returns 0, or the errno that ended it. */
int weir_dev_getrandom(void *b, uint64_t len);

/* LIST's kind byte of entry `name` of directory `dir` (`st_mode >> 12`): `d_type` as `readdir`
 * gave it, or where the file system left it DT_UNKNOWN (0) `fstatat`'s without following a link;
 * 0 when the entry was removed meanwhile (ENOENT), which the listing leaves out, and -errno when
 * the `fstatat` failed otherwise. */
int weir_dev_list_kind(int dir, const char *name, unsigned char d_type);

/* The simulated device's entropy stream (the interpreter's `device::sim_entropy`, byte for
 * byte): byte `j` of a run's stream is byte `j mod 8`, least significant first, of SplitMix64's
 * output for counter `j / 8`. Writes `len` bytes of it from byte `at` to `b`. Deterministic and
 * not secret: a test's stream, never a key. */
static inline void weir_dev_sim_entropy(uint64_t at, uint8_t *b, uint64_t len) {
  for (uint64_t i = 0; i < len; i++) {
    uint64_t j = at + i;
    uint64_t z = (j / 8 + 1) * 0x9e3779b97f4a7c15ull;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    z ^= z >> 31;
    b[i] = (uint8_t)(z >> (8 * (j % 8)));
  }
}

const char *weir_dev_backend(void);

/* Hands the program the directory at `path` under `name` (`--dir <path>[:<name>]`, R-Path clause
 * 3): opens it now, so PREOPEN answers a new descriptor of it whatever the working directory
 * becomes. Before the first op; 0, EEXIST for a name already handed, or the open's errno. */
int weir_dev_preopen(const char *name, size_t n, const char *path);

/* Hands the program the directory part of each path its arguments name, under that text (R-Path
 * clause 9): `args`, NULL-terminated, is kept, and so is `path`, the value of PATH or NULL. Before the
 * first op. */
void weir_dev_args(char **args, const char *path);

/* The snapshot a real backend's MAP descriptor `fd` holds (R-Path clause 6): its address, its
 * length in `*len`; an empty one for any other descriptor. */
const uint8_t *weir_dev_map_bytes(int64_t fd, uint64_t *len);

/* A SIGBUS at `addr`: 1 when it lies in a mapping, whose pages from there on now read zeros and
 * whose close answers EIO (the residual of `fs_map`'s lease), else 0. Async-signal-safe. */
int weir_dev_map_fault(void *addr);

/* The bytes of copies the live MAP descriptors still owe: what the next MAP open must leave room
 * for besides its own (tests/rt_dev's view of `map_owe`; 0 once every mapping is copied or
 * closed). */
size_t weir_dev_map_owed(void);

/* Whether a thread outside the program's `par`s may share the descriptor table: a file-pool
 * thread has started, or a worker kept an io_uring, whose async workers share it (decision 14280).
 * Any thread may call it. */
int weir_dev_table_shared(void);

/* Called before a thread's CPUs are set (`Threads.pin_errno`): the first time it keeps those the
 * process started with, which the file pool's threads run on. Any thread may call it. */
void weir_dev_keep_cpus(void);
/* As `weir_dev_keep_cpus`, of the process's name, before a thread is first named. */
void weir_dev_keep_name(void);
/* The name of a thread and its CPUs, each where some thread was given one: what a thread started late is
 * to be like, which the kernel makes as the thread that starts it is. */
typedef struct WeirLooks {
  uint8_t named;
  char name[16];
  long cpus_len; /* 0: none */
  uint8_t cpus[1024];
} WeirLooks;
/* Notes what the calling thread is like. */
void weir_dev_look(WeirLooks *l);
/* Makes the calling thread like `l`'s: one given nothing then was as the process started. */
void weir_dev_resemble(const WeirLooks *l);
/* Kills every child whose descriptor is open, for a run that ends without closing them. Waits for
 * nothing; async-signal-safe. */
void weir_dev_children_end(void);

/* `weir build --confine` (docs/systems.md §26): pins the real backend to epoll, then
 * PR_SET_NO_NEW_PRIVS, the Landlock domain and the seccomp filter for the root authority `held`
 * (`native::confine::Authority`'s bits: 1 network, 2 files). Before any worker or pool thread
 * starts. NULL when confined, else the halt line naming what the kernel lacks or refused. */
const char *weir_dev_confine(int64_t held);
/* Whether it was called. */
int weir_dev_confined(void);

/* How long a look-up of a name (RESOLVE) takes at most, in ns, after which the op is EAGAIN, or
 * ETIMEDOUT at an `until` before that;
 * selfhost/rt/pool.weir has the same. */
#ifndef WEIR_DEV_LOOK_NS
#define WEIR_DEV_LOOK_NS INT64_C(30000000000)
#endif

#endif
