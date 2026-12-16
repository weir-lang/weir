//! A native program pays at start for no facility it does not use (bench/startup): an empty
//! program loads libc alone, makes no device object (ring, epoll instance, eventfd, timerfd,
//! thread), reads no `/proc` file, allocates nothing, and takes about the page faults and
//! syscalls an empty C program takes; a facility's cost comes at its first use. Run plain, as a
//! user runs a binary: no `WEIR_RT`, the real device, no `LD_PRELOAD` or `LD_LIBRARY_PATH`.

use std::path::{Path, PathBuf};
use std::process::Command;

use super::common::{OutputWithin, RUN_LIMIT, Scratch, TOOL_LIMIT};
use super::{Bin, O0, O2, file_analysis};

/// `probe faults <cmd>`: runs the command with every syscall that makes a device object killing
/// it (`SIGSYS`) and prints its wait status and minor page faults (`ru_minflt`). `probe trace
/// <cmd>`: runs it so, traced, and prints its wait status, the syscalls it entered after its
/// `execve`, and how many of them were an `openat` of a path under `/proc/`.
const PROBE: &str = r#"
#define _GNU_SOURCE
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

#define DENY(nr) BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, nr, 0, 1), \
                 BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS)

/* The kernel's `struct ptrace_syscall_info` (PTRACE_GET_SYSCALL_INFO, Linux 5.3), its entry
 * form. */
struct call_info {
  uint8_t op;
  uint8_t pad[3];
  uint32_t arch;
  uint64_t ip, sp;
  uint64_t nr, args[6];
};
#define GET_CALL_INFO 0x420e
#define CALL_ENTRY 1

static void confine(void) {
  struct sock_filter f[] = {
    BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
    DENY(__NR_io_uring_setup), DENY(__NR_epoll_create1), DENY(__NR_eventfd2),
    DENY(__NR_timerfd_create), DENY(__NR_clone), DENY(__NR_clone3),
#ifdef __NR_epoll_create
    DENY(__NR_epoll_create),
#endif
#ifdef __NR_eventfd
    DENY(__NR_eventfd),
#endif
    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
  };
  struct sock_fprog p = {sizeof f / sizeof *f, f};
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) || prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &p)) _exit(126);
}

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  int trace = strcmp(argv[1], "trace") == 0;
  pid_t pid = fork();
  if (pid == 0) {
    if (trace) {
      if (ptrace(PTRACE_TRACEME, 0, 0, 0)) _exit(125);
      raise(SIGSTOP);
    }
    confine();
    execv(argv[2], argv + 2);
    _exit(127);
  }
  if (pid < 0) return 1;
  int st;
  if (!trace) {
    struct rusage ru;
    if (wait4(pid, &st, 0, &ru) != pid) return 1;
    printf("%d %ld\n", st, ru.ru_minflt);
    return 0;
  }
  if (waitpid(pid, &st, 0) != pid || !WIFSTOPPED(st)) return 1;
  ptrace(PTRACE_SETOPTIONS, pid, 0, PTRACE_O_TRACESYSGOOD | PTRACE_O_TRACEEXEC | PTRACE_O_EXITKILL);
  long calls = 0, procs = 0;
  int started = 0, sig = 0;
  for (;;) {
    if (ptrace(PTRACE_SYSCALL, pid, 0, sig)) return 1;
    sig = 0;
    if (waitpid(pid, &st, 0) != pid) return 1;
    if (WIFEXITED(st) || WIFSIGNALED(st)) break;
    if (WSTOPSIG(st) == (SIGTRAP | 0x80)) {
      struct call_info ci;
      memset(&ci, 0, sizeof ci);
      if (ptrace(GET_CALL_INFO, pid, sizeof ci, &ci) <= 0 || ci.op != CALL_ENTRY || !started) continue;
      calls++;
      if (ci.nr == __NR_openat) {
        char path[16] = {0};
        struct iovec local = {path, sizeof path - 1}, remote = {(void *)ci.args[1], sizeof path - 1};
        if (process_vm_readv(pid, &local, 1, &remote, 1, 0) > 0 && strncmp(path, "/proc/", 6) == 0) procs++;
      }
    } else if (st >> 8 == (SIGTRAP | (PTRACE_EVENT_EXEC << 8))) {
      started = 1;
    } else if (WSTOPSIG(st) != SIGTRAP) {
      sig = WSTOPSIG(st);
    }
  }
  printf("%d %ld %ld\n", st, calls, procs);
  return 0;
}
"#;

const EMPTY_C: &str = "int main(void) { return 0; }\n";

/// The empty program.
const EMPTY: &str = "fn main() -> Int { 0 }\n";

/// libm's `fmod` (a `frem`) of 7.5 plus the first argument's length in its bits, which no
/// optimisation can fold: answers 0 when it is 1.5.
const MATH: &str = "fn main[e: Env]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let n = match e.arg(0usize, array_view_mut(&mut b)) { Ok(k) => k, Err(x) => 0usize };
    let s = ffrom_bits<f64>(4620130267728707584u64 +% from<usize, u64>(n));
    if fto_bits(frem(s, 2.0)) == 4609434218613702656u64 { 0 } else { 1 }
}
";

/// Two pool threads, each napping once on the device.
const POOL: &str = "use std::task::Pool;
use std::time::{Clock};

fn main() -> Int with Alloc, Reactor, Sys, Threads {
    with Pool(slots(), 2usize, atomic(false)) {
        for j in 0..2 {
            spawn(|| { Clock.sleep(1000); })
        }
    };
    0
}
";

/// The tools, compiled in `dir` by the clang `weir build` runs.
struct Tools {
    probe: PathBuf,
    alloc_count: PathBuf,
    empty_c: PathBuf,
}

impl Tools {
    fn new(dir: &Scratch) -> Tools {
        let compile = |name: &str, src: &str, flags: &[&str]| {
            let (c, bin) = (dir.join(format!("{name}.c")), dir.join(name));
            std::fs::write(&c, src).expect("write C source");
            let out = Command::new(weir::native::clang())
                .args(["-O2"])
                .args(flags)
                .arg("-o")
                .arg(&bin)
                .arg(&c)
                .output_within(TOOL_LIMIT)
                .expect("run clang");
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            bin
        };
        Tools {
            probe: compile("probe", PROBE, &[]),
            alloc_count: compile(
                "alloccount.so",
                include_str!("../../bench/startup/alloccount.c"),
                &["-shared", "-fPIC"],
            ),
            empty_c: compile("empty_c", EMPTY_C, &[]),
        }
    }

    /// A command running `program` with no inherited runtime flag, device choice, preload or
    /// library path.
    fn plain(program: &Path) -> Command {
        let mut cmd = Command::new(program);
        for var in ["WEIR_RT", "WEIR_DEVICE", "LD_PRELOAD", "LD_LIBRARY_PATH"] {
            cmd.env_remove(var);
        }
        cmd
    }

    /// The probe's numbers for `bin` in `mode`.
    fn probe(&self, mode: &str, bin: &Path) -> Vec<i64> {
        let out = Tools::plain(&self.probe)
            .arg(mode)
            .arg(bin)
            .output_within(RUN_LIMIT)
            .expect("run the probe");
        let text = String::from_utf8_lossy(&out.stdout);
        (text.split_whitespace())
            .map(|w| w.parse().expect("a number"))
            .collect()
    }

    /// Independent minima amplify a single low outlier; alternate the lead under changing load.
    fn paired_costs(&self, program: &Path) -> [Cost; 2] {
        const SAMPLES: usize = 31;
        let bins = [self.empty_c.as_path(), program];
        let mut faults = [[0; SAMPLES]; 2];
        let [c, weir] = &mut faults;
        for (round, (a, b)) in c.iter_mut().zip(weir).enumerate() {
            let mut pair = [(bins[0], a), (bins[1], b)];
            if round % 2 == 1 {
                pair.reverse();
            }
            for (bin, sample) in pair {
                let v = self.probe("faults", bin);
                assert_eq!(v[0], 0, "{}: fault probe run {round}", bin.display());
                *sample = v[1];
            }
        }
        std::array::from_fn(|i| {
            let (_, median, _) = faults[i].select_nth_unstable(SAMPLES / 2);
            self.cost(bins[i], *median)
        })
    }

    fn cost(&self, bin: &Path, faults: i64) -> Cost {
        let v = self.probe("trace", bin);
        let out = Tools::plain(bin)
            .env("LD_PRELOAD", &self.alloc_count)
            .output_within(RUN_LIMIT)
            .expect("run with the allocation counter");
        let err = String::from_utf8_lossy(&out.stderr);
        let allocs = (err.lines())
            .find_map(|l| l.strip_prefix("allocs: "))
            .expect("the counter's line")
            .parse()
            .expect("a count");
        Cost {
            status: v[0],
            faults,
            syscalls: v[1],
            proc_opens: v[2],
            allocs,
        }
    }
}

/// Startup counters, with the median minor faults of the interleaved runs.
#[derive(Debug)]
struct Cost {
    status: i64,
    faults: i64,
    syscalls: i64,
    proc_opens: i64,
    allocs: i64,
}

/// The shared libraries the dynamic loader maps for `bin` (glibc's `LD_TRACE_LOADED_OBJECTS`).
fn loaded(bin: &Path) -> String {
    let out = Tools::plain(bin)
        .env("LD_TRACE_LOADED_OBJECTS", "1")
        .output_within(RUN_LIMIT)
        .expect("run the loader");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The empty program at -O0 and -O2 maps no libm, makes no device object, opens nothing under
/// `/proc`, allocates at most 4 times and, beside the empty C program, takes at most 8 page
/// faults and 8 syscalls more. A program that calls `fmod` maps libm and runs, and the probe
/// kills one that starts threads and naps, so its filter is live.
#[test]
fn empty_program_pays_for_nothing_at_start() {
    let dir = Scratch::new("startup");
    let tools = Tools::new(&dir);
    for opts in [O0, O2] {
        let empty = Bin::build(EMPTY, opts);
        let libs = loaded(&empty.path);
        assert!(
            !libs.contains("libm."),
            "{:?}: the empty program maps libm\n{libs}",
            opts.opt
        );
        let [c, w] = tools.paired_costs(&empty.path);
        assert_eq!(
            (c.status, c.proc_opens, c.allocs),
            (0, 0, 0),
            "the empty C program: {c:?}"
        );
        assert!(
            w.status == 0
                && w.proc_opens == 0
                && w.allocs <= 4
                && w.faults <= c.faults + 8
                && w.syscalls <= c.syscalls + 8,
            "{:?}: the empty program costs {w:?}, the empty C program {c:?} (at -O2 on \
             9cd0c1377: 175 faults against 83, 57 syscalls against 30, `/proc` opened once, 105 \
             allocations; at the fix: 86, 34, none, 0)",
            opts.opt
        );
        let math = Bin::build(MATH, opts);
        let libs = loaded(&math.path);
        assert!(
            libs.contains("libm."),
            "{:?}: `fmod` without libm\n{libs}",
            opts.opt
        );
        assert_eq!(
            tools.probe("faults", &math.path)[0],
            0,
            "{:?}: the `fmod` program",
            opts.opt
        );
    }
    let pool = Bin::of(&file_analysis(Path::new("pool.weir"), POOL), O2);
    let status = tools.probe("faults", &pool.path)[0];
    assert_eq!(
        status & 0x7f,
        31,
        "a pool napping on the device, under the probe"
    );
}
