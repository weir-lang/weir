//! Child processes: each in its own process group (so a timeout or an interrupt stops the test
//! and every `weir` it spawned), its output in a file, its CPU time from `wait4`; a test process
//! also in a systemd user scope of its own under the memory cap (`Cap`).

use std::fs::File;
use std::io::Read;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// Process groups alive now, stopped on an interrupt.
static GROUPS: Mutex<Vec<i32>> = Mutex::new(Vec::new());

const STOP_SIGNALS: [i32; 3] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP];

fn stop_set() -> libc::sigset_t {
    // SAFETY: `sigemptyset`/`sigaddset` initialise and fill a set we own.
    unsafe {
        let mut set: libc::sigset_t = std::mem::zeroed();
        libc::sigemptyset(&mut set);
        for s in STOP_SIGNALS {
            libc::sigaddset(&mut set, s);
        }
        set
    }
}

static SCRATCH: Mutex<Option<PathBuf>> = Mutex::new(None);

/// Has a stop signal remove `scratch`, the pass's copies of the tree: two stopped passes left 293 GiB.
pub fn clear_when_stopped(scratch: &Path) {
    *SCRATCH.lock().unwrap_or_else(|p| p.into_inner()) = Some(scratch.to_path_buf());
}

/// Blocks the stop signals in this thread (call before any other thread starts, so all inherit
/// it) and starts the thread that takes them: it kills every live child group, removes the
/// scratch of `clear_when_stopped` and exits 130.
pub fn handle_interrupts() {
    let set = stop_set();
    // SAFETY: masks the calling thread only; `set` is initialised.
    unsafe { libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut()) };
    std::thread::spawn(move || {
        let mut sig = 0;
        // SAFETY: waits for a signal in `set`, which every thread blocks.
        unsafe { libc::sigwait(&set, &mut sig) };
        eprintln!("weir-mutants: signal {sig}; stopping every test");
        kill_all();
        if let Some(scratch) = &*SCRATCH.lock().unwrap_or_else(|p| p.into_inner()) {
            // A worker may start another test before it sees its last one dead.
            for _ in 0..50 {
                if std::fs::remove_dir_all(scratch).is_ok() {
                    break;
                }
                std::thread::sleep(Duration::from_millis(100));
                kill_all();
            }
        }
        std::process::exit(130);
    });
}

/// Kills every live child group: every test process and what it started.
pub fn kill_all() {
    for g in GROUPS.lock().unwrap_or_else(|p| p.into_inner()).iter() {
        // SAFETY: signals a process group we started.
        unsafe { libc::kill(-g, libc::SIGKILL) };
    }
}

pub enum Exit {
    Passed,
    Failed(Death),
    TimedOut,
}

/// How a failing process ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Death {
    /// A nonzero exit status.
    Status,
    /// The kernel killed it, or a process it started, at its scope's memory cap (systemd's
    /// `Result=oom-kill`), and the scope went with it.
    Cap,
    /// A signal the driver did not send, not at the cap; `capped` when it ran under one.
    Signal { sig: i32, capped: bool },
}

impl Death {
    /// What the report adds after the killer.
    pub fn how(self) -> Option<String> {
        match self {
            Death::Status => None,
            Death::Cap => Some("killed at the memory cap".into()),
            Death::Signal { sig, capped: true } => {
                Some(format!("killed by signal {sig}, not at the memory cap"))
            }
            Death::Signal { sig, capped: false } => Some(format!("killed by signal {sig}")),
        }
    }
}

pub struct Ran {
    pub exit: Exit,
    /// User plus system time of the process and its waited-for children.
    pub cpu: f64,
    /// Largest resident size of the process or a waited-for child, in KiB.
    pub rss_kib: u64,
}

/// The variable that sets the cap.
pub const CAP_VAR: &str = "WEIR_MUTANT_MEM";
/// Its default: over twice the largest test process of an unmutated run of the suites the driver
/// runs, 4.57 GiB (`--test native` whole, docs/commands.md "just weir-mutants"); eight jobs of it
/// are a landing's 80 GiB.
const CAP_DEFAULT: &str = "10G";

/// The memory cap every test process runs under, the kernel's: `systemd-run --user --scope`
/// puts the process in a transient scope of its own with `MemoryMax` and no swap, then execs it
/// (same process, group, environment and cpu mask), through a shell that first prints the line
/// `started` checks, so a scope systemd refused to start is never read as a failing test.
pub struct Cap {
    bytes: u64,
    /// As `WEIR_MUTANT_MEM` gave it, for messages.
    pub text: String,
    /// `weir-mutants-<pid>`: the units of this pass.
    prefix: String,
}

/// The number of the next scope this process starts, unique in it.
static NEXT_UNIT: AtomicU64 = AtomicU64::new(0);

const SHIM: &str = r#"echo "weir-mutants: in scope $0"; exec "$@""#;

impl Cap {
    /// The cap `WEIR_MUTANT_MEM` names (`CAP_DEFAULT` unset, none for `0` or `off`), once a probe
    /// shows a user systemd enforcing it; without one it says so on stderr and answers none.
    pub fn from_env() -> Result<Option<Cap>, String> {
        Cap::probe(std::env::var(CAP_VAR).unwrap_or_else(|_| CAP_DEFAULT.into()))
    }

    /// The cap `text` names, as `from_env`.
    pub fn probe(text: String) -> Result<Option<Cap>, String> {
        let Some(bytes) = parse_size(&text)
            .ok_or_else(|| format!("{CAP_VAR}={text}: expected a size such as 8G, or off"))?
        else {
            eprintln!("weir-mutants: {CAP_VAR}={text}: test processes run with no memory cap");
            return Ok(None);
        };
        let cap = Cap {
            bytes,
            text,
            prefix: format!("weir-mutants-{}", std::process::id()),
        };
        // The scope's own `memory.max`, read from inside it.
        let probe = || {
            let mut c = Command::new("/bin/sh");
            c.args([
                "-c",
                r#"read -r l </proc/self/cgroup; cat "/sys/fs/cgroup${l#0::}/memory.max""#,
            ]);
            c
        };
        let timed = |mut c: Command| {
            let t = Instant::now();
            let out = c.stdin(Stdio::null()).stderr(Stdio::null()).output();
            (t.elapsed().as_secs_f64(), out)
        };
        let mut overhead = f64::INFINITY;
        for _ in 0..3 {
            let unit = cap.unit();
            let (wrapped, out) = timed(cap.wrap(&probe(), &unit));
            let want = format!("weir-mutants: in scope {unit}\n{bytes}\n");
            let got = match out {
                Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).into_owned(),
                Ok(o) => format!("exit {}", o.status),
                Err(e) => e.to_string(),
            };
            if got != want {
                eprintln!(
                    "weir-mutants: no user systemd enforces a memory cap here (`systemd-run --user --scope -p MemoryMax={bytes}`: {}); test processes run with no memory cap",
                    got.trim()
                );
                return Ok(None);
            }
            let (bare, _) = timed(probe());
            overhead = overhead.min(wrapped - bare);
        }
        eprintln!(
            "weir-mutants: each test process runs in a systemd user scope capped at {} ({CAP_VAR}), {:.0} ms a process",
            cap.text,
            overhead * 1e3
        );
        Ok(Some(cap))
    }

    /// This cap lowered to `bytes` (never raised): the halving that names a test killed at the
    /// cap reruns tests under a cap fitted to their unmutated size, so a diverging one reaches it
    /// in seconds.
    pub fn limited(&self, bytes: u64) -> Cap {
        Cap {
            bytes: bytes.min(self.bytes),
            text: self.text.clone(),
            prefix: self.prefix.clone(),
        }
    }

    fn unit(&self) -> String {
        let n = NEXT_UNIT.fetch_add(1, Ordering::Relaxed);
        format!("{}-{n}", self.prefix)
    }

    fn wrap(&self, cmd: &Command, unit: &str) -> Command {
        let mut c = Command::new("systemd-run");
        c.args(["--user", "--scope", "-q", "--unit", unit, "-p"])
            .arg(format!("MemoryMax={}", self.bytes))
            .args(["-p", "MemorySwapMax=0", "--", "/bin/sh", "-c", SHIM, unit])
            .arg(cmd.get_program())
            .args(cmd.get_args());
        if let Some(d) = cmd.get_current_dir() {
            c.current_dir(d);
        }
        for (k, v) in cmd.get_envs() {
            match v {
                Some(v) => c.env(k, v),
                None => c.env_remove(k),
            };
        }
        c
    }

    /// Whether `log` starts with the shim's line: the process ran inside `unit`.
    fn started(log: &Path, unit: &str) -> bool {
        let want = format!("weir-mutants: in scope {unit}\n");
        let mut head = vec![0; want.len()];
        File::open(log)
            .and_then(|mut f| f.read_exact(&mut head))
            .is_ok()
            && head == want.as_bytes()
    }

    /// Once `unit`'s process has exited: whether the kernel killed in it at the cap, by the
    /// scope's result once systemd has settled it. A failed scope is dropped.
    fn killed_at_cap(unit: &str) -> bool {
        let scope = format!("{unit}.scope");
        let deadline = Instant::now() + Duration::from_secs(10);
        loop {
            let out = Command::new("systemctl")
                .args(["--user", "show", "--property=LoadState,ActiveState,Result"])
                .arg(&scope)
                .output();
            let Ok(out) = out else { return false };
            let text = String::from_utf8_lossy(&out.stdout);
            let get = |k: &str| {
                (text.lines())
                    .find_map(|l| l.strip_prefix(k)?.strip_prefix('='))
                    .unwrap_or("")
            };
            let state = get("ActiveState");
            if get("LoadState") == "loaded"
                && !matches!(state, "inactive" | "failed")
                && Instant::now() < deadline
            {
                std::thread::sleep(Duration::from_millis(10));
                continue;
            }
            if state == "failed" {
                let _ = Command::new("systemctl")
                    .args(["--user", "reset-failed"])
                    .arg(&scope)
                    .output();
            }
            return get("Result") == "oom-kill";
        }
    }

    /// Drops whatever failed scope of this pass is left.
    pub fn finish(&self) {
        let _ = Command::new("systemctl")
            .args(["--user", "reset-failed"])
            .arg(format!("{}-*", self.prefix))
            .output();
    }
}

/// `16G`, `512M`, `1024K`, `2T` (binary units) or bytes; `None` inside for `0` or `off`.
fn parse_size(text: &str) -> Option<Option<u64>> {
    let t = text.trim();
    if t.eq_ignore_ascii_case("off") {
        return Some(None);
    }
    let (num, shift) = match t.char_indices().last()? {
        (i, 'k' | 'K') => (&t[..i], 10),
        (i, 'm' | 'M') => (&t[..i], 20),
        (i, 'g' | 'G') => (&t[..i], 30),
        (i, 't' | 'T') => (&t[..i], 40),
        _ => (t, 0),
    };
    let n: u64 = num.parse().ok()?;
    Some(Some(n.checked_mul(1 << shift)?).filter(|&b| b > 0))
}

/// Runs `cmd` to completion or `timeout`, stdout and stderr into `log`; under `cap` when given.
pub fn run(cmd: Command, log: &Path, timeout: Duration, cap: Option<&Cap>) -> Result<Ran, String> {
    let Some(cap) = cap else {
        let (status, ran) = spawn(cmd, log, timeout)?;
        return Ok(ran.finish(status, None));
    };
    for attempt in 1.. {
        let unit = cap.unit();
        let (status, ran) = spawn(cap.wrap(&cmd, &unit), log, timeout)?;
        if Cap::started(log, &unit) {
            return Ok(ran.finish(status, Some(&unit)));
        }
        if attempt == 3 {
            let text = std::fs::read_to_string(log).unwrap_or_default();
            return Err(format!(
                "systemd-run did not start {:?} in a scope, three times: {}",
                cmd.get_program(),
                text.trim()
            ));
        }
        std::thread::sleep(Duration::from_secs(1));
    }
    unreachable!()
}

/// A process run, its exit not yet judged.
struct Waited {
    timed_out: bool,
    cpu: f64,
    rss_kib: u64,
}

impl Waited {
    /// Judges `status`; `unit` names the scope it ran in, if any.
    fn finish(self, status: i32, unit: Option<&str>) -> Ran {
        let exit = if self.timed_out {
            Exit::TimedOut
        } else if libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0 {
            Exit::Passed
        } else if unit.is_some_and(Cap::killed_at_cap) {
            Exit::Failed(Death::Cap)
        } else if libc::WIFSIGNALED(status) {
            Exit::Failed(Death::Signal {
                sig: libc::WTERMSIG(status),
                capped: unit.is_some(),
            })
        } else {
            Exit::Failed(Death::Status)
        };
        Ran {
            exit,
            cpu: self.cpu,
            rss_kib: self.rss_kib,
        }
    }
}

/// Runs `cmd` in a process group of its own; its wait status and what it used.
fn spawn(mut cmd: Command, log: &Path, timeout: Duration) -> Result<(i32, Waited), String> {
    let out = File::create(log).map_err(|e| format!("{}: {e}", log.display()))?;
    let err = out.try_clone().map_err(|e| e.to_string())?;
    let set = stop_set();
    cmd.stdin(Stdio::null())
        .stdout(out)
        .stderr(err)
        .process_group(0);
    // SAFETY: `sigprocmask` is async-signal-safe; it undoes the mask the child inherited.
    unsafe {
        cmd.pre_exec(move || {
            libc::sigprocmask(libc::SIG_UNBLOCK, &set, std::ptr::null_mut());
            Ok(())
        });
    }
    let start = Instant::now();
    let child = cmd
        .spawn()
        .map_err(|e| format!("spawning {:?}: {e}", cmd.get_program()))?;
    let pid = i32::try_from(child.id()).expect("pid fits i32");
    // `child` is reaped by `wait4` below, never by `Child::wait`.
    drop(child);
    GROUPS.lock().unwrap_or_else(|p| p.into_inner()).push(pid);
    let mut nap = Duration::from_millis(1);
    let mut timed_out = false;
    loop {
        // Detect the exit without reaping, so the group id cannot be reused before it is killed.
        // SAFETY: zeroed `siginfo_t` is a valid out-parameter; `pid` is our unreaped child.
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        let r = unsafe {
            libc::waitid(
                libc::P_PID,
                pid as libc::id_t,
                &mut info,
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            )
        };
        if r < 0 {
            return Err(format!("waitid: {}", std::io::Error::last_os_error()));
        }
        // SAFETY: `si_pid` is set when `waitid` reports a child, zero otherwise.
        if unsafe { info.si_pid() } == pid {
            break;
        }
        if !timed_out && start.elapsed() > timeout {
            timed_out = true;
            // SAFETY: signals the group we started; the loop then sees the exit.
            unsafe { libc::kill(-pid, libc::SIGKILL) };
        }
        std::thread::sleep(nap);
        nap = (nap * 2).min(Duration::from_millis(50));
    }
    // Whatever the test left running in its group goes with it.
    // SAFETY: the leader is a zombie until reaped, so the id is still this group's.
    unsafe { libc::kill(-pid, libc::SIGKILL) };
    let mut status = 0;
    // SAFETY: zeroed `rusage` is a valid out-parameter; `pid` has exited and is unreaped.
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    if unsafe { libc::wait4(pid, &mut status, 0, &mut usage) } != pid {
        return Err(format!("wait4: {}", std::io::Error::last_os_error()));
    }
    GROUPS
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .retain(|&g| g != pid);
    let secs = |t: libc::timeval| t.tv_sec as f64 + t.tv_usec as f64 / 1e6;
    Ok((
        status,
        Waited {
            timed_out,
            cpu: secs(usage.ru_utime) + secs(usage.ru_stime),
            rss_kib: u64::try_from(usage.ru_maxrss).unwrap_or(0),
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::parse_size;

    #[test]
    fn cap_sizes() {
        assert_eq!(parse_size("16G"), Some(Some(16 << 30)));
        assert_eq!(parse_size("512m"), Some(Some(512 << 20)));
        assert_eq!(parse_size("4096"), Some(Some(4096)));
        assert_eq!(parse_size("off"), Some(None));
        assert_eq!(parse_size("0"), Some(None));
        assert_eq!(parse_size("0G"), Some(None));
        assert_eq!(parse_size("16GB"), None);
        assert_eq!(parse_size(""), None);
    }
}
