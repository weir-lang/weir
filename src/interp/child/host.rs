//! The host's children, of a run with real effects (`weir run`): what rt_dev.c does with the
//! system's calls, by `std::process` and those it has no name for. Linux alone, as there.

#[cfg(target_os = "linux")]
pub(in super::super) use linux::{HostChild, HostPipe, find_program, search_path, wait};
#[cfg(not(target_os = "linux"))]
pub(in super::super) use none::{HostChild, HostPipe, find_program, search_path, wait};

#[cfg(target_os = "linux")]
#[expect(
    clippy::disallowed_methods,
    reason = "the playground's engine is not Linux: it starts no child"
)]
mod linux {
    use std::collections::BTreeSet;
    use std::ffi::{CString, OsStr, c_int, c_long, c_short, c_ulong};
    use std::fs::File;
    use std::io::{Error, ErrorKind, Read, Write};
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{FileExt, OpenOptionsExt};
    use std::os::unix::process::CommandExt;
    use std::path::Path;
    use std::process::{Child, Command, Stdio};
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use super::super::{ESRCH, RECORD, SIGKILL, Spec, Stream};
    use crate::interp::child::EACCES;
    use crate::interp::desc::EIO;
    use crate::interp::files::ENOENT;

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct PollFd {
        fd: c_int,
        events: c_short,
        got: c_short,
    }

    // SAFETY: the system's libc has each, with these operands.
    unsafe extern "C" {
        fn poll(fds: *mut PollFd, n: c_ulong, ms: c_int) -> c_int;
        fn waitid(kind: c_int, id: u32, info: *mut [c_int; 32], options: c_int) -> c_int;
        fn ioctl(fd: c_int, what: c_ulong, to: *mut c_int) -> c_int;
        safe fn getpgid(process: c_int) -> c_int;
        fn signal(signal: c_int, handler: usize) -> usize;
        safe fn kill(process: c_int, signal: c_int) -> c_int;
        safe fn fcntl(fd: c_int, what: c_int, ...) -> c_int;
        safe fn dup2(from: c_int, to: c_int) -> c_int;
        safe fn syscall(number: c_long, ...) -> c_long;
    }

    const F_SETFD: c_int = 2;
    const F_SETFL: c_int = 4;
    const O_NONBLOCK: c_int = 0x800;
    const PIDFD_OPEN: c_long = 434;
    const CLOSE_RANGE: c_long = 436;
    const EXECVEAT: c_long = if cfg!(target_arch = "x86_64") {
        322
    } else {
        281
    };
    /// `AT_EMPTY_PATH`.
    const EMPTY_PATH: c_int = 0x1000;
    /// `CLOSE_RANGE_CLOEXEC`.
    const CLOEXEC: c_long = 4;
    const P_PID: c_int = 1;
    /// `WEXITED`, and with `WNOHANG` and `WNOWAIT`, which leaves the child to be waited for.
    const PEEK: c_int = 4 | 1 | 0x0100_0000;
    const FIONREAD: c_ulong = 0x541B;
    /// Of what `waitid` tells: how it ended, its number, its status.
    const CODE: usize = 2;
    const PID: usize = 4;
    const STATUS: usize = 6;
    const CLD_EXITED: c_int = 1;
    const CLD_DUMPED: c_int = 3;

    const O_PATH: c_int = 0x20_0000;
    const FACCESSAT2: c_long = 439;
    /// `AT_EACCESS`.
    const AS_IT_RUNS: c_int = 0x200;

    /// The directories that `path` names, each open for its names alone and once; an entry that is
    /// no absolute path, or cannot be opened, is none.
    pub(in super::super::super) fn search_path(path: &[u8]) -> Result<Arc<Vec<File>>, i64> {
        let mut seen = BTreeSet::new();
        let mut dirs = Vec::new();
        for p in path.split(|&b| b == b':').filter(|p| p.starts_with(b"/")) {
            if seen.insert(p)
                && let Some(d) = to_run(Path::new(OsStr::from_bytes(p)))?
                && d.metadata().is_ok_and(|m| m.is_dir())
            {
                dirs.push(d);
            }
        }
        Ok(Arc::new(dirs))
    }

    /// The program `name` of the first of `dirs` that has one this process may run.
    pub(in super::super::super) fn find_program(dirs: &[File], name: &[u8]) -> Result<File, i64> {
        let mut found = ENOENT;
        for d in dirs {
            let dir = format!("/proc/self/fd/{}", d.as_raw_fd());
            let Some(f) = to_run(&Path::new(&dir).join(OsStr::from_bytes(name)))? else {
                continue;
            };
            let how = AS_IT_RUNS | EMPTY_PATH;
            let runs = syscall(FACCESSAT2, f.as_raw_fd(), c"".as_ptr(), 1 as c_int, how) == 0;
            if runs && f.metadata().is_ok_and(|m| m.is_file()) {
                return Ok(f);
            }
            found = EACCES;
        }
        Err(found)
    }

    /// `path` open to be run or looked in, or `None` where it is not to be had; an errno is that of
    /// a shortage, `ENOMEM`, `ENFILE` or `EMFILE`, which says nothing of `path`.
    fn to_run(path: &Path) -> Result<Option<File>, i64> {
        let mut how = std::fs::OpenOptions::new();
        match how.read(true).custom_flags(O_PATH).open(path) {
            Ok(f) => Ok(Some(f)),
            Err(e) => match errno(&e) {
                short @ (12 | 23 | 24) => Err(short),
                _ => Ok(None),
            },
        }
    }

    /// Whether `prog` is a script, whose interpreter opens it by its number. One open to be run
    /// alone is read through a descriptor of its own.
    fn is_script(prog: &File) -> bool {
        let starts = |f: &File| {
            let mut head = [0; 2];
            f.read_at(&mut head, 0).map(|n| n == 2 && head == *b"#!")
        };
        starts(prog)
            .or_else(|_| starts(&File::open(format!("/proc/self/fd/{}", prog.as_raw_fd()))?))
            // One that may not be read is none: no interpreter could.
            .unwrap_or_else(|e: Error| errno(&e) != EACCES)
    }

    fn errno(e: &Error) -> i64 {
        i64::from(e.raw_os_error().unwrap_or(EIO as i32))
    }

    /// Asked of a child's own pipe for its input: the end of one is no record of the child.
    const BYTES: i64 = 1 | 1 << 32;

    /// Waits until one of `fds` has an event, for at most `ns` nanoseconds, `None` for ever. How
    /// long it took, `None` where none has.
    pub(in super::super::super) fn wait(fds: &[(RawFd, i64)], ns: Option<i64>) -> Option<i64> {
        let mut p: Vec<PollFd> = (fds.iter())
            .map(|&(fd, events)| PollFd {
                fd,
                events: events as c_short,
                got: 0,
            })
            .collect();
        // Rounded up, so that a deadline has passed once this says that none came.
        let begun = Instant::now();
        let spent = || i64::try_from(begun.elapsed().as_nanos()).unwrap_or(i64::MAX);
        loop {
            let ms = ns.map_or(-1, |n| {
                c_int::try_from((n - spent()).max(0).saturating_add(999_999) / 1_000_000)
                    .unwrap_or(c_int::MAX)
            });
            // SAFETY: `p` holds as many as it is told.
            let n = unsafe { poll(p.as_mut_ptr(), p.len() as c_ulong, ms) };
            if n == 0 {
                return None;
            }
            if n < 0 {
                if Error::last_os_error().kind() != ErrorKind::Interrupted {
                    return None;
                }
                continue;
            }
            for (p, &(_, events)) in p.iter_mut().zip(fds) {
                if p.got == 0 {
                    continue;
                }
                if events != BYTES || p.got & 1 != 0 {
                    return Some(spent());
                }
                // The kernel skips one below 0.
                p.fd = -1;
                p.got = 0;
            }
        }
    }

    /// The end of a pipe.
    pub(in super::super::super) struct HostPipe(File);

    impl Clone for HostPipe {
        fn clone(&self) -> Self {
            unreachable!("a checkpointed run starts no process of the host's")
        }
    }

    impl Clone for HostChild {
        fn clone(&self) -> Self {
            unreachable!("a checkpointed run starts no process of the host's")
        }
    }

    impl HostPipe {
        fn new(fd: OwnedFd) -> HostPipe {
            fcntl(fd.as_raw_fd(), F_SETFL, O_NONBLOCK);
            HostPipe(File::from(fd))
        }

        /// Which of the events `mask` it has, or a hang-up or an error.
        pub(in super::super::super) fn ready(&self, mask: i64) -> i64 {
            let mut p = PollFd {
                fd: self.0.as_raw_fd(),
                events: mask as c_short,
                got: 0,
            };
            // SAFETY: one `PollFd`, which `p` is.
            unsafe { poll(&raw mut p, 1, 0) };
            i64::from(p.got)
        }

        pub(in super::super::super) fn fd(&self) -> RawFd {
            self.0.as_raw_fd()
        }

        pub(in super::super::super) fn read(&mut self, want: usize) -> Result<Vec<u8>, i64> {
            let mut b = vec![0; want];
            let n = self.0.read(&mut b).map_err(|e| errno(&e))?;
            b.truncate(n);
            Ok(b)
        }

        pub(in super::super::super) fn write(&mut self, b: &[u8]) -> Result<usize, i64> {
            self.0.write(b).map_err(|e| errno(&e))
        }

        fn holds(&self) -> usize {
            let mut n = 0;
            // SAFETY: it writes one `int`, which `n` is.
            unsafe { ioctl(self.fd(), FIONREAD, &raw mut n) };
            usize::try_from(n).unwrap_or(0)
        }
    }

    pub(in super::super::super) struct HostChild {
        child: Child,
        /// Readable once it ended.
        pidfd: OwnedFd,
        pipe: [Option<HostPipe>; 3],
        group: bool,
        /// Its status, and what its outputs' pipes held as it was first seen, still unread.
        ended: Option<(i64, [usize; 3])>,
        turn: usize,
        /// When it was last waited for or read from.
        heard: Instant,
    }

    /// The most of what passes between two reads that is the child's: the rest is the program's.
    const BETWEEN: Duration = Duration::from_millis(10);

    impl HostChild {
        pub(in super::super::super) fn spawn(
            prog: &File,
            cwd: &Path,
            spec: Spec,
        ) -> Result<HostChild, i64> {
            // A copy whose descriptor the program may have, for a script's interpreter to open; what
            // is no script has it closed.
            let prog = prog.try_clone().map_err(|e| errno(&e))?;
            let script = is_script(&prog);
            // What the program is given, as `execveat` takes it: the standard library's own start has
            // a shell run a file that the kernel refuses.
            let strings = |of: Vec<Vec<u8>>| -> Vec<CString> {
                of.into_iter()
                    .filter_map(|s| CString::new(s).ok())
                    .collect()
            };
            let pointers = |of: &[CString]| -> Vec<usize> {
                of.iter().map(|s| s.as_ptr() as usize).chain([0]).collect()
            };
            let given = (strings(spec.args), strings(spec.vars));
            let (args, vars) = (pointers(&given.0), pointers(&given.1));
            let mut c = Command::new("program");
            c.current_dir(cwd);
            if spec.group {
                c.process_group(0);
            }
            let stream = |s: Stream| match s {
                // The errors are the output's once that is in its place, below.
                Stream::Inherit | Stream::Output => Stdio::inherit(),
                Stream::Null => Stdio::null(),
                Stream::Pipe | Stream::Bytes => Stdio::piped(),
            };
            let joined = spec.streams[2] == Stream::Output;
            let [i, o, e] = spec.streams.map(stream);
            c.stdin(i).stdout(o).stderr(e);
            let prog_fd = prog.as_raw_fd();
            // SAFETY: system calls alone, as a process that has one thread of many must keep to, and
            // `given` outlives the start, whose memory the process has a copy of.
            unsafe {
                c.pre_exec(move || {
                    // What this process ignores, the program does not, and it has the three
                    // streams of this process's descriptors, a script its own file.
                    for sig in 1..=64 {
                        signal(sig, 0);
                    }
                    if joined && dup2(1, 2) < 0 {
                        return Err(Error::last_os_error());
                    }
                    if syscall(CLOSE_RANGE, 3 as c_long, c_long::from(u32::MAX), CLOEXEC) < 0 {
                        return Err(Error::last_os_error());
                    }
                    if script {
                        fcntl(prog_fd, F_SETFD, 0);
                    }
                    let (args, vars) = (args.as_ptr(), vars.as_ptr());
                    syscall(EXECVEAT, prog_fd, c"".as_ptr(), args, vars, EMPTY_PATH);
                    Err(Error::last_os_error())
                });
            }
            let started = c.spawn();
            drop(given);
            let mut child = started.map_err(|e| errno(&e))?;
            let id = child.id();
            // SAFETY: a descriptor just made, nobody else's.
            let pidfd = match syscall(PIDFD_OPEN, c_long::from(id), 0 as c_long) {
                r if r >= 0 => unsafe { OwnedFd::from_raw_fd(r as RawFd) },
                _ => {
                    let e = Error::last_os_error();
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(errno(&e));
                }
            };
            let mut stdin = child.stdin.take();
            if spec.streams[0] == Stream::Bytes
                && let Some(mut to) = stdin.take()
            {
                // It may take less than it is given, and end first.
                std::thread::spawn(move || to.write_all(&spec.input));
            }
            let pipe = [
                stdin.map(|p| HostPipe::new(p.into())),
                child.stdout.take().map(|p| HostPipe::new(p.into())),
                child.stderr.take().map(|p| HostPipe::new(p.into())),
            ];
            Ok(HostChild {
                child,
                pidfd,
                pipe,
                group: spec.group,
                ended: None,
                turn: 1,
                heard: Instant::now(),
            })
        }

        pub(in super::super::super) fn pipe(&mut self, i: usize) -> Option<HostPipe> {
            self.pipe[i].take()
        }

        /// What says that there is a record of it, for `wait`.
        pub(in super::super::super) fn fds(&self) -> impl Iterator<Item = (RawFd, i64)> {
            (self.pipe[1..].iter().flatten())
                .map(|p| (p.fd(), BYTES))
                .chain([(self.pidfd.as_raw_fd(), 1)])
        }

        pub(in super::super::super) fn ready(&self) -> bool {
            self.ended.is_some() || wait(&self.fds().collect::<Vec<_>>(), Some(0)).is_some()
        }

        /// Whether it ended.
        pub(in super::super::super) fn is_over(&self) -> bool {
            self.ended.is_some() || wait(&[(self.pidfd.as_raw_fd(), 1)], Some(0)).is_some()
        }

        /// The nanoseconds since the last call or its start, `BETWEEN` at most.
        pub(in super::super::super) fn passed(&mut self) -> i64 {
            let now = Instant::now();
            let since = now.duration_since(self.heard).min(BETWEEN);
            self.heard = now;
            since.as_nanos() as i64
        }

        /// Sees whether it ended, and leaves it to be waited for: its number is its own till then.
        fn peek(&mut self) -> bool {
            if self.ended.is_some() {
                return true;
            }
            let mut info = [0; 32];
            // SAFETY: it writes a `siginfo_t`, which is 128 bytes.
            let r = unsafe { waitid(P_PID, self.child.id(), &raw mut info, PEEK) };
            if r < 0 || info[PID] == 0 {
                return false;
            }
            let status = i64::from(info[STATUS]);
            let status = match info[CODE] {
                CLD_EXITED => status & 255,
                CLD_DUMPED => 256 + 128 + status,
                _ => 256 + status,
            };
            let held = [0, 1, 2].map(|i| self.pipe[i].as_ref().map_or(0, HostPipe::holds));
            self.ended = Some((status, held));
            true
        }

        /// The next record of it, one that `ready` says is there.
        pub(in super::super::super) fn next(&mut self, want: usize) -> Result<Vec<u8>, i64> {
            debug_assert!(want >= RECORD);
            loop {
                for i in [self.turn, 3 - self.turn] {
                    let most = self
                        .ended
                        .map_or(want - 1, |(_, left)| left[i].min(want - 1));
                    let Some(p) = &mut self.pipe[i] else { continue };
                    match if most == 0 {
                        Ok(Vec::new())
                    } else {
                        p.read(most)
                    } {
                        Ok(b) if !b.is_empty() => {
                            if let Some((_, left)) = &mut self.ended {
                                left[i] -= b.len();
                            }
                            self.turn = 3 - i;
                            return Ok([&[i as u8][..], &b].concat());
                        }
                        Err(super::super::super::files::EAGAIN) if self.ended.is_none() => {}
                        _ => self.pipe[i] = None,
                    }
                }
                if let Some((status, _)) = self.ended {
                    return Ok(vec![0, status as u8, (status >> 8) as u8]);
                }
                if !self.peek() {
                    wait(&self.fds().collect::<Vec<_>>(), None);
                }
            }
        }

        pub(in super::super::super) fn kill(&mut self, sig: i64) -> Result<(), i64> {
            if self.peek() {
                return Err(ESRCH);
            }
            self.signal(sig)
        }

        fn signal(&self, sig: i64) -> Result<(), i64> {
            let id = self.child.id().cast_signed();
            let send = |to| match kill(to, sig as c_int) {
                0 => Ok(()),
                _ => Err(errno(&Error::last_os_error())),
            };
            // It may have left the group it was to lead.
            let leads = self.group && getpgid(id) == id;
            let of_group = if self.group { send(-id) } else { Ok(()) };
            if leads { of_group } else { send(id) }
        }
    }

    /// Its descriptor closed, or its run ended.
    impl Drop for HostChild {
        fn drop(&mut self) {
            // One that may not be killed, being another user's by now, is left to its own end, and
            // its entry in the kernel's table to this process's.
            if self.signal(SIGKILL) != Err(super::super::super::files::EPERM) {
                let _ = self.child.wait();
            }
        }
    }
}

#[cfg(not(target_os = "linux"))]
mod none {
    use std::fs::File;
    use std::path::Path;
    use std::sync::Arc;

    use super::super::Spec;
    use crate::interp::desc::ENOSYS;

    /// No child is started here, so there is none.
    #[derive(Clone)]
    pub(in super::super::super) enum HostChild {}
    #[derive(Clone)]
    pub(in super::super::super) enum HostPipe {}

    pub(in super::super::super) fn wait(_: &[(i32, i64)], _: Option<i64>) -> Option<i64> {
        None
    }

    pub(in super::super::super) fn search_path(_: &[u8]) -> Result<Arc<Vec<File>>, i64> {
        Err(ENOSYS)
    }

    pub(in super::super::super) fn find_program(_: &[File], _: &[u8]) -> Result<File, i64> {
        Err(ENOSYS)
    }

    impl HostPipe {
        pub(in super::super::super) fn ready(&self, _: i64) -> i64 {
            match *self {}
        }

        pub(in super::super::super) fn fd(&self) -> i32 {
            match *self {}
        }

        pub(in super::super::super) fn read(&mut self, _: usize) -> Result<Vec<u8>, i64> {
            match *self {}
        }

        pub(in super::super::super) fn write(&mut self, _: &[u8]) -> Result<usize, i64> {
            match *self {}
        }
    }

    impl HostChild {
        pub(in super::super::super) fn spawn(_: &File, _: &Path, _: Spec) -> Result<Self, i64> {
            Err(ENOSYS)
        }

        pub(in super::super::super) fn pipe(&mut self, _: usize) -> Option<HostPipe> {
            match *self {}
        }

        pub(in super::super::super) fn fds(&self) -> std::iter::Empty<(i32, i64)> {
            match *self {}
        }

        pub(in super::super::super) fn ready(&self) -> bool {
            match *self {}
        }

        pub(in super::super::super) fn is_over(&self) -> bool {
            match *self {}
        }

        pub(in super::super::super) fn passed(&mut self) -> i64 {
            match *self {}
        }

        pub(in super::super::super) fn next(&mut self, _: usize) -> Result<Vec<u8>, i64> {
            match *self {}
        }

        pub(in super::super::super) fn kill(&mut self, _: i64) -> Result<(), i64> {
            match *self {}
        }
    }
}
