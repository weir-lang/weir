//! `op_signals` (docs/systems.md §28.3): a descriptor of the signals a program asked for. In a run
//! that has the host's files they are the host's, by a handler of this process's that marks each as
//! come and wakes who waits; in any other only `op_kill` of the descriptor sends one.

use super::desc::{Desc, EINVAL};
use super::*;

const EBUSY: i64 = 16;

/// A bit for each signal a program may ask for, by Linux's numbers (rt_dev.h `WEIR_DEV_SIGNAL_ALL`):
/// HUP, INT, USR1, USR2, TERM and WINCH.
const ALL: i128 = 1 << 1 | 1 << 2 | 1 << 10 | 1 << 12 | 1 << 15 | 1 << 28;

/// A signal descriptor's.
#[derive(Clone)]
pub(super) struct Signals {
    set: u32,
    /// Those `op_kill` sent and nobody read.
    came: u32,
    host: Option<host::Holder>,
}

impl Signals {
    pub(super) fn is_ready(&self) -> bool {
        self.came != 0 || self.host.as_ref().is_some_and(|h| h.came(self.set) != 0)
    }

    /// Up to `n` of those that came, a byte each, the lowest number first.
    pub(super) fn take(&mut self, n: usize) -> Vec<u8> {
        if let Some(h) = &self.host {
            self.came = h.take(self.set);
        }
        let took: Vec<u8> = (1..32u8)
            .filter(|&s| self.came >> s & 1 == 1)
            .take(n)
            .collect();
        let bits = took.iter().fold(0, |b, s| b | 1 << s);
        self.came &= !bits;
        if let Some(h) = &self.host {
            h.told(bits);
            h.give_back(std::mem::take(&mut self.came));
        }
        took
    }

    pub(super) fn kill(&mut self, signal: i64) -> Result<(), i64> {
        if !(1..32).contains(&signal) || self.set >> signal & 1 == 0 {
            return Err(EINVAL);
        }
        match &self.host {
            Some(h) => h.kill(signal as i32),
            None => self.came |= 1 << signal,
        }
        Ok(())
    }

    /// The descriptor of the host's that is ready to read once a signal comes.
    pub(super) fn host_fd(&self) -> Option<i32> {
        self.host.as_ref().map(|h| h.awaited(self.set))
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `op_signals(set)`.
    pub(super) fn signals(
        &mut self,
        args: &[Value<'p>],
        loopback: bool,
    ) -> R<Result<Value<'p>, i64>> {
        let set = bytes::int_arg(&args[0])?;
        if set == 0 || set & !ALL != 0 {
            return Ok(Err(EINVAL));
        }
        let set = set as u32;
        let hosted = self.is_hosted() && !loopback;
        let taken = (0..self.fds.len()).any(|f| {
            matches!(&self.fds[f], Desc::Signals(s) if s.set & set != 0 && s.host.is_some() == hosted)
        });
        if taken {
            return Ok(Err(EBUSY));
        }
        let host = match hosted.then(|| host::Holder::new(set)).transpose() {
            Ok(h) => h,
            Err(e) => return Ok(Err(e)),
        };
        let came = 0;
        let s = Desc::Signals(Signals { set, came, host });
        Ok(Ok(Value::Fd(self.fds.push(s))))
    }
}

#[cfg(target_os = "linux")]
mod host {
    use std::ffi::{c_int, c_void};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicI32, AtomicU32, Ordering::SeqCst};

    unsafe extern "C" {
        /// glibc's keeps the handler installed and restarts interrupted calls.
        fn signal(signal: c_int, handler: usize) -> usize;
        safe fn kill(process: c_int, signal: c_int) -> c_int;
        safe fn getpid() -> c_int;
        safe fn eventfd(from: u32, flags: c_int) -> c_int;
        fn read(fd: c_int, to: *mut c_void, n: usize) -> isize;
        fn write(fd: c_int, from: *const c_void, n: usize) -> isize;
        fn pthread_sigmask(how: c_int, set: *const [u64; 16], was: *mut c_void) -> c_int;
        safe fn __errno_location() -> *mut c_int;
    }

    const IGNORED: usize = 1;
    const UNBLOCK: c_int = 1;
    /// `EFD_NONBLOCK | EFD_CLOEXEC`.
    const OWN: c_int = 0x800 | 0x80000;
    /// Those that ask a process to end, INT and TERM: one its holder never told of is sent again as
    /// the holder is dropped (rt_dev.c `SIGNAL_ENDS`).
    const ENDS: u32 = 1 << 2 | 1 << 15;

    /// The signals that came and nobody read, a bit each, and those their holder told of.
    static CAME: AtomicU32 = AtomicU32::new(0);
    static TOLD: AtomicU32 = AtomicU32::new(0);
    /// What a signal that came makes ready, its descriptor and one, 0 where it has no holder.
    static WAKES: [AtomicI32; 32] = [const { AtomicI32::new(0) }; 32];
    /// What a set whose lowest signal it is makes ready, once there was one: never closed, since a
    /// handler may be at it still, and of no two sets at once.
    static MADE: [AtomicI32; 32] = [const { AtomicI32::new(0) }; 32];

    fn post(fd: c_int) {
        let one = 1u64;
        // SAFETY: the call reads the 8 bytes of `one`. It fails only where it is ready already.
        unsafe { write(fd, (&raw const one).cast(), 8) };
    }

    /// Sends signal `n`, which came and has no holder any more, to what it does without one, where it
    /// asks for an end nobody was told of. Either the handler or the drop comes here first, and
    /// takes the mark.
    fn passed_on(n: c_int) {
        let bit = 1 << n;
        if CAME.fetch_and(!bit, SeqCst) & bit & ENDS & !TOLD.load(SeqCst) != 0 {
            kill(getpid(), n);
        }
    }

    /// Nothing here but atomics and calls that a handler may make (signal-safety(7)).
    extern "C" fn came(n: c_int) {
        let errno = __errno_location();
        // SAFETY: the thread's own `errno`, which the interrupted code may be about to read.
        let was = unsafe { *errno };
        CAME.fetch_or(1 << n, SeqCst);
        // The mark, then the holder; the drop takes the holder away, then looks at the mark.
        match WAKES[n as usize].load(SeqCst) {
            0 => passed_on(n),
            wake => post(wake - 1),
        }
        // SAFETY: as above.
        unsafe { *errno = was };
    }

    /// The signals of the host's that a descriptor has; each does again what it did once it is
    /// dropped.
    #[derive(Clone)]
    pub(in super::super) struct Holder(Arc<Held>);

    struct Held {
        wake: c_int,
        /// What each did.
        was: Vec<(c_int, usize)>,
    }

    impl Holder {
        pub(super) fn new(set: u32) -> Result<Holder, i64> {
            let mine = || (1..32).filter(|&n| set >> n & 1 == 1);
            let first = &MADE[mine().next().unwrap_or(0) as usize];
            if first.load(SeqCst) == 0 {
                let fd = eventfd(0, OWN);
                if fd < 0 {
                    let e = std::io::Error::last_os_error();
                    return Err(e.raw_os_error().map_or(super::super::desc::EIO, i64::from));
                }
                first.store(fd + 1, SeqCst);
            }
            let wake = first.load(SeqCst) - 1;
            CAME.fetch_and(!set, SeqCst);
            TOLD.fetch_and(!set, SeqCst);
            let mut was = Vec::new();
            let mut open = [0; 16];
            for n in mine() {
                WAKES[n as usize].store(wake + 1, SeqCst);
                open[0] |= 1 << (n - 1);
                // SAFETY: `came` does only what a handler may, and what it was is put back.
                unsafe {
                    let old = signal(n, came as extern "C" fn(c_int) as usize);
                    if old == IGNORED {
                        signal(n, IGNORED);
                    }
                    was.push((n, old));
                }
            }
            // SAFETY: the call reads one `sigset_t`, of 1,024 bits.
            unsafe { pthread_sigmask(UNBLOCK, &open, std::ptr::null_mut()) };
            Ok(Holder(Arc::new(Held { wake, was })))
        }

        /// The descriptor, to wait on: not ready where nothing of `set` came, as a handler's late
        /// post would have it.
        pub(super) fn awaited(&self, set: u32) -> c_int {
            self.drain();
            if self.came(set) != 0 {
                post(self.0.wake);
            }
            self.0.wake
        }

        fn drain(&self) {
            let mut n = 0u64;
            // SAFETY: the call writes at most the 8 bytes of `n`.
            unsafe { read(self.0.wake, (&raw mut n).cast(), 8) };
        }

        pub(super) fn came(&self, set: u32) -> u32 {
            CAME.load(SeqCst) & set
        }

        pub(super) fn take(&self, set: u32) -> u32 {
            self.drain();
            CAME.fetch_and(!set, SeqCst) & set
        }

        /// Those of `took` were told of.
        pub(super) fn told(&self, took: u32) {
            TOLD.fetch_or(took, SeqCst);
        }

        pub(super) fn give_back(&self, left: u32) {
            if left != 0 {
                CAME.fetch_or(left, SeqCst);
                post(self.0.wake);
            }
        }

        pub(super) fn kill(&self, n: c_int) {
            kill(getpid(), n);
        }
    }

    impl Drop for Held {
        fn drop(&mut self) {
            for &(n, was) in &self.was {
                // One still on its way does nothing, unless it asks for an end nobody was told of.
                let pending = ENDS & !TOLD.load(SeqCst) & 1 << n != 0;
                // SAFETY: what `signal` answered of this signal; ignored first, what is pending goes.
                unsafe {
                    if !pending {
                        signal(n, IGNORED);
                    }
                    signal(n, was);
                }
                WAKES[n as usize].store(0, SeqCst);
                passed_on(n);
            }
        }
    }
}

#[cfg(not(target_os = "linux"))]
mod host {
    /// None: the host's signals are Linux's alone here, as its children are.
    #[derive(Clone)]
    pub(in super::super) enum Holder {}

    impl Holder {
        pub(super) fn new(_: u32) -> Result<Holder, i64> {
            Err(super::super::desc::ENOSYS)
        }

        pub(super) fn awaited(&self, _: u32) -> i32 {
            match *self {}
        }

        pub(super) fn came(&self, _: u32) -> u32 {
            match *self {}
        }

        pub(super) fn take(&self, _: u32) -> u32 {
            match *self {}
        }

        pub(super) fn told(&self, _: u32) {
            match *self {}
        }

        pub(super) fn give_back(&self, _: u32) {
            match *self {}
        }

        pub(super) fn kill(&self, _: i32) {
            match *self {}
        }
    }
}
