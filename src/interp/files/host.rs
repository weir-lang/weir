//! The host's calls std has no name for: a rename that refuses a taken name or swaps the two, and
//! blocks taken for a file before it is as long. rt_dev.c makes the same ones. And the directories
//! a run holds open, which std names by path alone.

use std::fs::{File, TryLockError};
use std::io::Error;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::{EAGAIN, Host, Lock, Rename, errno};

/// A directory of the host's a descriptor holds: that one, wherever a rename puts it and whatever
/// takes its name.
#[derive(Clone)]
pub(in crate::interp) struct HeldDir {
    #[cfg(any(target_os = "linux", target_vendor = "apple"))]
    dir: Arc<File>,
    /// Where no path names an open directory, its path as it was opened.
    #[cfg(not(any(target_os = "linux", target_vendor = "apple")))]
    path: Arc<PathBuf>,
}

#[cfg(any(target_os = "linux", target_vendor = "apple"))]
impl HeldDir {
    pub(super) fn open(p: &Path) -> Result<HeldDir, i64> {
        let dir = File::open(p).map_err(|e| errno(&e))?;
        Ok(HeldDir { dir: Arc::new(dir) })
    }

    /// A path that is the directory for as long as it is held and, on Darwin, not renamed: made for
    /// each op.
    pub(super) fn path(&self) -> Result<PathBuf, i64> {
        sys::path_of(&self.dir).map_err(|e| errno(&e))
    }

    pub(super) fn metadata(&self) -> Result<std::fs::Metadata, i64> {
        self.dir.metadata().map_err(|e| errno(&e))
    }

    pub(super) fn sync(&self) -> Result<(), i64> {
        self.dir.sync_all().map_err(|e| errno(&e))
    }
}

#[cfg(not(any(target_os = "linux", target_vendor = "apple")))]
impl HeldDir {
    pub(super) fn open(p: &Path) -> Result<HeldDir, i64> {
        let path = Arc::new(p.to_path_buf());
        Ok(HeldDir { path })
    }

    pub(super) fn path(&self) -> Result<PathBuf, i64> {
        Ok(self.path.to_path_buf())
    }

    pub(super) fn metadata(&self) -> Result<std::fs::Metadata, i64> {
        std::fs::metadata(&*self.path).map_err(|e| errno(&e))
    }

    pub(super) fn sync(&self) -> Result<(), i64> {
        let d = File::open(&*self.path).map_err(|e| errno(&e))?;
        d.sync_all().map_err(|e| errno(&e))
    }
}

/// The host's directories a run was given, held from its start, as natively: no rename of the
/// program's makes one of their names lead elsewhere.
#[derive(Clone, Default)]
pub(in crate::interp) struct HostDirs {
    cwd: Option<HeldDir>,
    /// In `Host::dirs`' order; `None` for one that was not there yet.
    named: Vec<Option<HeldDir>>,
}

impl HostDirs {
    /// None where the run reaches no host, or its files through the overlay.
    pub(in crate::interp) fn hold(world: Option<&Host>) -> HostDirs {
        match world {
            Some(h) if h.overlay.is_none() => HostDirs {
                cwd: HeldDir::open(&h.cwd).ok(),
                named: h.dirs.iter().map(|(_, p)| HeldDir::open(p).ok()).collect(),
            },
            _ => HostDirs::default(),
        }
    }

    pub(super) fn cwd(&self) -> Result<HeldDir, i64> {
        self.cwd.clone().ok_or(super::ENOENT)
    }

    /// The `i`th named one, `path` when the run began.
    pub(super) fn named(&self, i: usize, path: &Path) -> Result<HeldDir, i64> {
        match &self.named[i] {
            Some(d) => Ok(d.clone()),
            None => HeldDir::open(path),
        }
    }
}

/// `f`'s length made `len`, its blocks taken first where `reserve`, so a full disk refuses it
/// whole.
pub(super) fn resize(f: &File, len: u64, reserve: bool) -> Result<(), i64> {
    if reserve && len > 0 {
        sys::reserve(f, len).map_err(|e| match errno(&e) {
            // What the reservation says of a descriptor whose length cannot be set.
            BADF | ISDIR | SPIPE | NODEV => super::EINVAL,
            n => n,
        })?;
    }
    f.set_len(len).map_err(|e| errno(&e))
}

const BADF: i64 = super::EBADF;
const NODEV: i64 = 19;
const ISDIR: i64 = super::EISDIR;
const SPIPE: i64 = super::ESPIPE;

/// The host's lock of `f`'s open file, never waited for.
pub(super) fn lock(f: &File, how: Lock) -> Result<(), i64> {
    let r = match how {
        Lock::None => return f.unlock().map_err(|e| errno(&e)),
        Lock::Shared => f.try_lock_shared(),
        Lock::Exclusive => f.try_lock(),
    };
    r.map_err(|e| match e {
        TryLockError::WouldBlock => EAGAIN,
        TryLockError::Error(e) => errno(&e),
    })
}

/// `from` renamed to `to` as `how`, `Fresh` or `Exchange`, says.
pub(super) fn rename(from: &Path, to: &Path, how: Rename) -> Result<(), i64> {
    sys::rename(from, to, matches!(how, Rename::Exchange)).map_err(|e| errno(&e))
}

#[cfg(unix)]
fn done(r: std::ffi::c_int) -> Result<(), Error> {
    if r < 0 {
        Err(Error::last_os_error())
    } else {
        Ok(())
    }
}

#[cfg(unix)]
fn c_path(p: &Path) -> Result<std::ffi::CString, Error> {
    Ok(std::ffi::CString::new(super::os_bytes(p.as_os_str()))?)
}

#[cfg(target_os = "linux")]
mod sys {
    use std::ffi::{c_char, c_int, c_uint};
    use std::os::fd::AsRawFd;

    use super::*;

    // SAFETY: glibc has both, `renameat2` since 2.28.
    unsafe extern "C" {
        fn renameat2(
            from_dir: c_int,
            from: *const c_char,
            to_dir: c_int,
            to: *const c_char,
            flags: c_uint,
        ) -> c_int;
        safe fn fallocate(fd: c_int, mode: c_int, at: i64, len: i64) -> c_int;
    }

    /// `/proc`'s link to an open file, which is followed to the file itself and not by its name.
    pub(super) fn path_of(f: &File) -> Result<PathBuf, Error> {
        Ok(PathBuf::from(format!("/proc/self/fd/{}/.", f.as_raw_fd())))
    }

    const AT_FDCWD: c_int = -100;
    const NOREPLACE: c_uint = 1;
    const EXCHANGE: c_uint = 2;
    const KEEP_SIZE: c_int = 1;

    pub(super) fn rename(from: &Path, to: &Path, swap: bool) -> Result<(), Error> {
        let (from, to) = (c_path(from)?, c_path(to)?);
        let how = if swap { EXCHANGE } else { NOREPLACE };
        // SAFETY: both paths end in a NUL and outlive the call.
        done(unsafe { renameat2(AT_FDCWD, from.as_ptr(), AT_FDCWD, to.as_ptr(), how) })
    }

    pub(super) fn reserve(f: &File, len: u64) -> Result<(), Error> {
        done(fallocate(f.as_raw_fd(), KEEP_SIZE, 0, len.cast_signed()))
    }
}

#[cfg(target_vendor = "apple")]
mod sys {
    use std::ffi::{c_char, c_int, c_uint};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::MetadataExt;

    use super::*;

    /// `<sys/fcntl.h>`'s `fstore_t`.
    #[repr(C)]
    struct Fstore {
        flags: c_uint,
        from: c_int,
        at: i64,
        len: i64,
        got: i64,
    }

    // SAFETY: Darwin's libSystem has both.
    unsafe extern "C" {
        fn renamex_np(from: *const c_char, to: *const c_char, flags: c_uint) -> c_int;
        fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    }

    /// Where the file is now.
    pub(super) fn path_of(f: &File) -> Result<PathBuf, Error> {
        let mut b = [0u8; 1024];
        // SAFETY: the call writes a path of at most `PATH_MAX`, 1024, its NUL included.
        done(unsafe { fcntl(f.as_raw_fd(), F_GETPATH, b.as_mut_ptr()) })?;
        let n = b.iter().position(|&c| c == 0).unwrap_or(b.len());
        Ok(super::super::os_path(&b[..n]).to_path_buf())
    }

    const F_GETPATH: c_int = 50;
    const SWAP: c_uint = 2;
    const EXCL: c_uint = 4;
    const F_PREALLOCATE: c_int = 42;
    const ALLOCATE_ALL: c_uint = 4;
    /// From where the file's blocks end.
    const PAST_END: c_int = 3;

    pub(super) fn rename(from: &Path, to: &Path, swap: bool) -> Result<(), Error> {
        let (from, to) = (c_path(from)?, c_path(to)?);
        // SAFETY: both paths end in a NUL and outlive the call.
        done(unsafe { renamex_np(from.as_ptr(), to.as_ptr(), if swap { SWAP } else { EXCL }) })
    }

    pub(super) fn reserve(f: &File, len: u64) -> Result<(), Error> {
        let more = len.saturating_sub(f.metadata()?.blocks() * 512);
        if more == 0 {
            return Ok(());
        }
        let mut s = Fstore {
            flags: ALLOCATE_ALL,
            from: PAST_END,
            at: 0,
            len: more.cast_signed(),
            got: 0,
        };
        // SAFETY: the call reads and writes one `fstore_t`, which `s` is.
        done(unsafe { fcntl(f.as_raw_fd(), F_PREALLOCATE, &raw mut s) })
    }
}

/// A platform whose calls for these are not known here.
#[cfg(not(any(target_os = "linux", target_vendor = "apple")))]
mod sys {
    use super::*;

    pub(super) fn rename(_: &Path, _: &Path, _: bool) -> Result<(), Error> {
        Err(std::io::ErrorKind::Unsupported.into())
    }

    pub(super) fn reserve(_: &File, _: u64) -> Result<(), Error> {
        Err(std::io::ErrorKind::Unsupported.into())
    }
}
