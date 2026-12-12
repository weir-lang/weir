//! A `MAP` open of a host file (R-Path clauses 6 to 8): the checks and the read lease under which
//! the interpreter copies the file's bytes, as the native runtime's `fs_map` (rt_dev.c) maps them,
//! so both refuse the same files with the same errno, and the copy is of one moment of the file:
//! while the lease is held no process opens the file for writing or truncates it.

use std::fs::File;

use super::{EOPNOTSUPP, errno};

#[cfg(target_os = "linux")]
const ENOMEM: i64 = 12;
#[cfg(target_os = "linux")]
const EMFILE: i64 = 24;

/// The host snapshots alive at once; the next `MAP` open is `EMFILE`, as natively, where they are
/// `fs_map`'s slots (rt_dev.h `WEIR_DEV_MAP_SLOTS`).
#[cfg(target_os = "linux")]
pub(in crate::interp) const MAP_SLOTS: usize = 256;

/// The address space a `MAP` open needs below `RLIMIT_AS`, in multiples of its length: natively
/// the mapping and the copy a writer's break makes (rt_dev.h `WEIR_DEV_MAP_AS_COPIES`).
#[cfg(target_os = "linux")]
pub(in crate::interp) const AS_COPIES: u64 = 2;

/// The file systems whose files a `MAP` open takes, by `statfs`'s `f_type`: ext2/3/4, btrfs,
/// XFS, tmpfs, F2FS and bcachefs, local ones, whose every writer opens the file through the
/// kernel that breaks a lease (rt_dev.h `WEIR_DEV_MAP_FS`, which
/// `local_file_systems_match_rt_dev` compares). A network or FUSE file system's server changes
/// a file with no open the kernel sees: `EOPNOTSUPP`.
#[cfg(target_os = "linux")]
pub(in crate::interp) const LOCAL_FS: [i64; 6] = [
    0xEF53,
    0x9123_683E,
    0x5846_5342,
    0x0102_1994,
    0xF2F5_2010,
    0xCA45_1A4E,
];

/// A read lease held on a host file while its bytes are copied; dropping it releases it.
pub(super) struct Held<'f> {
    file: &'f File,
    len: usize,
}

impl Held<'_> {
    /// The file's length, which no other process changes while the lease is held.
    pub(super) fn len(&self) -> usize {
        self.len
    }

    /// The file's bytes, the lease released after them.
    pub(super) fn read(self) -> Result<Vec<u8>, i64> {
        let mut b = vec![0; self.len];
        #[cfg(unix)]
        std::os::unix::fs::FileExt::read_exact_at(self.file, &mut b, 0).map_err(|e| errno(&e))?;
        #[cfg(not(unix))]
        {
            use std::io::{Read, Seek, SeekFrom};
            let mut f = self.file;
            f.seek(SeekFrom::Start(0)).map_err(|e| errno(&e))?;
            f.read_exact(&mut b).map_err(|e| errno(&e))?;
        }
        Ok(b)
    }
}

#[cfg(target_os = "linux")]
mod sys {
    use std::ffi::{c_int, c_long};

    pub(super) const F_SETSIG: c_int = 10;
    pub(super) const F_SETLEASE: c_int = 1024;
    pub(super) const F_RDLCK: c_int = 0;
    pub(super) const F_UNLCK: c_int = 2;
    /// What a lease break signals: SIGURG, which by default is ignored. A writer the break
    /// stops waits for the release that ends the copy.
    pub(super) const SIGURG: c_int = 23;
    pub(super) const RLIMIT_AS: c_int = 9;
    pub(super) const SC_PAGESIZE: c_int = 30;

    // SAFETY: glibc's `int fcntl(int fd, int cmd, ...)`, called with an `int` third argument for
    // `F_SETSIG` and `F_SETLEASE`, which read only their integers; `long sysconf(int)`, which
    // reads its integer; `int fstatfs(int fd, struct statfs *buf)`, handed a buffer longer than
    // Linux's 120-byte `struct statfs`; and `int getrlimit(int, struct rlimit *)`, handed Linux's
    // two-word `struct rlimit`.
    unsafe extern "C" {
        pub(super) safe fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
        pub(super) safe fn sysconf(name: c_int) -> c_long;
        pub(super) fn fstatfs(fd: c_int, buf: *mut [u64; 16]) -> c_int;
        pub(super) fn getrlimit(resource: c_int, rlim: *mut [u64; 2]) -> c_int;
    }
}

/// The read lease on host file `f` that a `MAP` open copies it under, `live` host snapshots
/// being alive: `EOPNOTSUPP` for a file that is no regular file or is on a file system
/// `LOCAL_FS` leaves out, `EMFILE` past `MAP_SLOTS`, the lease's own errno (`EACCES` for a file
/// the run neither owns nor may lease, `EAGAIN` for one a process holds open for writing), and
/// `ENOMEM` for a file whose copy the process could not pay for (`affordable`), in
/// `fs_map`'s order.
#[cfg(target_os = "linux")]
pub(super) fn take(f: &File, live: usize) -> Result<Held<'_>, i64> {
    use std::os::fd::AsRawFd;
    let last = || std::io::Error::last_os_error();
    let fd = f.as_raw_fd();
    if !f.metadata().map_err(|e| errno(&e))?.file_type().is_file() {
        return Err(EOPNOTSUPP);
    }
    let mut st = [0u64; 16];
    // SAFETY: `st` outlives the call and is longer than the record it writes.
    if unsafe { sys::fstatfs(fd, &mut st) } < 0 {
        return Err(errno(&last()));
    }
    // `f_type` is the record's first word.
    if !LOCAL_FS.contains(&(st[0] as i64)) {
        return Err(EOPNOTSUPP);
    }
    if MAP_SLOTS <= live {
        return Err(EMFILE);
    }
    if sys::fcntl(fd, sys::F_SETSIG, sys::SIGURG) < 0
        || sys::fcntl(fd, sys::F_SETLEASE, sys::F_RDLCK) < 0
    {
        return Err(errno(&last()));
    }
    let mut held = Held { file: f, len: 0 };
    let len = f.metadata().map_err(|e| errno(&e))?.len();
    held.len = usize::try_from(len).map_err(|_| EOPNOTSUPP)?;
    if !affordable(held.len) {
        return Err(ENOMEM);
    }
    Ok(held)
}

#[cfg(not(target_os = "linux"))]
pub(super) fn take(_: &File, _: usize) -> Result<Held<'_>, i64> {
    Err(EOPNOTSUPP)
}

/// The number after `key` in `text` (`/proc/meminfo`, `/proc/self/status`).
#[cfg(target_os = "linux")]
fn field(text: &str, key: &str) -> Option<u64> {
    let at = text.find(key)? + key.len();
    let rest = text[at..].trim_start();
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    rest[..end].parse().ok()
}

/// The limits a map's copy must fit below, as `affordable` reads them: each a limit and its use,
/// in bytes, a use that could not be read counting as all of it.
#[cfg(target_os = "linux")]
#[derive(Default)]
struct Headroom {
    /// `RLIMIT_AS` and `VmSize`, when the limit is set.
    address_space: Option<(u64, u64)>,
    /// `CommitLimit` and `Committed_AS`, under `vm.overcommit_memory` 2.
    commit: Option<(u64, u64)>,
    /// `memory.max` and `memory.current` of each cgroup v2 above the process that sets a limit.
    cgroups: Vec<(u64, u64)>,
}

#[cfg(target_os = "linux")]
impl Headroom {
    /// An `RLIMIT_AS` of `limit` and the address space `/proc/self/status` (`status`) says is used.
    fn address_space(limit: u64, status: &str) -> (u64, u64) {
        let used = field(status, "VmSize:").map_or(u64::MAX, |kib| kib.saturating_mul(1024));
        (limit, used)
    }

    /// The commit limit and its use from `/proc/meminfo` (`meminfo`), when
    /// `/proc/sys/vm/overcommit_memory` (`mode`) is 2, the only mode that refuses a commit.
    fn commit(mode: &str, meminfo: &str) -> Option<(u64, u64)> {
        let bytes = |key| field(meminfo, key).map(|kib| kib.saturating_mul(1024));
        (mode.starts_with('2')).then(|| {
            let limit = bytes("CommitLimit:").unwrap_or(0);
            (limit, bytes("Committed_AS:").unwrap_or(u64::MAX))
        })
    }

    /// The limit a cgroup's `memory.max` (`max`) sets: none for `max`.
    fn cgroup_limit(max: &str) -> Option<u64> {
        (!max.starts_with("max")).then(|| field(max, "").unwrap_or(0))
    }

    /// Whether a copy of `span` bytes fits below every limit: the address space holds the
    /// mapping and the copy, `AS_COPIES` times `span`.
    fn fits(&self, span: u64) -> bool {
        let below = |(limit, used): (u64, u64), need: u64| used <= limit && need <= limit - used;
        (self.address_space).is_none_or(|l| below(l, AS_COPIES.saturating_mul(span)))
            && self.commit.is_none_or(|l| below(l, span))
            && self.cgroups.iter().all(|&l| below(l, span))
    }
}

/// Whether the process can pay now for the copy a writer's break makes of a mapping of `len`
/// bytes, as rt_dev.c's `map_affordable` judges it natively (`Headroom::fits`): the copy's pages
/// fit below the memory limit of each cgroup v2 above the process (`memory.max` less
/// `memory.current`), its address space with `AS_COPIES` times the pages fits `RLIMIT_AS`, and
/// under `vm.overcommit_memory` 2 the copy fits `CommitLimit` less `Committed_AS`. The
/// interpreter's own copy is the one it pays.
#[cfg(target_os = "linux")]
fn affordable(len: usize) -> bool {
    let read = |p: &str| std::fs::read_to_string(p).ok();
    let page = u64::try_from(sys::sysconf(sys::SC_PAGESIZE))
        .unwrap_or(4096)
        .max(1);
    let span = (len as u64).div_ceil(page).saturating_mul(page);
    let mut room = Headroom::default();
    let mut rl = [0u64; 2];
    // SAFETY: `rl` outlives the call and is Linux's `struct rlimit` of two 64-bit words.
    if unsafe { sys::getrlimit(sys::RLIMIT_AS, &mut rl) } == 0 && rl[0] != u64::MAX {
        let status = read("/proc/self/status").unwrap_or_default();
        room.address_space = Some(Headroom::address_space(rl[0], &status));
    }
    room.commit = read("/proc/sys/vm/overcommit_memory")
        .and_then(|mode| Headroom::commit(&mode, &read("/proc/meminfo").unwrap_or_default()));
    let own = read("/proc/self/cgroup").unwrap_or_default();
    if let Some(path) = own.lines().find_map(|l| l.strip_prefix("0::")) {
        let mut dir = std::path::PathBuf::from(format!("/sys/fs/cgroup{path}"));
        while dir != std::path::Path::new("/sys/fs/cgroup") {
            let max = read(&dir.join("memory.max").to_string_lossy());
            if let Some(limit) = max.and_then(|m| Headroom::cgroup_limit(&m))
                && let Some(cur) = read(&dir.join("memory.current").to_string_lossy())
            {
                room.cgroups.push((limit, field(&cur, "").unwrap_or(0)));
            }
            if !dir.pop() {
                break;
            }
        }
    }
    room.fits(span)
}

impl Drop for Held<'_> {
    fn drop(&mut self) {
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            let _ = sys::fcntl(self.file.as_raw_fd(), sys::F_SETLEASE, sys::F_UNLCK);
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    /// The interpreter and the native runtime map files of the same file systems, so a map one
    /// refuses the other refuses too.
    #[test]
    fn local_file_systems_match_rt_dev() {
        let h = include_str!("../../native/rt_dev.h");
        let row = (h.lines())
            .find(|l| l.starts_with("#define WEIR_DEV_MAP_FS(F)"))
            .expect("rt_dev.h's WEIR_DEV_MAP_FS");
        let listed: Vec<i64> = (row.split("F(0x").skip(1))
            .map(|s| i64::from_str_radix(&s[..s.find(')').expect("a closing `)`")], 16))
            .collect::<Result<_, _>>()
            .expect("hexadecimal magic numbers");
        assert_eq!(listed, super::LOCAL_FS);
    }

    /// The interpreter refuses a map at the same count of live snapshots, and for the same want
    /// of address space, as the native runtime.
    #[test]
    fn map_limits_match_rt_dev() {
        let h = include_str!("../../native/rt_dev.h");
        let value = |name: &str| -> u64 {
            let row = (h.lines())
                .find_map(|l| l.strip_prefix(&format!("#define {name} ")))
                .expect("the define in rt_dev.h");
            row.trim().parse().expect("a decimal value")
        };
        assert_eq!(value("WEIR_DEV_MAP_SLOTS"), super::MAP_SLOTS as u64);
        assert_eq!(value("WEIR_DEV_MAP_AS_COPIES"), super::AS_COPIES);
    }

    /// The numbers of `/proc` and cgroup files, read as the native runtime's `map_field` and
    /// `strtoull` read them.
    #[test]
    fn fields_read_as_rt_dev_reads_them() {
        let status = "Name:\tweir\nVmPeak:\t  9 kB\nVmSize:\t  1234 kB\nVmLck:\t0 kB\n";
        assert_eq!(super::field(status, "VmSize:"), Some(1234));
        assert_eq!(super::field(status, "VmSwap:"), None);
        assert_eq!(super::field("536870912\n", ""), Some(536_870_912));
    }

    /// Each limit a map's copy must fit below, read from its file and judged at its boundary:
    /// the copy fits exactly at the room left, and a use over its limit fits nothing.
    #[test]
    fn headroom_bounds_a_copy_at_each_limit() {
        use super::Headroom;
        const P: u64 = 4096;
        let status = "VmSize:\t40 kB\n";
        assert_eq!(Headroom::address_space(100 * P, status), (100 * P, 10 * P));
        assert_eq!(Headroom::address_space(100 * P, "").1, u64::MAX);
        let meminfo = "CommitLimit:   400 kB\nCommitted_AS:   240 kB\n";
        assert_eq!(Headroom::commit("0\n", meminfo), None);
        assert_eq!(Headroom::commit("2\n", meminfo), Some((100 * P, 60 * P)));
        assert_eq!(
            Headroom::commit("2\n", "CommitLimit: 4 kB\n"),
            Some((P, u64::MAX))
        );
        assert_eq!(Headroom::cgroup_limit("max\n"), None);
        assert_eq!(Headroom::cgroup_limit("8192\n"), Some(2 * P));
        let only = |room: Headroom, fits: u64| {
            assert!(
                room.fits(fits * P) && !room.fits((fits + 1) * P),
                "{fits} pages"
            );
        };
        only(
            Headroom {
                address_space: Some((100 * P, 10 * P)),
                ..Headroom::default()
            },
            45,
        );
        only(
            Headroom {
                commit: Some((100 * P, 60 * P)),
                ..Headroom::default()
            },
            40,
        );
        let cgroups = vec![(100 * P, 10 * P), (50 * P, 20 * P)];
        only(
            Headroom {
                cgroups,
                ..Headroom::default()
            },
            30,
        );
        for over in [
            Headroom {
                address_space: Some((P, u64::MAX)),
                ..Headroom::default()
            },
            Headroom {
                commit: Some((P, 2 * P)),
                ..Headroom::default()
            },
            Headroom {
                cgroups: vec![(P, 2 * P)],
                ..Headroom::default()
            },
        ] {
            assert!(!over.fits(0));
        }
        assert!(Headroom::default().fits(u64::MAX));
    }
}
