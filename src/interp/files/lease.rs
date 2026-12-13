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

/// What a copy of `span` bytes costs below a cgroup's limit, as rt_dev.c's `map_margin`: the
/// bytes, a 256th for its page tables and to spare, and 8 MiB for the source pages the copy
/// evicts from the inactive cache before it has read them. With the bytes alone, `weir run` was
/// OOM-killed mapping a second cold-read file whose copy just fit (review MapReview3 P1-1).
#[cfg(target_os = "linux")]
fn with_margin(span: u64) -> u64 {
    span.saturating_add(span / 256).saturating_add(8 << 20)
}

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

/// The number after `key` at the start of a line of `text` (`/proc/meminfo`,
/// `/proc/self/status`, a cgroup's `memory.stat`), as rt_dev.c's `map_field` reads it.
#[cfg(target_os = "linux")]
fn field(text: &str, key: &str) -> Option<u64> {
    let rest = text.split('\n').find_map(|l| l.strip_prefix(key))?;
    let rest = rest.trim_start_matches([' ', '\t']);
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
    /// `CommitLimit` and `Committed_AS` under `vm.overcommit_memory` 2, else `MemAvailable`.
    system: Option<(u64, u64)>,
    /// The lower of `memory.max` and `memory.high`, and the use (`cgroup_use`), of each cgroup v2
    /// above the process that sets a limit.
    cgroups: Vec<(u64, u64)>,
}

#[cfg(target_os = "linux")]
impl Headroom {
    /// An `RLIMIT_AS` of `limit` and the address space `/proc/self/status` (`status`) says is used.
    fn address_space(limit: u64, status: &str) -> (u64, u64) {
        let used = field(status, "VmSize:").map_or(u64::MAX, |kib| kib.saturating_mul(1024));
        (limit, used)
    }

    /// The system's room for anonymous memory from `/proc/meminfo` (`meminfo`): the commit limit
    /// and its use when `/proc/sys/vm/overcommit_memory` (`mode`) is 2, the only mode that
    /// refuses a commit; else `MemAvailable`, all of it unused, past which a copy finds its pages
    /// only through the OOM killer; none, a room that cannot be read, without it.
    fn system(mode: &str, meminfo: &str) -> Option<(u64, u64)> {
        let bytes = |key| field(meminfo, key).map(|kib| kib.saturating_mul(1024));
        if mode.starts_with('2') {
            let limit = bytes("CommitLimit:").unwrap_or(0);
            Some((limit, bytes("Committed_AS:").unwrap_or(u64::MAX)))
        } else {
            bytes("MemAvailable:").map(|available| (available, 0))
        }
    }

    /// The limit a cgroup sets: the lower of its `memory.max` (`max`), past which the kernel
    /// kills, and its `memory.high` (`high`), past which it throttles; none for `max` or a file
    /// that is not there.
    fn cgroup_limit(max: Option<&str>, high: Option<&str>) -> Option<u64> {
        let limit = |text: Option<&str>| {
            text.filter(|t| !t.starts_with("max"))
                .map(|t| field(t, "").unwrap_or(0))
        };
        match (limit(max), limit(high)) {
            (Some(m), Some(h)) => Some(m.min(h)),
            (m, h) => m.or(h),
        }
    }

    /// The directories of the cgroups v2 above the process, deepest first, from
    /// `/proc/self/cgroup` (`own`): none, a room that cannot be read, unless it opens with the
    /// unified hierarchy's `0::` line (cgroup v1 or a hybrid one). In a cgroup namespace the
    /// process's own is `/`, the container's, whose `/sys/fs/cgroup/` is read as rt_dev.c reads
    /// it; the root of the hierarchy, which sets no limit, is not.
    fn cgroup_levels(own: &str) -> Option<Vec<String>> {
        let mut path = own.strip_prefix("0::")?.split('\n').next()?;
        let mut levels = Vec::new();
        while !path.is_empty() {
            levels.push(format!("/sys/fs/cgroup{path}"));
            path = &path[..path.rfind('/').unwrap_or(0)];
        }
        Some(levels)
    }

    /// A cgroup's use, from its `memory.current` (`current`) and `memory.stat` (`stat`): the
    /// current charge less `inactive_file`, the clean page cache the kernel reclaims before a
    /// copy's faults would kill or stall the process (a mapping's own pages once read among it);
    /// none where either cannot be read.
    fn cgroup_use(current: &str, stat: &str) -> Option<u64> {
        Some(field(current, "")?.saturating_sub(field(stat, "inactive_file ")?))
    }

    /// A cgroup file's text as a read of it answered (`read`): none where the file is not there,
    /// which sets no limit; `None`, a room that cannot be read, for any other failure.
    fn present(read: std::io::Result<String>) -> Option<Option<String>> {
        match read {
            Ok(text) => Some(Some(text)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Some(None),
            Err(_) => None,
        }
    }

    /// Whether a copy of `span` bytes fits below every limit: the address space holds the
    /// mapping and the copy, `AS_COPIES` times `span`, and a cgroup the copy `with_margin`.
    fn fits(&self, span: u64) -> bool {
        let below = |(limit, used): (u64, u64), need: u64| used <= limit && need <= limit - used;
        (self.address_space).is_none_or(|l| below(l, AS_COPIES.saturating_mul(span)))
            && self.system.is_none_or(|l| below(l, span))
            && self.cgroups.iter().all(|&l| below(l, with_margin(span)))
    }
}

/// Whether the process can pay now for the copy a writer's break makes of a mapping of `len`
/// bytes, as rt_dev.c's `map_affordable` judges it natively (`Headroom::fits`): the copy's pages
/// fit below the limit of each cgroup v2 above the process (the lower of `memory.max` and
/// `memory.high`, less its use, `Headroom::cgroup_use`), its address space with `AS_COPIES` times
/// the pages fits `RLIMIT_AS`, and the copy fits `MemAvailable` under `vm.overcommit_memory` 0 or
/// 1, or `CommitLimit` less `Committed_AS` under 2; and not when any of these cannot be read
/// (`room`). The interpreter's own copy is the one it pays, and its earlier ones are made
/// already, so the copies the native runtime counts as owed are in its use here.
#[cfg(target_os = "linux")]
fn affordable(len: usize) -> bool {
    let page = u64::try_from(sys::sysconf(sys::SC_PAGESIZE))
        .unwrap_or(4096)
        .max(1);
    let span = (len as u64).div_ceil(page).saturating_mul(page);
    room().is_some_and(|room| room.fits(span))
}

/// The limits a copy must fit below now, as rt_dev.c's `map_room` reads them; none when one
/// cannot be read (the descriptor limit reached, no `/proc`, no cgroup2 hierarchy at
/// `/sys/fs/cgroup`, cgroup v1). A cgroup file a level does not have is no limit there.
#[cfg(target_os = "linux")]
fn room() -> Option<Headroom> {
    let read = |p: &str| std::fs::read_to_string(p).ok();
    let present = |p: &str| Headroom::present(std::fs::read_to_string(p));
    let mut room = Headroom::default();
    let mut rl = [0u64; 2];
    // SAFETY: `rl` outlives the call and is Linux's `struct rlimit` of two 64-bit words.
    if unsafe { sys::getrlimit(sys::RLIMIT_AS, &mut rl) } == 0 && rl[0] != u64::MAX {
        let status = read("/proc/self/status")?;
        room.address_space = Some(Headroom::address_space(rl[0], &status));
    }
    let mode = read("/proc/sys/vm/overcommit_memory")?;
    room.system = Some(Headroom::system(&mode, &read("/proc/meminfo")?)?);
    let levels = Headroom::cgroup_levels(&read("/proc/self/cgroup")?)?;
    let deepest = levels.first().map_or("/sys/fs/cgroup", String::as_str);
    read(&format!("{deepest}/cgroup.controllers"))?;
    for dir in levels {
        let max = present(&format!("{dir}/memory.max"))?;
        let high = present(&format!("{dir}/memory.high"))?;
        if let Some(limit) = Headroom::cgroup_limit(max.as_deref(), high.as_deref()) {
            let current = read(&format!("{dir}/memory.current"))?;
            let stat = read(&format!("{dir}/memory.stat"))?;
            room.cgroups
                .push((limit, Headroom::cgroup_use(&current, &stat)?));
        }
    }
    Some(room)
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
    /// the copy (below a cgroup, `with_margin`) fits exactly at the room left, and a use over its
    /// limit fits nothing.
    #[test]
    fn headroom_bounds_a_copy_at_each_limit() {
        use super::Headroom;
        const P: u64 = 4096;
        let status = "VmSize:\t40 kB\n";
        assert_eq!(Headroom::address_space(100 * P, status), (100 * P, 10 * P));
        assert_eq!(Headroom::address_space(100 * P, "").1, u64::MAX);
        let meminfo = "MemAvailable:   80 kB\nCommitLimit:   400 kB\nCommitted_AS:   240 kB\n";
        assert_eq!(Headroom::system("0\n", meminfo), Some((20 * P, 0)));
        assert_eq!(Headroom::system("1\n", "CommitLimit: 4 kB\n"), None);
        assert_eq!(Headroom::system("2\n", meminfo), Some((100 * P, 60 * P)));
        assert_eq!(
            Headroom::system("2\n", "CommitLimit: 4 kB\n"),
            Some((P, u64::MAX))
        );
        assert_eq!(Headroom::cgroup_limit(Some("max\n"), Some("max\n")), None);
        assert_eq!(Headroom::cgroup_limit(Some("8192\n"), None), Some(2 * P));
        assert_eq!(
            Headroom::cgroup_limit(Some("max\n"), Some("4096\n")),
            Some(P)
        );
        assert_eq!(
            Headroom::cgroup_limit(Some("8192\n"), Some("16384\n")),
            Some(2 * P)
        );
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
                system: Some((100 * P, 60 * P)),
                ..Headroom::default()
            },
            40,
        );
        // The lower room, 27,748 pages, holds 25,600 pages with their 100 and 8 MiB's 2,048.
        let cgroups = vec![(40_000 * P, 10_000 * P), (30_000 * P, 2_252 * P)];
        only(
            Headroom {
                cgroups,
                ..Headroom::default()
            },
            25_600,
        );
        for over in [
            Headroom {
                address_space: Some((P, u64::MAX)),
                ..Headroom::default()
            },
            Headroom {
                system: Some((P, 2 * P)),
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

    /// The cgroups whose limits a copy is judged below, as rt_dev.c's `map_room` walks them: in a
    /// cgroup namespace the process's own is `/`, whose `memory.max` is the container's limit
    /// (before, `Path` equality ignored the trailing slash of `/sys/fs/cgroup/` and read no
    /// level, so `weir run` was OOM-killed where a native binary refused the map); under cgroup
    /// v1 or a hybrid hierarchy the room cannot be read.
    #[test]
    fn cgroup_levels_read_a_namespaces_own_cgroup() {
        use super::Headroom;
        assert_eq!(
            Headroom::cgroup_levels("0::/\n"),
            Some(vec!["/sys/fs/cgroup/".to_owned()])
        );
        assert_eq!(
            Headroom::cgroup_levels("0::/a.slice/b.scope\n"),
            Some(vec![
                "/sys/fs/cgroup/a.slice/b.scope".to_owned(),
                "/sys/fs/cgroup/a.slice".to_owned()
            ])
        );
        assert_eq!(Headroom::cgroup_levels("12:memory:/a\n0::/a\n"), None);
        assert_eq!(Headroom::cgroup_levels(""), None);
    }

    /// A cgroup's use leaves out its reclaimable page cache, `memory.stat`'s `inactive_file`
    /// read at the start of a line, so a mapping's own pages once read leave its copy room.
    #[test]
    fn cgroup_use_leaves_out_inactive_file() {
        use super::Headroom;
        let stat = "anon 5\nfile 400\nx_inactive_file 7\ninactive_file 300\nactive_file 2\n";
        assert_eq!(Headroom::cgroup_use("1000\n", stat), Some(700));
        assert_eq!(Headroom::cgroup_use("100\n", stat), Some(0));
        assert_eq!(Headroom::cgroup_use("1000\n", "anon 5\n"), None);
        assert_eq!(Headroom::cgroup_use("max\n", stat), None);
    }

    /// A cgroup file that is not there sets no limit; one that cannot be read for another reason
    /// (its permission refused, the descriptors run out) is a room that cannot be read.
    #[test]
    fn a_cgroup_file_not_read_is_no_room_unless_it_is_not_there() {
        use super::Headroom;
        use std::io::{Error, ErrorKind};
        let read = |text: &str| Ok(text.to_string());
        assert_eq!(
            Headroom::present(read("max\n")),
            Some(Some("max\n".to_string()))
        );
        assert_eq!(
            Headroom::present(Err(Error::from(ErrorKind::NotFound))),
            Some(None)
        );
        assert_eq!(
            Headroom::present(Err(Error::from(ErrorKind::PermissionDenied))),
            None
        );
    }
}
