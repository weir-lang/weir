//! Metadata and symbolic links on the device's file trees (systems.md §27.3, §27.4): the record
//! `op_statat` and `op_fstat` write, each simulated node's inode number and times, and the ops
//! that make and read links.

use super::*;
use crate::syntax::{FileKind, STAT_MASK_ALL, StatField};

/// `op_statat`'s `follow`: the last link followed (1) or not (0); any other value is `EINVAL`.
const FOLLOW: i128 = 1;
const NO_FOLLOW: i128 = 0;

/// The nanoseconds in a second.
const NS: i64 = 1_000_000_000;

impl Stat {
    /// The record's bytes.
    fn encode(&self) -> [u8; StatField::LEN] {
        let mut out = [0u8; StatField::LEN];
        let mut put = |f: StatField, v: u64| {
            let (at, w) = f.span();
            out[at..at + w].copy_from_slice(&v.to_le_bytes()[..w]);
        };
        put(StatField::Mask, self.mask.into());
        put(StatField::Mode, self.mode.into());
        put(StatField::Nlink, self.nlink.into());
        put(StatField::Uid, self.uid.into());
        put(StatField::Gid, self.gid.into());
        put(StatField::Blksize, self.blksize.into());
        put(StatField::Ino, self.ino);
        put(StatField::Size, self.size);
        put(StatField::Blocks, self.blocks);
        put(StatField::Dev, self.dev);
        put(StatField::Rdev, self.rdev);
        let fields = [
            (StatField::AtimeSec, StatField::AtimeNsec),
            (StatField::MtimeSec, StatField::MtimeNsec),
            (StatField::CtimeSec, StatField::CtimeNsec),
            (StatField::BtimeSec, StatField::BtimeNsec),
        ];
        for ((sec, nsec), t) in fields.into_iter().zip(self.times) {
            put(sec, t.div_euclid(NS) as u64);
            put(nsec, t.rem_euclid(NS) as u64);
        }
        out
    }

    /// The kind byte a listing gives the entry: the type bits of its mode.
    pub(super) fn kind(&self) -> u8 {
        (self.mode >> 12) as u8
    }

    /// A socket's record: no node, so no inode, size or times.
    fn socket() -> Stat {
        Stat {
            mode: FileKind::Socket.mode() | 0o777,
            nlink: 1,
            uid: 0,
            gid: 0,
            blksize: 4096,
            ino: 0,
            size: 0,
            blocks: 0,
            dev: 0,
            rdev: 0,
            times: [0; 4],
            mask: STAT_MASK_ALL,
        }
    }
}

/// The record of a host file's metadata `m`, as `lstat` or `fstat` gave it.
#[cfg(unix)]
pub(super) fn host_stat(m: &std::fs::Metadata) -> Stat {
    use std::os::unix::fs::MetadataExt;
    let at = |s: i64, n: i64| s.saturating_mul(NS).saturating_add(n);
    let born = m.created().ok().map(since_1970);
    Stat {
        mode: m.mode(),
        nlink: u32::try_from(m.nlink()).unwrap_or(u32::MAX),
        uid: m.uid(),
        gid: m.gid(),
        blksize: u32::try_from(m.blksize()).unwrap_or(u32::MAX),
        ino: m.ino(),
        size: m.size(),
        blocks: m.blocks(),
        dev: linux_dev(m.dev()),
        rdev: linux_dev(m.rdev()),
        times: [
            at(m.atime(), m.atime_nsec()),
            at(m.mtime(), m.mtime_nsec()),
            at(m.ctime(), m.ctime_nsec()),
            born.unwrap_or(0),
        ],
        // statx's `BTIME` bit (0x800) only where the file system keeps a birth time.
        mask: if born.is_some() {
            STAT_MASK_ALL
        } else {
            STAT_MASK_ALL & !0x800
        },
    }
}

/// Host device number `d` in Linux's `makedev` encoding, which a Darwin host's `dev_t` is not.
#[cfg(unix)]
fn linux_dev(d: u64) -> u64 {
    if cfg!(target_vendor = "apple") {
        super::darwin::dev(d)
    } else {
        d
    }
}

/// The record of a host file's metadata `m` where the platform has no Unix metadata: its type,
/// size and times.
#[cfg(not(unix))]
pub(super) fn host_stat(m: &std::fs::Metadata) -> Stat {
    let t = m.file_type();
    let kind = if t.is_dir() {
        FileKind::Dir
    } else if t.is_symlink() {
        FileKind::Link
    } else {
        FileKind::File
    };
    let time = |r: std::io::Result<std::time::SystemTime>| r.map_or(0, since_1970);
    Stat {
        mode: kind.mode() | 0o644,
        nlink: 1,
        uid: 0,
        gid: 0,
        blksize: 4096,
        ino: 0,
        size: m.len(),
        blocks: m.len().div_ceil(512),
        dev: 0,
        rdev: 0,
        times: [
            time(m.accessed()),
            time(m.modified()),
            time(m.modified()),
            time(m.created()),
        ],
        mask: STAT_MASK_ALL,
    }
}

/// `t` in nanoseconds since 1970, saturating.
fn since_1970(t: std::time::SystemTime) -> i64 {
    let ns = |d: std::time::Duration| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX);
    match t.duration_since(std::time::UNIX_EPOCH) {
        Ok(after) => ns(after),
        Err(before) => ns(before.duration()).saturating_neg(),
    }
}

/// A simulated node's identity and times (systems.md §27.3): its inode number, and when it was
/// made, last read (as on a `noatime` mount: when it was made, a read or write moving nothing),
/// last changed in status and last modified, in nanoseconds since 1970 on the device's wall
/// clock. A node the overlay loaded from the host keeps the host's record (`host`) until the run
/// changes it, then answers the simulation's with the host's inode number, access and birth.
#[derive(Clone)]
pub(in crate::interp) struct Meta {
    ino: u64,
    born: i64,
    accessed: i64,
    changed: i64,
    modified: i64,
    /// Its permissions, as whoever made it asked for them.
    mode: u32,
    host: Option<Box<Stat>>,
    /// The size and link count that record gave, which stand once it is gone while what the node
    /// holds is still the host's to load.
    held: (u64, u32),
}

impl Meta {
    /// A node made at `now` with inode number `ino` and permissions `mode`: all four times `now`.
    pub(super) fn made(ino: u64, now: i64, mode: u32) -> Meta {
        Meta {
            ino,
            born: now,
            accessed: now,
            changed: now,
            modified: now,
            mode,
            host: None,
            held: (0, 0),
        }
    }

    /// A node the overlay loaded from the host, whose record is `s`.
    pub(super) fn of_host(s: Stat) -> Meta {
        Meta {
            ino: s.ino,
            born: s.times[3],
            accessed: s.times[0],
            changed: s.times[2],
            modified: s.times[1],
            mode: s.mode & 0o7777,
            held: (s.size, s.nlink),
            host: Some(Box::new(s)),
        }
    }

    /// The run changed the node's contents at `now`: a file's bytes, a directory's names.
    pub(super) fn stamp(&mut self, now: i64) {
        self.modified = now;
        self.touch(now);
    }

    /// The run changed the node's status at `now`, not its contents: a name of it made, removed or
    /// moved (Linux stamps the inode's change time at `link`, `unlink` and `rename`).
    fn touch(&mut self, now: i64) {
        self.changed = now;
        self.host = None;
    }
}

/// The first inode number a node the run makes takes: the simulated root has 1.
pub(in crate::interp) const FIRST_INO: u64 = 2;

/// The metadata of `s` beneath host directory `root`, a last link's target where `follow`. One name
/// that is no link takes one lookup.
fn host_metadata(root: &Path, s: &Split<'_>, follow: bool) -> Result<std::fs::Metadata, i64> {
    if let Some(name) = s.name() {
        let m = std::fs::symlink_metadata(root.join(os_path(name))).map_err(|e| errno(&e))?;
        if !(follow && m.is_symlink()) {
            return Ok(m);
        }
    }
    let p = beneath(root, &s.walk(), follow, false)?;
    let m = if follow {
        std::fs::metadata(&p)
    } else {
        std::fs::symlink_metadata(&p)
    };
    m.map_err(|e| errno(&e))
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A fresh inode number for a node the run makes now with permissions `mode`, and the wall
    /// clock now.
    pub(super) fn new_meta(&mut self, mode: u32) -> Meta {
        let ino = self.inodes[0];
        self.inodes[0] = ino + 1;
        Meta::made(ino, self.wall_clock(), mode)
    }

    /// Simulated node `n`'s kind byte in a listing: its record's type, read without the rest.
    pub(super) fn kind_of(&self, n: usize) -> u8 {
        match &self.files[n] {
            FsNode::File {
                meta: Meta { host: Some(h), .. },
                ..
            } => h.kind(),
            FsNode::File { .. } => FileKind::File as u8,
            FsNode::Dir { .. } => FileKind::Dir as u8,
            FsNode::Link { .. } => FileKind::Link as u8,
        }
    }

    /// Stamps node `n`'s contents changed now (`Meta::stamp`).
    pub(super) fn stamp(&mut self, n: usize) {
        let now = self.wall_clock();
        match &mut self.files[n] {
            FsNode::File { meta, .. } | FsNode::Dir { meta, .. } | FsNode::Link { meta, .. } => {
                meta.stamp(now)
            }
        }
    }

    /// Stamps node `n`'s status changed now (`Meta::touch`): a name of it went or moved.
    pub(super) fn stamp_status(&mut self, n: usize) {
        let now = self.wall_clock();
        match &mut self.files[n] {
            FsNode::File { meta, .. } | FsNode::Dir { meta, .. } | FsNode::Link { meta, .. } => {
                meta.touch(now)
            }
        }
    }

    /// The permissions of simulated node `n`.
    pub(in crate::interp) fn permissions(&self, n: usize) -> u32 {
        self.record(n).mode & 0o777
    }

    /// Simulated node `n`'s record: the host's while the overlay keeps it, else the
    /// simulation's, with the permissions it was made with, no umask. A
    /// node no name links any more counts no link, as Linux's open but unlinked inode.
    fn record(&self, n: usize) -> Stat {
        let (meta, kind, size, nlink) = match &self.files[n] {
            FsNode::File {
                bytes,
                meta,
                links,
                host,
                ..
            } => {
                let size = match host {
                    Some(_) => meta.held.0,
                    None => bytes.len() as u64,
                };
                (meta, FileKind::File, size, *links)
            }
            FsNode::Dir {
                names,
                meta,
                links,
                host,
                ..
            } => {
                let subdirs = (names.values())
                    .filter(|&&c| matches!(self.files[c], FsNode::Dir { .. }))
                    .count();
                let links = match host {
                    _ if *links == 0 => 0,
                    Some(_) => meta.held.1 as usize,
                    None => 2 + subdirs,
                };
                (meta, FileKind::Dir, 0, links)
            }
            FsNode::Link {
                target,
                links,
                meta,
            } => (meta, FileKind::Link, target.len() as u64, *links),
        };
        if let Some(h) = &meta.host {
            return (**h).clone();
        }
        Stat {
            mode: kind.mode() | meta.mode,
            nlink: u32::try_from(nlink).unwrap_or(u32::MAX),
            uid: 0,
            gid: 0,
            blksize: 4096,
            ino: meta.ino,
            size,
            blocks: size.div_ceil(512),
            dev: 0,
            rdev: 0,
            times: [meta.accessed, meta.modified, meta.changed, meta.born],
            mask: STAT_MASK_ALL,
        }
    }

    /// Writes record `s` into the `&mut Slice u8` operand `b`, answering its length; `ERANGE` when
    /// `b` is shorter.
    fn put_record(&mut self, b: &Value<'p>, s: &Stat) -> R<Result<Value<'p>, i64>> {
        let to = self.span_mut_arg(b)?;
        if to.2 < StatField::LEN {
            return Ok(Err(ERANGE));
        }
        self.device_write(to, &s.encode())?;
        Ok(Ok(bytes::usize_val(StatField::LEN)))
    }

    /// `op_statat(dir, path, follow, b)` (systems.md §27.3): `path`'s record, its last link
    /// followed when `follow` is 1.
    pub(in crate::interp) fn fs_statat(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let dir = self.dir_arg(&args[0])?;
        let follow = match bytes::int_arg(&args[2])? {
            FOLLOW => true,
            NO_FOLLOW => false,
            _ => return Ok(Err(EINVAL)),
        };
        let s = match split(&path) {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let all = s.walk();
        // A trailing `/` follows the last link whatever `follow` says, as Linux's walk does.
        let follow = follow || s.slash;
        let found = match dir {
            Err(e) => Err(e),
            Ok(DirRef::Sim(d)) => match self.fs_resolve(d, &all, follow, false) {
                Ok(Walked::At(n)) => Ok(self.record(n)),
                Ok(Walked::Absent(..) | Walked::AbsentDir) => Err(ENOENT),
                Err(e) => Err(e),
            },
            Ok(DirRef::Host(root)) => host_metadata(&root, &s, follow).map(|m| host_stat(&m)),
        };
        match found {
            Ok(st) => self.put_record(&args[3], &st),
            Err(e) => Ok(Err(e)),
        }
    }

    /// `op_fstat(f, b)`: the record of what descriptor `f` names, a socket's included.
    pub(in crate::interp) fn fs_fstat(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let found = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            })
            | Desc::Dir { node: n, .. } => Ok(self.record(*n)),
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => h.metadata().map(|m| host_stat(&m)).map_err(|e| errno(&e)),
            Desc::HostDir(d) => d.metadata().map(|m| host_stat(&m)),
            Desc::Listener(_) | Desc::Conn(_) | Desc::Udp(_) => Ok(Stat::socket()),
            Desc::Child(..)
            | Desc::Proc(_)
            | Desc::HostChild(_)
            | Desc::HostPipe(_)
            | Desc::Search(_)
            | Desc::Signals(_) => Ok(Stat::socket()),
            Desc::Closed => return ill("a stat of a closed descriptor"),
        };
        match found {
            Ok(st) => self.put_record(&args[1], &st),
            Err(e) => Ok(Err(e)),
        }
    }

    /// `op_readlinkat(dir, path, b)` (systems.md §27.4): the target of the link `path` names, its
    /// last component not followed, into `b`, answering its length; `EINVAL` for a name that is
    /// no link, a trailing `/` following it as Linux's walk does (`ENOTDIR` or `ENOENT` where
    /// that leads), `ERANGE` when the target does not fit with a byte to spare.
    pub(in crate::interp) fn fs_readlinkat(
        &mut self,
        args: &[Value<'p>],
    ) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let dir = self.dir_arg(&args[0])?;
        let found = (|| {
            let s = split(&path)?;
            let all = s.walk();
            match dir? {
                DirRef::Sim(d) => match self.fs_resolve(d, &all, false, false)? {
                    Walked::At(n) => match &self.files[n] {
                        FsNode::Link { target, .. } => Ok(target.clone()),
                        FsNode::File { .. } | FsNode::Dir { .. } => Err(EINVAL),
                    },
                    Walked::Absent(..) | Walked::AbsentDir => Err(ENOENT),
                },
                DirRef::Host(root) => {
                    let p = match s.name() {
                        Some(name) => root.join(os_path(name)),
                        None => beneath(&root, &all, false, false)?,
                    };
                    std::fs::read_link(p)
                        .map(|t| os_bytes(t.as_os_str()))
                        .map_err(|e| errno(&e))
                }
            }
        })();
        let target = match found {
            Ok(t) => t,
            Err(e) => return Ok(Err(e)),
        };
        let to = self.span_mut_arg(&args[2])?;
        if target.len() >= to.2 {
            return Ok(Err(ERANGE));
        }
        self.device_write(to, &target)?;
        Ok(Ok(bytes::usize_val(target.len())))
    }

    /// `op_symlinkat(dir, target, path)` (systems.md §27.4): makes `path` a link to `target`, a
    /// name change like a creation (§21.14); `EEXIST` when the name is taken. `target` is
    /// checked as a path is but not resolved: `PATH_MAX` bytes or more `ENAMETOOLONG`, as
    /// `symlink(2)` refuses before anything else, empty `ENOENT`, holding NUL `EINVAL`,
    /// absolute `EXDEV` (cap-std's rule).
    pub(in crate::interp) fn fs_symlinkat(
        &mut self,
        args: &[Value<'p>],
    ) -> R<Result<Value<'p>, i64>> {
        let target = self.path_arg(&args[1])?;
        let path = self.path_arg(&args[2])?;
        let dir = self.dir_arg(&args[0])?;
        let res = (|| {
            if PATH_MAX <= target.len() {
                return Err(ENAMETOOLONG);
            }
            split(&target)?;
            let s = split(&path)?;
            if dots(s.last) {
                return Err(EINVAL);
            }
            match dir? {
                DirRef::Sim(d) => self.sim_symlink(d, &s, target),
                DirRef::Host(root) => host_symlink(&root, &s, &target),
            }
        })();
        Ok(res.map(|()| Value::Unit))
    }

    fn sim_symlink(&mut self, dir: usize, s: &Split<'_>, target: Vec<u8>) -> Result<(), i64> {
        let p = self.parent(dir, s)?;
        if self.names_of(p)?.is_some_and(|m| m.contains_key(s.last)) {
            return Err(EEXIST);
        }
        if !self.linked(p) {
            return Err(ENOENT);
        }
        if s.slash {
            return Err(ENOENT);
        }
        let meta = self.new_meta(0o777);
        let n = self.files.push(FsNode::Link {
            target,
            links: 1,
            meta,
        });
        self.enter(p, s.last.to_vec(), n);
        Ok(())
    }
}

#[cfg(unix)]
fn host_symlink(root: &Path, s: &Split<'_>, target: &[u8]) -> Result<(), i64> {
    let p = host_entry(root, s)?;
    std::os::unix::fs::symlink(os_path(target), p).map_err(|e| errno(&e))
}

/// No symbolic links to make where the platform has none of Unix's.
#[cfg(not(unix))]
fn host_symlink(_: &Path, _: &Split<'_>, _: &[u8]) -> Result<(), i64> {
    Err(EINVAL)
}
