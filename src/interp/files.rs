//! The device's file system (R-Path, systems.md §11.13): the simulated tree every run has, and
//! the host's, which `weir run`, `weir explore` and `weir test` give the interpreter. Every path
//! resolves beneath a directory descriptor; the errnos are Linux's for the same calls. `weir run`
//! reaches the host's files themselves; `weir explore` and `weir test` reach them through an
//! overlay: the host's directories are loaded into the simulated tree as a path first uses them,
//! from a [`Snapshot`] every path of the process shares, and every write stays in the path's tree.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::desc::{EINVAL, EIO, ESPIPE, FileRef, Lock, MAX_FILE_BYTES};
use super::device::file_off;
use super::verdict::{Kind, Listing, Stat};
use super::*;
use crate::syntax::FileKind;

mod darwin;
mod disk;
mod host;
mod lease;
mod meta;
use disk::synced;
pub(super) use host::{HeldDir, HostDirs};
pub(super) use meta::FIRST_INO;
use meta::{Meta, host_stat};

pub(super) const ENOENT: i64 = 2;
pub(super) const EBADF: i64 = 9;
pub(super) const EPERM: i64 = 1;
pub(super) const EAGAIN: i64 = 11;
const EEXIST: i64 = 17;
const EOPNOTSUPP: i64 = 95;
const EXDEV: i64 = 18;
const ENOTDIR: i64 = 20;
const EISDIR: i64 = 21;
const ENOMEM: i64 = 12;
pub(super) const ERANGE: i64 = 34;
const ENAMETOOLONG: i64 = 36;
const ENOTEMPTY: i64 = 39;
const ELOOP: i64 = 40;

/// The symbolic links one host resolution follows before it answers `ELOOP`, as Linux's 40.
const MAX_LINKS: usize = 40;

/// Linux's `PATH_MAX`, the terminating NUL included: `symlink(2)` refuses a target this long or
/// longer with `ENAMETOOLONG`.
const PATH_MAX: usize = 4096;

/// `op_openat`'s flags (decision 4131), the same on every device.
const READ: i64 = 1;
const WRITE: i64 = 2;
const CREATE: i64 = 4;
const TRUNC: i64 = 8;
const EXCL: i64 = 16;
const DIR: i64 = 32;
const MAP: i64 = 64;
const APPEND: i64 = 128;
const NOFOLLOW: i64 = 256;
const UNSYNCED: i64 = 512;

/// The permissions a creation may ask for (R-Path clause 10).
const MODES: std::ops::RangeInclusive<i128> = 0..=0o777;

/// The host's `O_NONBLOCK`, which a `MAP` open of a host file adds (`host_file`): Linux's, or
/// Darwin's and the BSDs' (Linux's bits there are `O_EXCL`, under which a FIFO open waits).
#[cfg(any(target_os = "linux", target_os = "android"))]
const O_NONBLOCK: i32 = 0o4000;
#[cfg(all(unix, not(any(target_os = "linux", target_os = "android"))))]
const O_NONBLOCK: i32 = 0x4;

/// The host's `O_APPEND`, given beside a truncation, which `OpenOptions::append` refuses.
#[cfg(any(target_os = "linux", target_os = "android"))]
const O_APPEND: i32 = 0o2000;
#[cfg(all(unix, not(any(target_os = "linux", target_os = "android"))))]
const O_APPEND: i32 = 0x8;

/// What an `op_openat`'s flags ask for, within their domain (R-Path clause 2).
#[derive(Clone, Copy)]
struct Open {
    read: bool,
    write: bool,
    create: bool,
    trunc: bool,
    excl: bool,
    dir: bool,
    map: bool,
    append: bool,
    nofollow: bool,
    unsynced: bool,
    /// The permissions of a file it makes.
    mode: u32,
}

impl Open {
    /// Whether it follows a link at the path's end. An exclusive creation finds the name taken
    /// by a link, wherever that leads.
    fn follows(self) -> bool {
        !self.nofollow && !(self.create && self.excl)
    }

    /// The descriptor of file `file` it opens.
    fn opened(self, file: FileRef, dirty: bool, failed: bool) -> Desc {
        Desc::File(OpenFile {
            file,
            read: self.read,
            write: self.write,
            append: self.append,
            unsynced: self.unsynced,
            lock: Lock::None,
            dirty,
            failed,
            snapshot: None,
        })
    }

    /// What it answers for a link it does not follow.
    fn refusal(self) -> i64 {
        if self.create && self.excl {
            EEXIST
        } else if self.dir {
            ENOTDIR
        } else {
            ELOOP
        }
    }
}

/// `flags` and `mode` read as an open, or `EINVAL` outside the domain: an unknown bit, no access,
/// `DIR` with a write or `MAP`, `CREATE`, `TRUNC`, `APPEND` or `UNSYNCED` without `WRITE`, `EXCL`
/// without `CREATE`, `MAP` with `WRITE`, a mode past `0o777`.
fn open_flags(flags: i64, mode: i128) -> Result<Open, i64> {
    let has = |b: i64| flags & b != 0;
    let o = Open {
        read: has(READ),
        write: has(WRITE),
        create: has(CREATE),
        trunc: has(TRUNC),
        excl: has(EXCL),
        dir: has(DIR),
        map: has(MAP),
        append: has(APPEND),
        nofollow: has(NOFOLLOW),
        unsynced: has(UNSYNCED),
        mode: u32::try_from(mode).unwrap_or(0),
    };
    let known = READ | WRITE | CREATE | TRUNC | EXCL | DIR | MAP | APPEND | NOFOLLOW | UNSYNCED;
    let bad = flags & !known != 0
        || !MODES.contains(&mode)
        || if o.dir {
            o.write || o.create || o.trunc || o.excl || o.map || o.append || o.unsynced
        } else {
            !(o.read || o.write)
                || ((o.create || o.trunc || o.append || o.unsynced) && !o.write)
                || (o.excl && !o.create)
                || (o.map && o.write)
        };
    if bad { Err(EINVAL) } else { Ok(o) }
}

/// A path operand split at its last component: what leads to it (`.` and `..` kept), the
/// component, and whether the path ends in `/` (its last component must be a directory).
struct Split<'b> {
    lead: Vec<&'b [u8]>,
    last: &'b [u8],
    slash: bool,
}

impl<'b> Split<'b> {
    /// The path when it is one name: a lookup that follows no link finds it in its directory or
    /// nowhere.
    fn name(&self) -> Option<&'b [u8]> {
        (self.lead.is_empty() && !self.slash && !dots(self.last)).then_some(self.last)
    }

    /// Every component a walk takes, a trailing `/` as a last empty one (`fs_resolve`, `beneath`).
    fn walk(&self) -> Vec<&'b [u8]> {
        let mut all = self.lead.clone();
        all.push(self.last);
        if self.slash {
            all.push(b"");
        }
        all
    }
}

/// `path` checked as R-Path clause 2 checks every path: a NUL byte is `EINVAL`, an empty path
/// `ENOENT`, an absolute one `EXDEV`.
fn split(path: &[u8]) -> Result<Split<'_>, i64> {
    if path.contains(&0) {
        return Err(EINVAL);
    }
    if path.is_empty() {
        return Err(ENOENT);
    }
    if path[0] == b'/' {
        return Err(EXDEV);
    }
    let mut parts: Vec<&[u8]> = path
        .split(|&c| c == b'/')
        .filter(|c| !c.is_empty())
        .collect();
    let last = parts
        .pop()
        .expect("a relative non-empty path has a component");
    Ok(Split {
        lead: parts,
        last,
        slash: path.ends_with(b"/"),
    })
}

/// `.` or `..`: no entry an op may make, remove or rename (`EINVAL`).
fn dots(c: &[u8]) -> bool {
    c == b"." || c == b".."
}

/// A node of the simulated tree. A removed node (no `links`) stays while descriptors name
/// it; a file's bytes count against the run's memory while it is linked or open, and are kept
/// while an unsynced name change could link it again. Under the host's overlay a node loaded
/// from the host keeps the host path its contents come from (`host`) until a path first needs
/// them: a directory's entries are loaded at its first lookup or listing, a file's bytes at its
/// first open (none when that open truncates). A file's `unsynced` writes, oldest first, are
/// those no sync has brought to the device (systems.md §21.14): what a crash may lose. `failed`:
/// a failed sync (`disk_lose`) left an error no description has reported yet, which a
/// description opened meanwhile owes too (`OpenFile::failed`, Linux's errseq), until a sync
/// reports it or a crash settles the node.
#[derive(Clone)]
pub(super) enum FsNode {
    File {
        bytes: Vec<u8>,
        /// How many entries of directories name it.
        links: usize,
        opens: usize,
        host: Option<PathBuf>,
        unsynced: Vec<Unsynced>,
        failed: bool,
        meta: Meta,
    },
    Dir {
        names: BTreeMap<Vec<u8>, usize>,
        parent: usize,
        /// As a file's; an exchange taken back gives a directory a name before it loses one.
        links: usize,
        host: Option<PathBuf>,
        failed: bool,
        meta: Meta,
    },
    /// A symbolic link and its target: `op_symlinkat` makes one, and a host directory's
    /// snapshot holds one. A walk follows it by `beneath`'s rule (systems.md §27.4).
    Link {
        target: Vec<u8>,
        links: usize,
        meta: Meta,
    },
}

/// A write to a simulated file that no sync has made durable: where it landed and how long it
/// was, the file's length before it, and the bytes it overwrote below that length, so a crash
/// can take it back. An append overwrote nothing. `to`: it was no write but `op_set_size` to that
/// length, of `len` 0 and `off` the shorter length, `old` the bytes it cut. `doomed`: a failed sync left it readable but
/// not durable (`disk_lose` with `how` 0): no later sync makes it durable and every crash takes
/// it back (systems.md §21.14). `by`: the label of the process whose op made it (`op_by`), whose
/// crash settles its file.
#[derive(Clone)]
pub(super) struct Unsynced {
    off: usize,
    len: usize,
    to: Option<usize>,
    before: usize,
    old: Vec<u8>,
    doomed: bool,
    by: i64,
}

/// An op's change to the tree's names that no sync of a directory has made durable (systems.md
/// §21.14): for each entry it changed, the directory, the name and the node the entry held
/// before it (`None`: no entry), and for each directory it moved, that directory and its parent
/// before, so a crash can take the op back. A creation, `mkdir` and `remove` change one entry,
/// a `rename` two, which a crash takes back together, two directories moving where it `swaps`
/// the names. `doomed`: a failed sync of a directory it
/// changed left it, and no later change stands on it (one would revive it,
/// `note_names`); no sync makes it durable and every crash takes it back. `by`: the label of the
/// process whose op made it (`op_by`).
#[derive(Clone)]
pub(super) struct NameChange {
    edits: Vec<(usize, Vec<u8>, Option<usize>)>,
    moved: Vec<(usize, usize)>,
    /// The directories the moved ones went beneath, up to the root.
    over: Vec<usize>,
    /// The directory it removed, or put another in the place of, which had to be empty.
    gone: Option<usize>,
    swaps: bool,
    doomed: bool,
    by: i64,
}

impl NameChange {
    /// Whether it changed an entry of directory `d`.
    fn changed(&self, d: usize) -> bool {
        self.edits.iter().any(|e| e.0 == d)
    }

    /// Whether it stands on change `on`, made before it: they changed entries of one directory, or
    /// it removed a directory that `on` changed an entry of, which would not be empty were `on`
    /// alone taken back, or it moved a directory beneath one that `on` moved, which would be
    /// beneath itself.
    fn stands_on(&self, on: &NameChange) -> bool {
        self.edits.iter().any(|e| on.changed(e.0))
            || self.gone.is_some_and(|d| on.changed(d))
            || on.moved.iter().any(|m| self.over.contains(&m.0))
    }
}

/// Marks each change of `cs` that `may` be marked and that stands on a marked one, or under one,
/// and so on from it.
fn spread(cs: &[NameChange], marked: &mut [bool], may: impl Fn(&NameChange) -> bool) {
    let mut todo: Vec<usize> = (0..cs.len()).filter(|&i| marked[i]).collect();
    while let Some(i) = todo.pop() {
        for (j, c) in cs.iter().enumerate() {
            let (later, on) = if i < j { (c, &cs[i]) } else { (&cs[i], c) };
            if !marked[j] && may(c) && later.stands_on(on) {
                marked[j] = true;
                todo.push(j);
            }
        }
    }
}

/// The node `op_cwd()` opens under the host's overlay: the process's working directory.
const HOST_ROOT: usize = 1;

impl FsNode {
    /// A run's tree: node 0 the simulated root directory, empty at the run's start (inode 1,
    /// made at the wall clock's epoch), then, when the run reaches the host through the overlay,
    /// node `HOST_ROOT`, the working directory as the snapshot has it, and after it each
    /// preopened directory in `Host::dirs`' order (`preopen_node`). Each is its own parent.
    pub(super) fn tree(world: Option<&Host>) -> Vec<FsNode> {
        let dir = |at, host, meta| FsNode::Dir {
            names: BTreeMap::new(),
            parent: at,
            links: 1,
            host,
            failed: false,
            meta,
        };
        let mut t = vec![dir(0, None, Meta::made(1, SIM_WALL_EPOCH_NS, 0o755))];
        if let Some(h) = world
            && let Some(snap) = &h.overlay
        {
            let meta = |p: &Path| match snap.stat(p, read_stat) {
                Ok(s) => Meta::of_host(s),
                Err(_) => Meta::made(0, SIM_WALL_EPOCH_NS, 0o755),
            };
            t.push(dir(HOST_ROOT, Some(h.cwd.clone()), meta(&h.cwd)));
            for (i, (_, p)) in h.dirs.iter().enumerate() {
                t.push(dir(preopen_node(i), Some(p.clone()), meta(p)));
            }
        }
        t
    }
}

/// The node of the `i`th preopened directory under the host's overlay: one fixed node per name,
/// so every `op_preopen` of it on a path reaches the same files.
const fn preopen_node(i: usize) -> usize {
    HOST_ROOT + 1 + i
}

/// Host directory `p`'s entries, each with what it is, not following a link, and its record.
fn read_listing(p: &Path) -> Listing {
    let mut out = Vec::new();
    for e in std::fs::read_dir(p).map_err(|e| errno(&e))? {
        let e = e.map_err(|e| errno(&e))?;
        let m = e.metadata().map_err(|e| errno(&e))?;
        let t = m.file_type();
        let kind = if t.is_dir() {
            Kind::Dir
        } else if t.is_symlink() {
            let target = std::fs::read_link(e.path()).map_err(|e| errno(&e))?;
            Kind::Link(os_bytes(target.as_os_str()))
        } else {
            Kind::File
        };
        out.push((os_bytes(&e.file_name()), kind, host_stat(&m)));
    }
    Ok(out.into())
}

/// Host directory `p`'s own record, its link followed.
fn read_stat(p: &Path) -> Result<Stat, i64> {
    std::fs::metadata(p)
        .map(|m| host_stat(&m))
        .map_err(|e| errno(&e))
}

/// What `op_renameat` does where the new name is taken (R-Path clause 10).
#[derive(Clone, Copy)]
enum Rename {
    Replace,
    /// It is refused.
    Fresh,
    /// The two names swap.
    Exchange,
}

/// Where a walk ends: at a node, or at a missing last component, which the directory it names
/// could take (`op_openat` with `CREATE`), only as a directory when a slash followed it.
enum Walked {
    At(usize),
    Absent(usize, Vec<u8>),
    AbsentDir,
}

impl Desc {
    /// The node of the simulated tree a file or directory descriptor names, if it owes the error
    /// of a failed sync.
    fn owes(&self) -> Option<usize> {
        match self {
            Desc::Dir { node, failed: true }
            | Desc::File(OpenFile {
                file: FileRef::Sim(node),
                failed: true,
                ..
            }) => Some(*node),
            _ => None,
        }
    }

    /// Sets whether a descriptor of the simulated tree owes a failed sync's error.
    fn set_owes(&mut self, to: bool) {
        if let Desc::Dir { failed, .. }
        | Desc::File(OpenFile {
            file: FileRef::Sim(_),
            failed,
            ..
        }) = self
        {
            *failed = to;
        }
    }
}

/// Where a directory descriptor's paths resolve.
pub(super) enum DirRef {
    Sim(usize),
    Host(PathBuf),
}

/// The errno of a host call that failed, as Linux numbers it (a Darwin host's, `darwin::errno`),
/// `EIO` when the platform names none.
fn errno(e: &std::io::Error) -> i64 {
    match e.raw_os_error() {
        Some(n) if cfg!(target_vendor = "apple") => darwin::errno(n),
        Some(n) => i64::from(n),
        None => match e.kind() {
            std::io::ErrorKind::NotFound => ENOENT,
            std::io::ErrorKind::AlreadyExists => EEXIST,
            _ => EIO,
        },
    }
}

#[cfg(unix)]
fn os_path(b: &[u8]) -> &Path {
    use std::os::unix::ffi::OsStrExt;
    Path::new(std::ffi::OsStr::from_bytes(b))
}

#[cfg(not(unix))]
fn os_path(b: &[u8]) -> PathBuf {
    PathBuf::from(String::from_utf8_lossy(b).into_owned())
}

#[cfg(unix)]
fn os_bytes(s: &std::ffi::OsStr) -> Vec<u8> {
    use std::os::unix::ffi::OsStrExt;
    s.as_bytes().to_vec()
}

#[cfg(not(unix))]
fn os_bytes(s: &std::ffi::OsStr) -> Vec<u8> {
    s.to_string_lossy().as_bytes().to_vec()
}

/// The host path `parts` names beneath `root`, as `openat2(RESOLVE_BENEATH)` resolves it: `.`
/// stays, `..` steps back out of a directory but never above `root`, and each symbolic link met
/// (the last component only when `follow` or a slash follows it) is read and resolved by the
/// same rule, an absolute target or one that leaves `root` being `EXDEV`. A path that ends in a
/// slash or `.`, an operand's or a link target's, keeps a trailing slash, so the call made on the
/// result checks it is a directory, as Linux's walk does. A component that does not exist ends
/// the walk's checks there: the call made on the result reports it. `create` is `fs_resolve`'s.
fn beneath(root: &Path, parts: &[&[u8]], follow: bool, create: bool) -> Result<PathBuf, i64> {
    let mut todo: std::collections::VecDeque<Vec<u8>> = parts.iter().map(|p| p.to_vec()).collect();
    let mut at: Vec<Vec<u8>> = Vec::new();
    let mut links = 0;
    let mut dir_needed = false;
    let path_of = |at: &[Vec<u8>]| {
        let mut p = root.to_path_buf();
        for a in at {
            p.push(os_path(a));
        }
        p
    };
    while let Some(c) = todo.pop_front() {
        if c.is_empty() || c == b"." {
            dir_needed = true;
            continue;
        }
        if c == b".." {
            reached(&path_of(&at))?;
            if at.pop().is_none() {
                return Err(EXDEV);
            }
            dir_needed = false;
            continue;
        }
        dir_needed = false;
        if create && !todo.is_empty() && todo.iter().all(Vec::is_empty) {
            reached(&path_of(&at))?;
            return Err(EISDIR);
        }
        let mut p = path_of(&at);
        p.push(os_path(&c));
        let is_link = std::fs::symlink_metadata(&p).is_ok_and(|m| m.file_type().is_symlink());
        if is_link && (follow || !todo.is_empty()) {
            links += 1;
            if links > MAX_LINKS {
                return Err(ELOOP);
            }
            let target = std::fs::read_link(&p).map_err(|e| errno(&e))?;
            let t = os_bytes(target.as_os_str());
            if t.first() == Some(&b'/') {
                return Err(EXDEV);
            }
            for (i, part) in t.split(|&b| b == b'/').enumerate() {
                todo.insert(i, part.to_vec());
            }
        } else {
            at.push(c);
        }
    }
    Ok(with_slash(path_of(&at), dir_needed))
}

/// That host path `p` is a directory.
fn reached(p: &Path) -> Result<(), i64> {
    match std::fs::metadata(p) {
        Ok(m) if m.is_dir() => Ok(()),
        Ok(_) => Err(ENOTDIR),
        Err(e) => Err(errno(&e)),
    }
}

/// `p` with a trailing `/` when the path operand had one, so the host call checks it is a
/// directory, as Linux does with the operand itself.
fn with_slash(p: PathBuf, slash: bool) -> PathBuf {
    if !slash {
        return p;
    }
    let mut s = p.into_os_string();
    s.push("/");
    PathBuf::from(s)
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The bytes of a `&Slice u8` path operand, which the device reads at once.
    pub(super) fn path_arg(&mut self, v: &Value<'p>) -> R<Vec<u8>> {
        let (_, src, off, len) = self.span_arg(v)?;
        self.read_span(src, off, len)
    }

    /// Where the directory operand `v` resolves its paths; `ENOTDIR` for any other descriptor.
    pub(super) fn dir_arg(&self, v: &Value<'p>) -> R<Result<DirRef, i64>> {
        let f = self.fd_of(v)?;
        Ok(match &self.fds[f] {
            Desc::Dir { node, .. } => Ok(DirRef::Sim(*node)),
            Desc::HostDir(d) => d.path().map(DirRef::Host),
            _ => Err(ENOTDIR),
        })
    }

    /// `op_cwd()`: the host's working directory when the run has a host and the op is not the
    /// `Loopback` device's (the overlay's `HOST_ROOT` when the host's files are overlaid), else
    /// the simulated tree's root.
    pub(super) fn fs_cwd(&mut self, loopback: bool) -> Result<Value<'p>, i64> {
        let d = match self.left.world {
            Some(h) if !loopback && h.overlay.is_none() => Desc::HostDir(self.host_dirs.cwd()?),
            _ => self.dir_desc(self.sim_cwd(loopback)),
        };
        Ok(Value::Fd(self.fds.push(d)))
    }

    /// Whether simulated node `n` holds a failed sync's error no description has reported.
    fn unseen(&self, n: usize) -> bool {
        matches!(
            &self.files[n],
            FsNode::File { failed: true, .. } | FsNode::Dir { failed: true, .. }
        )
    }

    /// A new descriptor of simulated directory `n`, owing the error no description has
    /// reported yet, as Linux reports one to a description opened before anyone saw it (4.16).
    fn dir_desc(&self, n: usize) -> Desc {
        Desc::Dir {
            node: n,
            failed: self.unseen(n),
        }
    }

    /// `op_preopen(name)`: the host directory the run was handed under `name` (`weir run --dir`)
    /// when the run has a host and the op is not the `Loopback` device's (its overlay node when
    /// the host's files are overlaid); `ENOENT` for one that was no directory as the run started.
    /// `EACCES` for a name it was not handed, whatever the host has there, and always in the
    /// simulated world, which is handed none.
    pub(super) fn fs_preopen(
        &mut self,
        name: &Value<'p>,
        loopback: bool,
    ) -> R<Result<Value<'p>, i64>> {
        let name = self.path_arg(name)?;
        let d = match self.left.world {
            Some(h) if !loopback => match h.dirs.iter().position(|(n, _)| *n == name) {
                Some(i) if h.overlay.is_some() => self.dir_desc(preopen_node(i)),
                Some(i) => match self.host_dirs.named(i, &h.dirs[i].1) {
                    Ok(d) => Desc::HostDir(d),
                    Err(e) => return Ok(Err(e)),
                },
                None if h.missing.contains(&name) => return Ok(Err(ENOENT)),
                None => return Ok(Err(super::child::EACCES)),
            },
            _ => return Ok(Err(super::child::EACCES)),
        };
        Ok(Ok(Value::Fd(self.fds.push(d))))
    }

    /// The snapshot a host-loaded node's contents come from.
    fn snapshot(&self) -> &'static Snapshot {
        (self.left.world)
            .and_then(|h| h.overlay.as_ref())
            .expect("a node loaded from the host exists only under the host's overlay")
    }

    /// Loads host directory `d`'s entries from the snapshot at its first use, each a node
    /// whose own contents wait for theirs; a directory the host could not list answers that
    /// errno at every use. Nothing else changes: the loaded tree is the snapshot's, whichever
    /// transition loads it.
    fn load_dir(&mut self, d: usize) -> Result<(), i64> {
        let FsNode::Dir { host: Some(p), .. } = &self.files[d] else {
            return Ok(());
        };
        let p = p.clone();
        let listing = self.snapshot().listing(&p, read_listing)?;
        let mut entries = BTreeMap::new();
        for (name, kind, stat) in listing.iter() {
            let at = p.join(os_path(name));
            let meta = Meta::of_host(stat.clone());
            let node = match kind {
                Kind::Dir => FsNode::Dir {
                    names: BTreeMap::new(),
                    parent: d,
                    links: 1,
                    host: Some(at),
                    failed: false,
                    meta,
                },
                Kind::File => FsNode::File {
                    bytes: Vec::new(),
                    links: 1,
                    opens: 0,
                    host: Some(at),
                    unsynced: Vec::new(),
                    failed: false,
                    meta,
                },
                Kind::Link(target) => FsNode::Link {
                    target: target.clone(),
                    links: 1,
                    meta,
                },
            };
            entries.insert(name.clone(), self.files.push(node));
        }
        if let FsNode::Dir { names, host, .. } = &mut self.files[d] {
            *names = entries;
            *host = None;
        }
        Ok(())
    }

    /// Loads host file `n`'s bytes from the snapshot at its first open, unless the open
    /// truncates it; they count against the run's memory as written bytes do. A file the host
    /// could not read answers that errno.
    fn load_file(&mut self, n: usize, trunc: bool) -> Result<(), i64> {
        let FsNode::File { host: Some(p), .. } = &self.files[n] else {
            return Ok(());
        };
        let loaded = if trunc {
            Vec::new()
        } else {
            let read = |p: &Path| std::fs::read(p).map(Arc::from).map_err(|e| errno(&e));
            self.snapshot().bytes(p, read)?.to_vec()
        };
        self.mem += loaded.len();
        if let FsNode::File { bytes, host, .. } = &mut self.files[n] {
            *bytes = loaded;
            *host = None;
        }
        Ok(())
    }

    /// A walk from directory `dir` along `parts`: `ENOENT` past a missing name, `ENOTDIR`
    /// through a file and for a slash, `.` or `..` after one, `EXDEV` for a `..` above `dir`. A
    /// symbolic link is followed as `beneath` follows it (systems.md §27.4), the last component's
    /// only when `follow` or a slash follows it: its target replaces it, an absolute one being
    /// `EXDEV`, one ending in `/` reaching a directory, and more than `MAX_LINKS` links `ELOOP`.
    /// A missing last component is `Walked::Absent`, `Walked::AbsentDir` when a slash follows.
    /// A trailing `/` of the operand is a last empty component (`Split::walk`). To a creation
    /// (`create`) a last name a slash follows, the operand's or a link's, is `EISDIR` once its
    /// directory is reached, whatever the name holds (Linux's `open_last_lookups`).
    fn fs_resolve(
        &mut self,
        dir: usize,
        parts: &[&[u8]],
        follow: bool,
        create: bool,
    ) -> Result<Walked, i64> {
        // The components still to walk, the next one last.
        let mut todo: Vec<Cow<'_, [u8]>> = parts.iter().rev().map(|&p| Cow::Borrowed(p)).collect();
        let mut stack = vec![dir];
        let mut links = 0;
        while let Some(c) = todo.pop() {
            let cur = *stack.last().expect("the walk starts at a directory");
            match &*c {
                b"" | b"." | b".." if !matches!(self.files[cur], FsNode::Dir { .. }) => {
                    return Err(ENOTDIR);
                }
                b"" | b"." => {}
                b".." => {
                    if stack.len() == 1 {
                        return Err(EXDEV);
                    }
                    stack.pop();
                }
                name => {
                    let Some(names) = self.names_of(cur)? else {
                        return Err(ENOTDIR);
                    };
                    let last = todo.iter().all(|c| c.is_empty());
                    if create && last && !todo.is_empty() {
                        return Err(EISDIR);
                    }
                    let Some(&n) = names.get(name) else {
                        return match (last, todo.is_empty()) {
                            (true, true) => Ok(Walked::Absent(cur, name.to_vec())),
                            (true, false) => Ok(Walked::AbsentDir),
                            (false, _) => Err(ENOENT),
                        };
                    };
                    let FsNode::Link { target, .. } = &self.files[n] else {
                        stack.push(n);
                        continue;
                    };
                    if todo.is_empty() && !follow {
                        stack.push(n);
                        continue;
                    }
                    links += 1;
                    if links > MAX_LINKS {
                        return Err(ELOOP);
                    }
                    if target.first() == Some(&b'/') {
                        return Err(EXDEV);
                    }
                    let target = target.clone();
                    todo.extend(
                        target
                            .rsplit(|&b| b == b'/')
                            .map(|p| Cow::Owned(p.to_vec())),
                    );
                }
            }
        }
        Ok(Walked::At(
            *stack.last().expect("the walk starts at a directory"),
        ))
    }

    /// `fs_resolve`'s node, every link followed; a missing last component is `ENOENT` too.
    fn fs_walk(&mut self, dir: usize, parts: &[&[u8]]) -> Result<usize, i64> {
        match self.fs_resolve(dir, parts, true, false)? {
            Walked::At(n) => Ok(n),
            Walked::Absent(..) | Walked::AbsentDir => Err(ENOENT),
        }
    }

    /// The working directory of the simulated tree: the host's under its overlay, but for the
    /// `Loopback` device, else the root.
    pub(super) fn sim_cwd(&self, loopback: bool) -> usize {
        match self.left.world {
            Some(h) if !loopback && h.overlay.is_some() => HOST_ROOT,
            _ => 0,
        }
    }

    /// The program `name` of `bin` in directory `cwd` of the simulated tree, opened.
    pub(super) fn sim_program(&mut self, cwd: usize, name: &[u8]) -> Result<usize, i64> {
        let n = self.fs_walk(cwd, &[b"bin", name])?;
        self.load_file(n, false)?;
        let runs = self.permissions(n) & 0o111 != 0;
        match &mut self.files[n] {
            FsNode::File { opens, .. } if runs => {
                *opens += 1;
                Ok(n)
            }
            _ => Err(super::child::EACCES),
        }
    }

    /// The simulated directory `s.lead` reaches from `dir`, which a new entry may join: `ENOTDIR`
    /// when it is a file.
    fn parent(&mut self, dir: usize, s: &Split<'_>) -> Result<usize, i64> {
        let p = self.fs_walk(dir, &s.lead)?;
        match &self.files[p] {
            FsNode::Dir { .. } => Ok(p),
            FsNode::File { .. } | FsNode::Link { .. } => Err(ENOTDIR),
        }
    }

    /// Directory `d`'s entries, loaded from the host's snapshot first if they come from it;
    /// `None` for a file.
    fn names_of(&mut self, d: usize) -> Result<Option<&BTreeMap<Vec<u8>, usize>>, i64> {
        self.load_dir(d)?;
        Ok(match &self.files[d] {
            FsNode::Dir { names, .. } => Some(names),
            FsNode::File { .. } | FsNode::Link { .. } => None,
        })
    }

    fn linked(&self, n: usize) -> bool {
        match &self.files[n] {
            FsNode::Dir { links, .. } | FsNode::File { links, .. } | FsNode::Link { links, .. } => {
                *links > 0
            }
        }
    }

    /// Takes entry `name` out of directory `d`; a file nothing holds open and no unsynced name
    /// change could link again gives its bytes back.
    fn unlink(&mut self, d: usize, name: &[u8]) {
        let n = match &mut self.files[d] {
            FsNode::Dir { names, .. } => names.remove(name),
            FsNode::File { .. } | FsNode::Link { .. } => None,
        };
        if let Some(n) = n {
            self.name_node(n, false);
            self.reclaim_node(n);
        }
    }

    /// Gives node `n` one name more (`more`) or one fewer: a file nothing holds open counts
    /// against the run's memory exactly while it has one.
    fn name_node(&mut self, n: usize, more: bool) {
        let node = &mut self.files[n];
        let (FsNode::File { links, .. } | FsNode::Dir { links, .. } | FsNode::Link { links, .. }) =
            node;
        *links = if more { *links + 1 } else { *links - 1 };
        let crossed = *links == usize::from(more);
        if crossed
            && let FsNode::File {
                bytes, opens: 0, ..
            } = node
        {
            let k = bytes.len();
            self.mem = if more { self.mem + k } else { self.mem - k };
        }
    }

    /// Whether no directory has node `n`, and no crash could give it to one again: an unsynced
    /// name change whose entry held it.
    fn is_lost(&self, n: usize) -> bool {
        !self.linked(n)
            && !(self.names_unsynced.iter()).any(|c| c.edits.iter().any(|e| e.2 == Some(n)))
    }

    /// Gives back what node `n` holds when nothing links it, holds it open or could link it
    /// again: a file's bytes, or a directory's entries, with what no other directory has and with
    /// the unsynced changes of them, of which no crash can show anything.
    fn reclaim_node(&mut self, n: usize) {
        let mut todo = Vec::new();
        let mut next = Some(n);
        while let Some(n) = next {
            if self.is_lost(n) {
                match &mut self.files[n] {
                    FsNode::File {
                        bytes,
                        opens: 0,
                        unsynced,
                        ..
                    } => {
                        bytes.clear();
                        bytes.shrink_to_fit();
                        unsynced.clear();
                    }
                    FsNode::Dir { names, .. } => {
                        for m in std::mem::take(names).into_values() {
                            self.name_node(m, false);
                            todo.push(m);
                        }
                        self.names_unsynced.retain_mut(|c| {
                            c.edits.retain(|e| {
                                if e.0 == n {
                                    todo.extend(e.2);
                                }
                                e.0 != n
                            });
                            !c.edits.is_empty()
                        });
                    }
                    FsNode::File { .. } | FsNode::Link { .. } => {}
                }
            }
            next = todo.pop();
        }
    }

    /// Records an op's name changes as unsynced (systems.md §21.14). The directories they change
    /// are written again, so each doomed change sharing a directory with them, or with one so
    /// revived, is unsynced again: a sync may make it durable, as a later write of a directory
    /// carries the entries a failed writeback left (decision 5416). So is one of a directory this
    /// op removes, and one that moved a directory this op moves another beneath. So no change
    /// stands on a doomed one.
    fn note_names(
        &mut self,
        edits: Vec<(usize, Vec<u8>, Option<usize>)>,
        moved: Vec<(usize, usize)>,
        swaps: bool,
    ) {
        let gone = (edits.iter().filter_map(|e| e.2)).find(|&n| {
            matches!(self.files[n], FsNode::Dir { .. }) && moved.iter().all(|m| m.0 != n)
        });
        let mut over = Vec::new();
        for &(n, _) in &moved {
            let i = usize::from(edits[0].2 == Some(n));
            let mut at = edits[i].0;
            over.push(at);
            while let Some(up) = self.dir_parent(at)
                && up != at
            {
                at = up;
                over.push(at);
            }
        }
        let cs = &mut self.names_unsynced;
        cs.push(NameChange {
            edits,
            moved,
            over,
            gone,
            swaps,
            doomed: false,
            by: self.op_by,
        });
        let mut written = vec![false; cs.len()];
        written[cs.len() - 1] = true;
        if cs.iter().any(|c| c.doomed) {
            spread(cs, &mut written, |c| c.doomed);
        }
        for (c, _) in cs.iter_mut().zip(written).filter(|(_, w)| *w) {
            c.doomed = false;
            // A revived change's directories are written too, beyond the op's own.
            for e in &c.edits {
                self.files.note_write(e.0);
            }
        }
    }

    /// Takes back name changes `cs`, newest last, which no longer belong to `names_unsynced`:
    /// each entry gets back the node it held before, newest first, and each node it unlinks
    /// or no change holds any more is reclaimed.
    fn undo_names(&mut self, cs: Vec<NameChange>) {
        let mut touched = Vec::new();
        for c in cs.into_iter().rev() {
            for (d, name, old) in c.edits.into_iter().rev() {
                let FsNode::Dir { names, .. } = &mut self.files[d] else {
                    continue;
                };
                let cur = match old {
                    Some(o) => names.insert(name, o),
                    None => names.remove(&name),
                };
                if cur != old {
                    if let Some(c) = cur {
                        self.name_node(c, false);
                        touched.push(c);
                    }
                    if let Some(o) = old {
                        self.name_node(o, true);
                    }
                }
            }
            for (n, p) in c.moved {
                if let FsNode::Dir { parent, .. } = &mut self.files[n] {
                    *parent = p;
                }
            }
        }
        for n in touched {
            self.reclaim_node(n);
        }
    }

    /// Name changes `cs` became durable: each node only they held is reclaimed.
    fn names_durable(&mut self, cs: Vec<NameChange>) {
        for c in cs {
            for (_, _, old) in c.edits {
                if let Some(o) = old {
                    self.reclaim_node(o);
                }
            }
        }
    }

    /// `op_openat(dir, path, flags, mode)` (R-Path).
    pub(super) fn fs_open(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let flags = bytes::int_arg(&args[2])?;
        let mode = bytes::int_arg(&args[3])?;
        let dir = self.dir_arg(&args[0])?;
        let o = match i64::try_from(flags)
            .map_err(|_| EINVAL)
            .and_then(|f| open_flags(f, mode))
        {
            Ok(o) => o,
            Err(e) => return Ok(Err(e)),
        };
        let s = match split(&path) {
            Ok(s) => s,
            Err(e) => return Ok(Err(e)),
        };
        let desc = match dir {
            Err(e) => Err(e),
            Ok(DirRef::Sim(d)) => self.sim_open(d, &s, o),
            Ok(DirRef::Host(root)) => host_open(&root, &s, o),
        };
        let desc = match desc {
            Ok(Desc::File(of)) if o.map => self.mapped(of)?,
            d => d,
        };
        Ok(desc.map(|d| Value::Fd(self.fds.push(d))))
    }

    /// A `MAP` open's descriptor `of` with its snapshot (R-Path clause 6): a simulated file's
    /// bytes, or a host file's read under a read lease (`lease::take`), which it may refuse.
    /// A refused open closes what it opened.
    fn mapped(&mut self, mut of: OpenFile) -> R<Result<Desc, i64>> {
        let live = (self.fds.iter())
            .filter(|d| {
                matches!(
                    d,
                    Desc::File(OpenFile {
                        file: FileRef::Host(_),
                        snapshot: Some(_),
                        ..
                    })
                )
            })
            .count();
        let bytes = match &of.file {
            FileRef::Sim(n) => match &self.files[*n] {
                FsNode::File { bytes, .. } => {
                    let b = bytes.clone();
                    self.pay_bytes(b.len())?;
                    Ok(b)
                }
                FsNode::Dir { .. } | FsNode::Link { .. } => Err(EISDIR),
            },
            FileRef::Host(h) => match lease::take(h, live) {
                // A copy past the interpreter's memory is one the process cannot pay for
                // (R-Path clause 8): the open is refused, for the program to read the file, as
                // natively a copy past the cgroup's room is, and the run goes on.
                Ok(held) if self.mem.saturating_add(held.len()) > MAX_MEMORY => Err(ENOMEM),
                Ok(held) => {
                    self.pay_bytes(held.len())?;
                    held.read()
                }
                Err(e) => Err(e),
            },
        };
        match bytes {
            Ok(b) => {
                // Its maker paid for the copy; it counts its length against `MAX_MEMORY`.
                of.snapshot = Some(self.byte_array(b, true));
                Ok(Ok(Desc::File(of)))
            }
            Err(e) => {
                let _ = self.close_file(of);
                Ok(Err(e))
            }
        }
    }

    fn sim_open(&mut self, dir: usize, s: &Split<'_>, o: Open) -> Result<Desc, i64> {
        let n = match self.fs_resolve(dir, &s.walk(), o.follows(), o.create)? {
            Walked::At(n) => n,
            Walked::AbsentDir => return Err(ENOENT),
            Walked::Absent(..) if !o.create => return Err(ENOENT),
            Walked::Absent(p, _) if !self.linked(p) => return Err(ENOENT),
            Walked::Absent(p, name) => {
                let meta = self.new_meta(o.mode);
                let n = self.files.push(FsNode::File {
                    bytes: Vec::new(),
                    links: 1,
                    opens: 1,
                    host: None,
                    unsynced: Vec::new(),
                    failed: false,
                    meta,
                });
                self.enter(p, name, n);
                return Ok(o.opened(FileRef::Sim(n), false, false));
            }
        };
        if o.create && o.excl {
            return Err(EEXIST);
        }
        match &self.files[n] {
            FsNode::Dir { .. } if o.write || o.map => return Err(EISDIR),
            FsNode::Dir { .. } => return Ok(self.dir_desc(n)),
            FsNode::File { .. } if o.dir => return Err(ENOTDIR),
            FsNode::File { .. } => {}
            FsNode::Link { .. } => return Err(o.refusal()),
        }
        self.load_file(n, o.trunc)?;
        if let FsNode::File {
            bytes,
            opens,
            unsynced,
            ..
        } = &mut self.files[n]
        {
            *opens += 1;
            if o.trunc {
                // A truncation is durable at once: no sync takes it back (systems.md §21.14).
                self.mem -= bytes.len();
                bytes.clear();
                bytes.shrink_to_fit();
                unsynced.clear();
            }
        }
        if o.trunc {
            self.stamp(n);
        }
        Ok(o.opened(FileRef::Sim(n), false, self.unseen(n)))
    }

    /// Makes `n` the entry `name` of directory `d`, which has none such: a creation's change of
    /// names.
    fn enter(&mut self, d: usize, name: Vec<u8>, n: usize) {
        if let FsNode::Dir { names, .. } = &mut self.files[d] {
            names.insert(name.clone(), n);
        }
        self.stamp(d);
        self.note_names(vec![(d, name, None)], Vec::new(), false);
    }

    /// `op_mkdirat(dir, path, mode)`, `op_removeat(dir, path)`: the entry checks first.
    pub(super) fn fs_entry_op(
        &mut self,
        op: DeviceOp,
        args: &[Value<'p>],
    ) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let dir = self.dir_arg(&args[0])?;
        let mode = match args.get(2) {
            Some(m) => bytes::int_arg(m)?,
            None => 0o755,
        };
        let res = (|| {
            if !MODES.contains(&mode) {
                return Err(EINVAL);
            }
            let mode = u32::try_from(mode).unwrap_or(0);
            let s = split(&path)?;
            if dots(s.last) {
                return Err(EINVAL);
            }
            match (dir?, op) {
                (DirRef::Sim(d), DeviceOp::Mkdirat) => self.sim_mkdir(d, &s, mode),
                (DirRef::Sim(d), _) => self.sim_remove(d, &s),
                (DirRef::Host(root), DeviceOp::Mkdirat) => host_mkdir(&root, &s, mode),
                (DirRef::Host(root), _) => host_remove(&root, &s),
            }
        })();
        Ok(res.map(|()| Value::Unit))
    }

    fn sim_mkdir(&mut self, dir: usize, s: &Split<'_>, mode: u32) -> Result<(), i64> {
        let p = self.parent(dir, s)?;
        if self.names_of(p)?.is_some_and(|m| m.contains_key(s.last)) {
            return Err(EEXIST);
        }
        if !self.linked(p) {
            return Err(ENOENT);
        }
        let meta = self.new_meta(mode);
        let n = self.files.push(FsNode::Dir {
            names: BTreeMap::new(),
            parent: p,
            links: 1,
            host: None,
            failed: false,
            meta,
        });
        self.enter(p, s.last.to_vec(), n);
        Ok(())
    }

    fn sim_remove(&mut self, dir: usize, s: &Split<'_>) -> Result<(), i64> {
        let p = self.parent(dir, s)?;
        let Some(&n) = self.names_of(p)?.and_then(|m| m.get(s.last)) else {
            return Err(ENOENT);
        };
        match self.names_of(n)? {
            None if s.slash => return Err(ENOTDIR),
            Some(names) if !names.is_empty() => return Err(ENOTEMPTY),
            _ => {}
        }
        self.note_names(vec![(p, s.last.to_vec(), Some(n))], Vec::new(), false);
        self.unlink(p, s.last);
        self.stamp_status(n);
        self.stamp(p);
        Ok(())
    }

    /// `op_renameat(dir, from, to, how)` and, with no `how`, `op_linkat(dir, from, to)`.
    pub(super) fn fs_rename(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let from = self.path_arg(&args[1])?;
        let to = self.path_arg(&args[2])?;
        let how = match args.get(3) {
            Some(h) => Some(bytes::int_arg(h)?),
            None => None,
        };
        let dir = self.dir_arg(&args[0])?;
        let res = (|| {
            let how = match how {
                None => None,
                Some(0) => Some(Rename::Replace),
                Some(1) => Some(Rename::Fresh),
                Some(2) => Some(Rename::Exchange),
                Some(_) => return Err(EINVAL),
            };
            let (f, t) = (split(&from)?, split(&to)?);
            if dots(f.last) || dots(t.last) {
                return Err(EINVAL);
            }
            match (dir?, how) {
                (DirRef::Sim(d), None) => self.sim_link(d, &f, &t),
                (DirRef::Sim(d), Some(how)) => self.sim_rename(d, &f, &t, how),
                (DirRef::Host(root), None) => {
                    // A slash after it follows a last link, which stays beneath the root.
                    let from = beneath(&root, &f.walk(), false, false)?;
                    // A name that is not there is told before a second path that leads nowhere.
                    std::fs::symlink_metadata(&from).map_err(|e| errno(&e))?;
                    let to = host_entry(&root, &t)?;
                    std::fs::hard_link(from, to).map_err(|e| errno(&e))
                }
                (DirRef::Host(root), Some(how)) => host_rename(&root, &f, &t, how),
            }
        })();
        Ok(res.map(|()| Value::Unit))
    }

    /// Makes `t` one more name of the file or link `f` names, its last link not followed.
    fn sim_link(&mut self, dir: usize, f: &Split<'_>, t: &Split<'_>) -> Result<(), i64> {
        let Walked::At(n) = self.fs_resolve(dir, &f.walk(), false, false)? else {
            return Err(ENOENT);
        };
        let p = self.parent(dir, t)?;
        if self.names_of(p)?.is_some_and(|m| m.contains_key(t.last)) {
            return Err(EEXIST);
        }
        if t.slash || !self.linked(p) {
            return Err(ENOENT);
        }
        if matches!(self.files[n], FsNode::Dir { .. }) {
            return Err(EPERM);
        }
        self.enter(p, t.last.to_vec(), n);
        self.name_node(n, true);
        self.stamp_status(n);
        Ok(())
    }

    /// Whether directory `d` is `top` or beneath it.
    fn is_beneath(&self, mut d: usize, top: usize) -> bool {
        loop {
            if d == top {
                return true;
            }
            match &self.files[d] {
                FsNode::Dir { parent, .. } if *parent != d => d = *parent,
                _ => return false,
            }
        }
    }

    /// The parent of `n` where it is a directory.
    fn dir_parent(&self, n: usize) -> Option<usize> {
        match &self.files[n] {
            FsNode::Dir { parent, .. } => Some(*parent),
            FsNode::File { .. } | FsNode::Link { .. } => None,
        }
    }

    /// Puts `n`, which leaves its entry, under `name` of directory `d`.
    fn move_to(&mut self, n: usize, d: usize, name: &[u8]) {
        if let FsNode::Dir { names, .. } = &mut self.files[d] {
            names.insert(name.to_vec(), n);
        }
        if let FsNode::Dir { parent, .. } = &mut self.files[n] {
            *parent = d;
        }
        self.stamp_status(n);
    }

    /// Swaps entry `f` of directory `fp`, which is `n`, and entry `t` of `tp`, which is `o`.
    fn sim_exchange(
        &mut self,
        (fp, f, n): (usize, &Split<'_>, usize),
        (tp, t, o): (usize, &Split<'_>, usize),
    ) -> Result<(), i64> {
        let moved: Vec<(usize, usize)> = [(n, fp), (o, tp)]
            .into_iter()
            .filter(|&(x, _)| self.dir_parent(x).is_some())
            .collect();
        let is_dir = |x| moved.iter().any(|m| m.0 == x);
        // Neither moves beneath itself.
        if is_dir(n) && self.is_beneath(tp, n) || is_dir(o) && self.is_beneath(fp, o) {
            return Err(EINVAL);
        }
        if t.slash && !is_dir(o) || f.slash && !is_dir(n) {
            return Err(ENOTDIR);
        }
        if n == o {
            return Ok(());
        }
        let edits = vec![
            (fp, f.last.to_vec(), Some(n)),
            (tp, t.last.to_vec(), Some(o)),
        ];
        self.note_names(edits, moved, true);
        self.move_to(n, tp, t.last);
        self.move_to(o, fp, f.last);
        self.stamp(fp);
        self.stamp(tp);
        Ok(())
    }

    fn sim_rename(
        &mut self,
        dir: usize,
        f: &Split<'_>,
        t: &Split<'_>,
        how: Rename,
    ) -> Result<(), i64> {
        let fp = self.parent(dir, f)?;
        // Both directories are reached before either name is looked up, as Linux does it.
        let tp = self.parent(dir, t)?;
        let Some(&n) = self.names_of(fp)?.and_then(|m| m.get(f.last)) else {
            return Err(ENOENT);
        };
        let held = self.names_of(tp)?.and_then(|m| m.get(t.last)).copied();
        match (how, held) {
            (Rename::Fresh, Some(_)) => return Err(EEXIST),
            (Rename::Exchange, None) => return Err(ENOENT),
            (Rename::Exchange, Some(o)) => return self.sim_exchange((fp, f, n), (tp, t, o)),
            _ => {}
        }
        let is_dir = matches!(self.files[n], FsNode::Dir { .. });
        if is_dir && self.is_beneath(tp, n) {
            return Err(EINVAL);
        }
        // What it is in is no name to give it.
        if held.is_some_and(|old| self.is_beneath(fp, old)) {
            return Err(ENOTEMPTY);
        }
        if !is_dir && (f.slash || t.slash) {
            return Err(ENOTDIR);
        }
        match held {
            Some(old) if old == n => return Ok(()),
            Some(old) => match (self.names_of(old)?, is_dir) {
                (Some(_), false) => return Err(EISDIR),
                (None, true) => return Err(ENOTDIR),
                (Some(names), true) if !names.is_empty() => return Err(ENOTEMPTY),
                _ => {}
            },
            None if !self.linked(tp) => return Err(ENOENT),
            None => {}
        }
        let was = self.dir_parent(n).map(|p| (n, p));
        let edits = vec![(fp, f.last.to_vec(), Some(n)), (tp, t.last.to_vec(), held)];
        self.note_names(edits, was.into_iter().collect(), false);
        if let Some(old) = held {
            self.unlink(tp, t.last);
            self.stamp_status(old);
        }
        if let FsNode::Dir { names, .. } = &mut self.files[fp] {
            names.remove(f.last);
        }
        self.move_to(n, tp, t.last);
        self.stamp(fp);
        self.stamp(tp);
        Ok(())
    }

    /// `op_size(fd)`: a file's length; `EISDIR` for a directory, `ESPIPE` for a socket.
    pub(super) fn fs_size(&mut self, v: &Value<'p>) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(v)?;
        let n = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            }) => match &self.files[*n] {
                FsNode::File { bytes, .. } => Ok(bytes.len()),
                FsNode::Dir { .. } | FsNode::Link { .. } => Err(EISDIR),
            },
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => h
                .metadata()
                .map_err(|e| errno(&e))
                .map(|m| usize::try_from(m.len()).unwrap_or(usize::MAX)),
            Desc::Dir { .. } | Desc::HostDir(_) => Err(EISDIR),
            Desc::Listener(_) | Desc::Conn(_) | Desc::Udp(_) => Err(ESPIPE),
            Desc::Child(..) | Desc::Proc(_) | Desc::HostChild(_) | Desc::HostPipe(_) => Err(ESPIPE),
            Desc::Search(_) | Desc::Signals(_) => Err(ESPIPE),
            Desc::Closed => return ill("a size of a closed descriptor"),
        };
        Ok(n.map(bytes::usize_val))
    }

    /// `op_list(dir, b, at)`: the entries after the `at`th, sorted by name, each its kind byte
    /// (systems.md §27.4), its name and a NUL, as many as fit whole; how many.
    pub(super) fn fs_list(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let at = bytes::int_arg(&args[2])?;
        let entries: Result<Vec<(Vec<u8>, u8)>, i64> = match self.dir_arg(&args[0])? {
            Err(e) => Err(e),
            Ok(DirRef::Sim(d)) => match self.names_of(d) {
                Err(e) => Err(e),
                Ok(m) => {
                    let nodes: Vec<(Vec<u8>, usize)> = m.map_or_else(Vec::new, |m| {
                        m.iter().map(|(name, &n)| (name.clone(), n)).collect()
                    });
                    Ok((nodes.into_iter())
                        .map(|(name, n)| (name, self.kind_of(n)))
                        .collect())
                }
            },
            Ok(DirRef::Host(p)) => host_names(&p),
        };
        let entries = match entries {
            Ok(n) => n,
            Err(e) => return Ok(Err(e)),
        };
        let at = usize::try_from(at).unwrap_or(usize::MAX);
        let to = self.span_mut_arg(&args[1])?;
        let cap = to.2;
        let mut out = Vec::new();
        let mut count = 0;
        for (name, kind) in entries.iter().skip(at) {
            if out.len() + name.len() + 2 > cap {
                break;
            }
            out.push(*kind);
            out.extend_from_slice(name);
            out.push(0);
            count += 1;
        }
        if count == 0 && at < entries.len() {
            return Ok(Err(ERANGE));
        }
        self.pay_bytes(out.len())?;
        self.device_write(to, &out)?;
        Ok(Ok(bytes::usize_val(count)))
    }

    /// The errno `pread`/`pwrite` give file descriptor `d` before any byte moves, in the kernel's
    /// order: an offset past `i64::MAX` (`EINVAL`), a descriptor that cannot seek (`ESPIPE`), one
    /// not opened for the access (`EBADF`), a directory read (`EISDIR`).
    pub(super) fn positional_err(&self, d: &Desc, off: usize, write: bool) -> Option<i64> {
        if off > i64::MAX as usize {
            return Some(EINVAL);
        }
        match d {
            Desc::File(f) if (write && !f.write) || (!write && !f.read) => Some(EBADF),
            Desc::File(f) => match f.file {
                FileRef::Sim(n) if matches!(self.files[n], FsNode::Dir { .. }) => Some(EISDIR),
                _ => None,
            },
            Desc::Dir { .. } | Desc::HostDir(_) if write => Some(EBADF),
            Desc::Dir { .. } | Desc::HostDir(_) => Some(EISDIR),
            _ => Some(ESPIPE),
        }
    }

    /// The bytes of the file `f` names from `off`, at most `want` of them.
    pub(super) fn file_read(&mut self, f: usize, off: usize, want: usize) -> Result<Vec<u8>, i64> {
        let Desc::File(of) = &mut self.fds[f] else {
            return Err(ESPIPE);
        };
        match &mut of.file {
            FileRef::Sim(n) => match &self.files[*n] {
                FsNode::File { bytes, .. } => {
                    let start = off.min(bytes.len());
                    let end = start + want.min(bytes.len() - start);
                    Ok(bytes[start..end].to_vec())
                }
                FsNode::Dir { .. } | FsNode::Link { .. } => Err(EISDIR),
            },
            FileRef::Host(h) => {
                let mut buf = vec![0; want];
                h.seek(SeekFrom::Start(off as u64)).map_err(|e| errno(&e))?;
                let got = h.read(&mut buf).map_err(|e| errno(&e))?;
                buf.truncate(got);
                Ok(buf)
            }
        }
    }

    /// Writes `src` into the file `f` names at `off`, growing a simulated file with zeros; how
    /// many bytes it took. A simulated file grown past `MAX_FILE_BYTES` ends the run.
    pub(super) fn file_write(&mut self, f: usize, off: usize, src: &[u8]) -> R<Result<usize, i64>> {
        let n = src.len();
        let (node, append) = match &mut self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => {
                // A descriptor opened to append writes at the end wherever it was sought to.
                let r = h
                    .seek(SeekFrom::Start(off as u64))
                    .and_then(|_| h.write(src))
                    .map_err(|e| errno(&e));
                self.wrote(f, r.is_ok());
                return Ok(r);
            }
            Desc::File(OpenFile {
                file: FileRef::Sim(node),
                append,
                ..
            }) => (*node, *append),
            _ => return Ok(Err(ESPIPE)),
        };
        let len = match &self.files[node] {
            FsNode::File { bytes, .. } => bytes.len(),
            FsNode::Dir { .. } | FsNode::Link { .. } => return Ok(Err(EBADF)),
        };
        let off = if append { len } else { off };
        if n > 0 && off + n > MAX_FILE_BYTES {
            return Err(Stop::Limit(Limit::Memory));
        }
        // The zeros a write past the end adds are made, and held, as its bytes are; a
        // zero-length write adds none.
        let grown = if n > 0 {
            (off + n).saturating_sub(len)
        } else {
            0
        };
        self.pay_bytes(n.max(grown))?;
        self.wrote(f, n > 0);
        if let FsNode::File {
            bytes, unsynced, ..
        } = &mut self.files[node]
            && n > 0
        {
            // What a crash would have to take back (systems.md §21.14).
            let old = bytes[off.min(len)..(off + n).min(len)].to_vec();
            unsynced.push(Unsynced {
                off,
                len: n,
                to: None,
                before: len,
                old,
                doomed: false,
                by: self.op_by,
            });
            if grown > 0 {
                bytes.resize(off + n, 0);
            }
            bytes[off..off + n].copy_from_slice(src);
        }
        self.mem += grown;
        if n > 0 {
            self.stamp(node);
        }
        Ok(Ok(n))
    }

    /// `op_set_size(f, len, reserve)`: `f`'s file cut to `len` bytes or grown with zeros, by a
    /// descriptor open for writing, else `EINVAL`. On the host `reserve` 1 has the blocks taken
    /// first; the tree has none. The change is unsynced as a write is, and does not tear.
    pub(super) fn fs_set_size(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let len = file_off(&args[1])?;
        let reserve = match bytes::int_arg(&args[2])? {
            0 => false,
            1 => true,
            _ => return Ok(Err(EINVAL)),
        };
        if i64::try_from(len).is_err() {
            return Ok(Err(EINVAL));
        }
        let node = match &self.fds[f] {
            Desc::Closed => return ill("a resize of a closed descriptor"),
            Desc::File(of) if of.write => match &of.file {
                FileRef::Sim(n) => *n,
                FileRef::Host(h) => {
                    let r = host::resize(h, len as u64, reserve);
                    self.wrote(f, r.is_ok());
                    return Ok(r.map(|()| Value::Unit));
                }
            },
            _ => return Ok(Err(EINVAL)),
        };
        if len > MAX_FILE_BYTES {
            return Err(Stop::Limit(Limit::Memory));
        }
        let FsNode::File { bytes, .. } = &self.files[node] else {
            return Ok(Err(EINVAL));
        };
        let before = bytes.len();
        self.pay_bytes(len.saturating_sub(before))?;
        self.wrote(f, len != before);
        if let FsNode::File {
            bytes, unsynced, ..
        } = &mut self.files[node]
            && len != before
        {
            let off = len.min(before);
            unsynced.push(Unsynced {
                off,
                len: 0,
                to: Some(len),
                before,
                old: bytes[off..].to_vec(),
                doomed: false,
                by: self.op_by,
            });
            bytes.resize(len, 0);
        }
        self.mem = self.mem - before + len;
        self.stamp(node);
        Ok(Ok(Value::Unit))
    }

    /// `op_lock(f, how)`: descriptor `f`'s lock of its file, in place of the one it had, which it
    /// loses too where another descriptor's refuses it (`EAGAIN`), as Linux's `flock` does.
    pub(super) fn fs_lock(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(&args[0])?;
        let how = match bytes::int_arg(&args[1])? {
            0 => Lock::None,
            1 => Lock::Shared,
            2 => Lock::Exclusive,
            _ => return Ok(Err(EINVAL)),
        };
        let node = match &self.fds[f] {
            Desc::File(of) => match &of.file {
                FileRef::Sim(n) => *n,
                FileRef::Host(h) => return Ok(host::lock(h, how).map(|()| Value::Unit)),
            },
            Desc::Dir { .. } | Desc::HostDir(_) => return Ok(Err(EISDIR)),
            Desc::Closed => return ill("a lock of a closed descriptor"),
            Desc::Listener(_) | Desc::Conn(_) | Desc::Udp(_) => return Ok(Err(EINVAL)),
            Desc::Child(..)
            | Desc::Proc(_)
            | Desc::HostChild(_)
            | Desc::HostPipe(_)
            | Desc::Search(_)
            | Desc::Signals(_) => return Ok(Err(EINVAL)),
        };
        let refused = (self.fds.iter().enumerate()).any(|(i, d)| {
            i != f
                && matches!(d, Desc::File(OpenFile { file: FileRef::Sim(n), lock, .. })
                    if *n == node && !how.beside(*lock))
        });
        if let Desc::File(of) = &mut self.fds[f] {
            of.lock = if refused { Lock::None } else { how };
        }
        Ok(if refused {
            Err(EAGAIN)
        } else {
            Ok(Value::Unit)
        })
    }

    /// Closes file descriptor `of`: one written through since its last successful sync first
    /// syncs its file's data, unless opened `UNSYNCED` (decision 4508: a close after a sync with
    /// nothing written since makes no second `fdatasync`); a simulated file nothing holds open, no
    /// directory names and no unsynced name change could link again gives its bytes back.
    /// `op_close` answers the error a host file's data met on its way to the device (decisions
    /// 4137, 4155); a device file has no disk behind it, of which the sync says `EINVAL`, and that
    /// is no error here.
    pub(super) fn close_file(&mut self, of: OpenFile) -> Result<(), i64> {
        if let Some(o) = of.snapshot {
            self.end_storage(o, Monitor::BorrowLiveness);
        }
        match of.file {
            FileRef::Sim(n) => {
                let mut freed = 0;
                if let FsNode::File {
                    bytes,
                    links,
                    opens,
                    unsynced,
                    ..
                } = &mut self.files[n]
                {
                    if of.owes_sync() {
                        synced(bytes, unsynced);
                    }
                    *opens -= 1;
                    if *opens == 0 && *links == 0 {
                        freed = bytes.len();
                    }
                }
                self.mem -= freed;
                self.reclaim_node(n);
                Ok(())
            }
            FileRef::Host(h) if of.owes_sync() => match h.sync_data().map_err(|e| errno(&e)) {
                Err(EINVAL) => Ok(()),
                r => r,
            },
            FileRef::Host(_) => Ok(()),
        }
    }

    /// Notes that a write through file descriptor `f` changed its file when `changed`: its
    /// close syncs (decision 4508).
    fn wrote(&mut self, f: usize, changed: bool) {
        if changed && let Desc::File(of) = &mut self.fds[f] {
            of.dirty = true;
        }
    }
}

fn host_open(root: &Path, s: &Split<'_>, o: Open) -> Result<Desc, i64> {
    let p = beneath(root, &s.walk(), o.follows(), o.create)?;
    match std::fs::symlink_metadata(&p) {
        // `beneath` followed every other.
        Ok(m) if m.is_symlink() => Err(o.refusal()),
        Ok(_) if o.create && o.excl => Err(EEXIST),
        Ok(m) if m.is_dir() && (o.write || o.map) => Err(EISDIR),
        Ok(m) if m.is_dir() => HeldDir::open(&p).map(Desc::HostDir),
        Ok(_) if o.dir => Err(ENOTDIR),
        Ok(_) => host_file(&p, o),
        Err(e) if errno(&e) != ENOENT => Err(errno(&e)),
        // A creation makes no directory, which `.` after a name asks for.
        Err(_) if !o.create || p.as_os_str().as_encoded_bytes().ends_with(b"/") => Err(ENOENT),
        Err(_) => host_file(&p, o),
    }
}

fn host_file(p: &Path, o: Open) -> Result<Desc, i64> {
    let mut opts = std::fs::OpenOptions::new();
    opts.read(o.read)
        .write(o.write)
        .create(o.create && !o.excl)
        .create_new(o.excl)
        .truncate(o.trunc);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(o.mode);
        // A FIFO with no writer blocks an open, as natively (rt_dev.c `fs_open`); a regular file
        // ignores `O_NONBLOCK`.
        let map = if o.map { O_NONBLOCK } else { 0 };
        opts.custom_flags(map | if o.append { O_APPEND } else { 0 });
    }
    let file = opts.open(p).map_err(|e| errno(&e))?;
    // A truncation counts as a write: its close syncs it, as natively.
    Ok(o.opened(FileRef::Host(file), o.trunc, false))
}

/// The host path of entry `s`'s last component, its leading components resolved beneath `root` to a
/// directory that is there.
fn host_entry(root: &Path, s: &Split<'_>) -> Result<PathBuf, i64> {
    let mut p = beneath(root, &s.lead, true, false)?;
    reached(&p)?;
    p.push(os_path(s.last));
    Ok(with_slash(p, s.slash))
}

/// The directory's permissions are `mode` under the umask, as natively.
#[cfg_attr(not(unix), expect(unused_variables, unused_mut))]
fn host_mkdir(root: &Path, s: &Split<'_>, mode: u32) -> Result<(), i64> {
    let p = host_entry(root, s)?;
    let mut b = std::fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut b, mode);
    b.create(&p).map_err(|e| errno(&e))
}

fn host_remove(root: &Path, s: &Split<'_>) -> Result<(), i64> {
    let mut p = beneath(root, &s.lead, true, false)?;
    p.push(os_path(s.last));
    let m = std::fs::symlink_metadata(&p).map_err(|e| errno(&e))?;
    if s.slash && !m.is_dir() {
        return Err(ENOTDIR);
    }
    let r = if m.is_dir() {
        std::fs::remove_dir(&p)
    } else {
        std::fs::remove_file(&p)
    };
    r.map_err(|e| errno(&e))
}

fn host_rename(root: &Path, f: &Split<'_>, t: &Split<'_>, how: Rename) -> Result<(), i64> {
    let (from, to) = (host_entry(root, f)?, host_entry(root, t)?);
    match how {
        Rename::Replace => std::fs::rename(from, to).map_err(|e| errno(&e)),
        Rename::Fresh | Rename::Exchange => host::rename(&from, &to, how),
    }
}

/// Host directory `p`'s entries sorted by name, each with its kind byte, not following a link.
fn host_names(p: &Path) -> Result<Vec<(Vec<u8>, u8)>, i64> {
    let rd = std::fs::read_dir(p).map_err(|e| errno(&e))?;
    let mut names = Vec::new();
    for e in rd {
        let e = e.map_err(|e| errno(&e))?;
        let t = e.file_type().map_err(|e| errno(&e))?;
        names.push((os_bytes(&e.file_name()), host_kind(t) as u8));
    }
    names.sort();
    Ok(names)
}

/// What a host file type is.
fn host_kind(t: std::fs::FileType) -> FileKind {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileTypeExt;
        if t.is_fifo() {
            return FileKind::Fifo;
        } else if t.is_char_device() {
            return FileKind::CharDevice;
        } else if t.is_block_device() {
            return FileKind::BlockDevice;
        } else if t.is_socket() {
            return FileKind::Socket;
        }
    }
    if t.is_dir() {
        FileKind::Dir
    } else if t.is_symlink() {
        FileKind::Link
    } else {
        FileKind::File
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The status a root function's result names when its type is the prelude's `ExitCode`
    /// (W-Root clause 4): the run ends `exit <code>`.
    pub(super) fn exit_code_of(&self, f: Option<&FnDecl>, v: &Value<'p>) -> Option<u8> {
        let is_code = f.is_some_and(|f| matches!(&f.ret, Ty::Named(n, ..) if n == "ExitCode"));
        let Value::Obj(o) = v else { return None };
        match self.objs[*o].fields.first() {
            Some(Some(Value::Fixed(IntTy::U8, c))) if is_code => u8::try_from(*c).ok(),
            _ => None,
        }
    }

    /// The root's `Env` ops (W-Root clause 4): `arg(i, b)`, `var(name, b)`, `var_at(i, b)` and
    /// `program(b)`. The answer's bytes go into `b` as far as they fit, and the call answers their
    /// whole length.
    pub(super) fn env_op(&mut self, op: &str, args: &[Value<'p>]) -> R<Value<'p>> {
        let host = self.left.world;
        let index =
            |v: &Value<'p>| R::Ok(usize::try_from(bytes::int_arg(v)?).unwrap_or(usize::MAX));
        let (found, b) = match op {
            "arg" => (env_arg(self.left.args, index(&args[0])?), &args[1]),
            "var" => {
                let name = self.path_arg(&args[0])?;
                (env_var(host, &name), &args[1])
            }
            "var_at" => (env_var_at(host, index(&args[0])?).map(Cow::Owned), &args[1]),
            "program" => (env_program(host), &args[0]),
            _ => return ill(format!("`Env` has no op `{op}`")),
        };
        let targs = [Ty::Fixed(IntTy::Usize), Ty::Int];
        let res = match found {
            Ok(v) => {
                let (o, boff, cap) = self.span_mut_arg(b)?;
                let n = v.len().min(cap);
                let (whole, fit) = (v.len(), v[..n].to_vec());
                self.write_span(o, boff, &fit)?;
                Ok(bytes::usize_val(whole))
            }
            Err(e) => Err(Value::Int(e)),
        };
        Ok(self.result_val(targs, res))
    }

    /// The root's `Stdin.read(b)` and `Stdin.read_line(b)` (W-Root clause 5): under `weir run`
    /// the process's standard input, through Rust's `Stdin` buffer; in the simulated world and
    /// under the host's overlay (`weir explore`, `weir test`) an input that is already at its
    /// end, so every path reads the same.
    pub(super) fn stdin_op(&mut self, op: &str, args: &[Value<'p>]) -> R<Value<'p>> {
        let line = match op {
            "read" => false,
            "read_line" => true,
            _ => return ill(format!("`Stdin` has no op `{op}`")),
        };
        let (o, off, cap) = self.span_mut_arg(&args[0])?;
        let host = self.left.world.is_some_and(|h| h.overlay.is_none());
        let got = if host {
            host_stdin(cap, line)
        } else {
            Ok(Vec::new())
        };
        let res = match got {
            Ok(v) => {
                self.pay_bytes(v.len())?;
                self.write_span(o, off, &v)?;
                Ok(bytes::usize_val(v.len()))
            }
            Err(e) => Err(Value::Int(e)),
        };
        Ok(self.result_val([Ty::Fixed(IntTy::Usize), Ty::Int], res))
    }
}

/// Up to `cap` bytes of the process's standard input: what one read finds, or under `line` up
/// to and including the next `\n`, reading on until one comes, the input ends or `cap` is
/// reached. Empty at the end of the input; an error after some bytes answers those bytes.
fn host_stdin(cap: usize, line: bool) -> Result<Vec<u8>, i64> {
    use std::io::BufRead;
    let mut input = std::io::stdin().lock();
    let mut out = Vec::new();
    while out.len() < cap {
        let avail = match input.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) if out.is_empty() => return Err(errno(&e)),
            Err(_) => break,
        };
        if avail.is_empty() {
            break;
        }
        let fits = &avail[..avail.len().min(cap - out.len())];
        let (take, done) = match fits.iter().position(|&b| b == b'\n') {
            Some(i) if line => (&fits[..=i], true),
            _ => (fits, !line),
        };
        out.extend_from_slice(take);
        let n = take.len();
        input.consume(n);
        if done {
            break;
        }
    }
    Ok(out)
}

/// The run's `i`th program argument, in either world (`ENOENT` past the last).
fn env_arg(args: &[Vec<u8>], i: usize) -> Result<Cow<'_, [u8]>, i64> {
    args.get(i)
        .map(|a| Cow::Borrowed(a.as_slice()))
        .ok_or(ENOENT)
}

/// The variable `name` of the environment the run started with: `EINVAL` for a name no variable
/// can have (empty, or holding `=` or NUL).
fn env_var<'h>(host: Option<&'h Host>, name: &[u8]) -> Result<Cow<'h, [u8]>, i64> {
    if name.is_empty() || name.contains(&b'=') || name.contains(&0) {
        return Err(EINVAL);
    }
    (host.and_then(|h| h.vars.iter().find(|(k, _)| k == name)))
        .map(|(_, v)| Cow::Borrowed(v.as_slice()))
        .ok_or(ENOENT)
}

/// The `i`th variable of the environment the run started with as `NAME=VALUE`, in its order
/// (`ENOENT` past the last, and always in the simulated world, which has none).
fn env_var_at(host: Option<&Host>, i: usize) -> Result<Vec<u8>, i64> {
    let (k, v) = host.and_then(|h| h.vars.get(i)).ok_or(ENOENT)?;
    Ok([k.as_slice(), b"=", v.as_slice()].concat())
}

/// The program's name (`argv[0]`): the entry's source path as the command line wrote it in a
/// host world, none (`ENOENT`) in the simulated one (systems.md §27.8).
fn env_program(host: Option<&Host>) -> Result<Cow<'_, [u8]>, i64> {
    (host.map(|h| Cow::Borrowed(h.program.as_slice()))).ok_or(ENOENT)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::cache::Scratch;

    /// A host call's errno reaches the program as Linux numbers it on any host: removing a
    /// directory that holds a name is `ENOTEMPTY` (39; Darwin's own is 66), making one whose
    /// name is past 255 bytes `ENAMETOOLONG` (36; Darwin's 63).
    #[test]
    fn host_errnos_are_linux_numbers() {
        let tmp = Scratch::in_temp("errno").expect("scratch");
        let d = tmp.path();
        std::fs::create_dir_all(d.join("full/inner")).expect("a directory with a name");
        let full = split(b"full").expect("a path");
        assert_eq!(host_remove(d, &full), Err(ENOTEMPTY));
        let long = split(&[b'n'; 300]).expect("a path");
        assert_eq!(host_mkdir(d, &long, 0o755), Err(ENAMETOOLONG));
    }

    /// A `MAP` open of a FIFO no process writes opens at once, its lease then refusing it
    /// (decision 14250): the host's own `O_NONBLOCK`, not Linux's bits, which are Darwin's
    /// `O_EXCL`, under which the open waits for a writer.
    #[cfg(unix)]
    #[test]
    fn a_map_open_of_a_fifo_does_not_wait_for_a_writer() {
        let tmp = Scratch::in_temp("fifo").expect("scratch");
        let q = tmp.path().join("q");
        let made = std::process::Command::new("mkfifo").arg(&q).status();
        assert!(made.expect("mkfifo").success(), "mkfifo");
        let o = open_flags(READ | MAP, 0).expect("a map open");
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || tx.send(host_file(&q, o).is_ok()));
        let opened = rx.recv_timeout(std::time::Duration::from_secs(10));
        assert_eq!(opened, Ok(true), "the open waited or failed");
    }
}
