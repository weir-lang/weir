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

use super::desc::{EINVAL, EIO, ESPIPE, FileRef, MAX_FILE_BYTES};
use super::verdict::{Kind, Listing};
use super::*;
use crate::syntax::FileKind;

mod lease;
mod meta;
pub(super) use meta::{FIRST_INO, Stat};
use meta::{Meta, host_stat};

pub(super) const ENOENT: i64 = 2;
pub(super) const EBADF: i64 = 9;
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

/// Linux's `O_NONBLOCK`, which a `MAP` open of a host file adds (`host_file`).
#[cfg(unix)]
const O_NONBLOCK: i32 = 0o4000;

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
}

/// `flags` read as an open, or `EINVAL` outside the domain: an unknown bit, no access, `DIR`
/// with a write or `MAP`, `CREATE` or `TRUNC` without `WRITE`, `EXCL` without `CREATE`, `MAP`
/// with `WRITE`.
fn open_flags(flags: i64) -> Result<Open, i64> {
    let has = |b: i64| flags & b != 0;
    let o = Open {
        read: has(READ),
        write: has(WRITE),
        create: has(CREATE),
        trunc: has(TRUNC),
        excl: has(EXCL),
        dir: has(DIR),
        map: has(MAP),
    };
    let bad = flags & !(READ | WRITE | CREATE | TRUNC | EXCL | DIR | MAP) != 0
        || if o.dir {
            o.write || o.create || o.trunc || o.excl || o.map
        } else {
            !(o.read || o.write)
                || ((o.create || o.trunc) && !o.write)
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

/// A node of the simulated tree. A removed node (`linked` false) stays while descriptors name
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
        linked: bool,
        opens: usize,
        host: Option<PathBuf>,
        unsynced: Vec<Unsynced>,
        failed: bool,
        meta: Meta,
    },
    Dir {
        names: BTreeMap<Vec<u8>, usize>,
        parent: usize,
        linked: bool,
        host: Option<PathBuf>,
        failed: bool,
        meta: Meta,
    },
    /// A symbolic link and its target: `op_symlinkat` makes one, and a host directory's
    /// snapshot holds one. A walk follows it by `beneath`'s rule (systems.md §27.4).
    Link { target: Vec<u8>, meta: Meta },
}

/// A write to a simulated file that no sync has made durable: where it landed and how long it
/// was, the file's length before it, and the bytes it overwrote below that length, so a crash
/// can take it back. An append overwrote nothing. `doomed`: a failed sync left it readable but
/// not durable (`disk_lose` with `how` 0): no later sync makes it durable and every crash takes
/// it back (systems.md §21.14). `by`: the label of the process whose op made it (`op_by`), whose
/// crash settles its file.
#[derive(Clone)]
pub(super) struct Unsynced {
    off: usize,
    len: usize,
    before: usize,
    old: Vec<u8>,
    doomed: bool,
    by: i64,
}

/// An op's change to the tree's names that no sync of a directory has made durable (systems.md
/// §21.14): for each entry it changed, the directory, the name and the node the entry held
/// before it (`None`: no entry), and for a directory it moved, that directory and its parent
/// before, so a crash can take the op back. A creation, `mkdir` and `remove` change one entry,
/// a `rename` two, which a crash takes back together. `doomed`: a failed sync of a directory it
/// changed left it, and no later change shares a directory with it (one would revive it,
/// `note_names`); no sync makes it durable and every crash takes it back. `by`: the label of the
/// process whose op made it (`op_by`).
#[derive(Clone)]
pub(super) struct NameChange {
    edits: Vec<(usize, Vec<u8>, Option<usize>)>,
    moved: Option<(usize, usize)>,
    doomed: bool,
    by: i64,
}

impl NameChange {
    /// Whether it changed an entry of a directory `ds` holds.
    fn shares(&self, ds: &[usize]) -> bool {
        self.edits.iter().any(|e| ds.contains(&e.0))
    }
}

/// How a crash leaves an item's unsynced changes (`disk_settle`'s `how`, R-Device clause 13).
/// Every outcome takes back the changes a failed sync doomed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Settle {
    /// As at the last sync.
    Lost,
    /// Every unsynced write or name change kept.
    Kept,
    /// Every unsynced change but the last kept, and of a file's last write the part `Tear`
    /// says; of the names, the last change taken back.
    Torn(Tear),
}

/// What of a file's last unsynced write a torn outcome puts on the disk, its first half being
/// the first `len / 2` bytes. A byte it leaves unwritten reads as before the write, zero past
/// the file's old end.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tear {
    /// The first half, the file no longer than the bytes kept reach: the disk wrote the write's
    /// sectors in order and the crash came between them.
    Prefix,
    /// The second half, the first unwritten: the disk wrote its sectors out of order.
    NoHead,
    /// The first half, the second unwritten, the file as long as if it were written: the
    /// file's new length reached the disk before its data (ext4's `data=writeback`).
    NoTail,
}

impl Settle {
    /// `how` read totally: 0 or less is lost, 1 kept, 2 torn as a prefix, 3 torn with its
    /// first half unwritten, 4 or more torn with its second half unwritten (a name change's
    /// torn outcomes are one).
    fn of(how: i64) -> Settle {
        match how {
            ..=0 => Settle::Lost,
            1 => Settle::Kept,
            2 => Settle::Torn(Tear::Prefix),
            3 => Settle::Torn(Tear::NoHead),
            _ => Settle::Torn(Tear::NoTail),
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
            linked: true,
            host,
            failed: false,
            meta,
        };
        let mut t = vec![dir(0, None, Meta::made(1, SIM_WALL_EPOCH_NS))];
        if let Some(h) = world
            && let Some(snap) = &h.overlay
        {
            let meta = |p: &Path| match snap.stat(p, read_stat) {
                Ok(s) => Meta::of_host(s),
                Err(_) => Meta::made(0, SIM_WALL_EPOCH_NS),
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
enum DirRef {
    Sim(usize),
    Host(PathBuf),
}

/// The errno of a host call that failed, `EIO` when the platform names none.
fn errno(e: &std::io::Error) -> i64 {
    match e.raw_os_error() {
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
/// the walk's checks there: the call made on the result reports it.
fn beneath(root: &Path, parts: &[&[u8]], follow: bool) -> Result<PathBuf, i64> {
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
            if !at.is_empty() {
                match std::fs::metadata(path_of(&at)) {
                    Ok(m) if m.is_dir() => {}
                    Ok(_) => return Err(ENOTDIR),
                    Err(e) => return Err(errno(&e)),
                }
            }
            if at.pop().is_none() {
                return Err(EXDEV);
            }
            dir_needed = false;
            continue;
        }
        dir_needed = false;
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
    fn path_arg(&mut self, v: &Value<'p>) -> R<Vec<u8>> {
        let (_, src, off, len) = self.span_arg(v)?;
        self.read_span(src, off, len)
    }

    /// Where the directory operand `v` resolves its paths; `ENOTDIR` for any other descriptor.
    fn dir_arg(&self, v: &Value<'p>) -> R<Result<DirRef, i64>> {
        let f = self.fd_of(v)?;
        Ok(match &self.fds[f] {
            Desc::Dir { node, .. } => Ok(DirRef::Sim(*node)),
            Desc::HostDir(p) => Ok(DirRef::Host(p.clone())),
            _ => Err(ENOTDIR),
        })
    }

    /// `op_cwd()`: the host's working directory when the run has a host and the op is not the
    /// `Loopback` device's (the overlay's `HOST_ROOT` when the host's files are overlaid), else
    /// the simulated tree's root.
    pub(super) fn fs_cwd(&mut self, loopback: bool) -> Value<'p> {
        let d = match self.left.world {
            Some(h) if !loopback && h.overlay.is_some() => self.dir_desc(HOST_ROOT),
            Some(h) if !loopback => Desc::HostDir(h.cwd.clone()),
            _ => self.dir_desc(0),
        };
        Value::Fd(self.fds.push(d))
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
    /// the host's files are overlaid); `ENOENT` for a name it was not handed, and always in the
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
                Some(i) => Desc::HostDir(h.dirs[i].1.clone()),
                None => return Ok(Err(ENOENT)),
            },
            _ => return Ok(Err(ENOENT)),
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
                    linked: true,
                    host: Some(at),
                    failed: false,
                    meta,
                },
                Kind::File => FsNode::File {
                    bytes: Vec::new(),
                    linked: true,
                    opens: 0,
                    host: Some(at),
                    unsynced: Vec::new(),
                    failed: false,
                    meta,
                },
                Kind::Link(target) => FsNode::Link {
                    target: target.clone(),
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
    /// A trailing `/` of the operand is a last empty component (`Split::walk`).
    fn fs_resolve(&mut self, dir: usize, parts: &[&[u8]], follow: bool) -> Result<Walked, i64> {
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
        match self.fs_resolve(dir, parts, true)? {
            Walked::At(n) => Ok(n),
            Walked::Absent(..) | Walked::AbsentDir => Err(ENOENT),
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
            FsNode::Dir { linked, .. } | FsNode::File { linked, .. } => *linked,
            FsNode::Link { .. } => true,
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
            self.set_linked(n, false);
            self.reclaim_file(n);
        }
    }

    /// Marks node `n` linked or not: a file nothing holds open counts against the run's memory
    /// exactly while it is linked.
    fn set_linked(&mut self, n: usize, to: bool) {
        let (was, held_bytes) = match &mut self.files[n] {
            FsNode::File {
                bytes,
                linked,
                opens,
                ..
            } => {
                let was = std::mem::replace(linked, to);
                (was, (*opens == 0).then_some(bytes.len()))
            }
            FsNode::Dir { linked, .. } => (std::mem::replace(linked, to), None),
            FsNode::Link { .. } => (true, None),
        };
        if let Some(k) = held_bytes
            && was != to
        {
            if to {
                self.mem += k;
            } else {
                self.mem -= k;
            }
        }
    }

    /// Gives back the bytes of file `n` when nothing links it, holds it open or could link it
    /// again: an unsynced name change whose entry held it.
    fn reclaim_file(&mut self, n: usize) {
        let held = (self.names_unsynced.iter()).any(|c| c.edits.iter().any(|e| e.2 == Some(n)));
        if !held
            && let FsNode::File {
                bytes,
                linked: false,
                opens: 0,
                unsynced,
                ..
            } = &mut self.files[n]
        {
            bytes.clear();
            bytes.shrink_to_fit();
            unsynced.clear();
        }
    }

    /// Records an op's name changes as unsynced (systems.md §21.14). The directories they change
    /// are written again, so each doomed change sharing a directory with them, or with one so
    /// revived, is unsynced again: a sync may make it durable, as a later write of a directory
    /// carries the entries a failed writeback left (decision 5416). So no doomed change shares a
    /// directory with a later one.
    fn note_names(
        &mut self,
        edits: Vec<(usize, Vec<u8>, Option<usize>)>,
        moved: Option<(usize, usize)>,
    ) {
        let mut dirs: Vec<usize> = edits.iter().map(|e| e.0).collect();
        let mut grew = true;
        while grew {
            grew = false;
            for c in &mut self.names_unsynced {
                if c.doomed && c.shares(&dirs) {
                    c.doomed = false;
                    dirs.extend(c.edits.iter().map(|e| e.0));
                    grew = true;
                }
            }
        }
        // A revived change's directories are written too, beyond the op's own.
        for &d in &dirs {
            self.files.note_write(d);
        }
        self.names_unsynced.push(NameChange {
            edits,
            moved,
            doomed: false,
            by: self.op_by,
        });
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
                        self.set_linked(c, false);
                        touched.push(c);
                    }
                    if let Some(o) = old {
                        self.set_linked(o, true);
                    }
                }
            }
            if let Some((n, p)) = c.moved
                && let FsNode::Dir { parent, .. } = &mut self.files[n]
            {
                *parent = p;
            }
        }
        for n in touched {
            self.reclaim_file(n);
        }
    }

    /// Name changes `cs` became durable: each node only they held is reclaimed.
    fn names_durable(&mut self, cs: Vec<NameChange>) {
        for c in cs {
            for (_, _, old) in c.edits {
                if let Some(o) = old {
                    self.reclaim_file(o);
                }
            }
        }
    }

    /// `op_openat(dir, path, flags)` (R-Path).
    pub(super) fn fs_open(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let flags = bytes::int_arg(&args[2])?;
        let dir = self.dir_arg(&args[0])?;
        let o = match i64::try_from(flags)
            .map_err(|_| EINVAL)
            .and_then(open_flags)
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
        // A creation's trailing slash is `EISDIR` once its directory is reached, whatever the
        // name holds (Linux's `open_last_lookups`).
        if o.create && s.slash {
            self.parent(dir, s)?;
            return Err(EISDIR);
        }
        let n = match self.fs_resolve(dir, &s.walk(), true)? {
            Walked::At(n) => n,
            Walked::Absent(..) | Walked::AbsentDir if !o.create => return Err(ENOENT),
            Walked::AbsentDir => return Err(EISDIR),
            Walked::Absent(p, _) if !self.linked(p) => return Err(ENOENT),
            Walked::Absent(p, name) => {
                let meta = self.new_meta();
                let n = self.files.push(FsNode::File {
                    bytes: Vec::new(),
                    linked: true,
                    opens: 1,
                    host: None,
                    unsynced: Vec::new(),
                    failed: false,
                    meta,
                });
                if let FsNode::Dir { names, .. } = &mut self.files[p] {
                    names.insert(name.clone(), n);
                }
                self.stamp(p);
                self.note_names(vec![(p, name, None)], None);
                return Ok(Desc::File(OpenFile {
                    file: FileRef::Sim(n),
                    read: o.read,
                    write: o.write,
                    dirty: false,
                    failed: false,
                    snapshot: None,
                }));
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
            FsNode::Link { .. } => unreachable!("a walk follows every link"),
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
        Ok(Desc::File(OpenFile {
            file: FileRef::Sim(n),
            read: o.read,
            write: o.write,
            dirty: false,
            failed: self.unseen(n),
            snapshot: None,
        }))
    }

    /// `op_mkdirat(dir, path)`, `op_removeat(dir, path)`: the entry checks first.
    pub(super) fn fs_entry_op(
        &mut self,
        op: DeviceOp,
        args: &[Value<'p>],
    ) -> R<Result<Value<'p>, i64>> {
        let path = self.path_arg(&args[1])?;
        let dir = self.dir_arg(&args[0])?;
        let res = (|| {
            let s = split(&path)?;
            if dots(s.last) {
                return Err(EINVAL);
            }
            match (dir?, op) {
                (DirRef::Sim(d), DeviceOp::Mkdirat) => self.sim_mkdir(d, &s),
                (DirRef::Sim(d), _) => self.sim_remove(d, &s),
                (DirRef::Host(root), DeviceOp::Mkdirat) => host_mkdir(&root, &s),
                (DirRef::Host(root), _) => host_remove(&root, &s),
            }
        })();
        Ok(res.map(|()| Value::Unit))
    }

    fn sim_mkdir(&mut self, dir: usize, s: &Split<'_>) -> Result<(), i64> {
        let p = self.parent(dir, s)?;
        if self.names_of(p)?.is_some_and(|m| m.contains_key(s.last)) {
            return Err(EEXIST);
        }
        if !self.linked(p) {
            return Err(ENOENT);
        }
        let meta = self.new_meta();
        let n = self.files.push(FsNode::Dir {
            names: BTreeMap::new(),
            parent: p,
            linked: true,
            host: None,
            failed: false,
            meta,
        });
        if let FsNode::Dir { names, .. } = &mut self.files[p] {
            names.insert(s.last.to_vec(), n);
        }
        self.stamp(p);
        self.note_names(vec![(p, s.last.to_vec(), None)], None);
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
        self.note_names(vec![(p, s.last.to_vec(), Some(n))], None);
        self.unlink(p, s.last);
        self.stamp_status(n);
        self.stamp(p);
        Ok(())
    }

    /// `op_renameat(dir, from, to)`.
    pub(super) fn fs_rename(&mut self, args: &[Value<'p>]) -> R<Result<Value<'p>, i64>> {
        let from = self.path_arg(&args[1])?;
        let to = self.path_arg(&args[2])?;
        let dir = self.dir_arg(&args[0])?;
        let res = (|| {
            let (f, t) = (split(&from)?, split(&to)?);
            if dots(f.last) || dots(t.last) {
                return Err(EINVAL);
            }
            match dir? {
                DirRef::Sim(d) => self.sim_rename(d, &f, &t),
                DirRef::Host(root) => host_rename(&root, &f, &t),
            }
        })();
        Ok(res.map(|()| Value::Unit))
    }

    fn sim_rename(&mut self, dir: usize, f: &Split<'_>, t: &Split<'_>) -> Result<(), i64> {
        let fp = self.parent(dir, f)?;
        let Some(&n) = self.names_of(fp)?.and_then(|m| m.get(f.last)) else {
            return Err(ENOENT);
        };
        let tp = self.parent(dir, t)?;
        let is_dir = matches!(self.files[n], FsNode::Dir { .. });
        if !is_dir && (f.slash || t.slash) {
            return Err(ENOTDIR);
        }
        if is_dir {
            // A directory may not move beneath itself.
            let mut up = tp;
            loop {
                if up == n {
                    return Err(EINVAL);
                }
                match &self.files[up] {
                    FsNode::Dir { parent, .. } if *parent != up => up = *parent,
                    _ => break,
                }
            }
        }
        let held = self.names_of(tp)?.and_then(|m| m.get(t.last)).copied();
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
        let was = match &self.files[n] {
            FsNode::Dir { parent, .. } => Some((n, *parent)),
            FsNode::File { .. } | FsNode::Link { .. } => None,
        };
        let edits = vec![(fp, f.last.to_vec(), Some(n)), (tp, t.last.to_vec(), held)];
        self.note_names(edits, was);
        if let Some(old) = held {
            self.unlink(tp, t.last);
            self.stamp_status(old);
        }
        if let FsNode::Dir { names, .. } = &mut self.files[fp] {
            names.remove(f.last);
        }
        if let FsNode::Dir { names, .. } = &mut self.files[tp] {
            names.insert(t.last.to_vec(), n);
        }
        if let FsNode::Dir { parent, .. } = &mut self.files[n] {
            *parent = tp;
        }
        self.stamp_status(n);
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
            Desc::Listener(_) | Desc::Conn(_) => Err(ESPIPE),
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
        let node = match &mut self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => {
                let r = h
                    .seek(SeekFrom::Start(off as u64))
                    .and_then(|_| h.write(src))
                    .map_err(|e| errno(&e));
                self.wrote(f, r.is_ok());
                return Ok(r);
            }
            Desc::File(OpenFile {
                file: FileRef::Sim(node),
                ..
            }) => *node,
            _ => return Ok(Err(ESPIPE)),
        };
        if n > 0 && off + n > MAX_FILE_BYTES {
            return Err(Stop::Limit(Limit::Memory));
        }
        let len = match &self.files[node] {
            FsNode::File { bytes, .. } => bytes.len(),
            FsNode::Dir { .. } | FsNode::Link { .. } => return Ok(Err(EBADF)),
        };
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

    /// Closes file descriptor `of`: one written through since its last successful sync first
    /// syncs its file's data (decision 4508: a close after a sync with nothing written since
    /// makes no second `fdatasync`); a simulated file nothing holds open, no directory names and
    /// no unsynced name change could link again gives its bytes back. `op_close` answers the
    /// error a host file's data met on its way to the device (decisions 4137, 4155).
    pub(super) fn close_file(&mut self, of: OpenFile) -> Result<(), i64> {
        if let Some(o) = of.snapshot {
            self.end_storage(o, Monitor::BorrowLiveness);
        }
        match of.file {
            FileRef::Sim(n) => {
                let mut freed = 0;
                if let FsNode::File {
                    bytes,
                    linked,
                    opens,
                    unsynced,
                    ..
                } = &mut self.files[n]
                {
                    if of.dirty {
                        synced(bytes, unsynced);
                    }
                    *opens -= 1;
                    if *opens == 0 && !*linked {
                        freed = bytes.len();
                    }
                }
                self.mem -= freed;
                self.reclaim_file(n);
                Ok(())
            }
            FileRef::Host(h) if of.dirty => h.sync_data().map_err(|e| errno(&e)),
            FileRef::Host(_) => Ok(()),
        }
    }

    /// `op_sync(f)` (systems.md §21.14): what was written to `f`'s file is durable, so a crash
    /// no longer takes it back. For a directory, every name change of an entry of it is, with
    /// every earlier one those depend on: each that changed an entry of a directory a durable
    /// one changed (a host directory is synced). A socket is `EINVAL`, as `fdatasync` answers.
    /// A descriptor owing a failed sync's error answers `EIO` once and changes nothing else, as
    /// Linux reports a writeback error once to each open file description (errseq).
    pub(super) fn fs_sync(&mut self, v: &Value<'p>) -> R<Result<Value<'p>, i64>> {
        let f = self.fd_of(v)?;
        if let Some(n) = self.fds[f].owes() {
            self.fds[f].set_owes(false);
            self.set_failed(n, false);
            return Ok(Err(EIO));
        }
        if let &Desc::Dir { node, .. } = &self.fds[f] {
            self.names_synced(node);
            return Ok(Ok(Value::Unit));
        }
        let res = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            }) => {
                if let FsNode::File {
                    bytes, unsynced, ..
                } = &mut self.files[*n]
                {
                    synced(bytes, unsynced);
                }
                Ok(())
            }
            Desc::File(OpenFile {
                file: FileRef::Host(h),
                ..
            }) => h.sync_data().map_err(|e| errno(&e)),
            Desc::Dir { .. } => unreachable!("a directory is synced above"),
            Desc::HostDir(p) => std::fs::File::open(p)
                .and_then(|d| d.sync_all())
                .map_err(|e| errno(&e)),
            Desc::Listener(_) | Desc::Conn(_) => Err(EINVAL),
            Desc::Closed => return ill("a sync of a closed descriptor"),
        };
        if res.is_ok()
            && let Desc::File(of) = &mut self.fds[f]
        {
            of.dirty = false;
        }
        Ok(res.map(|()| Value::Unit))
    }

    /// Notes that a write through file descriptor `f` changed its file when `changed`: its
    /// close syncs (decision 4508).
    fn wrote(&mut self, f: usize, changed: bool) {
        if changed && let Desc::File(of) = &mut self.fds[f] {
            of.dirty = true;
        }
    }

    /// A sync of directory `d`: the name changes of its entries become durable, and so does
    /// each earlier one that changed an entry of a directory a durable one changed, newest
    /// first, so what stays unsynced is never something a durable change depends on. A doomed
    /// change stays: a failed sync left it, and no sync makes it durable.
    fn names_synced(&mut self, d: usize) {
        let mut dirs = vec![d];
        let mut durable = vec![false; self.names_unsynced.len()];
        for (i, c) in self.names_unsynced.iter().enumerate().rev() {
            if !c.doomed && c.shares(&dirs) {
                durable[i] = true;
                dirs.extend(c.edits.iter().map(|e| e.0));
            }
        }
        let (done, left) = split_by(std::mem::take(&mut self.names_unsynced), &durable);
        self.names_unsynced = left;
        self.names_durable(done);
    }

    /// Which unsynced name changes are process `who`'s item (-1: every process's): those its
    /// ops made (`by`), with each change sharing a directory with one in it, earlier or later,
    /// whoever made it, so taking the item back or making it durable leaves no change outside
    /// it on a state the item changed (R-Device clause 13).
    fn item_names(&self, who: i64) -> Vec<bool> {
        let cs = &self.names_unsynced;
        let mut mine: Vec<bool> = cs.iter().map(|c| who == -1 || c.by == who).collect();
        let mut grew = true;
        while grew {
            grew = false;
            let dirs: Vec<usize> = (cs.iter().zip(&mine))
                .filter(|(_, m)| **m)
                .flat_map(|(c, _)| c.edits.iter().map(|e| e.0))
                .collect();
            for (c, m) in cs.iter().zip(mine.iter_mut()) {
                if !*m && c.shares(&dirs) {
                    *m = true;
                    grew = true;
                }
            }
        }
        mine
    }

    /// The first linked file, in the tree's order, holding an unsynced write process `who`'s op
    /// made (-1: any): `who`'s next item after its names.
    fn file_of(&self, who: i64) -> Option<usize> {
        (self.files.iter()).position(|x| match x {
            FsNode::File {
                linked: true,
                unsynced,
                ..
            } => unsynced.iter().any(|w| who == -1 || w.by == who),
            _ => false,
        })
    }

    /// `disk_unsynced[lb](who)` (R-Device clause 13): in how many ways a crash of process `who`
    /// (-1: the whole machine) can leave its first item holding what no sync made durable, 0
    /// when it has none. Its items: its unsynced name changes (`item_names`), one item, then each
    /// linked file holding an unsynced write of its, in the tree's order, with every unsynced
    /// write of the file whoever made it; the ways: `names_outcomes`, `file_outcomes`.
    pub(super) fn disk_unsynced(&self, who: i64) -> i64 {
        let mine = self.item_names(who);
        if mine.contains(&true) {
            let cs = self.names_unsynced.iter().zip(&mine).filter(|(_, m)| **m);
            names_outcomes(cs.map(|(c, _)| c))
        } else if let Some(n) = self.file_of(who)
            && let FsNode::File { unsynced, .. } = &self.files[n]
        {
            file_outcomes(unsynced)
        } else {
            0
        }
    }

    /// `disk_settle[lb](who, how)` (R-Device clause 13): the first item `disk_unsynced(who)`
    /// describes, the name changes before any file, is left as a crash with outcome `how` leaves
    /// it, and durable; `disk_unsynced(who)` of what is left.
    pub(super) fn disk_settle(&mut self, who: i64, how: i64) -> i64 {
        let how = Settle::of(how);
        let mine = self.item_names(who);
        if mine.contains(&true) {
            let (cs, rest) = split_by(std::mem::take(&mut self.names_unsynced), &mine);
            self.names_unsynced = rest;
            // The crash takes the error a failed sync of a directory they changed left from the
            // node, so a later open owes none; each description open at the failure still does.
            for d in cs.iter().flat_map(|c| c.edits.iter().map(|e| e.0)) {
                self.set_failed(d, false);
            }
            let last = cs.iter().rposition(|c| !c.doomed);
            let lost: Vec<bool> = (0..cs.len())
                .map(|i| match how {
                    Settle::Lost => true,
                    Settle::Kept => cs[i].doomed,
                    Settle::Torn(_) => cs[i].doomed || Some(i) == last,
                })
                .collect();
            if self.notes.is_some() {
                let lines = (cs.iter().zip(&lost))
                    .map(|(c, &l)| match (l, c.doomed) {
                        (true, true) => format!("lost: {} (its sync failed)", self.change_text(c)),
                        (true, false) => format!("lost: {}", self.change_text(c)),
                        (false, _) => format!("kept: {}", self.change_text(c)),
                    })
                    .collect();
                self.note_disk(lines);
            }
            let (gone, kept) = split_by(cs, &lost);
            // The lost taken back first, so no node they link again is reclaimed.
            self.undo_names(gone);
            self.names_durable(kept);
        } else if let Some(n) = self.file_of(who) {
            if self.notes.is_some() {
                let lines = self.settle_text(n, how);
                self.note_disk(lines);
            }
            self.settle_file(n, how);
            self.set_failed(n, false);
        }
        self.disk_unsynced(who)
    }

    /// `disk_lose[lb](f, how)` (R-Device clause 13): what a failed sync of `f` was to make
    /// durable, a simulated file's unsynced writes or a simulated directory's unsynced name
    /// changes with every later one that changed an entry of a directory one of them changed,
    /// is doomed (`how` 0 or less: still read, but no sync makes it durable until a later name
    /// change revives a directory's (`note_names`), and every crash takes it back) or taken back now
    /// (`how` 1 or more: as if evicted, as a crash's lost outcome takes it), and `f`'s node and
    /// every open description of it owe the error (`mark_failed`). 1 if there was any, else 0
    /// (a host descriptor or a socket has none).
    pub(super) fn disk_lose(&mut self, v: &Value<'p>, how: i64) -> R<i64> {
        let f = self.fd_of(v)?;
        let at = match &self.fds[f] {
            Desc::File(OpenFile {
                file: FileRef::Sim(n),
                ..
            }) => Ok(*n),
            Desc::Dir { node, .. } => Err(*node),
            _ => return Ok(0),
        };
        let label = if how <= 0 { "not durable" } else { "lost" };
        Ok(match at {
            Ok(n) => {
                let any =
                    matches!(&self.files[n], FsNode::File { unsynced, .. } if !unsynced.is_empty());
                if any && self.notes.is_some() {
                    let lines = self.writes_text(n, label);
                    self.note_disk(lines);
                }
                if how > 0 {
                    self.settle_file(n, Settle::Lost);
                } else if let FsNode::File { unsynced, .. } = &mut self.files[n] {
                    unsynced.iter_mut().for_each(|w| w.doomed = true);
                }
                self.mark_failed(n);
                i64::from(any)
            }
            Err(d) => {
                let mut dirs = vec![d];
                let mut lost = vec![false; self.names_unsynced.len()];
                for (i, c) in self.names_unsynced.iter().enumerate() {
                    if c.shares(&dirs) {
                        lost[i] = true;
                        dirs.extend(c.edits.iter().map(|e| e.0));
                    }
                }
                let any = lost.contains(&true);
                if any && self.notes.is_some() {
                    let lines = (self.names_unsynced.iter().zip(&lost))
                        .filter(|(_, l)| **l)
                        .map(|(c, _)| format!("{label}: {}", self.change_text(c)))
                        .collect();
                    self.note_disk(lines);
                }
                if how > 0 {
                    let (gone, left) = split_by(std::mem::take(&mut self.names_unsynced), &lost);
                    self.names_unsynced = left;
                    self.undo_names(gone);
                } else {
                    for (c, _) in (self.names_unsynced.iter_mut().zip(&lost)).filter(|(_, l)| **l) {
                        c.doomed = true;
                    }
                }
                self.mark_failed(d);
                i64::from(any)
            }
        })
    }

    /// Marks simulated node `n`, and every open description of it, as owing a failed sync's
    /// error, which Linux's errseq reports once to each (decision 5415).
    fn mark_failed(&mut self, n: usize) {
        self.set_failed(n, true);
        let open: Vec<usize> = (self.fds.iter().enumerate())
            .filter(|(_, d)| {
                matches!(d, Desc::Dir { node, .. } if *node == n)
                    || matches!(d, Desc::File(OpenFile { file: FileRef::Sim(m), .. }) if *m == n)
            })
            .map(|(i, _)| i)
            .collect();
        for i in open {
            self.fds[i].set_owes(true);
        }
    }

    /// Sets whether simulated node `n` holds an error no description has reported, writing it
    /// only when that changes it.
    fn set_failed(&mut self, n: usize, to: bool) {
        if let FsNode::File { failed, .. } | FsNode::Dir { failed, .. } = &self.files[n]
            && *failed != to
            && let FsNode::File { failed, .. } | FsNode::Dir { failed, .. } = &mut self.files[n]
        {
            *failed = to;
        }
    }

    /// Leaves file `n`'s unsynced writes as a crash with outcome `how` leaves them, and makes
    /// the file synced.
    fn settle_file(&mut self, n: usize, how: Settle) {
        let FsNode::File {
            bytes, unsynced, ..
        } = &mut self.files[n]
        else {
            return;
        };
        let writes = std::mem::take(unsynced);
        let was = bytes.len();
        settle_writes(bytes, &writes, how);
        self.mem = self.mem - was + bytes.len();
    }

    /// The path of directory `d` from the simulated tree's root, `/` after each component;
    /// empty for the root.
    fn dir_path(&self, d: usize) -> String {
        let mut parts = Vec::new();
        let mut at = d;
        while let FsNode::Dir { parent, .. } = &self.files[at]
            && *parent != at
            && let FsNode::Dir { names, .. } = &self.files[*parent]
            && let Some((name, _)) = names.iter().find(|(_, x)| **x == at)
        {
            parts.push(String::from_utf8_lossy(name).into_owned());
            at = *parent;
        }
        parts.iter().rev().map(|p| format!("{p}/")).collect()
    }

    /// Entry `name` of directory `d`, as a path from the root.
    fn entry_path(&self, d: usize, name: &[u8]) -> String {
        format!("{}{}", self.dir_path(d), String::from_utf8_lossy(name))
    }

    /// A path from the root of linked file `n`.
    fn file_path(&self, n: usize) -> String {
        (self.files.iter().enumerate())
            .find_map(|(d, x)| match x {
                FsNode::Dir { names, .. } => (names.iter())
                    .find(|(_, y)| **y == n)
                    .map(|(name, _)| self.entry_path(d, name)),
                _ => None,
            })
            .unwrap_or_else(|| "a removed file".into())
    }

    /// `the creation of disk0/log`, `the rename of disk0/tmp to disk0/data`: name change `c`,
    /// read before anything takes it back.
    fn change_text(&self, c: &NameChange) -> String {
        match c.edits.as_slice() {
            [(fd, from, _), (td, to, _)] => format!(
                "the rename of {} to {}",
                self.entry_path(*fd, from),
                self.entry_path(*td, to)
            ),
            [(d, name, old)] => {
                let p = self.entry_path(*d, name);
                let now = match &self.files[*d] {
                    FsNode::Dir { names, .. } => names.get(name).copied(),
                    _ => None,
                };
                match (old, now) {
                    (None, Some(x)) if matches!(self.files[x], FsNode::Dir { .. }) => {
                        format!("the creation of directory {p}")
                    }
                    (None, _) => format!("the creation of {p}"),
                    (Some(_), None) => format!("the removal of {p}"),
                    (Some(_), Some(_)) => format!("the replacement of {p}"),
                }
            }
            _ => "a change of names".into(),
        }
    }

    /// `12 bytes written at 0 to disk0/log`: write `w` to file `n`.
    fn write_text(&self, n: usize, w: &Unsynced) -> String {
        let s = if w.len == 1 { "" } else { "s" };
        format!(
            "{} byte{s} written at {} to {}",
            w.len,
            w.off,
            self.file_path(n)
        )
    }

    /// Each unsynced write of file `n`, oldest first, after `label`.
    fn writes_text(&self, n: usize, label: &str) -> Vec<String> {
        let FsNode::File { unsynced, .. } = &self.files[n] else {
            return Vec::new();
        };
        (unsynced.iter())
            .map(|w| format!("{label}: {}", self.write_text(n, w)))
            .collect()
    }

    /// What a crash with outcome `how` does to each unsynced write of file `n`, oldest first.
    fn settle_text(&self, n: usize, how: Settle) -> Vec<String> {
        let FsNode::File { unsynced, .. } = &self.files[n] else {
            return Vec::new();
        };
        let last = unsynced.iter().rposition(|w| !w.doomed);
        (unsynced.iter().enumerate())
            .map(|(i, w)| {
                let t = self.write_text(n, w);
                let (h, rest) = (w.len / 2, w.len - w.len / 2);
                match how {
                    _ if w.doomed => format!("lost: {t} (its sync failed)"),
                    Settle::Lost => format!("lost: {t}"),
                    Settle::Torn(tear) if Some(i) == last => match tear {
                        Tear::Prefix if h == 0 => format!("lost: {t}"),
                        Tear::Prefix => format!("torn: {t}: the first {h} on the disk"),
                        Tear::NoHead => {
                            format!("torn: {t}: the last {rest} on the disk, the first {h} not")
                        }
                        Tear::NoTail => format!(
                            "torn: {t}: the first {h} on the disk, the last {rest} not, the file as long as if they were"
                        ),
                    },
                    Settle::Kept | Settle::Torn(_) => format!("kept: {t}"),
                }
            })
            .collect()
    }
}

/// In how many ways a crash can leave unsynced name changes `cs`, a doomed one always taken
/// back: lost or kept, and with two or more not doomed the last taken back (torn).
fn names_outcomes<'c>(cs: impl Iterator<Item = &'c NameChange>) -> i64 {
    match cs.filter(|c| !c.doomed).count() {
        0 => 1,
        1 => 2,
        _ => 3,
    }
}

/// In how many ways a crash can leave a file's unsynced writes `ws`, a doomed one always taken
/// back, as `Settle::of` numbers them: lost (only that when every write is doomed), kept, and
/// the last write not doomed torn to its first half, to its second half, and, when it grew the
/// file, to its first half at full length. A write of one byte does not tear: its only torn
/// outcome takes it back whole, none when it is the only write not doomed.
fn file_outcomes(ws: &[Unsynced]) -> i64 {
    let mut live = ws.iter().filter(|w| !w.doomed);
    let Some(last) = live.next_back() else {
        return 1;
    };
    if last.len <= 1 {
        // One byte does not tear: torn takes it back whole, which is lost when it is alone.
        if live.next().is_none() { 2 } else { 3 }
    } else if last.off + last.len > last.before {
        5
    } else {
        // A write that grew no file: its third tear is its first.
        4
    }
}

/// Leaves `writes`, the unsynced writes of a file now holding `bytes`, oldest first, as a crash
/// with outcome `how` leaves them: each write taken back or put on the disk again, as it was
/// when written, oldest first. A write that is not doomed and older than every write that is,
/// and than a torn one, stays as it is.
fn settle_writes(bytes: &mut Vec<u8>, writes: &[Unsynced], how: Settle) {
    let last = writes.iter().rposition(|w| !w.doomed);
    let whole = |i: usize| !writes[i].doomed && (Some(i) != last || how == Settle::Kept);
    // The oldest write not kept whole: every older one stays as it is.
    let from = if how == Settle::Lost {
        Some(0)
    } else {
        (0..writes.len()).find(|&i| !whole(i))
    };
    let Some(from) = from else {
        return;
    };
    let mut data = Vec::with_capacity(writes.len() - from);
    for w in writes[from..].iter().rev() {
        let keep = how != Settle::Lost && !w.doomed;
        data.push(keep.then(|| bytes[w.off..w.off + w.len].to_vec()));
        w.undo(bytes);
    }
    for (i, d) in (from..writes.len()).zip(data.into_iter().rev()) {
        let (Some(d), w) = (d, &writes[i]) else {
            continue;
        };
        let h = w.len / 2;
        match how {
            Settle::Torn(tear) if Some(i) == last => match tear {
                Tear::Prefix => put(bytes, w.off, &d[..h]),
                Tear::NoHead => {
                    grow(bytes, w.off + w.len);
                    put(bytes, w.off + h, &d[h..]);
                }
                Tear::NoTail => {
                    grow(bytes, w.off + w.len);
                    put(bytes, w.off, &d[..h]);
                }
            },
            _ => put(bytes, w.off, &d),
        }
    }
}

/// `bytes` grown with zeros to at least `len`.
fn grow(bytes: &mut Vec<u8>, len: usize) {
    if bytes.len() < len {
        bytes.resize(len, 0);
    }
}

/// `d` written into `bytes` at `off`, growing it with zeros as a write past the end does; an
/// empty `d` changes nothing.
fn put(bytes: &mut Vec<u8>, off: usize, d: &[u8]) {
    if !d.is_empty() {
        grow(bytes, off + d.len());
        bytes[off..off + d.len()].copy_from_slice(d);
    }
}

/// A sync of a file holding `bytes` that answers `Ok`: its unsynced writes are durable, but
/// for those a failed sync doomed, which stay unsynced as one doomed write taking the file back
/// to what the disk holds (`settle_writes` keeping every other), by the oldest one's process.
fn synced(bytes: &[u8], unsynced: &mut Vec<Unsynced>) {
    let Some(by) = unsynced.iter().find(|w| w.doomed).map(|w| w.by) else {
        unsynced.clear();
        return;
    };
    let mut disk = bytes.to_vec();
    settle_writes(&mut disk, unsynced, Settle::Kept);
    unsynced.clear();
    let off = (disk.iter().zip(bytes))
        .position(|(a, b)| a != b)
        .unwrap_or(disk.len());
    if off < bytes.len() {
        unsynced.push(Unsynced {
            off,
            len: bytes.len() - off,
            before: disk.len(),
            old: disk[off..].to_vec(),
            doomed: true,
            by,
        });
    }
}

/// `cs` split by `marked`, each part in order: the marked ones, then the rest.
fn split_by(cs: Vec<NameChange>, marked: &[bool]) -> (Vec<NameChange>, Vec<NameChange>) {
    let (mut yes, mut no) = (Vec::new(), Vec::new());
    for (c, &m) in cs.into_iter().zip(marked) {
        if m { yes.push(c) } else { no.push(c) }
    }
    (yes, no)
}

impl Unsynced {
    /// Takes the write back from `bytes`, which no later write still changes: the bytes it
    /// overwrote return and the file is cut to its length before it.
    fn undo(&self, bytes: &mut Vec<u8>) {
        bytes[self.off..self.off + self.old.len()].copy_from_slice(&self.old);
        bytes.truncate(self.before);
    }
}

fn host_open(root: &Path, s: &Split<'_>, o: Open) -> Result<Desc, i64> {
    if o.create && s.slash {
        // `sim_open`'s rule: `EISDIR` once the directory is reached.
        return match std::fs::metadata(beneath(root, &s.lead, true)?) {
            Ok(m) if m.is_dir() => Err(EISDIR),
            Ok(_) => Err(ENOTDIR),
            Err(e) => Err(errno(&e)),
        };
    }
    let mut all = s.lead.clone();
    all.push(s.last);
    let base = beneath(root, &all, true)?;
    let p = with_slash(base.clone(), s.slash);
    match std::fs::metadata(&p) {
        Ok(_) if o.create && o.excl => Err(EEXIST),
        Ok(m) if m.is_dir() && (o.write || o.map) => Err(EISDIR),
        Ok(m) if m.is_dir() => Ok(Desc::HostDir(base)),
        Ok(_) if o.dir => Err(ENOTDIR),
        Ok(_) => host_file(&p, o),
        Err(e) if errno(&e) != ENOENT => Err(errno(&e)),
        Err(_) if !o.create => Err(ENOENT),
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
        opts.mode(0o644);
        // A FIFO with no writer blocks an open, as natively (rt_dev.c `fs_open`); a regular file
        // ignores `O_NONBLOCK`.
        if o.map {
            opts.custom_flags(O_NONBLOCK);
        }
    }
    let file = opts.open(p).map_err(|e| errno(&e))?;
    // A truncation counts as a write: its close syncs it, as natively.
    Ok(Desc::File(OpenFile {
        file: FileRef::Host(file),
        read: o.read,
        write: o.write,
        dirty: o.trunc,
        failed: false,
        snapshot: None,
    }))
}

/// The host path of entry `s`'s last component, its leading components resolved beneath `root`.
fn host_entry(root: &Path, s: &Split<'_>) -> Result<PathBuf, i64> {
    let mut p = beneath(root, &s.lead, true)?;
    p.push(os_path(s.last));
    Ok(with_slash(p, s.slash))
}

fn host_mkdir(root: &Path, s: &Split<'_>) -> Result<(), i64> {
    let p = host_entry(root, s)?;
    dir_builder().create(&p).map_err(|e| errno(&e))
}

/// A directory's mode is `0755` under the umask, as natively (decision 4131).
fn dir_builder() -> std::fs::DirBuilder {
    #[cfg_attr(not(unix), allow(unused_mut))]
    let mut b = std::fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut b, 0o755);
    b
}

fn host_remove(root: &Path, s: &Split<'_>) -> Result<(), i64> {
    let p = host_entry(root, s)?;
    let m = std::fs::symlink_metadata(&p).map_err(|e| errno(&e))?;
    let r = if m.is_dir() {
        std::fs::remove_dir(&p)
    } else {
        std::fs::remove_file(&p)
    };
    r.map_err(|e| errno(&e))
}

fn host_rename(root: &Path, f: &Split<'_>, t: &Split<'_>) -> Result<(), i64> {
    let (from, to) = (host_entry(root, f)?, host_entry(root, t)?);
    std::fs::rename(from, to).map_err(|e| errno(&e))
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
