//! Where weir keeps its files on disk (decision 561): a private scratch directory per use
//! (a clang invocation of `weir build`), and the per-user cache of compiled runtime objects,
//! which also holds the copy of std's sources the LSP names (decision 1530) and the entries the
//! layers above keep (`crate::kept`: checks, build products, test outcomes), each a sealed file
//! whose prefix names its kind. Nothing is written into a directory another user could have made
//! or can write in.
#![expect(
    clippy::disallowed_methods,
    reason = "the native backend's disk (`weir build`, the LSP's std); the engine's `llvm` \
              command emits its IR in memory"
)]

use std::fs;
use std::hash::{BuildHasher, DefaultHasher, Hash, Hasher, RandomState};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Once;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use crate::sha256::Sha256;

/// A scratch or cache file that could not be made, read or trusted; the message names the path.
#[derive(Debug)]
pub struct Error(pub String);

/// A scratch directory a killed build left is removed by a later build once it is this old.
const STALE_SCRATCH: Duration = Duration::from_secs(24 * 3600);
/// A kept file unused this long is removed by the next `tidy`.
const STALE_OBJECT: Duration = Duration::from_secs(30 * 24 * 3600);
/// Names tried before `Scratch::new` gives up on a parent full of collisions.
const SCRATCH_TRIES: usize = 16;

/// An I/O failure: what was being done, on which path, and why.
pub(crate) fn io_err(what: &str, path: &Path, e: io::Error) -> Error {
    Error(format!("{what} {}: {e}", path.display()))
}

/// A directory only this process writes in, made fresh under a parent as `mkdtemp` makes one:
/// `weir-<what>-<pid>-<random>`, by `create_dir` (which fails when the name exists, so a directory
/// or symlink someone planted is never entered) with mode 0700. Removed on drop, panics included;
/// one a killed build left is removed by a later build's sweep.
pub(crate) struct Scratch {
    path: PathBuf,
    /// The uid the directory was created with: the uid this process makes files as.
    owner: Option<u32>,
}

impl Scratch {
    /// A scratch directory under the system temp directory, which is swept of stale scratch
    /// directories once per process.
    pub(crate) fn in_temp(what: &str) -> Result<Scratch, Error> {
        static SWEPT: Once = Once::new();
        let tmp = Scratch::new(&std::env::temp_dir(), what)?;
        SWEPT.call_once(|| sweep(&std::env::temp_dir(), tmp.owner, false));
        Ok(tmp)
    }

    pub(crate) fn new(parent: &Path, what: &str) -> Result<Scratch, Error> {
        let pid = std::process::id();
        let mut last = None;
        for _ in 0..SCRATCH_TRIES {
            let path = parent.join(format!("weir-{what}-{pid}-{:016x}", random()));
            match dir_builder(false).create(&path) {
                Ok(()) => {
                    let m = fs::symlink_metadata(&path)
                        .map_err(|e| io_err("cannot inspect", &path, e))?;
                    return Ok(Scratch {
                        owner: owner_of(&m),
                        path,
                    });
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => last = Some(e),
                Err(e) => return Err(io_err("cannot create a scratch directory in", parent, e)),
            }
        }
        let e = last.expect("a collision was recorded");
        Err(io_err("cannot create a scratch directory in", parent, e))
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn owner(&self) -> Option<u32> {
        self.owner
    }

    /// A new file `name` in the directory holding `contents`. Opened with `create_new`
    /// (`O_CREAT | O_EXCL`), so it never follows or truncates anything already there.
    pub(crate) fn write(&self, name: &str, contents: &[u8]) -> Result<PathBuf, Error> {
        let p = self.path.join(name);
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&p)
            .and_then(|mut f| f.write_all(contents))
            .map_err(|e| io_err("cannot write", &p, e))?;
        Ok(p)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// The per-user cache: `$XDG_CACHE_HOME/weir`, else `$HOME/.cache/weir`, else `weir-<uid>` in the
/// system temp directory (a relative or empty variable is ignored, as the XDG base directory
/// specification says). Created with mode 0700, and used only when it is a directory, not a
/// symlink, owned by `owner` (the uid this process creates files as) and not writable by its
/// group or others: an object in it is linked into every program built.
pub(crate) fn cache_dir(owner: Option<u32>) -> Result<PathBuf, Error> {
    let abs = |var: &str| {
        std::env::var_os(var)
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
    };
    let dir = match (abs("XDG_CACHE_HOME"), abs("HOME")) {
        (Some(c), _) => c.join("weir"),
        (None, Some(h)) => h.join(".cache").join("weir"),
        (None, None) => std::env::temp_dir().join(match owner {
            Some(uid) => format!("weir-{uid}"),
            None => "weir-cache".to_string(),
        }),
    };
    (dir_builder(true).create(&dir))
        .map_err(|e| io_err("cannot create the per-user cache", &dir, e))?;
    let m = fs::symlink_metadata(&dir).map_err(|e| io_err("cannot inspect", &dir, e))?;
    let refused = if !m.is_dir() {
        Some("it is not a directory".to_string())
    } else if owner_of(&m) != owner {
        Some(format!(
            "it is owned by uid {}, not by this user",
            owner_of(&m).map_or("?".into(), |u| u.to_string())
        ))
    } else if shared_write(&m) {
        Some("its group or other users may write in it".to_string())
    } else {
        None
    };
    match refused {
        Some(why) => Err(Error(format!(
            "refusing the per-user cache {}: {why}; remove it, or point XDG_CACHE_HOME at \
             a directory only you can write in",
            dir.display()
        ))),
        None => Ok(dir),
    }
}

/// Unit `unit`'s object for `key` in cache `dir`, when the cache holds one intact. The index file
/// `<unit>-<key>.ref` names the object by the hash of its bytes, `<unit>-<hash>.o`, and the object
/// is used only when its bytes still hash to that name: a torn or altered object is compiled
/// again, never linked. (The hash checks integrity; `cache_dir`'s ownership check is what keeps
/// other users out.) A hit refreshes both files' modification times, which eviction reads.
pub(crate) fn cached(dir: &Path, unit: &str, key: &str) -> Option<PathBuf> {
    let idx = dir.join(format!("{unit}-{key}.ref"));
    let sum = fs::read_to_string(&idx).ok()?;
    let sum = sum.strip_prefix(key)?.strip_prefix(':')?;
    if sum.len() != 64 || !sum.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let obj = dir.join(format!("{unit}-{sum}.o"));
    let mut f = fs::File::open(&obj).ok()?;
    let mut bytes = Vec::new();
    f.read_to_end(&mut bytes).ok()?;
    if object_hash(key, &bytes) != sum {
        return None;
    }
    let now = SystemTime::now();
    let _ = f.set_modified(now);
    let _ = fs::File::open(&idx).and_then(|f| f.set_modified(now));
    Some(obj)
}

/// Moves the object clang built at `built` (in `tmp`, a scratch directory inside cache `dir`)
/// into the cache as unit `unit`'s object for `key`, and returns its cached path. The object is
/// renamed into place before its index names it, and each rename within one file system is
/// atomic, so a concurrent build sees either no entry or a whole one. Eviction leaves an object
/// used this last hour, so the path outlives the link it is for.
pub(crate) fn store(
    dir: &Path,
    tmp: &Scratch,
    unit: &str,
    key: &str,
    built: &Path,
) -> Result<PathBuf, Error> {
    let bytes = fs::read(built).map_err(|e| io_err("cannot read", built, e))?;
    let sum = object_hash(key, &bytes);
    let obj = dir.join(format!("{unit}-{sum}.o"));
    fs::rename(built, &obj).map_err(|e| io_err("cannot move the object to", &obj, e))?;
    let part = tmp.write(&format!("{unit}.ref"), format!("{key}:{sum}").as_bytes())?;
    let idx = dir.join(format!("{unit}-{key}.ref"));
    fs::rename(&part, &idx).map_err(|e| io_err("cannot write", &idx, e))?;
    stored(dir, tmp.owner(), Kept::Object, 2);
    Ok(obj)
}

/// A valid object for another input is not a hit, even if its index was copied intact.
fn object_hash(key: &str, bytes: &[u8]) -> String {
    let mut h = crate::sha256::Sha256::default();
    h.update(key.as_bytes());
    h.update(bytes);
    h.hex()
}

/// The name `cached_std` gives its copies and their scratch directories.
const STD: &str = "std";

/// A read-only copy of std's `files` (each a name in the directory and its text) in the
/// per-user cache, as `std-<hash>/` where the hash is of every name and text, so each version of
/// std has its own directory. Written once: a later call, from any process, finds the copy
/// intact (every file a regular file holding its text) and refreshes its modification time,
/// which eviction reads. A copy that is not intact is replaced. The files are written in a
/// scratch directory inside the cache that is renamed into place, so a concurrent writer's
/// reader sees either no copy or a whole one.
pub(crate) fn cached_std(files: &[(&str, &str)]) -> Result<PathBuf, Error> {
    let owner = Scratch::in_temp(STD)?.owner();
    std_copy(&cache_dir(owner)?, owner, files)
}

/// `cached_std` in cache directory `dir`, its entries made by `owner`.
fn std_copy(dir: &Path, owner: Option<u32>, files: &[(&str, &str)]) -> Result<PathBuf, Error> {
    let mut h = DefaultHasher::new();
    files.hash(&mut h);
    let tree = dir.join(format!("{STD}-{:016x}", h.finish()));
    if tree_intact(&tree, owner, files) {
        let _ = fs::File::open(&tree).and_then(|f| f.set_modified(SystemTime::now()));
        return Ok(tree);
    }
    let tmp = Scratch::new(dir, STD)?;
    for (name, text) in files {
        let p = tmp.write(name, text.as_bytes())?;
        let mut perms = fs::metadata(&p)
            .map_err(|e| io_err("cannot inspect", &p, e))?
            .permissions();
        perms.set_readonly(true);
        fs::set_permissions(&p, perms).map_err(|e| io_err("cannot make read-only", &p, e))?;
    }
    // A concurrent writer's copy may have landed since the check above: as good as this one,
    // so it stays (removing it would pull the files from under the paths that writer handed
    // out). Only a copy still not intact is replaced.
    if fs::rename(tmp.path(), &tree).is_err() && !tree_intact(&tree, owner, files) {
        let _ = fs::remove_dir_all(&tree).or_else(|_| fs::remove_file(&tree));
        if let Err(e) = fs::rename(tmp.path(), &tree)
            && !tree_intact(&tree, owner, files)
        {
            return Err(io_err("cannot move the copy to", &tree, e));
        }
    }
    tidy(dir, owner, Kept::Std);
    Ok(tree)
}

/// Whether `tree` is a directory owned by `owner`, not writable by its group or others, whose
/// `files` are regular files holding their texts.
fn tree_intact(tree: &Path, owner: Option<u32>, files: &[(&str, &str)]) -> bool {
    let ok = fs::symlink_metadata(tree)
        .is_ok_and(|m| m.is_dir() && owner_of(&m) == owner && !shared_write(&m));
    ok && files.iter().all(|(name, text)| {
        let p = tree.join(name);
        fs::symlink_metadata(&p).is_ok_and(|m| m.is_file())
            && fs::read(&p).is_ok_and(|b| b == text.as_bytes())
    })
}

/// A kind of file the cache keeps, each with a bound of its own (decision 16426).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kept {
    /// A clean check (`kept::kept`).
    Check,
    /// A program's certified instance checks, by its declaration environment (`kept::units`).
    Units,
    /// A kept test outcome, or a load's test summary (`kept::outcomes`).
    Test,
    /// A build's generic LLVM IR (`kept::build`).
    Ir,
    /// A build's ordered object keys (`kept::build`).
    Link,
    /// An object or the index naming it (`store`).
    Object,
    /// A copy of std (`cached_std`).
    Std,
}

impl Kept {
    /// What the kind's file names start with, before a key; objects' start with their unit's.
    const fn prefix(self) -> &'static str {
        match self {
            Kept::Check => "check-",
            Kept::Units => "units-",
            Kept::Test => "test-",
            Kept::Ir => "llvm-",
            Kept::Link => "link-",
            Kept::Object => "",
            Kept::Std => "std-",
        }
    }

    /// The kind of the cache's file `name`; `None` for one weir does not name so.
    fn of(name: &str) -> Option<Kept> {
        if name.ends_with(".o") || name.ends_with(".ref") {
            return Some(Kept::Object);
        }
        if name.strip_prefix(Kept::Std.prefix()).is_some_and(hex16) {
            return Some(Kept::Std);
        }
        [Kept::Check, Kept::Units, Kept::Test, Kept::Ir, Kept::Link]
            .into_iter()
            .find(|k| {
                name.strip_prefix(k.prefix())
                    .is_some_and(|k| k.len() == 64 && k.bytes().all(|b| b.is_ascii_hexdigit()))
            })
    }

    /// The entry of the kind under `key` in cache `dir`.
    pub(crate) fn path(self, dir: &Path, key: &str) -> PathBuf {
        dir.join(format!("{}{key}", self.prefix()))
    }

    /// The most files of the kind the cache keeps.
    const fn max(self) -> usize {
        match self {
            Kept::Check => 1024,
            Kept::Units => 512,
            Kept::Test => 4096,
            // One dump can be tens of MiB.
            Kept::Ir => 8,
            Kept::Link => 128,
            // An object and its index each.
            Kept::Object => 2 * 4096,
            Kept::Std => 16,
        }
    }

    /// How many files are stored between two scans of the cache for the kind.
    const fn slack(self) -> usize {
        self.max() / 8
    }

    /// How recent a use keeps a file from eviction, past the bound too: a build links objects by
    /// the paths it was given, an editor opens std's files by theirs. An entry is read whole.
    const fn in_use(self) -> Duration {
        match self {
            Kept::Object => Duration::from_secs(3600),
            Kept::Std => Duration::from_secs(24 * 3600),
            _ => Duration::ZERO,
        }
    }
}

/// The scratch directories an entry is written in before its rename.
pub(crate) const SCRATCH: &str = "chk";

/// Where a mutation schema build records the mutants a run reaches: the checker's and the
/// interpreter's code must run under it, so nothing is read or kept unless asked for by name.
const REACH: &str = "WEIR_SCHEMA_REACH";

/// Whether a cache switched by variable `switch` is on: `0` is off, any other value on, and
/// unset is on unless a schema build is recording the mutants a run reaches. A recording's
/// tests share one cache directory, where a hit hides what its check reaches; a test whose
/// directory is its own sets the switch, so the code only a hit runs is recorded too.
pub(crate) fn enabled(switch: &str) -> bool {
    match std::env::var_os(switch) {
        Some(v) => v != "0",
        None => std::env::var_os(REACH).is_none(),
    }
}

/// `bytes` into `h`, after their length, so no two sequences of fields hash alike.
pub(crate) fn field(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

/// `bytes` into `h` as `field` does, told apart from none.
pub(crate) fn maybe(h: &mut Sha256, bytes: Option<&[u8]>) {
    match bytes {
        Some(b) => {
            h.update(&[1]);
            field(h, b);
        }
        None => h.update(&[0]),
    }
}

/// The running weir's GNU build id (`build_id`) from `/proc/self/exe`, which names the running
/// program only when the kernel loaded it as an executable with an interpreter: started as
/// `ld.so ./weir`, it names the loader, which has no `PT_INTERP`, and a static weir has none
/// either, so neither keeps anything.
#[cfg(target_os = "linux")]
pub(crate) fn binary() -> Option<Vec<u8>> {
    build_id(&fs::File::open("/proc/self/exe").ok()?)
}

/// The loaded executable, not its path: an upgrade may already have replaced that path.
#[cfg(target_os = "macos")]
pub(crate) fn binary() -> Option<Vec<u8>> {
    unsafe extern "C" {
        fn _dyld_get_image_header(index: u32) -> *const [u32; 8];
    }
    // SAFETY: image zero is the main executable. Its mach_header_64 and load commands
    // are mapped read-only in its first segment for the lifetime of the process.
    let commands = unsafe {
        let image = _dyld_get_image_header(0);
        let header = image.as_ref()?;
        if header[0] != 0xfeedfacf || header[3] != 2 {
            return None;
        }
        std::slice::from_raw_parts(image.add(1).cast::<u8>(), header[5] as usize)
    };
    macho_uuid(commands).map(Vec::from)
}

#[cfg(any(target_os = "macos", all(test, unix)))]
fn macho_uuid(mut commands: &[u8]) -> Option<&[u8; 16]> {
    const LC_UUID: u32 = 0x1b;
    while let Some(header) = commands.first_chunk::<8>() {
        let (kind, size) = header.split_at(4);
        let size = u32::from_le_bytes(size.try_into().ok()?) as usize;
        let (command, rest) = commands.split_at_checked(size)?;
        let body = command.get(8..)?;
        if kind == LC_UUID.to_le_bytes() {
            return body.try_into().ok();
        }
        commands = rest;
    }
    None
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn binary() -> Option<Vec<u8>> {
    None
}

/// The GNU build id of ELF executable `f` (64-bit, little-endian; the linker's hash of its
/// contents, which tells two builds apart however they were copied), when it has one and
/// names an interpreter (`PT_INTERP`).
#[cfg(any(target_os = "linux", all(test, unix)))]
fn build_id(f: &fs::File) -> Option<Vec<u8>> {
    use std::os::unix::fs::FileExt;
    /// Past this, a program header table or note segment is no linker's.
    const LIMIT: u64 = 1 << 20;
    const PT_INTERP: u64 = 3;
    const PT_NOTE: u64 = 4;
    const NT_GNU_BUILD_ID: u64 = 3;
    let at = |off: u64, len: u64| {
        let mut b = vec![0; usize::try_from(len).ok().filter(|_| len <= LIMIT)?];
        f.read_exact_at(&mut b, off).ok().map(|()| b)
    };
    let word = |b: &[u8], o: usize, n: usize| -> Option<u64> {
        let mut le = [0u8; 8];
        le[..n].copy_from_slice(b.get(o..o + n)?);
        Some(u64::from_le_bytes(le))
    };
    let head = at(0, 64)?;
    if head[..6] != *b"\x7fELF\x02\x01" {
        return None;
    }
    let (phoff, entsize, count) = (
        word(&head, 0x20, 8)?,
        word(&head, 0x36, 2)?,
        word(&head, 0x38, 2)?,
    );
    let table = at(phoff, entsize * count)?;
    let headers = table.chunks_exact(usize::try_from(entsize).ok().filter(|&n| n >= 56)?);
    let kind = |ph: &[u8]| word(ph, 0, 4);
    if !headers.clone().any(|ph| kind(ph) == Some(PT_INTERP)) {
        return None;
    }
    for ph in headers.filter(|ph| kind(ph) == Some(PT_NOTE)) {
        let notes = at(word(ph, 8, 8)?, word(ph, 32, 8)?)?;
        let mut o = 0;
        while o + 12 <= notes.len() {
            let pad = |n: u64| usize::try_from(n.next_multiple_of(4)).ok();
            let (name, desc, kind) = (
                word(&notes, o, 4)?,
                word(&notes, o + 4, 4)?,
                word(&notes, o + 8, 4)?,
            );
            let start = o + 12 + pad(name)?;
            if kind == NT_GNU_BUILD_ID && notes.get(o + 12..o + 16) == Some(b"GNU\0") {
                return notes
                    .get(start..start + usize::try_from(desc).ok()?)
                    .map(<[u8]>::to_vec);
            }
            o = start + pad(desc)?;
        }
    }
    None
}

/// The uid this process makes files as, which owns the cache.
#[cfg(target_os = "linux")]
pub(crate) fn owner() -> Option<u32> {
    use std::os::unix::fs::MetadataExt;
    Some(fs::metadata("/proc/self").ok()?.uid())
}

#[cfg(target_os = "macos")]
pub(crate) fn owner() -> Option<u32> {
    unsafe extern "C" {
        fn geteuid() -> u32;
    }
    // SAFETY: Darwin's geteuid takes no arguments and returns a 32-bit uid_t.
    Some(unsafe { geteuid() })
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn owner() -> Option<u32> {
    None
}

/// The bytes of the entry at `path`, when it can be read; the read refreshes its time, which
/// eviction reads as its use.
pub(crate) fn read_entry(path: &Path) -> Option<Vec<u8>> {
    let bytes = fs::read(path).ok()?;
    let _ = fs::File::open(path).and_then(|f| f.set_modified(SystemTime::now()));
    Some(bytes)
}

/// Writes `bytes` as the entry of `kind` under `key` in cache `dir`: in a scratch directory, then
/// renamed into place, so a reader sees no entry or a whole one. Best effort.
pub(crate) fn write_entry(dir: &Path, kind: Kept, key: &str, bytes: &[u8]) {
    let Ok(tmp) = Scratch::new(dir, SCRATCH) else {
        return;
    };
    if (tmp.write("entry", bytes)).is_ok_and(|p| fs::rename(p, kind.path(dir, key)).is_ok()) {
        stored(dir, tmp.owner(), kind, 1);
    }
}

/// Counts `files` more files of `kind` stored in cache `dir`, made by `owner`, and tidies it once
/// `slack` were stored since the last time. The length of `stored-<kind>` is one more than their
/// number, so a store reads no directory; a cache without that file is tidied at once.
fn stored(dir: &Path, owner: Option<u32>, kind: Kept, files: usize) {
    let log = dir.join(format!("stored-{kind:?}").to_ascii_lowercase());
    if let Ok(mut f) = fs::File::options().append(true).create(true).open(log) {
        let n = f.metadata().map_or(0, |m| m.len());
        if n != 0 && n + files as u64 <= 1 + kind.slack() as u64 {
            let _ = f.write_all(&[0; 2][..files]);
            return;
        }
        // Before the scan, so stores beside it do not scan too.
        let _ = f.set_len(1);
    }
    tidy(dir, owner, kind);
}

/// Sweeps what is stale in cache `dir` and evicts down to `slack` under the bound of `kind`, so
/// the files stored before the next scan stay within it.
fn tidy(dir: &Path, owner: Option<u32>, kind: Kept) {
    sweep(dir, owner, true);
    evict(dir, kind, kind.max() - kind.slack());
}

/// `body` followed by the SHA-256 of it, which `unseal` checks.
pub(crate) fn seal(mut body: Vec<u8>) -> Vec<u8> {
    let mut h = Sha256::default();
    h.update(&body);
    body.extend_from_slice(h.hex().as_bytes());
    body
}

/// What `seal` sealed in `bytes`; `None` for a torn or altered entry.
pub(crate) fn unseal(bytes: &[u8]) -> Option<&[u8]> {
    let (body, sum) = bytes.split_at_checked(bytes.len().checked_sub(64)?)?;
    let mut h = Sha256::default();
    h.update(body);
    (h.hex().as_bytes() == sum).then_some(body)
}

/// Removes the least recently used files of `kind` in `dir` past `max`, but those `in_use`.
fn evict(dir: &Path, kind: Kept, max: usize) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut files: Vec<(SystemTime, PathBuf)> = (rd.flatten())
        .filter(|e| e.file_name().to_str().and_then(Kept::of) == Some(kind))
        .filter_map(|e| Some((e.metadata().ok()?.modified().ok()?, e.path())))
        .collect();
    let excess = files.len().saturating_sub(max);
    if excess == 0 {
        return;
    }
    files.sort_unstable();
    let now = SystemTime::now();
    for (used, p) in &files[..excess] {
        if now.duration_since(*used).unwrap_or_default() < kind.in_use() {
            break;
        }
        let _ = if kind == Kept::Std {
            fs::remove_dir_all(p)
        } else {
            fs::remove_file(p)
        };
    }
}

/// Best-effort removal of what is stale in `dir`, among entries owned by `owner` that are not
/// symlinks: scratch directories a killed build left (`stale_scratch`) older than
/// `STALE_SCRATCH`; with `cache`, also what the cache keeps (`Kept::of`) unused for
/// `STALE_OBJECT`.
pub(crate) fn sweep(dir: &Path, owner: Option<u32>, cache: bool) {
    let Some(owner) = owner else { return };
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let now = SystemTime::now();
    for e in entries.flatten() {
        let name = e.file_name();
        let Some(name) = name.to_str() else { continue };
        let scratch = stale_scratch(name);
        let kept = if cache { Kept::of(name) } else { None };
        if scratch.is_none() && kept.is_none() {
            continue;
        }
        // `DirEntry::metadata` does not follow a symlink.
        let Ok(m) = e.metadata() else { continue };
        let limit = match scratch {
            Some(Kind::Dir) if m.is_dir() => STALE_SCRATCH,
            Some(Kind::File) if m.is_file() => STALE_SCRATCH,
            _ if kept == Some(Kept::Std) && m.is_dir() => STALE_OBJECT,
            _ if kept.is_some_and(|k| k != Kept::Std) && m.is_file() => STALE_OBJECT,
            _ => continue,
        };
        let age = m.modified().ok().and_then(|t| now.duration_since(t).ok());
        if owner_of(&m) != Some(owner) || age.is_none_or(|a| a < limit) {
            continue;
        }
        let _ = if m.is_dir() {
            fs::remove_dir_all(e.path())
        } else {
            fs::remove_file(e.path())
        };
    }
}

/// What a sweepable entry must be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Dir,
    File,
}

/// Whether `name` is exactly a name `weir build`, `weir test --native`, `cached_tree` or a kept
/// check makes in the temp or cache directory, and so may be swept once stale: a `Scratch`
/// directory `weir-<build|opt|test|rt|std|chk>-<pid>-<16 hex>`, or a runtime object
/// `weir-<rt|rt_dev>-<16 hex>.o`
/// that versions before decision 561 cached in the temp directory. A user's
/// `weir-build-project/` or `weir-rt-notes.txt` matches neither.
fn stale_scratch(name: &str) -> Option<Kind> {
    let rest = name.strip_prefix("weir-")?;
    if let Some(obj) = rest.strip_suffix(".o") {
        let (unit, key) = obj.rsplit_once('-')?;
        return (matches!(unit, "rt" | "rt_dev") && hex16(key)).then_some(Kind::File);
    }
    let (what, rest) = rest.split_once('-')?;
    let (pid, suffix) = rest.split_once('-')?;
    let pid_ok = !pid.is_empty() && pid.len() <= 10 && pid.bytes().all(|b| b.is_ascii_digit());
    let made = matches!(what, "build" | "opt" | "test" | "rt" | "std" | SCRATCH);
    (made && pid_ok && hex16(suffix)).then_some(Kind::Dir)
}

/// Whether `s` is 16 lowercase hex digits, as `std_copy` and `random` names write them.
fn hex16(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// A value other users cannot predict: a hash under this process's randomly keyed `RandomState`.
fn random() -> u64 {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    RandomState::new().hash_one((SEQ.fetch_add(1, Ordering::Relaxed), SystemTime::now()))
}

#[cfg(unix)]
fn dir_builder(recursive: bool) -> fs::DirBuilder {
    use std::os::unix::fs::DirBuilderExt;
    let mut b = fs::DirBuilder::new();
    b.recursive(recursive).mode(0o700);
    b
}

#[cfg(not(unix))]
fn dir_builder(recursive: bool) -> fs::DirBuilder {
    let mut b = fs::DirBuilder::new();
    b.recursive(recursive);
    b
}

#[cfg(unix)]
fn owner_of(m: &fs::Metadata) -> Option<u32> {
    use std::os::unix::fs::MetadataExt;
    Some(m.uid())
}

#[cfg(not(unix))]
fn owner_of(_: &fs::Metadata) -> Option<u32> {
    None
}

#[cfg(unix)]
fn shared_write(m: &fs::Metadata) -> bool {
    use std::os::unix::fs::PermissionsExt;
    m.permissions().mode() & 0o022 != 0
}

#[cfg(not(unix))]
fn shared_write(_: &fs::Metadata) -> bool {
    false
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    /// The test binary, linked as `weir` is, carries a GNU build id (20 bytes, SHA-1).
    #[cfg(target_os = "linux")]
    #[test]
    fn the_running_binary_has_a_build_id() {
        assert_eq!(binary().map(|id| id.len()), Some(20));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_running_image_identifies_its_cache() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        assert_eq!(owner(), tmp.owner());
        assert_eq!(binary().map(|id| id.len()), Some(16));
    }

    #[test]
    fn only_a_complete_mach_uuid_names_a_build() {
        let mut cmds = vec![0x19, 0, 0, 0, 16, 0, 0, 0, 0x1b, 0, 0, 0, 24, 0, 0, 0];
        assert_eq!(macho_uuid(&cmds), None);
        cmds.extend_from_slice(&[0x1b, 0, 0, 0, 24, 0, 0, 0]);
        cmds.extend_from_slice(b"0123456789abcdef");
        assert_eq!(macho_uuid(&cmds), Some(b"0123456789abcdef"));
        assert_eq!(macho_uuid(&cmds[..39]), None);
        cmds[4] = 0;
        assert_eq!(macho_uuid(&cmds), None);
    }

    /// An ELF image of program headers `kinds` (`PT_NOTE` holding build id `id`).
    fn image(kinds: &[u32], id: &[u8; 4]) -> Vec<u8> {
        let mut b = vec![0u8; 64];
        b[..6].copy_from_slice(b"\x7fELF\x02\x01");
        b[0x20..0x28].copy_from_slice(&64u64.to_le_bytes());
        b[0x36..0x38].copy_from_slice(&56u16.to_le_bytes());
        b[0x38..0x3a].copy_from_slice(&(kinds.len() as u16).to_le_bytes());
        let notes = 64 + 56 * kinds.len() as u64;
        for &k in kinds {
            let mut ph = [0u8; 56];
            ph[..4].copy_from_slice(&k.to_le_bytes());
            ph[8..16].copy_from_slice(&notes.to_le_bytes());
            ph[32..40].copy_from_slice(&20u64.to_le_bytes());
            b.extend_from_slice(&ph);
        }
        for w in [4u32, 4, 3] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        b.extend_from_slice(b"GNU\0");
        b.extend_from_slice(id);
        b
    }

    /// The build id is read only from an executable naming an interpreter: the loader, or an
    /// image whose program headers have no `PT_INTERP`, has none to tell the running weir by.
    #[test]
    fn only_an_image_with_an_interpreter_has_a_build_id() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let id = |kinds: &[u32]| {
            let p = tmp.write(&format!("elf{}", kinds.len()), &image(kinds, b"wxyz"));
            build_id(&fs::File::open(p.expect("write")).expect("open"))
        };
        assert_eq!(id(&[3, 4]), Some(b"wxyz".to_vec()));
        assert_eq!(id(&[4]), None);
        let loader = Path::new("/lib64/ld-linux-x86-64.so.2");
        if let Ok(f) = fs::File::open(loader) {
            assert_eq!(build_id(&f), None, "{}", loader.display());
        }
    }

    #[test]
    fn eviction_removes_the_least_recently_used_entries_past_the_bound() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let names: Vec<String> = (0..4).map(|i| format!("check-{i:064x}")).collect();
        let old = SystemTime::now() - Duration::from_secs(3600);
        for (i, n) in names.iter().enumerate() {
            let p = tmp.write(n, b"x").expect("write");
            let f = fs::File::options().write(true).open(&p).expect("open");
            f.set_modified(old + Duration::from_secs(i as u64))
                .expect("touch");
        }
        tmp.write("check-other", b"x").expect("write");
        let test = format!("test-{:064x}", 0);
        tmp.write(&test, b"x").expect("write");
        evict(tmp.path(), Kept::Check, 2);
        let mut left: Vec<String> = (fs::read_dir(tmp.path()).expect("read").flatten())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, [&names[2], &names[3], "check-other", &test]);
    }

    /// Objects have a bound too, but one a build may be linking stays past it.
    #[test]
    fn eviction_keeps_the_objects_in_use() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let made: Vec<PathBuf> = (0..6)
            .map(|i| {
                let p = tmp.write(&format!("rt-{i}.o"), b"x").expect("write");
                if i < 2 {
                    age(&p);
                }
                p
            })
            .collect();
        evict(tmp.path(), Kept::Object, 3);
        let left: Vec<bool> = made.iter().map(|p| p.exists()).collect();
        assert_eq!(left, [false, false, true, true, true, true]);
    }

    /// The first store in a cache tidies it, the next `slack` stores scan nothing though it is
    /// full (what is stale stays), the one after tidies again, and the bound holds throughout.
    #[test]
    fn a_store_into_a_full_cache_scans_it_once_in_slack() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let (dir, kind) = (tmp.path(), Kept::Link);
        for i in 0..2 * kind.max() {
            let p = kind.path(dir, &format!("{i:064x}"));
            fs::write(&p, "x").expect("write");
            age(&p);
        }
        let stale = dir.join("weir-chk-1-0123456789abcdef");
        let mut next = 2 * kind.max();
        let mut store = || {
            fs::create_dir_all(&stale).expect("mkdir");
            age(&stale);
            let key = format!("{next:064x}");
            next += 1;
            write_entry(dir, kind, &key, b"x");
            assert!(kind.path(dir, &key).exists());
            let n = (fs::read_dir(dir).expect("list").flatten())
                .filter(|e| e.file_name().to_str().and_then(Kept::of) == Some(kind))
                .count();
            assert!(n <= kind.max(), "{n} entries");
            !stale.exists()
        };
        for _ in 0..3 {
            assert!(store(), "tidied");
            for i in 0..kind.slack() {
                assert!(!store(), "store {i} scanned the cache");
            }
        }
    }

    /// Sets `p`'s modification time three days back, past both stale limits' shorter one.
    fn age(p: &Path) {
        let then = SystemTime::now() - Duration::from_secs(3 * 24 * 3600);
        fs::File::open(p)
            .and_then(|f| f.set_modified(then))
            .expect("set mtime");
    }

    /// N2 (third adversarial review): the sweep removes only names `weir build` makes, so a
    /// user's stale `weir-build-project/` or `weir-rt-notes.txt` survives it.
    #[test]
    fn sweep_removes_only_weir_scratch() {
        let tmp = Scratch::new(&std::env::temp_dir(), "sweep-test").expect("scratch");
        let dir = tmp.path();
        let made = |name: &str, is_dir: bool| {
            let p = dir.join(name);
            if is_dir {
                fs::create_dir(&p).expect("mkdir");
                fs::write(p.join("f"), "x").expect("write");
            } else {
                fs::write(&p, "x").expect("write");
            }
            age(&p);
            p
        };
        let gone = [
            made("weir-build-4242-0123456789abcdef", true),
            made("weir-opt-1-fedcba9876543210", true),
            made("weir-test-1-0123456789abcdef", true),
            made("weir-rt-4242-0123456789abcdef", true),
            made("weir-std-4242-0123456789abcdef", true),
            made("weir-rt-0123456789abcdef.o", false),
            made("weir-rt_dev-0123456789abcdef.o", false),
        ];
        let kept = [
            made("weir-build-project", true),
            made("weir-rt-notes.txt", false),
            made("weir-rt_dev-backup", true),
            made("weir-build-4242-FEDCBA9876543210", true),
            made("weir-build-4242-0123456789abcdef.txt", false),
            made("weir-build-4242-0123456789abcdef-old", true),
            made("weir-build-x-0123456789abcdef", true),
            made("weir-rt-dev-1-0123456789abcdef", true),
            made("weir-build-1-0123456789abcdef.o", true),
            // A weir-shaped name with the wrong kind of entry is not something weir made.
            made("weir-opt-1-0123456789abcdef", false),
            made("weir-rt-1111111111111111.o", true),
        ];
        let fresh = dir.join("weir-build-4242-1111111111111111");
        fs::create_dir(&fresh).expect("mkdir");
        sweep(dir, tmp.owner(), false);
        for p in &gone {
            assert!(!p.exists(), "{} should be swept", p.display());
        }
        for p in kept.iter().chain([&fresh]) {
            assert!(p.exists(), "{} should survive", p.display());
        }
    }

    /// A copy of std (`cached_std`, decision 1530) unused for `STALE_OBJECT` is swept from the
    /// cache as a stale object is, by a cache sweep only; a user's `std-notes/` and a copy used
    /// since survive it.
    #[test]
    fn cache_sweep_removes_stale_std_copies() {
        let tmp = Scratch::new(&std::env::temp_dir(), "sweep-std-test").expect("scratch");
        let dir = tmp.path();
        let made = |name: &str| {
            let p = dir.join(name);
            fs::create_dir(&p).expect("mkdir");
            fs::write(p.join("time.weir"), "x").expect("write");
            let then = SystemTime::now() - STALE_OBJECT - Duration::from_secs(24 * 3600);
            (fs::File::open(&p).and_then(|f| f.set_modified(then))).expect("set mtime");
            p
        };
        let stale = made("std-0123456789abcdef");
        let kept = [made("std-notes"), made("std-FEDCBA9876543210")];
        let fresh = dir.join("std-1111111111111111");
        fs::create_dir(&fresh).expect("mkdir");
        age(&fresh);
        sweep(dir, tmp.owner(), false);
        assert!(stale.exists(), "only a cache sweep removes a copy");
        sweep(dir, tmp.owner(), true);
        assert!(!stale.exists(), "{} should be swept", stale.display());
        for p in kept.iter().chain([&fresh]) {
            assert!(p.exists(), "{} should survive", p.display());
        }
    }

    /// Processes making the std copy at once (`std_copy`, decision 1530) keep the first copy
    /// that lands: one finding an intact copy where it would rename its own never removes it,
    /// so the files under a path one of them handed out stay (docs/state-machines.md, issue C2).
    #[test]
    fn concurrent_std_copies_keep_the_first() {
        use std::os::unix::fs::MetadataExt;
        let files: Vec<(String, String)> = (0..64)
            .map(|i| (format!("m{i}.weir"), format!("// {i}\n").repeat(200)))
            .collect();
        let files: Vec<(&str, &str)> = files
            .iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
            .collect();
        for round in 0..8 {
            let tmp = Scratch::new(&std::env::temp_dir(), "std-race-test").expect("scratch");
            let (dir, owner) = (tmp.path(), tmp.owner());
            let start = std::sync::Barrier::new(8);
            let seen: Vec<u64> = std::thread::scope(|s| {
                let racers: Vec<_> = (0..8)
                    .map(|_| {
                        s.spawn(|| {
                            start.wait();
                            let tree = std_copy(dir, owner, &files).expect("copy");
                            fs::metadata(tree).expect("the copy handed out").ino()
                        })
                    })
                    .collect();
                racers
                    .into_iter()
                    .map(|r| r.join().expect("racer"))
                    .collect()
            });
            assert!(
                seen.windows(2).all(|w| w[0] == w[1]),
                "round {round}: copies replaced: {seen:?}"
            );
        }
    }
}
