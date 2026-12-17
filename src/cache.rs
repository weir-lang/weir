//! Where weir keeps its files on disk (decision 561): a private scratch directory per use
//! (a clang invocation of `weir build`), and the per-user cache of compiled runtime objects,
//! which also holds the copy of std's sources the LSP names (decision 1530) and the checks a run
//! keeps (`checks`). Nothing is written into a directory another user could have made or can
//! write in.
#![expect(
    clippy::disallowed_methods,
    reason = "the native backend's disk (`weir build`, the LSP's std); the engine's `llvm` \
              command emits its IR in memory"
)]

pub(crate) mod checks;
pub(crate) mod test_runs;

use std::fs;
use std::hash::{BuildHasher, DefaultHasher, Hash, Hasher, RandomState};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::Once;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

/// A scratch or cache file that could not be made, read or trusted; the message names the path.
#[derive(Debug)]
pub struct Error(pub String);

/// A scratch directory a killed build left is removed by a later build once it is this old.
const STALE_SCRATCH: Duration = Duration::from_secs(24 * 3600);
/// A cached runtime object unused this long is removed when a build compiles a new one.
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
/// atomic, so a concurrent build sees either no entry or a whole one.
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
    sweep(dir, owner, true);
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

/// Best-effort removal of what is stale in `dir`, among entries owned by `owner` that are not
/// symlinks: scratch directories a killed build left (`stale_scratch`) older than
/// `STALE_SCRATCH`; with `cache`, also objects, index files, kept checks and `cached_tree`
/// copies unused for `STALE_OBJECT`.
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
        let object =
            cache && (name.ends_with(".o") || name.ends_with(".ref") || checks::is_entry(name));
        let tree = cache
            && (name.strip_prefix(STD))
                .and_then(|r| r.strip_prefix('-'))
                .is_some_and(hex16);
        if scratch.is_none() && !object && !tree {
            continue;
        }
        // `DirEntry::metadata` does not follow a symlink.
        let Ok(m) = e.metadata() else { continue };
        let limit = match scratch {
            Some(Kind::Dir) if m.is_dir() => STALE_SCRATCH,
            Some(Kind::File) if m.is_file() => STALE_SCRATCH,
            _ if object && m.is_file() => STALE_OBJECT,
            _ if tree && m.is_dir() => STALE_OBJECT,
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
    let made = matches!(
        what,
        "build" | "opt" | "test" | "rt" | "std" | checks::SCRATCH
    );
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
            made("weir-build-4242-0123456789ABCDEF", true),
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
        let kept = [made("std-notes"), made("std-0123456789ABCDEF")];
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
