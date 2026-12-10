//! `weir fetch` (decision 4101): resolves a package's dependency graph, fetching each git
//! revision it names into the cache with the `git` binary, and writes the package's
//! `weir.lock`. It is the only command that touches the network: every other command reads the
//! cache and the lockfile and fails, R-Lock, on what is missing. `Repo` is the other use of
//! git, on the repository a file is in and nothing else: `weir interface --since` and
//! `--blame` read an earlier revision of it as a tree in the same cache (decision 4816).
#![expect(
    clippy::disallowed_methods,
    reason = "fetching runs git on the host's disk (`weir fetch`), never in the engine"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::graph::{Graph, Start};
use super::lock::{self, LOCKFILE, Lock, LockEntry, TreeHash};
use super::{Dep, Rev, directory, read_manifest, replace, site};
use crate::diagnostics::Diagnostic;
use crate::surface::MANIFEST;

/// Whether `weir fetch` may change the lockfile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FetchMode {
    /// Fetch what is missing and rewrite `weir.lock` to the graph.
    Update,
    /// `--locked`: refuse, before fetching it, a revision the lockfile does not pin, and refuse
    /// a lockfile the graph would change; never write it.
    Locked,
}

/// What a fetch did: a line per git package (`fetched` or `cached`, its URL and revision), and
/// the lockfile it wrote, if it changed.
pub struct Fetched {
    pub lines: Vec<String>,
    pub wrote: Option<PathBuf>,
}

/// Why a fetch stopped.
#[derive(Debug)]
pub enum FetchError {
    /// No package at the directory, or an unreadable or invalid manifest.
    Usage(String),
    /// The dependency graph breaks its rules (R-DepCycle, R-DepName, R-DepSource, R-UnsafeDep).
    Graph(Vec<Diagnostic>),
    /// `--locked`, and the lockfile does not pin the graph.
    Locked(String),
    /// git is missing or failed, the cache cannot be made or trusted, or a fetched tree is not
    /// the one the lockfile pins.
    Tool(String),
}

impl From<String> for FetchError {
    fn from(msg: String) -> FetchError {
        FetchError::Usage(msg)
    }
}

/// `weir fetch [--locked]` for the package at or above `dir`.
pub fn fetch(dir: &Path, mode: FetchMode) -> Result<Fetched, FetchError> {
    let site =
        site(dir)?.ok_or_else(|| format!("no `{MANIFEST}` in {} or above it", dir.display()))?;
    let lockfile = site.written.join(LOCKFILE);
    let old = match lock::read(&site.canon) {
        Ok(old) => old,
        Err((line, why)) if mode == FetchMode::Locked => {
            let at = format!("{}:{line}", lockfile.display());
            return Err(FetchError::Locked(format!("{at}: {why}")));
        }
        // `fetch` rewrites a lockfile it cannot read back.
        Err(_) => None,
    };
    let old_lock = old.clone().unwrap_or_default();
    let mut pinned: Vec<LockEntry> = Vec::new();
    let mut lines: Vec<String> = Vec::new();
    let mut get = |dep: &Dep, url: &str, rev: &Rev| -> Result<Option<PathBuf>, FetchError> {
        let home = lock::home().ok_or_else(|| {
            FetchError::Tool("no cache directory: set WEIR_HOME, XDG_CACHE_HOME or HOME".into())
        })?;
        let dest = home.join("git").join(rev.as_str());
        if pinned.iter().any(|p| p.url == url && p.rev == *rev) {
            return Ok(Some(dest));
        }
        let held = old_lock.pins(url, rev);
        if mode == FetchMode::Locked && held.is_none() {
            return Err(FetchError::Locked(format!(
                "`{}` does not pin dependency `{}` ({url} rev {rev}): the manifest changed; run `weir fetch` without `--locked`",
                lockfile.display(),
                dep.name
            )));
        }
        let fresh = !dest.is_dir();
        let pin = held.map(|h| (&h.hash, lockfile.as_path()));
        let hash = if fresh {
            fetch_tree(&home, url, rev, &dest, pin)?
        } else {
            let hash = lock::tree_hash(&dest).map_err(FetchError::Tool)?;
            check_pin(url, rev, &dest, &hash, pin)?;
            hash
        };
        // A tree with no manifest is R-DepSource, which the walk reports.
        let name = (read_manifest(&dest.join(MANIFEST)).map(|p| p.name))
            .unwrap_or_else(|_| dep.name.clone());
        let verb = if fresh { "fetched" } else { "cached" };
        lines.push(format!("{verb} {name} {url} rev {rev}"));
        pinned.push(LockEntry {
            name,
            url: url.to_string(),
            rev: rev.clone(),
            hash,
        });
        Ok(Some(dest))
    };
    let start = Start {
        canon: site.canon.clone(),
        shown: site.written.clone(),
        package: site.package,
    };
    let graph = Graph::walk(vec![start], &mut get)?;
    if !graph.problems.is_empty() {
        let ds = graph.problems.iter().map(|p| p.diagnostic()).collect();
        return Err(FetchError::Graph(ds));
    }
    let new = Lock { entries: pinned }.render();
    let current = old.as_ref().map(Lock::render);
    let wrote = match (mode, current.as_deref() == Some(new.as_str())) {
        (_, true) => None,
        (FetchMode::Locked, false) => {
            return Err(FetchError::Locked(format!(
                "`{}` does not match the dependency graph: run `weir fetch` without `--locked`",
                lockfile.display()
            )));
        }
        (FetchMode::Update, false) => {
            replace(&site.canon.join(LOCKFILE), &new).map_err(FetchError::Tool)?;
            Some(lockfile)
        }
    };
    Ok(Fetched { lines, wrote })
}

/// A scratch directory in the cache, removed on drop, failures included.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Fetches revision `rev` of the repository at `url` into `dest` under the cache `home`: a
/// clone in a scratch directory of the cache, checked out at `rev` with no line-ending
/// conversion, its `.git` removed and its files made read-only, hashed (which refuses a
/// symlink) and compared with `pin` (a hash and the lockfile holding it), then renamed into
/// place, so a concurrent fetch or a reader sees no tree or a whole, verified one. Answers the
/// hash of the tree at `dest`.
fn fetch_tree(
    home: &Path,
    url: &str,
    rev: &Rev,
    dest: &Path,
    pin: Option<(&TreeHash, &Path)>,
) -> Result<TreeHash, FetchError> {
    let git_dir = home.join("git");
    let cache = |e: std::io::Error| FetchError::Tool(format!("cache {}: {e}", git_dir.display()));
    dir_builder().create(&git_dir).map_err(cache)?;
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let tmp = Scratch(git_dir.join(format!(".tmp-{}-{stamp}", std::process::id())));
    dir_builder().create(&tmp.0).map_err(cache)?;
    trusted(home, &tmp.0)?;
    let tree = tmp.0.join("tree");
    let tree_s = tree.to_string_lossy().into_owned();
    git(&["clone", "--quiet", "--no-checkout", "--", url, &tree_s])?;
    let checkout = [
        "-C",
        &tree_s,
        "-c",
        "core.autocrlf=false",
        "-c",
        "advice.detachedHead=false",
        "checkout",
        "--quiet",
        "--detach",
        rev.as_str(),
    ];
    git(&checkout)?;
    let head = git(&["-C", &tree_s, "rev-parse", "HEAD"])?;
    if head.trim() != rev.as_str() {
        return Err(FetchError::Tool(format!(
            "{url}: checking out {rev} gave {}",
            head.trim()
        )));
    }
    std::fs::remove_dir_all(tree.join(".git")).map_err(cache)?;
    read_only(&tree).map_err(FetchError::Tool)?;
    let hash = lock::tree_hash(&tree).map_err(FetchError::Tool)?;
    check_pin(url, rev, dest, &hash, pin)?;
    if let Err(e) = std::fs::rename(&tree, dest) {
        // Another fetch put the same revision in place first: verify the tree it installed.
        if !dest.is_dir() {
            return Err(cache(e));
        }
        let theirs = lock::tree_hash(dest).map_err(FetchError::Tool)?;
        check_pin(url, rev, dest, &theirs, pin)?;
        return Ok(theirs);
    }
    Ok(hash)
}

/// Refuses `hash`, the tree of `url` at `rev` for `dest`, when it is not `pin`'s hash.
fn check_pin(
    url: &str,
    rev: &Rev,
    dest: &Path,
    hash: &TreeHash,
    pin: Option<(&TreeHash, &Path)>,
) -> Result<(), FetchError> {
    match pin {
        Some((pinned, lockfile)) if pinned != hash => Err(FetchError::Tool(format!(
            "{url} rev {rev} for `{}` hashes to {hash}, but `{}` pins {pinned}: the cache or the repository cannot be trusted",
            dest.display(),
            lockfile.display(),
        ))),
        _ => Ok(()),
    }
}

/// The git repository a program file is in: what `weir interface --since` and `--blame` read
/// earlier revisions of. Every command it runs is local to that repository.
pub struct Repo {
    /// The repository's top directory, as git names it.
    top: PathBuf,
    /// The file's path from `top`.
    file: PathBuf,
}

/// One commit of a history: its revision and how a line names it, `<short id> <date>
/// <author>: <subject>`.
pub struct Commit {
    pub rev: Rev,
    pub line: String,
}

impl Repo {
    /// The repository holding `file`; `Usage` when it is in none or cannot be read.
    pub fn of(file: &Path) -> Result<Repo, FetchError> {
        let canon = std::fs::canonicalize(file)
            .map_err(|e| FetchError::Usage(format!("{}: {e}", file.display())))?;
        let dir = directory(&canon).to_string_lossy().into_owned();
        let top = git(&["-C", &dir, "rev-parse", "--show-toplevel"]).map_err(|_| {
            FetchError::Usage(format!("{} is in no git repository", file.display()))
        })?;
        let top = PathBuf::from(top.trim_end_matches(['\r', '\n']));
        let top = std::fs::canonicalize(&top).unwrap_or(top);
        let file = (canon.strip_prefix(&top).map(Path::to_path_buf)).map_err(|_| {
            FetchError::Usage(format!(
                "{} is outside its repository's tree",
                file.display()
            ))
        })?;
        Ok(Repo { top, file })
    }

    fn top(&self) -> String {
        self.top.to_string_lossy().into_owned()
    }

    /// The commit `rev` names here (a branch, a tag, `HEAD~2`, an id); `Usage` when none.
    pub fn resolve(&self, rev: &str) -> Result<Rev, FetchError> {
        let no = || FetchError::Usage(format!("`{rev}` names no commit of {}", self.top.display()));
        // A name starting with `-` would read as an option of git's.
        if rev.starts_with('-') {
            return Err(no());
        }
        let commit = format!("{rev}^{{commit}}");
        let id = git(&[
            "-C",
            &self.top(),
            "rev-parse",
            "--verify",
            "--quiet",
            &commit,
        ])
        .map_err(|_| no())?;
        Rev::parse(id.trim()).ok_or_else(no)
    }

    /// The file as revision `rev` has it: its path in that revision's tree in the cache,
    /// fetched from this repository when it is not there yet (`fetch_tree`); `Usage` when the
    /// revision has no such file.
    pub fn file_at(&self, rev: &Rev) -> Result<PathBuf, FetchError> {
        let home = lock::home().ok_or_else(|| {
            FetchError::Tool("no cache directory: set WEIR_HOME, XDG_CACHE_HOME or HOME".into())
        })?;
        let dest = home.join("git").join(rev.as_str());
        if !dest.is_dir() {
            fetch_tree(&home, &self.top(), rev, &dest, None)?;
        }
        let at = dest.join(&self.file);
        match at.is_file() {
            true => Ok(at),
            false => Err(FetchError::Usage(format!(
                "{} is not in revision {rev}",
                self.file.display()
            ))),
        }
    }

    /// The commits that changed one of `files` (paths from the repository's top), newest
    /// first, as `git log` simplifies history for them.
    pub fn history(&self, files: &[PathBuf]) -> Result<Vec<Commit>, FetchError> {
        let top = self.top();
        let mut args = vec![
            "-C",
            &top,
            "log",
            "--date=short",
            "--format=%H %h %ad %an: %s",
            "--",
        ];
        let files: Vec<String> = (files.iter())
            .map(|f| f.to_string_lossy().into_owned())
            .collect();
        args.extend(files.iter().map(String::as_str));
        let log = git(&args)?;
        (log.lines())
            .map(|l| {
                let (id, line) = l.split_once(' ').unwrap_or((l, ""));
                let rev = Rev::parse(id)
                    .ok_or_else(|| FetchError::Tool(format!("git log printed `{l}`")))?;
                Ok(Commit {
                    rev,
                    line: line.to_string(),
                })
            })
            .collect()
    }

    /// `path`, a file of the working tree, from the repository's top; `None` outside it.
    pub fn relative(&self, path: &Path) -> Option<PathBuf> {
        let canon = std::fs::canonicalize(path).ok()?;
        canon.strip_prefix(&self.top).ok().map(Path::to_path_buf)
    }
}

/// Runs git with `args`, never prompting; its stdout, or why it failed.
fn git(args: &[&str]) -> Result<String, FetchError> {
    let out = Command::new("git")
        .args(args)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("LC_ALL", "C")
        .stdin(Stdio::null())
        .output()
        .map_err(|e| FetchError::Tool(format!("cannot run git: {e}")))?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        return Err(FetchError::Tool(format!(
            "git {} failed: {}",
            args.join(" "),
            err.trim()
        )));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Makes every file under `dir` read-only, so an edit cannot change a fetched tree unseen.
fn read_only(dir: &Path) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        let meta =
            std::fs::symlink_metadata(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if meta.is_dir() {
            read_only(&path)?;
        } else if meta.is_file() {
            let mut perms = meta.permissions();
            perms.set_readonly(true);
            std::fs::set_permissions(&path, perms)
                .map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(())
}

#[cfg(unix)]
fn dir_builder() -> std::fs::DirBuilder {
    use std::os::unix::fs::DirBuilderExt;
    let mut b = std::fs::DirBuilder::new();
    b.recursive(true).mode(0o700);
    b
}

#[cfg(not(unix))]
fn dir_builder() -> std::fs::DirBuilder {
    let mut b = std::fs::DirBuilder::new();
    b.recursive(true);
    b
}

/// The cache `home` is trusted when it is owned by the user this process creates files as
/// (`mine`'s owner, a directory it just made) and no one else may write in it: its trees are
/// read as the programs that depend on them.
#[cfg(unix)]
fn trusted(home: &Path, mine: &Path) -> Result<(), FetchError> {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let meta = |p: &Path| {
        std::fs::metadata(p).map_err(|e| FetchError::Tool(format!("{}: {e}", p.display())))
    };
    let (h, m) = (meta(home)?, meta(mine)?);
    if h.uid() != m.uid() || h.permissions().mode() & 0o022 != 0 {
        return Err(FetchError::Tool(format!(
            "refusing the dependency cache {}: it is not owned by this user, or others may write in it; point WEIR_HOME at a directory only you can write in",
            home.display()
        )));
    }
    Ok(())
}

#[cfg(not(unix))]
fn trusted(_: &Path, _: &Path) -> Result<(), FetchError> {
    Ok(())
}
