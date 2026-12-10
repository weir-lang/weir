//! The lockfile and the cache of fetched trees (decision 4101). `weir.lock`, beside a root
//! package's `weir.pkg`, pins every git package of its dependency graph: one line per package,
//! `<name> git <url> rev <rev> hash sha256:<hex>`, sorted by name, the hash being `tree_hash` of
//! the fetched tree. The cache (`home`) holds each fetched revision's tree at `git/<rev>`, files
//! read-only; `weir fetch` writes both and is the only command that touches the network.

use std::path::{Path, PathBuf};

use super::Rev;
use crate::sha256::Sha256;

/// The lockfile's name, beside the manifest.
pub const LOCKFILE: &str = "weir.lock";

/// The lockfile's first line.
const HEADER: &str =
    "# weir.lock: the git packages of this package's dependency graph, written by `weir fetch`";

/// Where fetched trees live: `$WEIR_HOME`, else `$XDG_CACHE_HOME/weir/deps`, else
/// `$HOME/.cache/weir/deps` (a relative or empty variable is ignored); `None` when none is set.
pub fn home() -> Option<PathBuf> {
    let abs = |var: &str| {
        std::env::var_os(var)
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
    };
    (abs("WEIR_HOME"))
        .or_else(|| abs("XDG_CACHE_HOME").map(|c| c.join("weir").join("deps")))
        .or_else(|| abs("HOME").map(|h| h.join(".cache").join("weir").join("deps")))
}

/// The cached tree of revision `rev`, whether or not it is fetched.
pub fn tree_dir(rev: &Rev) -> Option<PathBuf> {
    home().map(|h| h.join("git").join(rev.as_str()))
}

/// A tree's content hash, `sha256:<64 hex digits>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeHash(String);

impl TreeHash {
    fn parse(s: &str) -> Option<TreeHash> {
        let hex = s.strip_prefix("sha256:")?;
        let ok = hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        ok.then(|| TreeHash(s.to_string()))
    }
}

impl std::fmt::Display for TreeHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// The hash of the tree at `dir`: SHA-256 over each regular file in order of its path from
/// `dir` (`/`-separated, UTF-8), as the path, a NUL, its length in decimal, a NUL and its
/// bytes. A symbolic link or another special file is refused, since what it names is outside
/// what the hash pins.
pub fn tree_hash(dir: &Path) -> Result<TreeHash, String> {
    let mut files = Vec::new();
    walk(dir, String::new(), &mut files)?;
    files.sort();
    let mut h = Sha256::default();
    for rel in files {
        let path = dir.join(&rel);
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        h.update(rel.as_bytes());
        h.update(format!("\0{}\0", bytes.len()).as_bytes());
        h.update(&bytes);
    }
    Ok(TreeHash(format!("sha256:{}", h.hex())))
}

/// The regular files under `dir`, by their paths from the tree's root (`prefix` is `dir`'s).
fn walk(dir: &Path, prefix: String, out: &mut Vec<String>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let name = entry.file_name();
        let name = (name.to_str())
            .ok_or_else(|| format!("{}: a file name that is not UTF-8", entry.path().display()))?;
        let rel = match prefix.is_empty() {
            true => name.to_string(),
            false => format!("{prefix}/{name}"),
        };
        let kind = (entry.file_type()).map_err(|e| format!("{}: {e}", entry.path().display()))?;
        if kind.is_dir() {
            walk(&entry.path(), rel, out)?;
        } else if kind.is_file() {
            out.push(rel);
        } else {
            return Err(format!(
                "`{rel}` is a symbolic link or special file, which a package tree may not hold"
            ));
        }
    }
    Ok(())
}

/// One git package a lockfile pins: its source (URL and revision), which identifies it, the
/// hash of its fetched tree, and the name its manifest declares, for the reader.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockEntry {
    pub name: String,
    pub url: String,
    pub rev: Rev,
    pub hash: TreeHash,
}

/// A lockfile: its entries.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lock {
    pub entries: Vec<LockEntry>,
}

impl Lock {
    /// Parses a lockfile; an error carries its 1-based line.
    pub fn parse(text: &str) -> Result<Lock, (usize, String)> {
        let mut entries: Vec<LockEntry> = Vec::new();
        for (i, raw) in text.lines().enumerate() {
            let line = i + 1;
            let body = raw.split_once('#').map_or(raw, |(code, _)| code);
            let words: Vec<&str> = body.split_whitespace().collect();
            let entry = match words.as_slice() {
                [] => continue,
                [name, "git", url, "rev", rev, "hash", hash] => {
                    let rev = Rev::parse(rev);
                    let hash = TreeHash::parse(hash);
                    let (Some(rev), Some(hash)) = (rev, hash) else {
                        return Err((line, "a revision or a hash is malformed".into()));
                    };
                    LockEntry {
                        name: (*name).to_string(),
                        url: (*url).to_string(),
                        rev,
                        hash,
                    }
                }
                _ => {
                    let msg = "a lock line is `<package> git <url> rev <rev> hash sha256:<hex>`";
                    return Err((line, msg.into()));
                }
            };
            if entries
                .iter()
                .any(|e| e.url == entry.url && e.rev == entry.rev)
            {
                let msg = format!("`{} rev {}` is pinned twice", entry.url, entry.rev);
                return Err((line, msg));
            }
            entries.push(entry);
        }
        Ok(Lock { entries })
    }

    /// The lockfile's text: the header, then the entries sorted by package name and source.
    pub fn render(&self) -> String {
        let mut entries: Vec<&LockEntry> = self.entries.iter().collect();
        entries.sort_by(|a, b| (&a.name, &a.url, &a.rev).cmp(&(&b.name, &b.url, &b.rev)));
        let mut out = format!("{HEADER}\n");
        for e in entries {
            out += &format!("{} git {} rev {} hash {}\n", e.name, e.url, e.rev, e.hash);
        }
        out
    }

    /// The entry pinning revision `rev` of the repository at `url`.
    pub fn pins(&self, url: &str, rev: &Rev) -> Option<&LockEntry> {
        self.entries.iter().find(|e| e.url == url && e.rev == *rev)
    }
}

/// The lockfile beside the manifest of the package rooted at `root`: `Ok(None)` when there is
/// none, `Err` an unreadable one or a malformed line (with the line, 0 when unreadable).
pub fn read(root: &Path) -> Result<Option<Lock>, (usize, String)> {
    let path = root.join(LOCKFILE);
    match std::fs::read_to_string(&path) {
        Ok(text) => Lock::parse(&text).map(Some),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err((0, format!("cannot be read: {e}"))),
    }
}

#[cfg(test)]
#[test]
fn lockfile_renders_sorted_and_parses_back() {
    let rev = |c: char| Rev::parse(&c.to_string().repeat(40)).expect("rev");
    let hash = TreeHash(format!("sha256:{}", "0".repeat(64)));
    let entry = |name: &str, c| LockEntry {
        name: name.into(),
        url: format!("file:///{name}"),
        rev: rev(c),
        hash: hash.clone(),
    };
    let lock = Lock {
        entries: vec![entry("zeta", 'b'), entry("alpha", 'a')],
    };
    let text = lock.render();
    assert!(text.lines().nth(1).is_some_and(|l| l.starts_with("alpha ")));
    let back = Lock::parse(&text).expect("parses");
    assert_eq!(back.render(), text);
    assert!(Lock::parse("x git u rev abc hash sha256:00\n").is_err());
}
