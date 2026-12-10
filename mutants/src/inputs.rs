//! What a test's unmutated run depends on, so that a kept recording is reused only while all of
//! it is unchanged (`suite.rs`). A test's run is a function of its code and of what it reads:
//!
//! - the tree's library and build: every file under `src/`, `std/` and `.cargo/`, `build.rs`,
//!   `Cargo.toml`, `Cargo.lock` and the toolchain pin, as the build read them (a file the schema
//!   rewrote by the text it rewrote: the rewrite is the plan's, not the source's), with `rustc
//!   -vV`, the environment the tests run in and this driver's own schema and runtime: the
//!   `global` key, whose change re-records every test;
//! - its target's compile inputs, the tree's files its executable's dep-info lists, and the
//!   compile-time variables it read;
//! - every path under the scratch tree that it, or a process it started, named in a file system
//!   call (`strace -f`): a file read or probed keyed by its content, or by its absence when the
//!   call failed, so a file that appears invalidates; a directory it listed keyed by its entry
//!   names, so a case added to a directory a harness walks invalidates.
//!
//! The rule for everything else: a path outside the scratch tree is the host's, not the tree's:
//! `/proc`, `/sys`, `/dev`, the toolchain, system libraries, the target directory (whose files the
//! compile inputs above determine), the pass's own `XDG_CACHE_HOME` under its scratch (`Env`:
//! made empty each pass, and a recording run neither reads nor fills the cache of accepted
//! checks, which `WEIR_SCHEMA_REACH` turns off), and the temporary files a test makes under
//! `TMPDIR`. A pass reuses a recording only on the host that made it, and these are assumed
//! unchanged there or made fresh by the test. A path the trace cannot place (relative to a
//! directory descriptor it does not name) makes the test depend on the whole tree.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

/// FNV-1a over 128 bits: a content key, not a defence against a chosen collision.
#[derive(Clone, Copy)]
pub struct Hasher(u128);

impl Hasher {
    pub fn new() -> Hasher {
        Hasher(0x6c62_272e_07bb_0142_62b8_2175_6295_c58d)
    }

    pub fn bytes(&mut self, b: &[u8]) -> &mut Hasher {
        for &x in b {
            self.0 =
                (self.0 ^ u128::from(x)).wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        }
        self
    }

    /// `s` with its length first, so two fields never run together.
    pub fn str(&mut self, s: &str) -> &mut Hasher {
        self.bytes(&(s.len() as u64).to_le_bytes())
            .bytes(s.as_bytes())
    }

    pub fn u128(&mut self, v: u128) -> &mut Hasher {
        self.bytes(&v.to_le_bytes())
    }

    pub fn finish(&self) -> u128 {
        self.0
    }
}

/// A file's key by its content; `None` when it cannot be read.
pub fn content(path: &Path) -> Option<u128> {
    std::fs::read(path).ok().map(|b| content_of(&b))
}

/// The key of a file whose content is `bytes`.
pub fn content_of(bytes: &[u8]) -> u128 {
    Hasher::new().str("file").bytes(bytes).finish()
}

/// How a test used a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Use {
    /// Opened, probed or executed: keyed by its content (or kind, or absence).
    Read,
    /// Opened as a directory to list it: keyed by its entry names.
    List,
}

/// A path under the scratch tree, from its root, and how a test used it.
pub type Input = (Use, String);

/// What a test's trace shows it depends on.
#[derive(Default, Debug, PartialEq, Eq)]
pub struct Reads {
    pub inputs: BTreeSet<Input>,
    /// The tree's paths it created, wrote, removed or renamed: a recording that read one of them,
    /// or made one, is never kept (`suite.rs`), since its key would read the tree as the writer
    /// left it, not as the reader found it.
    pub written: BTreeSet<String>,
    /// A path the trace could not place: the test depends on the whole tree.
    pub opaque: bool,
}

/// Adds what one `strace -ff -y -e trace=%file` output file of a process shows it used, for a
/// process started in `cwd` under the tree `trees[0]` (the others: that tree's other spellings,
/// as the kernel resolves it).
pub fn read_trace(text: &str, trees: &[PathBuf], cwd: &Path, into: &mut Reads) {
    let mut cwd = cwd.to_path_buf();
    for line in text.lines() {
        let Some(call) = Call::parse(line) else {
            continue;
        };
        if let Some(d) = &call.cwd {
            cwd = normal(Path::new(d));
        }
        for (dir, path) in &call.paths {
            if path.is_empty() {
                continue;
            }
            let base = match dir {
                Dir::Implicit => Some(cwd.clone()),
                Dir::Named(d) => Some(PathBuf::from(d)),
                Dir::Unnamed => None,
            };
            let p = Path::new(path);
            let abs = match (p.is_absolute(), base) {
                (true, _) => p.to_path_buf(),
                (false, Some(b)) => b.join(p),
                (false, None) => {
                    into.opaque = true;
                    continue;
                }
            };
            let abs = normal(&abs);
            if call.name == "chdir" {
                if call.ok {
                    cwd = abs;
                }
                continue;
            }
            let Some(rel) = trees.iter().find_map(|t| abs.strip_prefix(t).ok()) else {
                continue;
            };
            let Some(rel) = rel.to_str() else {
                into.opaque = true;
                continue;
            };
            if call.writes && call.ok {
                into.written.insert(rel.to_string());
            }
            let used = if call.directory { Use::List } else { Use::Read };
            into.inputs.insert((used, rel.to_string()));
        }
    }
}

/// A path with `.` and `..` resolved by name.
fn normal(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// The directory a call's relative path is taken from.
#[derive(Debug, PartialEq, Eq)]
enum Dir {
    /// None given: the process's working directory.
    Implicit,
    /// A descriptor `-y` decoded (`AT_FDCWD</d>`, `3</d>`).
    Named(String),
    /// A descriptor it did not.
    Unnamed,
}

/// One traced file system call.
#[derive(Debug)]
struct Call {
    name: String,
    /// A working directory `AT_FDCWD</d>` showed, which the process's own then is.
    cwd: Option<String>,
    /// The paths it names (two for a rename or link), each with the directory it is taken from.
    paths: Vec<(Dir, String)>,
    /// Opened with `O_DIRECTORY`.
    directory: bool,
    /// Creates, writes, removes, renames or changes the metadata of what it names.
    writes: bool,
    ok: bool,
}

/// Calls that change what they name.
const WRITES: &[&str] = &[
    "creat",
    "mkdir",
    "mkdirat",
    "mknod",
    "mknodat",
    "rmdir",
    "unlink",
    "unlinkat",
    "rename",
    "renameat",
    "renameat2",
    "link",
    "linkat",
    "symlink",
    "symlinkat",
    "truncate",
    "chmod",
    "fchmodat",
    "fchmodat2",
    "chown",
    "lchown",
    "fchownat",
    "utime",
    "utimes",
    "utimensat",
    "futimesat",
    "setxattr",
    "lsetxattr",
    "removexattr",
    "lremovexattr",
];

impl Call {
    /// `name(args) = result`, as strace prints it with `-y`; `None` for other lines (signals,
    /// exits) and for calls that name no path.
    fn parse(line: &str) -> Option<Call> {
        let open = line.find('(')?;
        let name = &line[..open];
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return None;
        }
        let (dir, cwd, path, mut tail) = path_arg(&line[open + 1..])?;
        let mut paths = vec![(dir, path)];
        let two = ["rename", "link", "symlink"]
            .iter()
            .any(|p| name.starts_with(p));
        if let Some((dir, _, path, t)) =
            (tail.strip_prefix(", ").filter(|_| two)).and_then(path_arg)
        {
            paths.push((dir, path));
            tail = t;
        }
        let result = tail.rsplit_once(") = ")?.1;
        let opened_to_write = ["O_WRONLY", "O_RDWR", "O_CREAT", "O_TRUNC"]
            .iter()
            .any(|f| tail.contains(f));
        Some(Call {
            name: name.to_string(),
            cwd,
            paths,
            directory: tail.contains("O_DIRECTORY"),
            writes: WRITES.contains(&name) || (name.starts_with("open") && opened_to_write),
            ok: !result.starts_with('-'),
        })
    }
}

/// An argument naming a path, `"p"` or `<dirfd>, "p"`: the directory it is taken from, the
/// working directory `AT_FDCWD</d>` shows, the path, and what follows.
fn path_arg(s: &str) -> Option<(Dir, Option<String>, String, &str)> {
    if s.starts_with('"') {
        let (path, tail) = unquote(s)?;
        return Some((Dir::Implicit, None, path, tail));
    }
    let comma = s.find(", ")?;
    let fd = &s[..comma];
    let (path, tail) = unquote(&s[comma + 2..])?;
    let (dir, cwd) = match (fd.find('<'), fd.strip_suffix('>')) {
        (Some(i), Some(f)) => {
            let d = f[i + 1..].to_string();
            let cwd = fd.starts_with("AT_FDCWD").then(|| d.clone());
            (Dir::Named(d), cwd)
        }
        _ if fd == "AT_FDCWD" => (Dir::Implicit, None),
        _ => (Dir::Unnamed, None),
    };
    Some((dir, cwd, path, tail))
}

/// The C string literal strace printed at the start of `s` (escapes resolved), and what follows.
fn unquote(s: &str) -> Option<(String, &str)> {
    let b = s.as_bytes();
    if b.first() != Some(&b'"') {
        return None;
    }
    let mut out = Vec::new();
    let mut i = 1;
    while i < b.len() {
        match b[i] {
            b'"' => {
                let tail = &s[i + 1..];
                // `"…"...`: strace cut the string; the path is not whole.
                if tail.starts_with("...") {
                    return None;
                }
                return Some((String::from_utf8(out).ok()?, tail));
            }
            b'\\' => {
                i += 1;
                match *b.get(i)? {
                    b'n' => out.push(b'\n'),
                    b't' => out.push(b'\t'),
                    b'r' => out.push(b'\r'),
                    b'v' => out.push(0x0b),
                    b'f' => out.push(0x0c),
                    b'x' => {
                        let h = s.get(i + 1..i + 3)?;
                        out.push(u8::from_str_radix(h, 16).ok()?);
                        i += 2;
                    }
                    d @ b'0'..=b'7' => {
                        let mut v = u32::from(d - b'0');
                        let mut n = 1;
                        while n < 3 && b.get(i + 1).is_some_and(|c| (b'0'..=b'7').contains(c)) {
                            i += 1;
                            n += 1;
                            v = v * 8 + u32::from(b[i] - b'0');
                        }
                        out.push(u8::try_from(v).ok()?);
                    }
                    c => out.push(c),
                }
            }
            c => out.push(c),
        }
        i += 1;
    }
    None
}

/// A dep-info file (Makefile syntax, as rustc writes it): the paths the first rule's target
/// depends on, and the `# env-dep:NAME[=value]` lines.
pub fn dep_info(text: &str) -> (Vec<String>, Vec<String>) {
    let mut files = Vec::new();
    if let Some(first) = text
        .lines()
        .find(|l| !l.trim().is_empty() && !l.starts_with('#'))
    {
        let deps = match first.find(": ") {
            Some(i) => &first[i + 2..],
            None => first.strip_suffix(':').map_or("", |_| ""),
        };
        let mut cur = String::new();
        let mut chars = deps.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => cur.extend(chars.next()),
                ' ' => {
                    if !cur.is_empty() {
                        files.push(std::mem::take(&mut cur));
                    }
                }
                c => cur.push(c),
            }
        }
        if !cur.is_empty() {
            files.push(cur);
        }
    }
    let env = (text.lines())
        .filter_map(|l| l.strip_prefix("# env-dep:"))
        .map(str::to_string)
        .collect();
    (files, env)
}

/// Whether `rel` (from the tree's root) is part of the global key.
pub fn global(rel: &str) -> bool {
    const DIRS: &[&str] = &["src/", "std/", ".cargo/"];
    const FILES: &[&str] = &[
        "build.rs",
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain",
        "rust-toolchain.toml",
    ];
    DIRS.iter().any(|d| rel.starts_with(d)) || FILES.contains(&rel)
}

/// Every file under `dir`, as paths from `root`, sorted.
pub fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = rd.filter_map(Result::ok).collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let p = e.path();
        match e.file_type() {
            Ok(t) if t.is_dir() => walk(root, &p, out),
            Ok(_) => {
                if let Some(rel) = p.strip_prefix(root).ok().and_then(Path::to_str) {
                    out.push(rel.to_string());
                }
            }
            Err(_) => {}
        }
    }
}

/// The tree's paths by number and the sets of inputs by content, so that the thousands of tests
/// that read the same files hold one copy. An input's code is its path's number, shifted, with
/// the low bit set when the path was listed.
#[derive(Default)]
pub struct Interner {
    paths: Vec<String>,
    ix: HashMap<String, u32>,
    sets: HashSet<Arc<[u32]>>,
}

impl Interner {
    /// Numbering `paths` as given (a kept recording's table).
    pub fn new(paths: Vec<String>) -> Interner {
        let ix = (paths.iter().enumerate())
            .map(|(i, p)| (p.clone(), u32::try_from(i).expect("fewer than 2^31 paths")))
            .collect();
        Interner {
            paths,
            ix,
            sets: HashSet::new(),
        }
    }

    pub fn code(&mut self, used: Use, path: &str) -> u32 {
        let n = match self.ix.get(path) {
            Some(&n) => n,
            None => {
                let n = u32::try_from(self.paths.len()).expect("fewer than 2^31 paths");
                self.paths.push(path.to_string());
                self.ix.insert(path.to_string(), n);
                n
            }
        };
        n << 1 | u32::from(used == Use::List)
    }

    pub fn decode(&self, code: u32) -> (Use, &str) {
        let used = if code & 1 == 1 { Use::List } else { Use::Read };
        (used, &self.paths[(code >> 1) as usize])
    }

    /// `codes` as a set shared with every equal one.
    pub fn set(&mut self, mut codes: Vec<u32>) -> Arc<[u32]> {
        codes.sort_unstable();
        codes.dedup();
        if let Some(s) = self.sets.get(&codes[..]) {
            return Arc::clone(s);
        }
        let s: Arc<[u32]> = codes.into();
        self.sets.insert(Arc::clone(&s));
        s
    }

    pub fn paths(&self) -> &[String] {
        &self.paths
    }
}

/// Each input's state now, computed once.
pub struct States<'a> {
    tree: &'a Path,
    pub names: Interner,
    memo: HashMap<u32, u128>,
    rest: Option<u128>,
}

impl<'a> States<'a> {
    pub fn new(tree: &'a Path, names: Interner) -> States<'a> {
        States {
            tree,
            names,
            memo: HashMap::new(),
            rest: None,
        }
    }

    /// What input `code` is now: absent, a directory (its entry names when listed), or a file
    /// (its content).
    pub fn of(&mut self, code: u32) -> u128 {
        if let Some(&k) = self.memo.get(&code) {
            return k;
        }
        let (used, rel) = self.names.decode(code);
        let path = self.tree.join(rel);
        let k = match std::fs::metadata(&path) {
            Err(_) => Hasher::new().str("absent").finish(),
            Ok(m) if m.is_dir() => {
                let mut h = Hasher::new();
                h.str("dir");
                if used == Use::List {
                    let mut names: Vec<_> = (std::fs::read_dir(&path).into_iter().flatten())
                        .filter_map(Result::ok)
                        .map(|e| e.file_name())
                        .collect();
                    names.sort();
                    for n in names {
                        h.bytes(n.as_encoded_bytes()).bytes(b"/");
                    }
                }
                h.finish()
            }
            Ok(_) => content(&path).unwrap_or_else(|| Hasher::new().str("unreadable").finish()),
        };
        self.memo.insert(code, k);
        k
    }

    /// `of` the path `rel` used as `used`.
    pub fn input(&mut self, used: Use, rel: &str) -> u128 {
        let code = self.names.code(used, rel);
        self.of(code)
    }

    /// Every file of the tree outside the global key's, by content: what a test whose reads are
    /// not known depends on.
    pub fn rest(&mut self) -> u128 {
        if let Some(k) = self.rest {
            return k;
        }
        let mut files = Vec::new();
        walk(self.tree, self.tree, &mut files);
        let mut h = Hasher::new();
        for f in files.iter().filter(|f| !global(f)) {
            let k = self.input(Use::Read, f);
            h.str(f).u128(k);
        }
        let k = h.finish();
        self.rest = Some(k);
        k
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reads(trace: &str) -> Reads {
        let mut r = Reads::default();
        read_trace(
            trace,
            &[PathBuf::from("/t/tree")],
            Path::new("/t/tree"),
            &mut r,
        );
        r
    }

    fn set(v: &[(Use, &str)]) -> BTreeSet<Input> {
        v.iter().map(|(u, p)| (*u, p.to_string())).collect()
    }

    #[test]
    fn writes_renames_and_removals_are_written() {
        let r = reads(
            r#"openat(AT_FDCWD</t/tree>, "out/a.txt", O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC, 0666) = 3</t/tree/out/a.txt>
openat(AT_FDCWD</t/tree>, "in.txt", O_RDONLY|O_CLOEXEC) = 3</t/tree/in.txt>
renameat2(AT_FDCWD</t/tree>, "/var/tmp/x.tmp", AT_FDCWD</t/tree>, "cache/b", RENAME_NOREPLACE) = 0
unlink("gone.txt") = -1 ENOENT (No such file or directory)
mkdir("/t/tree/made", 0777) = 0
"#,
        );
        let w: Vec<&str> = r.written.iter().map(String::as_str).collect();
        assert_eq!(w, ["cache/b", "made", "out/a.txt"]);
        assert!(r.inputs.contains(&(Use::Read, "in.txt".to_string())));
        assert!(
            r.inputs.contains(&(Use::Read, "gone.txt".to_string())),
            "a failed removal still probes"
        );
    }

    #[test]
    fn a_trace_names_the_tree_paths_read_listed_and_missed() {
        let r = reads(
            r#"execve("/t/target/gate/x", ["x", "--exact"], 0x7ffd /* 9 vars */) = 0
openat(AT_FDCWD</t/tree>, "/etc/ld.so.cache", O_RDONLY|O_CLOEXEC) = 3</etc/ld.so.cache>
openat(AT_FDCWD</t/tree>, "/t/tree/tests/corpus/accept", O_RDONLY|O_NONBLOCK|O_CLOEXEC|O_DIRECTORY) = 3</t/tree/tests/corpus/accept>
openat(AT_FDCWD</t/tree>, "tests/corpus/accept/A b\"c.w", O_RDONLY|O_CLOEXEC) = 3</t/tree/tests/corpus/accept/A b"c.w>
statx(3</t/tree/tests/x.w>, "", AT_STATX_SYNC_AS_STAT|AT_EMPTY_PATH, STATX_ALL, {stx_mask=0}) = 0
statx(AT_FDCWD</t/tree>, "tests/cli/absent.weir", AT_STATX_SYNC_AS_STAT, STATX_ALL, 0x7fff) = -1 ENOENT (No such file or directory)
access("docs/../README.md", R_OK) = 0
+++ exited with 0 +++
openat(AT_FDCWD</t/tree>, "/var/tmp/x/scratch", O_RDONLY) = 3</var/tmp/x/scratch>"#,
        );
        assert!(!r.opaque);
        assert_eq!(
            r.inputs,
            set(&[
                (Use::List, "tests/corpus/accept"),
                (Use::Read, "tests/corpus/accept/A b\"c.w"),
                (Use::Read, "tests/cli/absent.weir"),
                (Use::Read, "README.md"),
            ])
        );
    }

    #[test]
    fn a_working_directory_change_and_an_unnamed_descriptor() {
        let r = reads(
            "chdir(\"/t/tree/examples\") = 0\nopenat(AT_FDCWD, \"pkg/a.weir\", O_RDONLY) = 3\n",
        );
        assert_eq!(r.inputs, set(&[(Use::Read, "examples/pkg/a.weir")]));
        assert!(!r.opaque);
        let r = reads("openat(7, \"x\", O_RDONLY) = 3\n");
        assert!(r.opaque);
    }

    #[test]
    fn octal_escapes_are_bytes() {
        let r = reads("openat(AT_FDCWD</t/tree>, \"a\\342\\200\\224b\", O_RDONLY) = 3\n");
        assert_eq!(r.inputs, set(&[(Use::Read, "a\u{2014}b")]));
    }

    #[test]
    fn dep_info_lists_files_and_variables() {
        let (files, env) = dep_info(
            "/x/out/corpus-1: tests/corpus.rs tests/a\\ b.rs /x/out/gen.rs\n\ntests/corpus.rs:\n\n# env-dep:CARGO_MANIFEST_DIR=/t/tree\n# env-dep:WEIR_COMMIT\n",
        );
        assert_eq!(files, ["tests/corpus.rs", "tests/a b.rs", "/x/out/gen.rs"]);
        assert_eq!(env, ["CARGO_MANIFEST_DIR=/t/tree", "WEIR_COMMIT"]);
    }

    #[test]
    fn a_state_follows_content_listing_and_presence() {
        let dir = std::env::temp_dir().join(format!("weir-mutants-states-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("d")).unwrap();
        std::fs::write(dir.join("d/a"), "1").unwrap();
        let snap = || {
            let mut s = States::new(&dir, Interner::default());
            [
                s.input(Use::Read, "d/a"),
                s.input(Use::List, "d"),
                s.input(Use::Read, "d"),
                s.input(Use::Read, "d/b"),
            ]
        };
        let before = snap();
        std::fs::write(dir.join("d/b"), "2").unwrap();
        let after = snap();
        assert_eq!(before[0], after[0]);
        assert_ne!(before[1], after[1], "an added entry changes the listing");
        assert_eq!(
            before[2], after[2],
            "a probed directory is keyed by its kind alone"
        );
        assert_ne!(
            before[3], after[3],
            "an absent file that appears invalidates"
        );
        std::fs::write(dir.join("d/a"), "3").unwrap();
        assert_ne!(after[0], snap()[0]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
