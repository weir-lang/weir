//! Packages (design decisions 25, 63; decisions 421, 571, 2300, 4100): a directory whose
//! `weir.pkg` manifest names it, lists the modules whose files may use `unsafe`, and lists the
//! packages it depends on (`dep` lines: a path or a pinned git revision, an optional effect
//! ceiling, an `unsafe` acknowledgement). Every file of a program, the entry and each module it
//! loads, belongs to the package of the nearest ancestor directory holding a manifest, whatever
//! package the entry is in. Each file `X.w` / `X.weir` in a package has a committed `X.iface`
//! holding exactly the interfaces of its `pub` items: `weir check` reports any difference
//! (R-Interface), and `weir interface --bless` rewrites it. A file outside every package has no
//! interface check and may use `unsafe`. A package file's module path, and so its items' Core W
//! names and its `.iface`, start at the package's root, and its `use` paths resolve there or,
//! when the first segment names a dependency, at that dependency's root (decisions 621, 4100).
//! The `unsafe` permission is judged per module (S-Unsafe, surface.md §11): at elaboration for a
//! surface file, here for a Core W one. The dependency graph's rules (R-Ceiling, R-UnsafeDep,
//! R-DepCycle, R-DepName, R-DepSource, R-Lock) are `graph`'s; `weir fetch` is `fetch`'s.

mod fetch;
mod graph;
pub mod lock;
pub mod reach;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::Write as _;
use std::path::{Component, Path, PathBuf};

use crate::Analysis;
use crate::check::{
    InterfaceChange, InterfaceHolds, InterfaceItem, InterfaceOrder, InterfaceReader, ItemInterface,
    interface_diff, interface_file_text, interface_row_entry, interface_with_entry,
};
use crate::diagnostics::{Code, Diagnostic, Fix, FixClass, PackageRule, bare, file_edit};
use crate::stdlib;
use crate::surface::{
    DepRoot, ItemPath, LoadOptions, Loader, MANIFEST, PackageRoot, SRule, is_module_segment,
    unsafe_denied,
};
use crate::syntax::{FileId, ItemId, ItemRef, SourceMap, Span, Ty, rename};
use crate::syntax::{Ground, GroundAtom};

use reach::{Reached, Whose};

pub use fetch::{Commit, FetchError, FetchMode, Fetched, Repo, fetch};

/// A package: its name, the line of its `package` directive, the modules whose files may use
/// `unsafe` (`unsafe <path>` lines, each a module path under the package's root, as `use`
/// writes it there), and its dependencies (`dep` lines, decision 4100).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Package {
    pub name: String,
    pub line: usize,
    pub unsafe_modules: Vec<Vec<String>>,
    pub deps: Vec<Dep>,
    /// `package <name> app with { … }`: the effects the package's root grant (each `main`'s and
    /// `#[test]`'s capabilities) and its externs' declared rows may name (R-Ceiling clause 4).
    pub app: Option<Vec<EffectPath>>,
    /// `package <name> lib with { … }`: the effects its `pub fn` entries may name, and the
    /// ceiling of a `dep` line naming it that writes none (R-Ceiling clause 5).
    pub lib: Option<Vec<EffectPath>>,
    /// `runtime sealed`: the package's binaries read no `WEIR_` variable (`BuildOpts::sealed`).
    pub sealed: bool,
    /// The `package` line's width in characters, for diagnostics.
    pub width: usize,
}

impl Package {
    /// Whether the file whose module path under the package's root is `module` (`["sys",
    /// "ring"]` for `sys/ring.weir`) may use `unsafe` (S-Unsafe).
    pub fn allows_unsafe(&self, module: &[String]) -> bool {
        self.unsafe_modules.iter().any(|m| m == module)
    }

    /// The dependency named `name`.
    pub fn dep(&self, name: &str) -> Option<&Dep> {
        self.deps.iter().find(|d| d.name == name)
    }
}

/// A `dep` line (decision 4100): `dep <name> <source> [unsafe] [with { <effect>, … }]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dep {
    /// The depender's local alias for the dependency, which its `use` paths start with; the
    /// dependency is identified by its source, never by a name (decision 4100).
    pub name: String,
    pub source: Source,
    /// `unsafe`: the depender accepts a dependency whose manifest grants `unsafe` modules
    /// (R-UnsafeDep).
    pub unsafe_ok: bool,
    /// `with { … }`: the effects the dependency's `pub fn` entries may name (R-Ceiling); `None`
    /// when the line has no ceiling.
    pub ceiling: Option<Vec<EffectPath>>,
    /// The manifest line, 1-based, and its width in characters, for diagnostics.
    pub line: usize,
    pub width: usize,
}

/// Where a dependency's tree comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// `path <dir>`: a directory holding the package's `weir.pkg`, relative to the depending
    /// package's root unless absolute.
    Path(PathBuf),
    /// `git <url> rev <rev>`: one commit of a git repository whose root holds the package's
    /// `weir.pkg`, fetched by `weir fetch` into the cache (decision 4101).
    Git { url: String, rev: Rev },
}

/// A git commit id written in full: 40 (SHA-1) or 64 (SHA-256) lowercase hex digits, so a
/// revision names one tree and nothing is resolved (decision 4100).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Rev(String);

impl Rev {
    pub fn parse(s: &str) -> Option<Rev> {
        let hex = s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
        (hex && matches!(s.len(), 40 | 64)).then(|| Rev(s.to_string()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for Rev {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// An effect a ceiling names, as its depender writes it: a prelude effect (`Alloc`) or a module's
/// (`std::net::Net`); segments are identifiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectPath(Vec<String>);

impl EffectPath {
    /// The effect's Core W name (surface.md §11): `Net__std__net` for `std::net::Net`.
    pub fn core(&self) -> String {
        let (last, module) = self.0.split_last().expect("an effect path has a segment");
        std::iter::once(last.as_str())
            .chain(module.iter().map(String::as_str))
            .collect::<Vec<_>>()
            .join("__")
    }
}

impl std::fmt::Display for EffectPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0.join("::"))
    }
}

/// How a ceiling is written: `with { Alloc, std::net::Net }`.
pub fn ceiling_text(ceiling: &[EffectPath]) -> String {
    match ceiling {
        [] => "with {}".to_string(),
        es => {
            let names: Vec<String> = es.iter().map(EffectPath::to_string).collect();
            format!("with {{ {} }}", names.join(", "))
        }
    }
}

/// The path a ceiling writes the effect of Core W name `core` by: `std::cmp::Hash` for
/// `Hash__std__cmp`, `Alloc` for a prelude effect.
fn effect_path(core: &str) -> String {
    let mut segs = core.split("__");
    let name = segs.next().unwrap_or_default();
    segs.chain([name]).collect::<Vec<_>>().join("::")
}

/// S-Name for bare ceiling name `name` of `whose` ceiling (`dependency `x``, `package `p``), on
/// line `at` (line, width) of `manifest`, that no prelude effect has: it would never match,
/// since a module's effect is named by its path, so it names the paths of the loaded effects of
/// that name.
fn unknown_bare(
    name: &str,
    manifest: &Path,
    (whose, line, width): (&str, usize, usize),
    effects: &HashMap<&str, &crate::syntax::EffectDecl>,
) -> Diagnostic {
    let mut paths: Vec<String> = (effects.keys())
        .filter(|core| core.split("__").next() == Some(name) && core.contains("__"))
        .map(|core| format!("`{}`", effect_path(core)))
        .collect();
    paths.sort();
    let fix = match paths.as_slice() {
        [] => String::new(),
        ps => format!(": write its path, {}", ps.join(" or ")),
    };
    Diagnostic {
        code: Code::Surface(SRule::Name),
        severity: crate::diagnostics::Severity::Error,
        primary: graph::line_location(manifest, line, width),
        message: format!(
            "`{name}` in the ceiling of {whose} names no prelude effect, and a ceiling names any other effect by its path from the root{fix}"
        ),
        notes: Vec::new(),
        chain: Vec::new(),
        fixes: Vec::new(),
        tag: None,
    }
}

/// The directory `file` is in.
fn directory(file: &Path) -> &Path {
    match file.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    }
}

/// The package of the files in `dir`, with its root: the nearest directory holding a manifest,
/// from `dir` up, canonical. `Ok(None)` when no ancestor holds one; `Err` names an unreadable
/// or invalid manifest.
fn discover(dir: &Path) -> Result<Option<(PathBuf, Package)>, String> {
    let dir = std::fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for d in dir.ancestors() {
        let manifest = d.join(MANIFEST);
        if manifest.is_file() {
            return read_manifest(&manifest).map(|p| Some((d.to_path_buf(), p)));
        }
    }
    Ok(None)
}

/// The manifest at `path`, parsed; `Err` names it unreadable or invalid, with the line.
pub(crate) fn read_manifest(path: &Path) -> Result<Package, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    parse(&text).map_err(|(line, msg)| format!("{}:{line}: {msg}", path.display()))
}

/// `p` as a directory path: `.` for the empty path.
fn here(p: &Path) -> PathBuf {
    match p.as_os_str().is_empty() {
        true => PathBuf::from("."),
        false => p.to_path_buf(),
    }
}

/// Where the files of a directory sit in their package: the package, its root canonical and
/// as written from the directory (its last components dropped, or `..` appended, when that
/// names it, else canonical), and the directory's path from the root.
pub(crate) struct Site {
    pub canon: PathBuf,
    pub written: PathBuf,
    pub sub: Vec<String>,
    pub package: Package,
}

/// The site of `dir`: `Ok(None)` outside every package; `Err` names an unreadable or invalid
/// manifest.
pub(crate) fn site(dir: &Path) -> Result<Option<Site>, String> {
    let canon = std::fs::canonicalize(here(dir)).map_err(|e| format!("{}: {e}", dir.display()))?;
    let Some((root, package)) = discover(&canon)? else {
        return Ok(None);
    };
    let sub: Option<Vec<String>> = (canon.strip_prefix(&root).ok()).and_then(|rest| {
        (rest.components())
            .map(|c| c.as_os_str().to_str().map(str::to_string))
            .collect()
    });
    let Some(sub) = sub else {
        return Ok(None);
    };
    let mut written = dir.to_path_buf();
    for _ in &sub {
        if matches!(written.components().next_back(), Some(Component::Normal(_))) {
            written.pop();
        } else {
            written.push("..");
        }
    }
    if std::fs::canonicalize(here(&written)).ok().as_ref() != Some(&root) {
        written = root.clone();
    }
    // `./weir.pkg` and `./../b` are shown as `weir.pkg` and `../b`.
    let written = (written.components())
        .filter(|c| !matches!(c, Component::CurDir))
        .collect();
    Ok(Some(Site {
        canon: root,
        written,
        sub,
        package,
    }))
}

/// Where a package rooted at `root` (as written) reads dependency `dep` from (decision 4100):
/// a `path` directory from the root, a `git` revision from the cache, which `weir fetch` fills.
pub(crate) fn dep_root(root: &Path, dep: &Dep) -> DepRoot {
    match &dep.source {
        Source::Path(p) => DepRoot::Dir(root.join(p)),
        Source::Git { rev, .. } => match lock::tree_dir(rev) {
            Some(dir) if dir.is_dir() => DepRoot::Dir(dir),
            _ => DepRoot::Unfetched,
        },
    }
}

/// Where the files in `dir` sit in their package (surface.md §11), with where its dependencies
/// are read from. `None` outside every package and under an unreadable or invalid manifest,
/// which `Packages::of` reports.
pub fn root(dir: &Path) -> Option<PackageRoot> {
    let site = site(dir).ok()??;
    let deps = (site.package.deps.iter())
        .map(|d| (d.name.clone(), dep_root(&site.written, d)))
        .collect();
    Some(PackageRoot {
        name: site.package.name,
        root: site.written,
        sub: site.sub,
        unsafe_modules: site.package.unsafe_modules,
        deps,
    })
}

/// Reads module files and package manifests from disk.
pub struct FsLoader;

impl Loader for FsLoader {
    fn load(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        root(dir)
    }
}

/// `loader`, with the embedded std's files under `stdlib::ROOT` (decision 825): what every
/// program is elaborated through (`Analysis`'s loads).
pub struct Std<'a>(pub &'a dyn Loader);

impl Loader for Std<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        match stdlib::is_std(path) {
            true => stdlib::file(path).map(str::to_string),
            false => self.0.load(path),
        }
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        match stdlib::is_std(dir) {
            true => std_root(dir),
            false => self.0.package(dir),
        }
    }

    fn doc_test(&self, path: &Path) -> bool {
        self.0.doc_test(path)
    }

    fn beside_entry(&self, path: &Path) -> bool {
        self.0.beside_entry(path)
    }
}

/// The place of directory `dir` (under `stdlib::ROOT`) in the std package, whose `unsafe` lines
/// its embedded manifest gives (S-Unsafe, decision 2300).
fn std_root(dir: &Path) -> Option<PackageRoot> {
    let sub = (dir.strip_prefix(stdlib::ROOT).ok()?.components())
        .map(|c| match c {
            Component::Normal(s) => s.to_str().map(str::to_string),
            _ => None,
        })
        .collect::<Option<_>>()?;
    let manifest =
        stdlib::file(&Path::new(stdlib::ROOT).join(MANIFEST)).expect("std embeds its manifest");
    let std = parse(manifest).expect("std's manifest parses");
    Some(PackageRoot {
        name: stdlib::NAME.to_string(),
        root: Path::new(stdlib::ROOT).to_path_buf(),
        sub,
        unsafe_modules: std.unsafe_modules,
        deps: Default::default(),
    })
}

/// A program that loads every module of the package at or above `dir`, read through `loader`:
/// the path of an entry file at the package's root, named `<stem>.weir` apart from its modules
/// (`<stem>_.weir` when a module is named `stem`), and its text, one `use m::{};` per module of
/// `modules`. `weir doc <dir>` documents that program's package files, and `weir test <dir>` runs
/// their `#[test]`s. `Err` names a directory in no package, or a package with no module.
pub fn whole(dir: &Path, stem: &str, loader: &dyn Loader) -> Result<(PathBuf, String), String> {
    let pkg = loader
        .package(dir)
        .ok_or_else(|| format!("no `{MANIFEST}` at or above {}", dir.display()))?;
    let modules = modules(&pkg.root);
    if modules.is_empty() {
        return Err(format!("package `{}` has no `.weir` module", pkg.name));
    }
    let mut stem = stem.to_string();
    while (modules.iter()).any(|m| m.len() == 1 && m[0] == stem) {
        stem.push('_');
    }
    let src = (modules.iter())
        .map(|m| format!("use {}::{{}};\n", m.join("::")))
        .collect();
    Ok((pkg.root.join(format!("{stem}.weir")), src))
}

/// Every module of the package rooted at `root`: each `.weir` file under it, by its module path
/// under the root (`b::c` for `b/c.weir`), leaving out the directories of nested packages, hidden
/// ones and those that are no identifier, in path order. Each directory is walked once, by the
/// real directories that lead to it before any symbolic link does, and a link to a directory
/// outside the root is not followed, so a link cycle ends. `whole` and the language server's
/// completion (`lsp::declared::modules`) read it.
pub(crate) fn modules(root: &Path) -> Vec<Vec<String>> {
    struct Walk {
        /// The root, canonical.
        root: PathBuf,
        /// Each directory walked, canonical.
        seen: HashSet<PathBuf>,
        /// Each link to a directory met, with its module path, walked once no real directory is
        /// left.
        links: Vec<(PathBuf, Vec<String>)>,
        out: Vec<Vec<String>>,
    }
    fn walk(w: &mut Walk, dir: &Path, prefix: Vec<String>) {
        if !prefix.is_empty() && dir.join(MANIFEST).exists() {
            return;
        }
        let Ok(canon) = std::fs::canonicalize(dir) else {
            return;
        };
        if !canon.starts_with(&w.root) || !w.seen.insert(canon) {
            return;
        }
        let Ok(rd) = std::fs::read_dir(dir) else {
            return;
        };
        let mut names: Vec<(String, PathBuf, bool)> = rd
            .filter_map(Result::ok)
            .map(|e| {
                let link = e.file_type().is_ok_and(|t| t.is_symlink());
                (e.file_name().to_string_lossy().into_owned(), e.path(), link)
            })
            .collect();
        names.sort();
        for (name, path, link) in names {
            if path.is_dir() {
                if is_module_segment(&name) {
                    let mut p = prefix.clone();
                    p.push(name);
                    match link {
                        true => w.links.push((path, p)),
                        false => walk(w, &path, p),
                    }
                }
            } else if let Some(stem) = name.strip_suffix(".weir")
                && is_module_segment(stem)
            {
                let mut p = prefix.clone();
                p.push(stem.to_string());
                w.out.push(p);
            }
        }
    }
    let dir = here(root);
    let Ok(canon) = std::fs::canonicalize(&dir) else {
        return Vec::new();
    };
    let mut w = Walk {
        root: canon,
        seen: HashSet::new(),
        links: Vec::new(),
        out: Vec::new(),
    };
    walk(&mut w, &dir, Vec::new());
    let mut next = 0;
    while let Some((link, prefix)) = w.links.get(next).cloned() {
        next += 1;
        walk(&mut w, &link, prefix);
    }
    w.out.sort();
    w.out
}

/// Parses a manifest: one directive per line, `#` starts a comment, `package <name>` comes
/// first, then any number of `unsafe <module>` lines, each naming one module path under the
/// package's root (`unsafe sys::ring` for `sys/ring.weir`), `dep` lines (`parse_dep`), and at
/// most one `runtime sealed`. An error carries its 1-based line.
pub fn parse(text: &str) -> Result<Package, (usize, String)> {
    let mut name: Option<(String, usize)> = None;
    let mut unsafe_modules: Vec<Vec<String>> = Vec::new();
    let mut deps: Vec<Dep> = Vec::new();
    let (mut app, mut lib, mut width) = (None, None, 0);
    let mut sealed = false;
    for (i, raw) in text.lines().enumerate() {
        let line = i + 1;
        let body = raw.split_once('#').map_or(raw, |(code, _)| code);
        let words: Vec<&str> = body.split_whitespace().collect();
        match words.as_slice() {
            [] => {}
            ["package", n, rest @ ..] if name.is_none() && is_module_segment(n) => {
                name = Some(((*n).to_string(), line));
                (app, lib) = parse_self_ceilings(rest).map_err(|m| (line, m))?;
                width = raw.trim_end().chars().count();
            }
            ["package", n, ..] if name.is_none() => {
                let msg = format!("package name `{n}` is not an identifier without `__`");
                return Err((line, msg));
            }
            ["package", ..] if name.is_some() => {
                return Err((line, "duplicate `package` directive".into()));
            }
            ["package", ..] => return Err((line, "`package` takes one name".into())),
            _ if name.is_none() => {
                return Err((line, "the first directive must be `package <name>`".into()));
            }
            ["unsafe", m] => {
                let path: Vec<String> = m.split("::").map(str::to_string).collect();
                if !path.iter().all(|s| is_module_segment(s)) {
                    let msg = format!(
                        "`unsafe {m}` is not a module path: identifiers without `__` joined by `::`"
                    );
                    return Err((line, msg));
                }
                if unsafe_modules.contains(&path) {
                    return Err((line, format!("duplicate `unsafe {m}`")));
                }
                unsafe_modules.push(path);
            }
            ["unsafe", ..] => {
                let msg = "`unsafe` names one module the package permits `unsafe` in: `unsafe <module path>`";
                return Err((line, msg.into()));
            }
            ["dep", rest @ ..] => {
                let width = raw.trim_end().chars().count();
                let dep = parse_dep(rest, line, width).map_err(|m| (line, m))?;
                if deps.iter().any(|d| d.name == dep.name) {
                    return Err((line, format!("duplicate dependency `{}`", dep.name)));
                }
                deps.push(dep);
            }
            ["runtime", "sealed"] if sealed => {
                return Err((line, "duplicate `runtime sealed`".into()));
            }
            ["runtime", "sealed"] => sealed = true,
            ["runtime", ..] => {
                let msg = "`runtime` takes one word, `sealed`: the package's binaries read no `WEIR_` variable";
                return Err((line, msg.into()));
            }
            [directive, ..] => {
                return Err((line, format!("unknown directive `{directive}`")));
            }
        }
    }
    let (name, line) = name.ok_or((1, "missing `package <name>` directive".to_string()))?;
    Ok(Package {
        name,
        line,
        unsafe_modules,
        deps,
        app,
        lib,
        sealed,
        width,
    })
}

/// The words of a `package` line after its name: `app with { … }` and `lib with { … }`, each
/// at most once, in either order (R-Ceiling clauses 4–5).
type SelfCeilings = (Option<Vec<EffectPath>>, Option<Vec<EffectPath>>);
fn parse_self_ceilings(words: &[&str]) -> Result<SelfCeilings, String> {
    const FORM: &str = "a package line is `package <name>`, then `app with { <effect>, … }` and `lib with { <effect>, … }` if wanted";
    let (mut app, mut lib) = (None, None);
    let mut rest = words;
    while let [kind, "with", tail @ ..] = rest {
        let close = (tail.iter().position(|w| w.ends_with('}'))).ok_or_else(|| FORM.to_string())?;
        let ceiling = parse_ceiling(&tail[..=close].join(" "))?;
        let slot = match *kind {
            "app" => &mut app,
            "lib" => &mut lib,
            _ => return Err(format!("unexpected `{kind}`: {FORM}")),
        };
        if slot.replace(ceiling).is_some() {
            return Err(format!("`{kind} with {{ … }}` twice on the package line"));
        }
        rest = &tail[close + 1..];
    }
    match rest {
        [] => Ok((app, lib)),
        [word, ..] => Err(format!("unexpected `{word}`: {FORM}")),
    }
}

/// The words of a `dep` line after `dep`: `<name> path <dir>` or `<name> git <url> rev <rev>`,
/// then `unsafe` if the depender accepts its `unsafe` modules, then a ceiling `with { … }`.
fn parse_dep(words: &[&str], line: usize, width: usize) -> Result<Dep, String> {
    const FORM: &str = "`dep <name> path <dir>` or `dep <name> git <url> rev <full commit id>`, then `unsafe` and `with { <effect>, … }` if wanted";
    let [name, kind, rest @ ..] = words else {
        return Err(format!("a dependency is {FORM}"));
    };
    if !is_module_segment(name) {
        return Err(format!(
            "dependency name `{name}` is not an identifier without `__`"
        ));
    }
    if *name == crate::stdlib::NAME {
        return Err("`std` is built in, never a dependency".into());
    }
    let (source, rest) = match (*kind, rest) {
        ("path", [dir, rest @ ..]) => (Source::Path(PathBuf::from(dir)), rest),
        ("git", [url, "rev", rev, rest @ ..]) => {
            let rev = Rev::parse(rev).ok_or_else(|| {
                format!("`{rev}` is not a full commit id: 40 or 64 lowercase hex digits")
            })?;
            let url = (*url).to_string();
            (Source::Git { url, rev }, rest)
        }
        _ => return Err(format!("a dependency is {FORM}")),
    };
    let (unsafe_ok, rest) = match rest {
        ["unsafe", rest @ ..] => (true, rest),
        _ => (false, rest),
    };
    let ceiling = match rest {
        [] => None,
        ["with", rest @ ..] => Some(parse_ceiling(&rest.join(" "))?),
        [word, ..] => return Err(format!("unexpected `{word}`: a dependency is {FORM}")),
    };
    Ok(Dep {
        name: (*name).to_string(),
        source,
        unsafe_ok,
        ceiling,
        line,
        width,
    })
}

/// A ceiling's `{ <effect>, … }`: effect paths, each once, a trailing comma allowed.
fn parse_ceiling(text: &str) -> Result<Vec<EffectPath>, String> {
    let inner = (text.trim().strip_prefix('{'))
        .and_then(|t| t.strip_suffix('}'))
        .ok_or("a ceiling is `with { <effect>, … }`")?;
    let mut items: Vec<&str> = inner.split(',').map(str::trim).collect();
    if items.last() == Some(&"") {
        items.pop();
    }
    let mut out: Vec<EffectPath> = Vec::new();
    for item in items {
        let path = ItemPath::parse(item)
            .ok_or_else(|| format!("`{item}` in a ceiling is not an effect's path"))?;
        let path = EffectPath(path.0);
        if out.contains(&path) {
            return Err(format!("`{item}` is in the ceiling twice"));
        }
        out.push(path);
    }
    Ok(out)
}

/// How a function's current interface compares with its committed lines
/// (`InterfaceReader::order`): the order `interface_diff` judges a changed entry by.
pub fn order_by<'r>(
    reader: &'r InterfaceReader<'_>,
) -> impl Fn(&ItemInterface, &[&str]) -> Result<InterfaceOrder, (usize, String)> + 'r {
    |item, old| {
        let lines: Vec<&str> = item.lines.iter().map(|l| l.text.as_str()).collect();
        reader.order(item.item.name(), &lines, old)
    }
}

/// The items declared in `file` that its `.iface` commits, in header order: the `pub` ones, and
/// those of `rows`.
fn committed_items<'r>(
    sm: &SourceMap,
    items: &'r [ItemInterface],
    rows: &'r [ItemInterface],
    file: FileId,
) -> Vec<&'r ItemInterface> {
    let mut out: Vec<&ItemInterface> = (items.iter().filter(|i| i.public))
        .chain(rows)
        .filter(|i| sm.range(i.decl).0 == file)
        .collect();
    out.sort_by(|a, b| a.header.cmp(&b.header));
    out
}

/// R-Interface for one program file: its `pub` items against the committed `.iface` beside
/// it, which `weir interface --bless` writes; `bless` is the clause saying how (the command
/// that does, run for the file's own package). A committed `pub fn` entry is the function's
/// declaration: its callers read it, and the body's interface must stay below it (`reader`'s
/// order); one the body exceeds is reported at the item, with a fix writing the entry the
/// body needs (a suggestion: widening may break callers). Any other difference in an item's
/// entry is reported at the item, a missing entry with a fix writing it; a malformed line or
/// an entry for an item the file no longer has `pub` is reported at line 1 of the file. Messages
/// and fix titles name items as the author writes them (`syntax::rename`; decision 1531), the
/// `.iface` lines they quote and a stale entry's item included, though the file itself records
/// Core W names.
fn interface_diags(
    sm: &SourceMap,
    file: FileId,
    path: &str,
    pubs: &[&ItemInterface],
    reader: &InterfaceReader,
    bless: &str,
) -> Vec<Diagnostic> {
    let iface = Path::new(path).with_extension("iface");
    let shown = iface.display();
    let rule = |span: Span, msg: String| {
        let msg = rename(sm, span, &msg);
        bare(sm, Code::Package(PackageRule::Interface), span, &msg)
    };
    // A drop glue's entry is named by its struct.
    let who = |i: &ItemInterface| match &i.item {
        InterfaceItem::Drop(n) => format!("the drop of `{n}`"),
        i => format!("`{}`", i.name()),
    };
    let line_one = Span {
        file,
        item: ItemId::FILE,
        lo: 0,
        hi: 1,
    };
    let (committed, exists) = match std::fs::read_to_string(&iface) {
        Ok(text) => (text, true),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (String::new(), false),
        Err(e) => return vec![rule(line_one, format!("`{shown}` cannot be read: {e}"))],
    };
    // A missing file is one difference, whatever the number of items it would commit.
    if !exists {
        if pubs.is_empty() {
            return Vec::new();
        }
        let items = match pubs.iter().filter(|i| i.public).count() {
            0 => "what the file lets others run".to_string(),
            1 => "the file's `pub` item".to_string(),
            n => format!("the file's {n} `pub` items"),
        };
        let mut d = rule(
            line_one,
            format!("`{shown}` is missing: it commits the interfaces of {items}; {bless}"),
        );
        d.fixes.push(Fix {
            class: FixClass::MachineApplicable,
            title: format!("write `{shown}`"),
            edits: vec![file_edit(
                &iface.to_string_lossy(),
                "",
                interface_file_text(pubs.iter().copied()),
            )],
        });
        return vec![d];
    }
    let order = order_by(reader);
    let diff = interface_diff(
        &committed,
        InterfaceHolds::Pub,
        pubs.iter().copied(),
        Some(&order),
    );
    let mut out: Vec<Diagnostic> = (diff.malformed.iter())
        .map(|m| rule(line_one, format!("`{shown}` {m}; {bless}")))
        .collect();
    // A fix writing `item`'s current entry into the `.iface`.
    let write = |item: &ItemInterface, class: FixClass, title: String| Fix {
        class,
        title: rename(sm, item.decl, &title).into_owned(),
        edits: vec![file_edit(
            &iface.to_string_lossy(),
            &committed,
            interface_with_entry(&committed, item),
        )],
    };
    for h in &diff.hunks {
        let lines = (h.removed.iter().map(|l| format!("`-   {l}`")))
            .chain(h.added.iter().map(|l| format!("`+   {l}`")));
        let mut fix = None;
        let (span, msg) = match h.change {
            InterfaceChange::Added(i) => {
                let name = who(i);
                let what = format!("{name} has no entry in `{shown}`");
                let title = format!("publish {name}'s interface in `{shown}`");
                fix = Some(write(i, FixClass::MachineApplicable, title));
                (i.decl, what)
            }
            InterfaceChange::Changed(i) => {
                let lines: Vec<String> = lines.collect();
                let name = i.item.name();
                let what = match &h.order {
                    Some(Ok(InterfaceOrder::Wider)) => {
                        let title = format!("widen `{name}`'s declaration in `{shown}`");
                        fix = Some(write(i, FixClass::Suggestion, title));
                        format!(
                            "`{name}`'s body exceeds its declaration in `{shown}`, which its callers read: {}; widening it may break callers",
                            lines.join(", ")
                        )
                    }
                    Some(Err((line, why))) => {
                        format!("`{name}`'s entry in `{shown}` does not read back: `{line}`: {why}")
                    }
                    _ => format!(
                        "{}'s interface differs from its entry in `{shown}`: {}",
                        who(i),
                        lines.join(", ")
                    ),
                };
                (i.decl, what)
            }
            InterfaceChange::Signature(i, old) => {
                let header = [format!("`- {old}`"), format!("`+ {}`", h.header)];
                let lines: Vec<String> = header.into_iter().chain(lines).collect();
                let what = format!(
                    "{}'s signature differs from its entry in `{shown}`: {}",
                    who(i),
                    lines.join(", ")
                );
                (i.decl, what)
            }
            InterfaceChange::Removed(name) => (
                line_one,
                format!(
                    "`{shown}` has an entry for `{name}`, which is not a `pub` item of `{path}`"
                ),
            ),
        };
        let mut d = rule(span, format!("{msg}; {bless}"));
        d.fixes.extend(fix);
        out.push(d);
    }
    out
}

/// What a stale import lacks (`stale_imports`): the called functions its `.iface` has no entry
/// for, and those whose entry is of another signature or does not read back.
#[derive(Default)]
struct Stale<'p> {
    missing: Vec<&'p str>,
    other: Vec<&'p str>,
}

/// The modules `prog`'s entry reads by their committed entries alone (`Interfaces::imports`)
/// whose entries do not serve it.
fn stale_imports<'p>(
    prog: &'p crate::syntax::Program,
    reader: &InterfaceReader,
) -> BTreeMap<FileId, Stale<'p>> {
    let interfaces = &prog.interfaces;
    // What a `const`'s run enters is loaded with its body, which serves where no entry does.
    let read = |f: &&crate::syntax::FnDecl| {
        f.public && interfaces.imports.contains(&f.span.file) && !interfaces.run.contains(&f.name)
    };
    let mut stale: BTreeMap<FileId, Stale<'p>> = BTreeMap::new();
    for f in prog.fns.iter().filter(read) {
        match interfaces.entries.get(&f.name) {
            None => stale.entry(f.span.file).or_default().missing.push(&f.name),
            Some(e) => {
                let lines: Vec<&str> = e.lines.iter().map(String::as_str).collect();
                let same = reader.header(&f.name).as_deref() == Some(e.header.as_str());
                if !same || reader.read(&f.name, &lines).is_err() {
                    stale.entry(f.span.file).or_default().other.push(&f.name);
                }
            }
        }
    }
    stale
}

/// R-Interface for each stale import of `an`'s entry (`stale_imports`), in one report at the
/// line that loads the module. Whether a body stays within its entry is its own module's
/// check's.
fn import_diags(
    an: &Analysis,
    prog: &crate::syntax::Program,
    reader: &InterfaceReader,
) -> Vec<Diagnostic> {
    let sm = an.sources();
    let files = an.elaboration().map_or(&[][..], |e| &e.files);
    let named = |fs: &[&str]| {
        let named: Vec<String> = fs.iter().map(|f| format!("`{f}`")).collect();
        named.join(", ")
    };
    (stale_imports(prog, reader).into_iter())
        .filter_map(|(file, Stale { missing, other })| {
            let f = files.iter().find(|f| f.id == file)?;
            let iface = Path::new(&f.name).with_extension("iface");
            let why = match (missing.is_empty(), other.is_empty()) {
                _ if !iface.is_file() => "is missing".to_string(),
                (false, true) => format!("has no entry for {}", named(&missing)),
                (true, _) => format!("has another signature of {}", named(&other)),
                (false, false) => format!(
                    "has no entry for {}, and another signature of {}",
                    named(&missing),
                    named(&other)
                ),
            };
            let msg = format!(
                "`{}`, which this check reads the module by, {why}; `weir interface --bless --lib {}` rewrites it",
                iface.display(),
                f.name
            );
            Some(bare(sm, Code::Import, f.imported, &rename(sm, f.imported, &msg)))
        })
        .collect()
}

/// The program `weir interface --bless --lib` blesses, at `path` with text `src`: its module,
/// the rest of its package read by their entries (`LoadOptions::imports`), but for the modules
/// it lies on a circle of imports with whose entries are stale. Neither side of such a circle
/// could be blessed first, so those are read whole and blessed with it.
pub fn load_to_bless(path: &str, src: &str, loader: &dyn Loader, opts: LoadOptions) -> Analysis {
    let mut beside = Vec::new();
    loop {
        let read = Beside {
            inner: loader,
            files: &beside,
        };
        let an = Analysis::load(path, src, &read, opts);
        let more = stale_circle(&an);
        if more.is_empty() {
            return an;
        }
        beside.extend(more);
    }
}

/// The stale imports of `an`'s entry (`stale_imports`) that import it, directly or through
/// others.
fn stale_circle(an: &Analysis) -> Vec<PathBuf> {
    let (Ok(prog), Some(e)) = (an.program(), an.elaboration()) else {
        return Vec::new();
    };
    // The files that reach the entry, by their `use` lines backwards.
    let mut circle = HashSet::from([an.entry_file()]);
    let mut work = vec![an.entry_file()];
    while let Some(to) = work.pop() {
        for f in e.files.iter().filter(|f| f.uses.values().any(|&u| u == to)) {
            if circle.insert(f.id) {
                work.push(f.id);
            }
        }
    }
    let stale = stale_imports(prog, &InterfaceReader::new(prog));
    (e.files.iter())
        .filter(|f| stale.contains_key(&f.id) && circle.contains(&f.id))
        .map(|f| PathBuf::from(&f.name))
        .collect()
}

/// A loader reading `files` whole beside the entry (`load_to_bless`).
struct Beside<'a> {
    inner: &'a dyn Loader,
    files: &'a [PathBuf],
}

impl Loader for Beside<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        self.inner.load(path)
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        self.inner.package(dir)
    }

    fn doc_test(&self, path: &Path) -> bool {
        self.inner.doc_test(path)
    }

    fn beside_entry(&self, path: &Path) -> bool {
        self.files.iter().any(|f| f == path)
    }
}

/// Replaces the file at `path` with one holding `text`: a fresh file beside it, with the
/// replaced file's permissions, renamed over it. A symlink at `path` is replaced, never written
/// through, and no reader sees a partly written file, nor does a failed write leave one.
#[expect(
    clippy::disallowed_methods,
    reason = "writes the host's disk (`weir fmt --write`, the lock file), never in the engine"
)]
pub(crate) fn replace(path: &Path, text: &str) -> Result<(), String> {
    let fail = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let name = path.file_name().expect("a replaced path names a file");
    let mut temp_name = std::ffi::OsString::from(".");
    temp_name.push(name);
    temp_name.push(format!(".{}.tmp", std::process::id()));
    let temp = directory(path).join(temp_name);
    let perms = std::fs::symlink_metadata(path)
        .ok()
        .filter(|m| m.is_file())
        .map(|m| m.permissions());
    // `create_new` fails on anything already at `temp`, a symlink included.
    let written = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)
        .and_then(|mut f| {
            f.write_all(text.as_bytes())?;
            perms.map_or(Ok(()), |p| f.set_permissions(p))
        });
    if let Err(e) = written.and_then(|()| std::fs::rename(&temp, path)) {
        let _ = std::fs::remove_file(&temp);
        return Err(fail(path, e));
    }
    Ok(())
}

/// A program file in a package: its id, its path, its package's graph node, its package, and
/// its module path under the package's root (`["sys", "ring"]` for `sys/ring.w`).
struct Member {
    file: FileId,
    path: String,
    node: usize,
    package: Package,
    module: Vec<String>,
}

/// The packages of a program's files (decisions 421, 571, 4100): each user file, the entry and
/// each module, belongs to the package of the nearest ancestor directory holding a manifest,
/// and that package's rules apply to it alone; the packages and, transitively, their
/// dependencies form the dependency graph, whose rules the manifests decide.
#[derive(Default)]
pub struct Packages {
    members: Vec<Member>,
    graph: graph::Graph,
    /// The graph node of each user file in a package.
    file_node: HashMap<FileId, usize>,
    /// The entry of a doc test's program (`of_doc_test`): a root written in a doc comment and
    /// no module of its package, so it commits no interface.
    doc_entry: Option<FileId>,
}

impl Packages {
    /// The package of each of `an`'s user files, those in none left out, and the dependency
    /// graph from them; `Err` names an unreadable or invalid manifest of one of its packages.
    pub fn of(an: &Analysis) -> Result<Packages, String> {
        let mut by_dir: HashMap<PathBuf, Option<(PathBuf, Vec<String>)>> = HashMap::new();
        let mut starts: Vec<graph::Start> = Vec::new();
        let mut files = Vec::new();
        // The embedded std is checked by its own suite and is in no graph (decision 825).
        for (file, path) in an.user_files() {
            if crate::stdlib::is_std(Path::new(path)) {
                continue;
            }
            let dir = directory(Path::new(path));
            let at = match by_dir.get(dir) {
                Some(at) => at.clone(),
                None => {
                    let at = site(dir)?.map(|s| {
                        let at = (s.canon.clone(), s.sub);
                        if !starts.iter().any(|t| t.canon == s.canon) {
                            starts.push(graph::Start {
                                canon: s.canon,
                                shown: s.written,
                                package: s.package,
                            });
                        }
                        at
                    });
                    by_dir.insert(dir.to_path_buf(), at.clone());
                    at
                }
            };
            if let Some(at) = at {
                files.push((file, path.to_string(), at));
            }
        }
        // A git dependency is read where `weir fetch` put it; one not there is R-Lock.
        let mut cached = |_: &Dep, _: &str, rev: &Rev| -> Result<Option<PathBuf>, String> {
            Ok(lock::tree_dir(rev).filter(|d| d.is_dir()))
        };
        let mut graph = graph::Graph::walk(starts, &mut cached)?;
        let locks = graph.lock_problems();
        graph.problems.extend(locks);
        let mut members = Vec::new();
        let mut file_node = HashMap::new();
        for (file, path, (canon, mut module)) in files {
            let node = graph.node(&canon).expect("every start is a node");
            file_node.insert(file, node);
            let stem = Path::new(&path).file_stem().map(|s| s.to_string_lossy());
            module.extend(stem.map(|s| s.into_owned()));
            members.push(Member {
                file,
                path,
                node,
                package: graph.nodes[node].package.clone(),
                module,
            });
        }
        Ok(Packages {
            members,
            graph,
            file_node,
            doc_entry: None,
        })
    }

    /// `of` for a doc test's program (`doc::doctest`), whose entry is the block, loaded at its
    /// package's root: a root, never a library module, so it owes no `.iface` (R-Interface)
    /// whatever `pub` items it declares; every other rule of its package holds it, its `app`
    /// ceiling among them.
    pub fn of_doc_test(an: &Analysis) -> Result<Packages, String> {
        let mut p = Packages::of(an)?;
        p.doc_entry = Some(an.entry_file());
        Ok(p)
    }

    /// Whether no file of the program is in a package.
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// The name of user file `file`'s package, when it is in one.
    pub fn package_name(&self, file: FileId) -> Option<&str> {
        let m = self.members.iter().find(|m| m.file == file)?;
        Some(&m.package.name)
    }

    /// Whether a binary whose `main` is in user file `file` reads no `WEIR_` variable, as its own
    /// package's manifest says.
    pub fn sealed(&self, file: FileId) -> bool {
        self.members
            .iter()
            .any(|m| m.file == file && m.package.sealed)
    }

    /// Whether user file `file` is one of the program's own: in the entry's package, or, for an
    /// entry in no package, in none either; std's files never are. `weir test` runs the
    /// `#[test]`s of these alone, so a dependency's tests stay its own (systems.md §13.1).
    pub fn own(&self, an: &Analysis, file: FileId) -> bool {
        let std = an.program().is_ok_and(|p| p.std_files.contains(&file));
        !std && self.file_node.get(&file) == self.file_node.get(&an.entry_file())
    }

    /// The diagnostics the packages add to `an`: the dependency graph's, at their manifest or
    /// lockfile lines; R-Interface per difference between a file's `pub` items and its
    /// `.iface`, a dependency's files included, whichever command loads them; S-Unsafe per
    /// `unsafe` block or extern's declared row in a Core W file whose module its package's
    /// manifest does not permit `unsafe` in (a surface file's are reported at elaboration); and
    /// R-Ceiling per effect a dependency's `pub fn` names outside the ceiling its depender
    /// gives it. Only the graph's when the program does not parse.
    pub fn diagnostics(&self, an: &Analysis) -> Vec<Diagnostic> {
        self.reported(an, true)
    }

    /// `diagnostics` of a program run from the check this binary kept of it (`Analysis::kept`),
    /// without the R-Interface part, which needs the check: a check is kept only when
    /// `diagnostics` reported nothing, and that part is a function of the check's interfaces
    /// (of the program) and of each member's committed `.iface`, which the load reads through
    /// its loader at the same path (`surface::committed_interfaces`), so both are in the key.
    pub fn kept_diagnostics(&self, an: &Analysis) -> Vec<Diagnostic> {
        self.reported(an, false)
    }

    /// `diagnostics`, its R-Interface part only when `interfaces`.
    fn reported(&self, an: &Analysis, interfaces: bool) -> Vec<Diagnostic> {
        let mut out: Vec<Diagnostic> = (self.graph.problems.iter())
            .map(graph::Problem::diagnostic)
            .collect();
        let Ok(prog) = an.program() else {
            return out;
        };
        let sm = an.sources();
        if self.members.is_empty() {
            return out;
        }
        if interfaces {
            let checked = an.interfaces().expect("parsed");
            let reader = InterfaceReader::new(prog);
            let rows = self.rows(an, prog, checked);
            let read = &prog.interfaces.imports;
            out.extend(import_diags(an, prog, &reader));
            for m in (self.members.iter())
                .filter(|m| Some(m.file) != self.doc_entry && !read.contains(&m.file))
            {
                let pubs = committed_items(sm, checked, &rows, m.file);
                let bless = self.bless_clause(an, m);
                out.extend(interface_diags(sm, m.file, &m.path, &pubs, &reader, &bless));
            }
        }
        let code = Code::Surface(SRule::Unsafe);
        // A declared extern row is a trust assertion, as an `unsafe` block is (R-NoAmbient).
        let unsafes = prog.unsafes.iter().map(|s| (*s, "an `unsafe` block"));
        let rows = (prog.externs.iter()).filter(|x| x.row.is_some() && x.as_static().is_none());
        let rows = rows.map(|x| (x.span, "an extern's declared row"));
        for (span, what) in unsafes.chain(rows) {
            let file = sm.range(span).0;
            // The prelude is in no package, and elaboration gates a surface file.
            let Some(m) = (self.members.iter())
                .find(|m| m.file == file && Path::new(&m.path).extension() == Some("w".as_ref()))
            else {
                continue;
            };
            if !m.package.allows_unsafe(&m.module) {
                let msg = unsafe_denied(&m.package.name, &m.module, what);
                out.push(bare(sm, code, span, &msg));
            }
        }
        // W-Export clause 4: the entry's package alone exports.
        let own = self.file_node.get(&an.entry_file());
        for f in prog.fns.iter().filter(|f| f.export.is_some()) {
            let node = self.file_node.get(&sm.range(f.span).0);
            if let Some(&n) = node.filter(|_| node != own) {
                let msg = format!(
                    "`{}` is an export of `{}`, a dependency: a program would define for C a symbol it never wrote, so export a function of its own that calls it",
                    rename(sm, f.span, &f.name),
                    self.graph.nodes[n].package.name
                );
                out.push(bare(
                    sm,
                    Code::Check(crate::check::Rule::Export),
                    f.span,
                    &msg,
                ));
            }
        }
        out.extend(self.ceiling_diags(an, prog));
        out
    }

    /// What the packages' `.iface` files commit beside their `pub` items: the row of each other
    /// item that runs for a depender (`reach`), as `checked`, the program's interfaces, state it.
    fn rows(
        &self,
        an: &Analysis,
        prog: &crate::syntax::Program,
        checked: &[ItemInterface],
    ) -> Vec<ItemInterface> {
        let sm = an.sources();
        let whose = |s: Span| match self.file_node.contains_key(&sm.range(s).0) {
            true => Whose::Own,
            false => Whose::Other,
        };
        let of: HashMap<&str, &ItemInterface> =
            checked.iter().map(|i| (i.item.name(), i)).collect();
        let answers = |h: &str| {
            let i = of.get(h)?;
            reach::answer(i.lines.iter().map(|l| l.text.as_str()))
        };
        (reach::reached(prog, an.surface_names(), &whose, &answers).into_iter())
            .filter(|i| !matches!(i.item, ItemRef::Fn(f) if f.public))
            .filter_map(|i| {
                let item = i.code?;
                let checked = of.get(item.name()).filter(|c| c.item == item)?;
                interface_row_entry(checked, !i.takes.is_empty(), i.answers)
            })
            .collect()
    }

    /// The packages `node` depends on, through any number of `dep` lines.
    fn beneath(&self, node: usize) -> Vec<usize> {
        let mut met = vec![node];
        let mut k = 0;
        while k < met.len() {
            let from = met[k];
            for e in self.graph.edges.iter().filter(|e| e.from == from) {
                if !met.contains(&e.to) {
                    met.push(e.to);
                }
            }
            k += 1;
        }
        met.split_off(1)
    }

    /// R-Ceiling (decision 4102): for each `dep` line with a ceiling, or without one to a
    /// package that declares a `lib` ceiling for itself (clause 5), each item of a loaded file
    /// that the dependency lets its depender run (`reach`), as its declared row (a `pub fn`'s
    /// committed header) and its committed entry's ambient lines state it, each closure type it
    /// is declared with and each `pub` extern's row name only effects the ceiling admits: those it lists
    /// and the effects they include (`effect Alloc : Free`), or effects the dependency declares
    /// itself, whose handlers its callers choose, unless it is a foreign effect, whose `link`
    /// handler the root installs (W-Root clause 6). A ground atom of an ambient line (`foreign`,
    /// `block`, …) is admitted only when listed by its ground name; `diverge` is no authority
    /// and is not bounded. A ceiling names an effect by its path from the root, a prelude effect
    /// bare: a bare name that is no prelude effect or ground atom is S-Name at the `dep` line,
    /// naming the paths of the loaded effects so named (`std::cmp::Hash` for `Hash`).
    /// Then the entry package's own ceilings (`self_ceiling_diags`).
    fn ceiling_diags(&self, an: &Analysis, prog: &crate::syntax::Program) -> Vec<Diagnostic> {
        let effects: HashMap<&str, &crate::syntax::EffectDecl> = (prog.effects.iter())
            .map(|e| (e.name.as_str(), e))
            .collect();
        let mut out = Vec::new();
        for &e in &self.graph.edges {
            let dep = self.graph.dep(e);
            let own = &self.graph.nodes[e.to].package;
            let (ceiling, written) = match (&dep.ceiling, &own.lib) {
                (Some(c), _) => (c, true),
                (None, Some(c)) => (c, false),
                (None, None) => continue,
            };
            let manifest = self.graph.manifest(e.from);
            let whose = format!("dependency `{}`", dep.name);
            let admitted = match written {
                true => self.admitted(
                    an,
                    (e.from, Some(e.to)),
                    ceiling,
                    &effects,
                    (&whose, dep.line, dep.width),
                    &mut out,
                ),
                // The dependency's own names, which its manifest reports itself.
                false => self.admitted(
                    an,
                    (e.to, Some(e.to)),
                    ceiling,
                    &effects,
                    (&whose, dep.line, dep.width),
                    &mut Vec::new(),
                ),
            };
            let (at, note) = match written {
                true => (
                    graph::line_location(&manifest, dep.line, dep.width),
                    format!(
                        "the ceiling of dependency `{}`: widen it here, or narrow the dependency",
                        dep.name
                    ),
                ),
                false => {
                    let theirs = self.graph.manifest(e.to);
                    (
                        graph::line_location(&theirs, own.line, own.width),
                        format!(
                            "the `lib` ceiling package `{}` declares for itself, which a `dep` line without one takes",
                            own.name
                        ),
                    )
                }
            };
            let gives = format!(
                "that `{}` gives dependency `{}`",
                manifest.display(),
                dep.name
            );
            out.extend(self.pub_outside(
                an,
                prog,
                e.to,
                (&admitted, ceiling, &effects),
                &gives,
                (at, note),
            ));
        }
        out.extend(self.self_ceiling_diags(an, prog, &effects));
        out
    }

    /// What `ceiling`, written in node `from`'s manifest to bound what node `of` lets others run
    /// (`None`: a root grant), admits: the Core W name of each effect it names and of the effects
    /// that one includes, but what an effect of `of`'s own or of a package beneath it includes,
    /// which those choose, and each ground atom it names by its ground name; a bare name that is
    /// no prelude effect or ground atom is S-Name at `line` (the manifest line, as `unknown_bare`
    /// takes it), into `out`.
    fn admitted(
        &self,
        an: &Analysis,
        (from, of): (usize, Option<usize>),
        ceiling: &[EffectPath],
        effects: &HashMap<&str, &crate::syntax::EffectDecl>,
        line: (&str, usize, usize),
        out: &mut Vec<Diagnostic>,
    ) -> Admits {
        let mut admits = Admits {
            names: Vec::new(),
            ground: Ground::NONE,
        };
        let mut bounded = of.map_or(Vec::new(), |n| self.beneath(n));
        bounded.extend(of);
        let theirs = |d: &crate::syntax::EffectDecl| {
            let file = an.sources().range(d.span).0;
            (self.file_node.get(&file)).is_some_and(|n| bounded.contains(n))
        };
        for path in ceiling {
            let name = self.effect_core(from, path);
            match effects.get(name.as_str()) {
                Some(&d) => {
                    let mut left = vec![d];
                    while let Some(d) = left.pop() {
                        if admits.names.contains(&d.name) {
                            continue;
                        }
                        admits.names.push(d.name.clone());
                        if !theirs(d) {
                            left.extend(d.parents.iter().filter_map(|p| effects.get(&*p.name)));
                        }
                    }
                }
                None if path.0.len() == 1 => match GroundAtom::from_name(&name) {
                    Some(g) => admits.ground = admits.ground.with(g),
                    None => {
                        let manifest = self.graph.manifest(from);
                        out.push(unknown_bare(&name, &manifest, line, effects));
                    }
                },
                None => admits.names.push(name),
            }
        }
        admits
    }

    /// R-Ceiling at each item node `node` lets code outside it run (`reach`) that names an
    /// effect outside `admitted` (of `ceiling`, as written) which neither the package nor the
    /// item's own declares; the message says whose ceiling (`gives`) and the note points at it
    /// (`at`).
    fn pub_outside(
        &self,
        an: &Analysis,
        prog: &crate::syntax::Program,
        node: usize,
        (admitted, ceiling, effects): (
            &Admits,
            &[EffectPath],
            &HashMap<&str, &crate::syntax::EffectDecl>,
        ),
        gives: &str,
        (at, note): (crate::diagnostics::Location, String),
    ) -> Vec<Diagnostic> {
        let sm = an.sources();
        let node_of = |span: Span| self.file_node.get(&sm.range(span).0).copied();
        let beneath = self.beneath(node);
        let whose = |span: Span| match node_of(span) {
            Some(n) if n == node => Whose::Own,
            Some(n) if beneath.contains(&n) => Whose::Beneath,
            _ => Whose::Other,
        };
        // A foreign effect is authority the root supplies, not a handler the caller picks.
        let own = |eff: &str, at: Span| {
            (effects.get(eff)).is_some_and(|d| {
                let of = node_of(d.span);
                of == Some(node) || of == node_of(at)
            }) && !reach::foreign(prog, eff)
        };
        let mut out = Vec::new();
        for i in reach::reached(prog, an.surface_names(), &whose, &committed_answers(prog)) {
            let (name, span) = (rename(sm, i.span(), i.name()), i.span());
            // `H::_`, the clause of an effect-generic handler.
            let name = name.strip_suffix("::_").unwrap_or(&name);
            let mut outside: Vec<(String, String, &str)> = Vec::new();
            let mut ask = |who: &dyn Fn() -> String, eff: String, how| {
                if !outside.iter().any(|(_, o, _)| *o == eff) {
                    outside.push((who(), eff, how));
                }
            };
            if i.code.is_some() {
                let who = || match i.item {
                    ItemRef::Struct(_) => format!("the drop of `{name}`"),
                    _ => format!("`{name}`"),
                };
                for &e in &i.takes {
                    if !own(e, span) && !admitted.names.iter().any(|n| n == e) {
                        ask(&who, e.to_string(), "takes");
                    }
                }
                for atom in ambient_atoms(committed_lines(prog, i.name())) {
                    if let Some(atom) = admitted.outside(&atom) {
                        ask(&who, atom, "performs with no capability");
                    }
                }
            }
            for eff in &i.closures {
                if !own(eff, span) && !admitted.names.iter().any(|n| n == eff) {
                    let who = || format!("a boxed closure in `{name}`");
                    ask(&who, eff.to_string(), "takes");
                }
            }
            if let ItemRef::Extern(x) = i.item {
                let who = || format!("extern `{name}`");
                for atom in extern_row(x) {
                    if let Some(atom) = admitted.outside(&atom) {
                        ask(&who, atom, "performs");
                    }
                }
            }
            // Of a package beneath, which the ceiling bounds as the dependency's own code, it is that
            // package's to narrow.
            let of = (node_of(span).filter(|&n| n != node)).map(|n| &self.graph.nodes[n].package);
            let through = of.map_or(String::new(), |p| {
                format!(" and so package `{}`, which it depends on", p.name)
            });
            let gives = format!("{gives}{through}");
            let note = of.map_or(note.clone(), |p| {
                note.replace(
                    "narrow the dependency",
                    &format!("narrow package `{}`", p.name),
                )
            });
            for (who, eff, how) in outside {
                let msg = format!(
                    "{who} {how} `{}`, outside the ceiling `{}` {gives}",
                    effect_path(&eff),
                    ceiling_text(ceiling),
                );
                let mut d = bare(sm, Code::Package(PackageRule::Ceiling), span, &msg);
                d.notes.push(crate::diagnostics::Note {
                    location: at.clone(),
                    message: note.clone(),
                });
                out.push(d);
            }
        }
        out
    }

    /// R-Ceiling clauses 4–5 on the entry's package: its `app` ceiling bounds the capabilities of
    /// each `main` and `#[test]` in its files (the root grant) and each of their externs'
    /// declared rows (`foreign` for one without a row), its `lib` ceiling its `pub fn` entries as
    /// a depender's ceiling would. Effect names and ground atoms, not clause rows: what a package
    /// may name is its authority; `diverge` is no authority.
    fn self_ceiling_diags(
        &self,
        an: &Analysis,
        prog: &crate::syntax::Program,
        effects: &HashMap<&str, &crate::syntax::EffectDecl>,
    ) -> Vec<Diagnostic> {
        let mut out = Vec::new();
        let sm = an.sources();
        let Some(&node) = self.file_node.get(&an.entry_file()) else {
            return out;
        };
        let pkg = &self.graph.nodes[node].package;
        let manifest = self.graph.manifest(node);
        let node_of = |span: Span| self.file_node.get(&sm.range(span).0).copied();
        let whose = format!("package `{}`", pkg.name);
        let line = (whose.as_str(), pkg.line, pkg.width);
        let at = graph::line_location(&manifest, pkg.line, pkg.width);
        let gives = format!(
            "that package `{}` gives itself in `{}`",
            pkg.name,
            manifest.display()
        );
        if let Some(app) = &pkg.app {
            let admitted = self.admitted(an, (node, None), app, effects, line, &mut out);
            let mut outside: Vec<(Span, String, String)> = Vec::new();
            let roots = (prog.fns.iter()).filter(|f| f.is_root() && node_of(f.span) == Some(node));
            for f in roots {
                for cap in f
                    .caps
                    .iter()
                    .filter(|c| !admitted.names.contains(&c.effect))
                {
                    let who = rename(sm, f.span, &f.name).into_owned();
                    outside.push((cap.span, format!("`{who}` takes"), cap.effect.clone()));
                }
            }
            for x in prog
                .externs
                .iter()
                .filter(|x| node_of(x.span) == Some(node))
            {
                for atom in extern_row(x) {
                    if let Some(atom) = admitted.outside(&atom) {
                        outside.push((x.span, format!("extern `{}` performs", x.name), atom));
                    }
                }
            }
            for (span, how, eff) in outside {
                let msg = format!(
                    "{how} `{}`, outside the `app` ceiling `{}` {gives}: it bounds the root grant",
                    effect_path(&eff),
                    ceiling_text(app),
                );
                let mut d = bare(sm, Code::Package(PackageRule::Ceiling), span, &msg);
                d.notes.push(crate::diagnostics::Note {
                    location: at.clone(),
                    message: format!(
                        "the `app` ceiling of package `{}`: widen it here, or narrow the grant",
                        pkg.name
                    ),
                });
                out.push(d);
            }
        }
        if let Some(lib) = &pkg.lib {
            let admitted = self.admitted(an, (node, Some(node)), lib, effects, line, &mut out);
            let note = format!(
                "the `lib` ceiling of package `{}`: widen it here, or narrow the item",
                pkg.name
            );
            out.extend(self.pub_outside(
                an,
                prog,
                node,
                (&admitted, lib, effects),
                &gives,
                (at, note),
            ));
        }
        out
    }

    /// The Core W name of ceiling effect `path` written in node `from`'s manifest: a path whose
    /// first segment is one of `from`'s dependency aliases names that package's effect.
    fn effect_core(&self, from: usize, path: &EffectPath) -> String {
        let mut segs = path.0.clone();
        if segs.len() > 1 {
            let to = (self.graph.edges.iter())
                .find(|e| e.from == from && self.graph.dep(**e).name == segs[0]);
            if let Some(e) = to {
                segs[0] = self.graph.nodes[e.to].package.name.clone();
            }
        }
        EffectPath(segs).core()
    }

    /// The clause an R-Interface on member `m`'s `.iface` ends with: the command that rewrites
    /// it, which blesses the entry's package (`bless`), so for a file of another package the
    /// command run on that file, in its own package.
    fn bless_clause(&self, an: &Analysis, m: &Member) -> String {
        let entry = an.entry_file();
        let name = an.sources().name(entry);
        // The entry `weir test <dir>` and `weir doc <dir>` load is no file: name the member.
        let shown = match Path::new(name).is_file() {
            true => name,
            false => m.path.as_str(),
        };
        let alone = an.program().is_ok_and(|p| !p.interfaces.imports.is_empty());
        match self.file_node.get(&entry) == Some(&m.node) {
            true if alone => format!("`weir interface --bless --lib {shown}` rewrites it"),
            true => format!("`weir interface --bless {shown}` rewrites it"),
            false => format!(
                "package `{}` rewrites it: `weir interface --bless {}`",
                m.package.name, m.path
            ),
        }
    }

    /// `weir interface --bless` (decision 4213): rewrites the `.iface` of each program file in
    /// the entry's package (none for an entry in no package) to the interfaces of its `pub`
    /// items (`replace`), and answers each `.iface` with whether it was written (else it was
    /// current). A file without `pub` items gets no `.iface` unless one exists, which is
    /// emptied. Another package's `.iface` is its own to bless, a path dependency's as a fetched
    /// git package's (whose interfaces are its publisher's): one that is not current refuses
    /// the whole blessing, naming the package and the command to run there, and nothing is
    /// written. The caller checks that the program has no diagnostics but R-Interface ones, of a
    /// load that did not read the package's own `.iface`s (`LoadOptions::blessing`): one run
    /// then writes what every later run would. A module read by its committed entries
    /// (`LoadOptions::imports`, `load_to_bless`) keeps its `.iface`.
    pub fn bless(&self, an: &Analysis) -> Result<Vec<(PathBuf, bool)>, String> {
        let Ok(interfaces) = an.interfaces() else {
            return Err("the program does not check".to_string());
        };
        let sm = an.sources();
        let entry = sm.name(an.entry_file());
        let own = self.file_node.get(&an.entry_file()).copied();
        if own.is_some_and(|n| self.graph.nodes[n].git) {
            return Err(format!(
                "{entry} is in a fetched git package, whose interfaces are its publisher's"
            ));
        }
        let prog = an.program().expect("checked");
        let rows = self.rows(an, prog, interfaces);
        let mut written = Vec::new();
        let mut foreign = Vec::new();
        let entry_package = match own {
            Some(n) => format!("not to `{}`, the entry's", self.graph.nodes[n].package.name),
            None => format!("and {entry} is in no package"),
        };
        let read = &prog.interfaces.imports;
        for m in self.members.iter().filter(|m| !read.contains(&m.file)) {
            let iface = Path::new(&m.path).with_extension("iface");
            let pubs = committed_items(sm, interfaces, &rows, m.file);
            let current = std::fs::read_to_string(&iface).ok();
            if pubs.is_empty() && current.is_none() {
                continue;
            }
            let text = interface_file_text(pubs);
            let stale = current.as_deref() != Some(text.as_str());
            match Some(m.node) == own {
                true => written.push((iface, text, stale)),
                false if stale => foreign.push(format!(
                    "`{}` is not current, and it belongs to package `{}` ({}), {entry_package}: bless it there with `weir interface --bless {}`",
                    iface.display(),
                    m.package.name,
                    self.graph.nodes[m.node].shown.display(),
                    m.path
                )),
                false => {}
            }
        }
        if !foreign.is_empty() {
            return Err(foreign.join("\nweir: "));
        }
        for (iface, text, stale) in &written {
            if *stale {
                replace(iface, text)?;
            }
        }
        Ok(written.into_iter().map(|(p, _, s)| (p, s)).collect())
    }
}

/// What an R-Ceiling ceiling admits: the Core W names of the effects it names and of those
/// they include, and the ground atoms it names.
struct Admits {
    names: Vec<String>,
    ground: Ground,
}

impl Admits {
    /// Row atom `atom` (an effect, or a ground atom by its name) as the ceiling's
    /// diagnostic names it when the ceiling does not admit it, else `None`; `diverge` is no authority and is not bounded.
    fn outside(&self, atom: &str) -> Option<String> {
        match GroundAtom::from_name(atom) {
            Some(GroundAtom::Diverge) => None,
            Some(g) => (!self.ground.contains(g)).then(|| g.name().to_string()),
            None => (!self.names.iter().any(|n| n == atom)).then(|| atom.to_string()),
        }
    }
}

/// The lines the committed entry of `prog`'s item `name` states: a `pub fn`'s, or the row of one
/// that is not `pub`.
fn committed_lines<'p>(prog: &'p crate::syntax::Program, name: &str) -> &'p [String] {
    let i = &prog.interfaces;
    let lines = i.entries.get(name).map(|e| &e.lines);
    lines
        .or_else(|| i.rows.get(name))
        .map_or(&[], Vec::as_slice)
}

/// What the committed entry of each handler of `prog` fixes its answer to (`reach::answer`).
pub fn committed_answers(prog: &crate::syntax::Program) -> impl Fn(&str) -> Option<Ty> {
    |h| reach::answer(committed_lines(prog, h).iter().map(String::as_str))
}

/// What the code of `i`, an item a depender may run, names that its ceiling bounds (R-Ceiling
/// clause 2): each capability its row takes and each atom of its committed entry's ambient
/// lines; the package's own effects are not set aside, here or in `declared_names`.
pub fn code_names(prog: &crate::syntax::Program, i: &Reached) -> Vec<String> {
    (i.takes.iter().map(|e| e.to_string()))
        .chain(ambient_atoms(committed_lines(prog, i.name())))
        .collect()
}

/// What `i`'s declaration names so: each effect of a boxed closure's row, each atom of an
/// extern's.
pub fn declared_names(i: &Reached) -> Vec<String> {
    let mut out = i.closures.clone();
    if let ItemRef::Extern(x) = i.item {
        out.extend((extern_row(x).into_iter()).filter(|a| a != GroundAtom::Diverge.name()));
    }
    out
}

/// The atoms `x` performs: its declared row, `foreign` without one (R-NoAmbient).
fn extern_row(x: &crate::syntax::ExternDecl) -> Vec<String> {
    let foreign = || vec![GroundAtom::Foreign.name().to_string()];
    x.row.clone().unwrap_or_else(foreign)
}

/// The atoms a committed entry's ambient lines state (R-NoAmbient's `runs foreign code` and
/// `performs with no capability: …`), by name, `diverge` aside.
fn ambient_atoms(lines: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for l in lines {
        if l == crate::syntax::RUNS_FOREIGN {
            out.push(GroundAtom::Foreign.name().to_string());
        } else if let Some(atoms) = l.strip_prefix(crate::syntax::PERFORMS_AMBIENT) {
            out.extend(atoms.split(',').map(|a| a.trim().to_string()));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_manifest_says_runtime_sealed_once() {
        let sealed = |text: &str| parse(text).map(|p| p.sealed);
        assert_eq!(sealed("package a\n"), Ok(false));
        assert_eq!(sealed("package a\nruntime sealed # ours\n"), Ok(true));
        let twice = sealed("package a\nruntime sealed\nruntime sealed\n");
        assert_eq!(twice, Err((3, "duplicate `runtime sealed`".into())));
        for text in ["package a\nruntime\n", "package a\nruntime sealed now\n"] {
            let (line, msg) = sealed(text).expect_err("a malformed line");
            assert_eq!(line, 2);
            assert!(
                msg.starts_with("`runtime` takes one word, `sealed`"),
                "{msg}"
            );
        }
    }

    /// R-Interface for the header files a program reads (surface.md §11): each committed entry
    /// of a std module whose body was not loaded must read back over the function's signature,
    /// which must be its header; else its consumers cannot be checked against it. Only std is read
    /// as headers, its bodies and `.iface` files being the binary's own, so they read back in every
    /// program alike and its suite judges them once (`std_headers_read_back`, decision 825).
    fn header_diags(
        an: &Analysis,
        reader: &InterfaceReader,
        judged: impl Fn(FileId) -> bool,
    ) -> Vec<Diagnostic> {
        let (Ok(prog), sm) = (an.program(), an.sources()) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let rule = Code::Package(PackageRule::Interface);
        for f in prog.fns.iter().filter(|f| judged(sm.range(f.span).0)) {
            let bless = format!("`weir interface --bless {}`", sm.name(sm.range(f.span).0));
            if let Some(iface) = prog.interfaces.unpublished.get(&f.name) {
                let msg = format!(
                    "`{}` has no entry in `{iface}`, which this program reads as a header: its package must bless it with {bless}",
                    f.name
                );
                out.push(bare(sm, rule, f.span, &rename(sm, f.span, &msg)));
                continue;
            }
            let Some(e) = prog.interfaces.entries.get(&f.name).filter(|e| e.opaque) else {
                continue;
            };
            let lines: Vec<&str> = e.lines.iter().map(String::as_str).collect();
            let why = match reader.read(&f.name, &lines) {
                _ if reader.header(&f.name).as_deref() != Some(e.header.as_str()) => format!(
                    "its signature differs from its header `{}` in `{}`",
                    e.header, e.iface
                ),
                Err((at, why)) => format!(
                    "its entry in `{}` does not read back: `{}`: {why}",
                    e.iface,
                    lines.get(at).copied().unwrap_or_default()
                ),
                Ok(()) => continue,
            };
            let msg = format!(
                "`{}` is read as a header, and {why}; its package must re-bless it with {bless}",
                f.name
            );
            out.push(bare(sm, rule, f.span, &rename(sm, f.span, &msg)));
        }
        out
    }

    /// The embedded std's headers read back in every program (decision 825): this judges each one
    /// with `header_diags`, in a program loading every std module as headers but those declaring
    /// a `const fn`, and fails unless it judged every entry their `.iface` files commit.
    #[test]
    fn std_headers_read_back() {
        let uses: String = (crate::stdlib::FILES.iter())
            .filter_map(|(p, _)| p.strip_suffix(".weir"))
            .map(|m| format!("use std::{m}::{{}};\n"))
            .collect();
        let mode = crate::surface::LoadOptions {
            headers: true,
            library: true,
            imports: false,
            // Every item of every module, not what this program reaches of them (surface.md §11).
            std: crate::surface::StdLoad::Whole,
            partial: crate::surface::Partial::Dropped,
            blessing: false,
        };
        let an = Analysis::load("t.weir", &uses, &crate::surface::NoFiles, mode);
        let prog = an
            .program()
            .expect("every std module elaborates as headers");
        let headers = |f: FileId| an.header_file(f);
        // A module declaring a `const fn` is loaded whole (surface.md §11 "Headers").
        let header_ifaces: Vec<&str> = (crate::stdlib::FILES.iter())
            .filter(|(p, _)| p.ends_with(".iface"))
            .map(|(_, text)| *text)
            .filter(|t| !t.lines().any(|l| l.starts_with("pub const fn ")))
            .collect();
        let read = prog.std_files.iter().filter(|&&f| headers(f)).count();
        assert_eq!(read, header_ifaces.len());
        let diags = header_diags(&an, &InterfaceReader::new(prog), headers);
        assert!(diags.is_empty(), "{diags:?}");
        let judged = (prog.interfaces.entries.values()).filter(|e| e.opaque);
        let committed: usize = (header_ifaces.iter())
            .map(|text| crate::check::interface_entries(text).len())
            .sum();
        assert_eq!(
            judged.count(),
            committed,
            "every committed std entry is judged"
        );
    }
}
