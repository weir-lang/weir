//! Loading a surface program's files (surface.md §11): from its entry, or a Core W file's `use`
//! lines, every module its files `use` or a rooted path reaches, read through the `Loader`,
//! parsed and built; the implicit std modules, and std's lazy lines by what the files outside
//! std write (`lazy`). `Loading` is the state and its operations, `Loaded` what it hands the
//! elaboration (`elaborate_files`).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use super::read::ast::{self, Bodies};
use super::read::{cst, lex, parse};
use super::{
    DepRoot, LoadOptions, Loader, MANIFEST, PRELUDE_TYPE_MODULES, PackageRoot, SRule, SourceFile,
    StdLoad, StdLowering, SurfaceError, UnsafeDenied, is_module_segment, lazy, lower,
    std_declarations,
};
use crate::stdlib::{Embedded, FILES};
use crate::syntax::{FileId, ItemId, SourceMap, Span};

/// The std modules every surface program loads besides `PRELUDE_TYPE_MODULES`: `std::slice`,
/// whose functions the view sugar (`v[i]` on a `Slice`, `a.iter()`, `&a[lo..hi]`, `for x in s`)
/// calls, so those forms need no `use` (R-Array); `std::cmp`, whose `Eq` and `Ord` the
/// comparison operators name (decision 4294); and `std::tuple`, whose structs the tuple types,
/// literals and patterns are (decision 4486).
pub(crate) const IMPLICIT_STD_MODULES: &[&[&str]] = &[
    &[crate::stdlib::NAME, "slice"],
    &[crate::stdlib::NAME, "cmp"],
    &[crate::stdlib::NAME, "tuple"],
];

/// The std module an interpolated literal's formatting functions are in (decision 9276).
const INTERP_MODULE: &[&str] = &[crate::stdlib::NAME, "string"];

/// The module of the prelude's `#[builtin]` declarations (surface.md §3), which no `use` line
/// reaches and only a whole-std load reads, so hover and `weir query` find them.
const PRELUDE_MODULE: &[&str] = &[crate::stdlib::NAME, crate::stdlib::PRELUDE];

/// The std module whose functions are methods of a byte view (`b.find(x)`, `b.lines()`):
/// loaded as [`INTERP_MODULE`] is, only for a program that writes one of their names after a
/// `.`, so no other's load set grows.
const BYTES_MODULE: &[&str] = &[crate::stdlib::NAME, "bytes"];

/// Whether a file outside std writes, after a `.`, the name of a function of `std::bytes` (its
/// committed `.iface`'s) that is a method of a byte view (`lower::byte_method`), as `written`
/// read them.
fn names_byte_method(written: Option<&lazy::Written>) -> bool {
    let Some(written) = written else {
        return false;
    };
    let iface = Path::new(crate::stdlib::ROOT).join("bytes.iface");
    let text = crate::stdlib::file(&iface).expect("std::bytes' .iface");
    (text.lines()).any(|l| {
        (l.strip_prefix("pub fn "))
            .and_then(|r| r.split_once("__std__bytes"))
            .is_some_and(|(name, _)| written.methods.contains(name) && lower::byte_method(name))
    })
}

/// The std module a hole's `?` specification calls (decision 10600): loaded as
/// [`INTERP_MODULE`] is, only for a program that writes one, so no other's load set grows.
const DEBUG_MODULE: &[&str] = &[crate::stdlib::NAME, "debug"];

/// What loading a program found (`Loading::load`), which its elaboration reads: its files in
/// load order (numbered as `Loading` says) and each one's package root, the syntax errors and
/// the module errors, the typed trees of the files it built, the embedded std modules read
/// whole over std's kept lowering, the implicit modules, what the files outside std write, and
/// how std is loaded.
pub(super) struct Loaded {
    pub(super) files: Vec<SourceFile>,
    pub(super) roots_of: Vec<Option<PathBuf>>,
    pub(super) parse_errors: Vec<SurfaceError>,
    pub(super) module_errors: Vec<SurfaceError>,
    pub(super) ast_files: Vec<ast::File>,
    /// The embedded std modules read whole over std's kept lowering, built only when that
    /// lowering is (`std_base`) or there is none.
    pub(super) std_whole: Vec<Embedded>,
    pub(super) implicit: Vec<FileId>,
    /// What the files outside std write, read when loading is lazy.
    pub(super) written: Option<lazy::Written>,
    /// A surface program outside std loads what it names of std (decision 8700).
    pub(super) lazy: bool,
    pub(super) outside_std: bool,
    /// A program outside std loading all of std is lowered over std's lowering, which the
    /// process keeps (`lower::StdBase`).
    pub(super) over_kept: bool,
}

/// What a program is elaborated from: a surface entry file's text, or the `use` lines of a
/// Core W file (`syntax::Use`), each loading a module of the embedded std.
#[derive(Clone, Copy)]
pub(super) enum Root<'a> {
    Entry(&'a str),
    Uses(&'a [crate::syntax::Use]),
}

/// The modules loaded so far and what loading them found: the files of a program in load
/// order, each one's tree with whether it parsed without errors, the directory its `use` paths
/// start from, its package's dependencies and its package's root, kept in step by `add`; the
/// syntax errors and the module errors. A surface program's files are `FileId::User(1 + i)`,
/// the entry first, and a Core W file's modules `FileId::User(2 + i)`, beside its `USER`, `i`
/// counting the files loaded but embedded std modules, which have their own ids
/// (`FileId::EMBEDDED`) unless one is the entry; a Core W program's are registered as modules
/// (its messages name items by their Core W names).
pub(super) struct Loading<'l> {
    loader: &'l dyn Loader,
    entry_dir: PathBuf,
    files: Vec<SourceFile>,
    /// Each file's tree: a std file's is shared by every program (`std_tree`,
    /// `std_declarations`).
    trees: Vec<Tree>,
    bases: Vec<PathBuf>,
    deps: Vec<BTreeMap<String, DepRoot>>,
    /// Each loaded file's package root, by load order.
    roots_of: Vec<Option<PathBuf>>,
    parse_errors: Vec<SurfaceError>,
    module_errors: Vec<SurfaceError>,
    core: bool,
    /// How many files it numbered from `ENTRY` (all but embedded std modules).
    numbered: u32,
    /// How an embedded std file's bodies are read: skipped when the program declares only what
    /// it reaches of std (`lower::Std::Reached`).
    std_bodies: Bodies,
    roots: HashMap<PathBuf, Option<PackageRoot>>,
    /// Each loaded file by module path, a surface entry's included so that `use`ing it loads
    /// it once.
    by_module: HashMap<Vec<String>, usize>,
    missing: HashSet<PathBuf>,
}

/// A loaded file's tree, with how it was read.
struct Tree {
    node: Arc<cst::Node>,
    /// It parsed without errors.
    parsed: bool,
    bodies: Bodies,
    /// The embedded std file it is, its text being the embedded one.
    std: Option<Embedded>,
}

impl Loading<'_> {
    /// Loads the program `root` is the entry of, at `entry_path` (the surface entry, or the
    /// Core W file whose `use` lines `root` holds), through `loader`: every module its files
    /// `use` or a rooted path reaches, then the implicit modules and what of std they name, as
    /// `opts` says, std's embedded modules read whole over std's kept lowering when `lowering`
    /// keeps one; each file's text added to `sources`.
    pub(super) fn load(
        entry_path: &str,
        root: Root<'_>,
        loader: &dyn Loader,
        opts: LoadOptions,
        lowering: StdLowering,
        sources: &mut SourceMap,
    ) -> Loaded {
        let entry_dir = Path::new(entry_path).parent().unwrap_or(Path::new(""));
        let core = matches!(root, Root::Uses(_));
        let mut ld = Loading {
            loader,
            entry_dir: entry_dir.to_path_buf(),
            files: Vec::new(),
            trees: Vec::new(),
            bases: Vec::new(),
            deps: Vec::new(),
            roots_of: Vec::new(),
            parse_errors: Vec::new(),
            module_errors: Vec::new(),
            core,
            numbered: 0,
            std_bodies: Bodies::default(),
            roots: HashMap::new(),
            by_module: HashMap::new(),
            missing: HashSet::new(),
        };
        let mut in_std: Option<bool>;
        match root {
            Root::Entry(entry_src) => {
                let stem = Path::new(entry_path).file_stem().and_then(|s| s.to_str());
                let outside = stem.map(|s| vec![s.to_string()]).unwrap_or_default();
                let mut entry = place(
                    loader,
                    &mut ld.roots,
                    Path::new(entry_path),
                    outside,
                    entry_dir,
                );
                // An entry in a package is named as a module of it, so its `.iface` is the same
                // when `use`d.
                let entry_module = entry.module.clone();
                if entry.root.is_some() {
                    if let Some(msg) = not_a_module_path(Path::new(entry_path), &entry_module) {
                        let at = Span {
                            file: FileId::ENTRY,
                            item: ItemId::FILE,
                            lo: 0,
                            hi: 0,
                        };
                        ld.module_errors
                            .push(SurfaceError::new(SRule::Module, at, msg));
                    }
                } else {
                    entry.module = Vec::new();
                }
                // A module of std itself (checked on its own, `weir interface --lib std/m.weir`)
                // reaches std's modules by package-relative paths, as its `use` lines do.
                in_std =
                    Some(entry_module.first().map(String::as_str) == Some(crate::stdlib::NAME));
                ld.by_module.insert(entry_module, 0);
                let at = super::file_start(FileId::ENTRY);
                ld.add(entry_path.to_string(), entry, at, entry_src, sources);
            }
            Root::Uses(uses) => {
                for u in uses {
                    ld.resolve(&u.path, u.span, entry_dir, None, sources);
                }
                // A Core W `use` reaches std alone, and a std module names every std module its
                // bodies need in its own `use` lines, so a Core W file loads what those lines
                // reach (decision 6791) and no implicit module.
                in_std = None;
            }
        }
        // A surface program outside std loads what it names of std (decision 8700); std's own
        // modules, as the entry, and a Core W file's `use` lines see all of it.
        let lazy = opts.std != StdLoad::Whole && !core && in_std == Some(false);
        // Nor does one of std, as the entry, see more than its `use` lines bring: what it names else
        // no program that uses it has loaded.
        let std_alone = opts.std != StdLoad::Whole && !core && in_std == Some(true);
        let outside_std = !core && in_std == Some(false);
        // A program outside std loading all of it is lowered over std's lowering, which the process
        // keeps (`lower::StdBase`), building none of std's files unless it builds that lowering.
        let over_kept = opts.std == StdLoad::Whole && outside_std && lowering == StdLowering::Kept;
        // Declaring only what it reaches of std (`lower::Std::Reached`), a program builds an
        // embedded std file's items with their declarations alone, and the reach builds whole
        // those it takes.
        if lazy && opts.std == StdLoad::Reached {
            ld.std_bodies = Bodies::Skip;
        }
        let mut pending: Vec<Pending> = Vec::new();
        // The identifiers the files outside std write, read once they are all loaded (std loads
        // none of them), for the lazy lines' names.
        let mut written: Option<lazy::Written> = None;

        let mut ast_files = Vec::new();
        // The embedded std modules read whole over std's kept lowering, built only when that
        // lowering is (`std_base`) or there is none.
        let mut std_whole: Vec<Embedded> = Vec::new();
        let mut implicit = Vec::new();
        // Files first loaded by the implicit modules (and what they `use`) are implicit too.
        let mut first_implicit = usize::MAX;
        let mut idx = 0;
        loop {
            // The prelude types' methods, once every module the program names is loaded (so its
            // files keep their ids): loaded as if the entry `use`d their modules, each only when
            // a file outside std names one of its type's methods or consts, unless `lazy` is off.
            if idx == ld.files.len()
                && let Some(in_std) = in_std.take()
            {
                let at = Span {
                    file: FileId::ENTRY,
                    item: ItemId::FILE,
                    lo: 0,
                    hi: 0,
                };
                let base = ld.bases[0].clone();
                first_implicit = ld.files.len();
                // `std::string`, whose functions an interpolated literal calls (surface.md §5), is
                // loaded as an implicit module when a file outside std writes one (decision 9276),
                // and `std::debug` when one writes a hole `{x:?}` (decision 10600); `std::bytes`
                // when one names a method of a byte view.
                let debug = ld.shows_debug(sources);
                let named = match lazy || std_alone {
                    true => {
                        let mut named = match lazy {
                            true => ld.prelude_named(sources, &mut written),
                            false => vec![false; PRELUDE_TYPE_MODULES.len()],
                        };
                        named.extend(IMPLICIT_STD_MODULES.iter().map(|_| true));
                        named.push(lazy && ld.interpolates());
                        named.push(lazy && names_byte_method(written.as_ref()));
                        named.extend(debug.then_some(lazy));
                        named
                    }
                    false => Vec::new(),
                };
                let modules = (PRELUDE_TYPE_MODULES.iter().map(|(_, m)| *m))
                    .chain(IMPLICIT_STD_MODULES.iter().copied())
                    .chain(std::iter::once(INTERP_MODULE))
                    .chain(std::iter::once(BYTES_MODULE))
                    .chain(debug.then_some(DEBUG_MODULE))
                    .chain((opts.std == StdLoad::Whole).then_some(PRELUDE_MODULE));
                for (i, module) in modules.enumerate() {
                    let key = &module[usize::from(in_std)..];
                    let key: Vec<String> = key.iter().map(|s| s.to_string()).collect();
                    if named.get(i) == Some(&false) && !ld.by_module.contains_key(&key) {
                        continue;
                    }
                    match ld.resolve(&key, at, &base, Some(0), sources) {
                        Some(f) if f != FileId::ENTRY => implicit.push(f),
                        _ => {}
                    }
                }
            }
            if idx == ld.files.len() {
                if ld.follow_lazy(&mut pending, &ast_files, sources, written.as_ref()) {
                    continue;
                }
                break;
            }
            let id = ld.files[idx].id;
            let tree = &ld.trees[idx];
            let node = &tree.node;
            let text = sources.text(id).expect("registered");
            let base = ld.bases[idx].clone();
            let mut rooted = Vec::new();
            // An embedded std module read whole over std's kept lowering is built only when that
            // lowering is: its `use` lines are read once per process (`std_uses`).
            let kept = match (tree.std, tree.bodies, id.embedded()) {
                (Some(e), Bodies::Parse, Some(_)) if over_kept => std_uses(e).map(|us| (e, us)),
                _ => None,
            };
            // A file with syntax errors or a reserved identifier is not built (or followed): the
            // program stops after parsing anyway. The embedded std holds no reserved identifier.
            let built = match kept {
                Some(_) => None,
                None => tree.parsed.then(|| {
                    match crate::stdlib::is_std(Path::new(&ld.files[idx].name)) {
                        true => {
                            let part = tree.std.filter(|_| tree.bodies == Bodies::Skip);
                            let decls = part.map(|e| std_declarations(e).expect("read"));
                            let number = |at| decls.expect("a part of a file").number(at);
                            let numbers = decls.map(|_| &number as &dyn Fn(u32) -> usize);
                            Ok(parse::build_std(id, text, node, tree.bodies, numbers))
                        }
                        false => parse::build(id, text, node),
                    }
                }),
            };
            let uses: Vec<(Vec<String>, Span)> = match (kept, built) {
                (Some((e, us)), _) => {
                    std_whole.push(e);
                    us.to_vec()
                }
                (None, Some(Ok(mut ast_file))) => {
                    let deps = &ld.deps[idx];
                    let is_root = |s: &str| s == crate::stdlib::NAME || deps.contains_key(s);
                    // No embedded std file writes the identifier `std`
                    // (`tests::std_files_root_no_path`), so none roots a path.
                    rooted = match tree.std {
                        Some(_) => Vec::new(),
                        None => rooted_paths(node, text, id, is_root),
                    };
                    // `use a::b;` imports module `a::b` when its file exists, else item `b` of `a`;
                    // so does `use a::b as c;`, binding `c`.
                    for u in &mut ast_file.uses {
                        if let ast::UseNames::One(one) = &u.names {
                            let mut key: Vec<String> =
                                u.path.iter().map(|p| p.name.clone()).collect();
                            key.push(one.name.name.clone());
                            if ld.is_module(&key, &base, idx) {
                                u.path.push(one.name.clone());
                                u.names = ast::UseNames::Module(one.alias.clone());
                            }
                        }
                    }
                    let us = use_keys(&ast_file);
                    ast_files.push(ast_file);
                    us
                }
                (None, Some(Err(errs))) => {
                    ld.parse_errors.extend(errs);
                    Vec::new()
                }
                (None, None) => Vec::new(),
            };
            for (key, span) in uses {
                // A line of `LAZY_STD_USES` waits until every other file is loaded.
                if lazy && lazy::lazy_use(&ld.files[idx].module, &key).is_some() {
                    pending.push(Pending {
                        file: idx,
                        key,
                        span,
                        line: None,
                    });
                    continue;
                }
                if let Some(target) = ld.resolve(&key, span, &base, Some(idx), sources) {
                    ld.files[idx].uses.insert(key, target);
                }
            }
            // A path from `std` or a dependency's name loads what it reaches, as a `use` would.
            for (segs, span) in rooted {
                ld.rooted(idx, &segs, span, sources);
            }
            idx += 1;
        }
        // A lazy line not followed, read when it was not (`follow_lazy`): its file is what it is to
        // a program that names none of the items reaching it and calls none of the impls it gates.
        for p in pending {
            let id = ld.files[p.file].id;
            let line = p.line.expect("read when it was not followed");
            let file = ast_files
                .iter_mut()
                .find(|a| a.file == id)
                .expect("std builds");
            lazy::drop_items(file, &p.key, &line.reach.items, line.traits);
        }
        let later: Vec<FileId> = (ld.files.iter().skip(first_implicit))
            .map(|f| f.id)
            .filter(|f| *f != FileId::ENTRY && !implicit.contains(f))
            .collect();
        implicit.extend(later);
        Loaded {
            files: ld.files,
            roots_of: ld.roots_of,
            parse_errors: ld.parse_errors,
            module_errors: ld.module_errors,
            ast_files,
            std_whole,
            implicit,
            written,
            lazy,
            outside_std,
            over_kept,
        }
    }

    /// Adds the file `name`, of text `text`, where `at` says it sits, first loaded by what
    /// stands at `imported`, to every table and to `sources`, numbering it unless it is an
    /// embedded std module.
    fn add(
        &mut self,
        name: String,
        at: Place,
        imported: Span,
        text: &str,
        sources: &mut SourceMap,
    ) {
        let std = Embedded::of(Path::new(&name), text);
        let id = match std.filter(|_| self.core || !self.files.is_empty()) {
            Some(e) => e.file_id(),
            None => {
                self.numbered += 1;
                FileId::User(self.numbered + u32::from(self.core))
            }
        };
        let declared = (std.filter(|_| self.std_bodies == Bodies::Skip)).and_then(std_declarations);
        let tree = match declared {
            Some(d) => Ok((d.tree.clone(), Bodies::Skip)),
            None => match std.and_then(std_tree) {
                Some(node) => Ok((node, Bodies::Parse)),
                None => Err(parse::parse(id, text)),
            },
        };
        let (node, bodies, errs) = match tree {
            Ok((node, bodies)) => (node, bodies, Vec::new()),
            Err((node, errs)) => (Arc::new(node), Bodies::Parse, errs),
        };
        self.trees.push(Tree {
            node,
            parsed: errs.is_empty(),
            bodies,
            std,
        });
        let package = at.root.is_some();
        self.bases.push(at.base);
        self.roots_of.push(at.root);
        let deps = at.deps.keys().cloned().collect();
        self.deps.push(at.deps);
        self.parse_errors.extend(errs);
        match self.core {
            true => sources.add_module(id, &name, text),
            false => sources.add_surface(id, &name, text),
        }
        self.files.push(SourceFile {
            id,
            name,
            module: at.module,
            uses: HashMap::new(),
            rooted: Vec::new(),
            deps,
            package,
            header: false,
            imported,
            unsafe_denied: at.unsafe_denied,
        });
    }

    /// The file `use` path `key` names from the loaded file `from` whose `use` paths start at
    /// `base`, and the dependency root it is reached through; `Err` (the S-Module message) for
    /// a path that names a package or an unfetched dependency.
    fn module_file(
        &self,
        key: &[String],
        base: &Path,
        from: Option<usize>,
    ) -> Result<(PathBuf, Option<PathBuf>), String> {
        let std = key.first().is_some_and(|f| f == crate::stdlib::NAME);
        let dep = (key.split_first())
            .filter(|_| !std)
            .and_then(|(first, rest)| {
                let dep = from.and_then(|k| self.deps[k].get(first))?;
                Some((first, rest, dep.clone()))
            });
        // `std` is a reserved root (decision 825): the embedded std, from any file.
        let (rel, via) = match dep {
            _ if std => {
                let rest = key[1..].iter().collect::<PathBuf>();
                (Path::new(crate::stdlib::ROOT).join(rest), None)
            }
            Some((first, [], _)) => {
                return Err(format!(
                    "`{first}` is a dependency, a package: `use` one of its modules, `{first}::<module>`"
                ));
            }
            Some((first, _, DepRoot::Unfetched)) => {
                return Err(format!(
                    "cannot load module `{}`: dependency `{first}` is not fetched; run `weir fetch`",
                    key.join("::")
                ));
            }
            Some((_, rest, DepRoot::Dir(root))) => {
                (root.join(rest.iter().collect::<PathBuf>()), Some(root))
            }
            None => (base.join(key.iter().collect::<PathBuf>()), None),
        };
        Ok((rel.with_extension("weir"), via))
    }

    /// Whether `use` path `key` names a module file that exists (`use a::b;` then imports
    /// module `a::b`, not item `b` of `a`).
    fn is_module(&self, key: &[String], base: &Path, from: usize) -> bool {
        let Ok((full, _)) = self.module_file(key, base, Some(from)) else {
            return false;
        };
        let loaded = self.files.iter().any(|f| Path::new(&f.name) == full);
        loaded || (!self.missing.contains(&full) && self.loader.load(&full).is_some())
    }

    /// The file `use` path `key`, written at `span` in the loaded file `from` (none for a Core
    /// W file's `use` lines) whose `use` paths start at `base`, loads: once per module, `None`
    /// (with its S-Module) when it cannot. A path starting with a dependency's name loads from
    /// that dependency's root, and a package file loads only its own package's files and its
    /// dependencies' (decision 4105).
    fn resolve(
        &mut self,
        key: &[String],
        span: Span,
        base: &Path,
        from: Option<usize>,
        sources: &mut SourceMap,
    ) -> Option<FileId> {
        let error = |msg: String| SurfaceError::new(SRule::Module, span, msg);
        let std = key.first().is_some_and(|f| f == crate::stdlib::NAME);
        let (full, via) = match self.module_file(key, base, from) {
            Ok(found) => found,
            Err(msg) => {
                self.module_errors.push(error(msg));
                return None;
            }
        };
        if self.missing.contains(&full) {
            return None;
        }
        let at = place(
            self.loader,
            &mut self.roots,
            &full,
            key.to_vec(),
            &self.entry_dir,
        );
        let module = at.module.clone();
        if at.root.is_some()
            && let Some(msg) = not_a_module_path(&full, &module)
        {
            self.module_errors.push(error(msg));
            return None;
        }
        // A package reaches another only through a `dep` line, which its ceiling and `unsafe`
        // acknowledgement ride on.
        let requester = from.and_then(|k| Some((k, self.roots_of[k].clone()?)));
        if let Some((k, own)) = requester
            && !std
        {
            let expected = via.as_deref().unwrap_or(&own);
            if !at.root.as_deref().is_some_and(|r| same_file(r, expected)) {
                let package = &self.files[k].module[0];
                let msg = match (&via, &at.root) {
                    (Some(_), _) => format!(
                        "`{}` is not a file of dependency `{}`, whose package is rooted at `{}`",
                        full.display(),
                        key[0],
                        expected.display()
                    ),
                    (None, Some(root)) => format!(
                        "`{}` is in package `{}`, which package `{package}` reaches only as a dependency: add `dep {} path {}` to its {}",
                        full.display(),
                        module[0],
                        module[0],
                        root.strip_prefix(&own).unwrap_or(root).display(),
                        MANIFEST
                    ),
                    (None, None) => match self.sibling(&own, &key[0]) {
                        // Decision 4214: a package beside this one (the usual layout), or
                        // beside an ancestor, is reached through a `dep` line too.
                        Some((name, path)) => format!(
                            "`{}` names no file of package `{package}`, and `{}` is no dependency of it; package `{name}` is at `{}`: add `dep {} path {}` to `{package}`'s {}",
                            key.join("::"),
                            key[0],
                            path.display(),
                            key[0],
                            path.display(),
                            MANIFEST
                        ),
                        None => format!(
                            "cannot load module `{}`: `{}` is no file of package `{package}`, and `{}` is no dependency of it (a `dep {} path <dir>` line in its {} names one)",
                            key.join("::"),
                            full.display(),
                            key[0],
                            key[0],
                            MANIFEST
                        ),
                    },
                };
                self.module_errors.push(error(msg));
                return None;
            }
        }
        let target = match self.by_module.get(&module) {
            Some(&k) if same_file(Path::new(&self.files[k].name), &full) => k,
            Some(&k) => {
                let msg = format!(
                    "`{}` and `{}` are both module `{}`",
                    self.files[k].name,
                    full.display(),
                    module.join("::")
                );
                self.module_errors.push(error(msg));
                return None;
            }
            None => match self.loader.load(&full) {
                Some(src) => {
                    let k = self.files.len();
                    self.by_module.insert(module, k);
                    let name = full.to_string_lossy().into_owned();
                    self.add(name, at, span, &src, sources);
                    k
                }
                None => {
                    let msg = format!(
                        "cannot load module `{}` ({})",
                        key.join("::"),
                        full.display()
                    );
                    self.module_errors.push(error(msg));
                    self.missing.insert(full);
                    return None;
                }
            },
        };
        Some(self.files[target].id)
    }

    /// Loads the module path `segs`, written at `span` in loaded file `k` from its root (`std`
    /// or a dependency's name), reaches (§11 "Rooted paths"), as a `use` of it would: its
    /// longest leading segments, the last one never and the root alone never, that name a
    /// module file. A path into an unfetched dependency, which has no file to look in, is the
    /// S-Module of its first module's `use`.
    fn rooted(&mut self, k: usize, segs: &[String], span: Span, sources: &mut SourceMap) {
        let base = self.bases[k].clone();
        let mut keys = (2..segs.len()).rev().map(|n| &segs[..n]);
        let key = match self.deps[k].get(&segs[0]) {
            Some(DepRoot::Unfetched) => keys.next_back(),
            _ => keys.find(|key| self.is_module(key, &base, k)),
        };
        let Some(key) = key.map(<[String]>::to_vec) else {
            return;
        };
        if let Some(target) = self.resolve(&key, span, &base, Some(k), sources) {
            let file = &mut self.files[k];
            file.rooted.push((segs[0].clone(), span));
            file.uses.insert(key, target);
        }
    }

    /// A package named by directory `name` beside package root `own` or beside one of its
    /// three nearest ancestors, which a `use` of `name::…` meant to reach (decision 4214): its
    /// package name and its root as a `dep` line of `own` writes it (`../ring`).
    fn sibling(&self, own: &Path, name: &str) -> Option<(String, PathBuf)> {
        let mut up = PathBuf::new();
        for _ in 0..3 {
            up.push("..");
            let candidate = own.join(&up).join(name);
            let found = self.loader.package(&candidate).filter(|p| p.sub.is_empty());
            if let Some(p) = found.filter(|_| !same_file(&candidate, own)) {
                return Some((p.name, up.join(name)));
            }
        }
        None
    }

    /// Whether a file outside std writes an interpolated literal, `f"…"`.
    fn interpolates(&self) -> bool {
        let mut found = false;
        for (f, tree) in self.files.iter().zip(&self.trees) {
            if !crate::stdlib::is_std(Path::new(&f.name)) {
                (tree.node)
                    .each_token(&mut |t| found |= matches!(t.kind, lex::TokenKind::Interp(_)));
            }
        }
        found
    }

    /// Whether a file outside std writes a hole whose specification is `Debug`'s, `{x:?}`.
    fn shows_debug(&self, sources: &SourceMap) -> bool {
        let mut found = false;
        for (f, tree) in self.files.iter().zip(&self.trees) {
            if !crate::stdlib::is_std(Path::new(&f.name))
                && let Some(text) = sources.text(f.id)
            {
                tree.node.each_token(&mut |t| {
                    found |= t.kind == lex::TokenKind::FmtSpec && t.text(text).ends_with('?')
                });
            }
        }
        found
    }

    /// Whether a file outside std names a method or const of each prelude type, by
    /// `PRELUDE_TYPE_MODULES`' order: its module is loaded only then (decision 8700). The names
    /// are its committed `.iface`'s, which every module of it has (tests/std.rs reads them too); a
    /// method by its name, a const or a function with no receiver by its path (`f64::PI`,
    /// `ExitCode::from`; decision 10490). Reads what the files
    /// outside std write into `written`, which the lazy lines' names read too.
    fn prelude_named(&self, sources: &SourceMap, written: &mut Option<lazy::Written>) -> Vec<bool> {
        // Each module's `.iface` read once, though `std::num` and `std::math` hold several types'.
        let mut names: Vec<Vec<(&'static str, bool)>> =
            vec![Vec::new(); PRELUDE_TYPE_MODULES.len()];
        for (k, (_, module)) in PRELUDE_TYPE_MODULES.iter().enumerate() {
            if PRELUDE_TYPE_MODULES[..k].iter().any(|(_, m)| m == module) {
                continue;
            }
            let iface =
                (module.iter().skip(1)).fold(PathBuf::from(crate::stdlib::ROOT), |p, m| p.join(m));
            let text = crate::stdlib::file(&iface.with_extension("iface")).expect("its .iface");
            for (ty, name, konst) in lazy::prelude_names(text) {
                let of = (PRELUDE_TYPE_MODULES[k..].iter())
                    .position(|(t, m)| *t == ty && m == module)
                    .map(|i| k + i);
                if let Some(i) = of {
                    names[i].push((name, konst));
                }
            }
        }
        let consts: Vec<(&'static str, &'static str)> = (PRELUDE_TYPE_MODULES.iter().zip(&names))
            .flat_map(|((ty, _), ns)| ns.iter().filter(|(_, k)| *k).map(move |(n, _)| (*ty, *n)))
            .collect();
        let written = written.insert(lazy::Written::default());
        for (f, tree) in self.files.iter().zip(&self.trees) {
            if !crate::stdlib::is_std(Path::new(&f.name)) {
                let text = sources.text(f.id).expect("registered");
                lazy::written(&tree.node, text, &consts, written);
            }
        }
        (PRELUDE_TYPE_MODULES.iter().zip(&names))
            .map(|((ty, _), ns)| {
                (ns.iter()).any(|&(n, konst)| match konst {
                    true => written.consts.contains(&(*ty, n)),
                    false => written.idents.contains(n),
                })
            })
            .collect()
    }

    /// The `LAZY_STD_USES` line `key` of loaded std file `k` (`lazy::line`); only named items and
    /// gated impls reach a lazy line (`lazy::tests`).
    fn lazy_line(&self, k: usize, ast_files: &[ast::File], key: &[String]) -> lazy::Line {
        let f = &self.files[k];
        let text = crate::stdlib::file(Path::new(&f.name)).expect("a std file");
        let file = (ast_files.iter().find(|a| a.file == f.id)).expect("std builds");
        let (Some(module), [key]) = (f.module.get(1), key) else {
            unreachable!("a lazy line is a std module's one-segment path")
        };
        lazy::line(&self.trees[k].node, text, file, module, key)
            .expect("reached by named items and gated impls")
    }

    /// Follows each `pending` line of `LAZY_STD_USES` whose module is loaded another way, which an
    /// item of its file reaches that a file outside std names, or whose gated traits' methods such
    /// a file names (no std file `use`s an item reaching a lazy line, and a gated impl reaching
    /// another lazy line of its file is gated by a module that loads the other's: `lazy::tests`).
    /// `written` is what the files outside std write (`Loading::prelude_named`), read before any
    /// line is pending. Returns whether it followed one, so that what it loaded is followed in
    /// turn; the lines left are those nothing reaches, each read.
    fn follow_lazy(
        &mut self,
        pending: &mut Vec<Pending>,
        ast_files: &[ast::File],
        sources: &mut SourceMap,
        written: Option<&lazy::Written>,
    ) -> bool {
        if pending.is_empty() {
            return false;
        }
        let written = written
            .expect("a pending line is lazy, and lazy loading read the prelude types' names");
        let mut followed = false;
        let mut i = 0;
        while i < pending.len() {
            let k = pending[i].file;
            let target = lazy::lazy_use(&self.files[k].module, &pending[i].key);
            let target = [
                crate::stdlib::NAME.to_string(),
                target.expect("a lazy line").to_string(),
            ];
            let follow = self.by_module.contains_key(&target[..]) || {
                if pending[i].line.is_none() {
                    pending[i].line = Some(self.lazy_line(k, ast_files, &pending[i].key));
                }
                let line = pending[i].line.as_ref().expect("just read");
                (line.reach.items.iter())
                    .chain(line.traits.iter().flat_map(|g| g.methods.iter()))
                    .any(|n| written.idents.contains(*n))
            };
            if !follow {
                i += 1;
                continue;
            }
            let p = pending.remove(i);
            let base = self.bases[p.file].clone();
            if let Some(target) = self.resolve(&p.key, p.span, &base, Some(p.file), sources) {
                self.files[p.file].uses.insert(p.key, target);
            }
            followed = true;
        }
        followed
    }
}

/// A `LAZY_STD_USES` line of loaded std file `file` waiting to be followed: its path, where it
/// is written, and what reaches it once read (`lazy_line`). A file's syntax is read before any
/// line is dropped, as a line's gated impls are known by the other lines of its file.
struct Pending {
    file: usize,
    key: Vec<String>,
    span: Span,
    line: Option<lazy::Line>,
}

/// Where a file sits (§11), as `place` finds it.
pub(super) struct Place {
    /// Its module path.
    pub(super) module: Vec<String>,
    /// The directory its `use` paths start from.
    base: PathBuf,
    /// Its package's root, when it is in one.
    pub(super) root: Option<PathBuf>,
    /// Its package's dependencies, which `use` paths starting with their names load from.
    pub(super) deps: BTreeMap<String, DepRoot>,
    /// Whether its package's manifest denies its module `unsafe` (S-Unsafe).
    pub(super) unsafe_denied: Option<UnsafeDenied>,
}

/// Where the file at `path` sits (§11). In a package its module path is the package's name
/// followed by the file's path from the package root, from which its `use` paths start, and its
/// manifest's `unsafe` lines say whether that path under the root may use `unsafe`; outside every
/// package they are `outside` and `entry_dir`, with no gate.
pub(super) fn place(
    loader: &dyn Loader,
    roots: &mut HashMap<PathBuf, Option<PackageRoot>>,
    path: &Path,
    outside: Vec<String>,
    entry_dir: &Path,
) -> Place {
    let dir = path.parent().unwrap_or(Path::new(""));
    let site = (roots.entry(dir.to_path_buf())).or_insert_with(|| loader.package(dir));
    let stem = path.file_stem().and_then(|s| s.to_str());
    match (site, stem) {
        (Some(site), Some(stem)) => {
            let mut under: Vec<String> = site.sub.clone();
            under.push(stem.to_string());
            let doc_test = loader.doc_test(path);
            let unsafe_denied =
                (doc_test || !site.unsafe_modules.contains(&under)).then(|| UnsafeDenied {
                    package: site.name.clone(),
                    module: under.clone(),
                    doc_test,
                });
            let mut module = vec![site.name.clone()];
            module.extend(under);
            Place {
                module,
                base: site.root.clone(),
                root: Some(site.root.clone()),
                deps: site.deps.clone(),
                unsafe_denied,
            }
        }
        _ => Place {
            module: outside,
            base: entry_dir.to_path_buf(),
            root: None,
            deps: BTreeMap::new(),
            unsafe_denied: None,
        },
    }
}

/// The S-Module message for a package file whose module path is not identifiers.
fn not_a_module_path(file: &Path, module: &[String]) -> Option<String> {
    (!module.iter().all(|s| is_module_segment(s))).then(|| {
        format!(
            "`{}` is at `{}` in package `{}`, which is not a module path: each directory and the file stem must be an identifier without `__`",
            file.display(),
            module[1..].join("/"),
            module[0]
        )
    })
}

/// Whether `a` and `b` name one file: the same path, or the same file on disk.
pub(super) fn same_file(a: &Path, b: &Path) -> bool {
    a == b
        || (std::fs::canonicalize(a).ok())
            .is_some_and(|a| std::fs::canonicalize(b).is_ok_and(|b| a == b))
}

/// The lossless tree of embedded std file `std`, when it parses without errors, parsed once per
/// process: std's text is constant per binary, and a tree holds byte offsets only, never the
/// file id the program's load order gives the file, so one parse serves every program. A std
/// file with syntax errors has none, as its errors carry its id: the caller parses it itself.
fn std_tree(std: Embedded) -> Option<Arc<cst::Node>> {
    // One cell per file, each filled the first time its file is loaded.
    static TREES: [OnceLock<Option<Arc<cst::Node>>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    let tree = TREES[std.index()].get_or_init(|| {
        let (node, errors) = parse::parse(FileId::OUTSIDE, std.text());
        errors.is_empty().then(|| Arc::new(node))
    });
    tree.clone()
}

/// The syntax tree of embedded std file `std` read whole (`Bodies::Parse`), when it parses
/// without errors, from its tree parsed once per process (`std_tree`): its file id is its place
/// in std (`FileId::EMBEDDED`), and each `use a::b;` naming a module of std reads as importing
/// that module (`Loading::is_module`, which, std naming no dependency, asks whether std has the
/// file).
pub(super) fn std_file(std: Embedded) -> Option<ast::File> {
    let node = std_tree(std)?;
    let mut file = parse::build_std(std.file_id(), std.text(), &node, Bodies::Parse, None);
    for u in &mut file.uses {
        if let ast::UseNames::One(one) = &u.names {
            let path = (u.path.iter().map(|p| p.name.as_str()))
                .chain([one.name.name.as_str()])
                .collect::<PathBuf>();
            let at = Path::new(crate::stdlib::ROOT)
                .join(path)
                .with_extension("weir");
            if crate::stdlib::file(&at).is_some() {
                u.path.push(one.name.clone());
                u.names = ast::UseNames::Module(one.alias.clone());
            }
        }
    }
    Some(file)
}

/// The module paths embedded std file `std` read whole loads (`use_keys` of `std_file`), read
/// once per process; `None` when it does not parse.
pub(super) fn std_uses(std: Embedded) -> Option<&'static [(Vec<String>, Span)]> {
    static USES: [OnceLock<Option<UseKeys>>; FILES.len()] =
        [const { OnceLock::new() }; FILES.len()];
    let uses = USES[std.index()].get_or_init(|| std_file(std).map(|f| use_keys(&f)));
    uses.as_deref()
}

/// The module paths a file's `use` lines load, each with its line's span.
type UseKeys = Vec<(Vec<String>, Span)>;

/// What `file`'s `use` lines load (`UseKeys`).
fn use_keys(file: &ast::File) -> UseKeys {
    (file.uses.iter())
        .filter(|u| !u.path.is_empty())
        .map(|u| (u.path.iter().map(|p| p.name.clone()).collect(), u.span))
        .collect()
}

/// Each path the file of tree `tree` (text `src`, id `file`) writes outside its `use` lines
/// whose first segment `is_root` holds of (§11 "Rooted paths"): its segments, to the first
/// `::` no identifier follows (`::<`, `::{`), and its span. A path is read whole, so a segment
/// after a `::` starts none.
fn rooted_paths(
    tree: &cst::Node,
    src: &str,
    file: FileId,
    is_root: impl Fn(&str) -> bool,
) -> Vec<(Vec<String>, Span)> {
    let sep = |t: &lex::Token| t.kind == lex::TokenKind::Sym(lex::Sym::ColonColon);
    let ident = |t: &lex::Token| t.kind == lex::TokenKind::Ident;
    let mut out = Vec::new();
    for item in (tree.child_nodes()).filter(|n| n.kind != cst::SyntaxKind::Use) {
        let mut toks: Vec<&lex::Token> = Vec::new();
        item.each_token(&mut |t| {
            if !t.is_trivia() {
                toks.push(t);
            }
        });
        let mut i = 0;
        while i < toks.len() {
            let mut j = i;
            while let [s, n, ..] = &toks[j + 1..]
                && sep(s)
                && ident(n)
            {
                j += 2;
            }
            if ident(toks[i]) && is_root(toks[i].text(src)) {
                let segs = (toks[i..=j].iter().step_by(2))
                    .map(|t| t.text(src).to_string())
                    .collect();
                let span = Span {
                    file,
                    item: ItemId::FILE,
                    lo: toks[i].lo,
                    hi: toks[j].hi,
                };
                out.push((segs, span));
            }
            i = j + 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stdlib::{FILES, ROOT};
    use crate::surface::StdDeclarations;

    /// Every std module parses without errors, so `std_tree` serves it, and the tree it serves
    /// is the one a parse under any file id gives; `Embedded::of` names no other text at the
    /// path, nor the text at a path outside `ROOT`.
    #[test]
    fn tree_is_each_std_module_parse() {
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let path = Path::new(ROOT).join(file);
            let (node, errors) = parse::parse(FileId::User(7), text);
            assert!(errors.is_empty(), "{file}: {errors:?}");
            let std = Embedded::of(&path, text).expect("embedded");
            assert_eq!(std_tree(std).as_deref(), Some(&node), "{file}");
            assert_eq!(Embedded::of(&path, &format!("{text}\n")), None, "{file}");
            assert_eq!(
                Embedded::of(&Path::new("std").join(file), text),
                None,
                "{file}"
            );
        }
    }

    /// No std file writes the identifier `std`, so none roots a path at std (its paths are
    /// package-relative), and `Loading::load` reads none for an embedded one.
    #[test]
    fn std_files_root_no_path() {
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let std = Embedded::of(&Path::new(ROOT).join(file), text).expect("embedded");
            let tree = std_tree(std).expect("parsed");
            let mut idents: Vec<&lex::Token> = Vec::new();
            tree.each_token(&mut |t| idents.extend((t.kind == lex::TokenKind::Ident).then_some(t)));
            assert!(
                idents.iter().all(|t| t.text(text) != crate::stdlib::NAME),
                "{file}"
            );
            assert!(rooted_paths(&tree, text, FileId::User(7), |s| s == "std").is_empty());
        }
    }

    /// `file` with every body emptied, as a declarations parse builds it (`ast::Bodies::Skip`).
    fn declarations(mut file: ast::File) -> ast::File {
        fn empty(b: &mut ast::Block) {
            b.stmts.clear();
            b.tail = None;
        }
        for item in &mut file.items {
            match &mut item.kind {
                ast::ItemKind::Fn(f) => empty(&mut f.body),
                ast::ItemKind::Extern(x) => x.body.iter_mut().for_each(empty),
                ast::ItemKind::Handler(h) => {
                    h.clauses.iter_mut().for_each(|c| empty(&mut c.body));
                    h.finally.iter_mut().for_each(|f| empty(&mut f.body));
                }
                ast::ItemKind::Trait(t) => t.provided.iter_mut().for_each(|m| empty(&mut m.body)),
                ast::ItemKind::Impl(i) => {
                    i.methods.iter_mut().for_each(|(_, m)| empty(&mut m.body))
                }
                ast::ItemKind::Struct(s) => s.drop.iter_mut().for_each(|d| empty(&mut d.body)),
                ast::ItemKind::Effect(_)
                | ast::ItemKind::Limit(_)
                | ast::ItemKind::Row(_)
                | ast::ItemKind::Enum(_)
                | ast::ItemKind::Const(_)
                | ast::ItemKind::Builtin(_) => {}
            }
        }
        file.bodies = Bodies::Skip;
        file
    }

    /// An item is found by its span, which starts after its inline hint, on a line of its own or
    /// not.
    #[test]
    fn a_hinted_std_item_is_found_by_its_span() {
        let id = FileId::User(7);
        let text = "fn a() {}\n\n/// Said.\n#[inline(always)]\npub fn b() {}\n#[cold] fn c() {}\n";
        let (tree, _) = parse::parse(id, text);
        let whole = parse::build_std(id, text, &tree, Bodies::Parse, None);
        let decls = StdDeclarations::read(text).expect("declared");
        assert_eq!(whole.items.len(), 3);
        for item in &whole.items {
            assert!(decls.build(id, item.span.lo).0 == *item, "{:?}", item.span);
        }
    }

    /// What a program declaring only what it reaches reads of each std file is what a whole
    /// parse gives: the declarations tree holds every token, and builds the whole parse's AST
    /// with each body empty; each item parsed alone from its tokens is the whole parse's node,
    /// and builds alone as the whole file builds it; its words are in text order; and each lazy line of the
    /// file is reached as over the whole tree.
    #[test]
    fn std_items_parse_alone_as_in_their_file() {
        let id = FileId::User(7);
        for (file, text) in FILES.iter().filter(|(f, _)| f.ends_with(".weir")) {
            let std = Embedded::of(&Path::new(ROOT).join(file), text).expect("embedded");
            let tree = std_tree(std).expect("parsed");
            let decls = std_declarations(std).expect("declared");
            assert_eq!(decls.tree.text(text), *text, "{file}");
            let whole = parse::build_std(id, text, &tree, Bodies::Parse, None);
            let number = |at| decls.number(at);
            let declared = parse::build_std(id, text, &decls.tree, Bodies::Skip, Some(&number));
            let mut empty = declarations(whole.clone());
            // What a body lifts, its declarations lack.
            empty.items.retain(|i| {
                !matches!(&i.kind, ast::ItemKind::Const(c) if c.lifted.is_some())
                    || declared.items.contains(i)
            });
            assert!(declared == empty, "{file}");
            let nodes: Vec<&cst::Node> = (tree.child_nodes())
                .filter(|n| n.kind != cst::SyntaxKind::Use)
                .collect();
            let written = nodes.len();
            let mut lifted = Vec::new();
            for (n, item) in nodes.into_iter().zip(&whole.items) {
                let alone = decls.item(item.span.lo);
                assert!(alone.node == *n, "{file} at {}", n.lo);
                let (built, extra) = decls.build(id, item.span.lo);
                assert!(built == *item, "{file} at {}", n.lo);
                lifted.extend(extra);
                assert!(alone.words.windows(2).all(|w| w[0].0 < w[1].0), "{file}");
            }
            assert_eq!(lifted, &whole.items[written..], "{file}: lifted constants");
            let module = file.strip_suffix(".weir").expect("a module");
            for (_, key) in lazy::LAZY_STD_USES.iter().filter(|(m, _)| *m == module) {
                let reach = |tree: &cst::Node, ast: &ast::File| {
                    lazy::line(tree, text, ast, module, key).map(|l| (l.reach, l.traits))
                };
                assert!(
                    reach(&tree, &whole) == reach(&decls.tree, &declared),
                    "{file} {key}"
                );
            }
        }
    }
}
