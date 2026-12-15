//! The surface files whose declarations completion and hover read besides the buffer's own: the
//! files the buffer's last elaborated analysis loaded, then, for completion, every other module
//! of the document's package and of its dependencies (`modules::Package`), then every module of
//! the embedded std. A std module's tree is the one the elaborator parsed once per process
//! (`surface::std_declarations`), and a package module's on disk the one its enumeration keeps
//! (`modules::Module`), so a request parses only the buffer, the open documents and the loaded
//! package files it reads, those without bodies.

use std::cell::OnceCell;
use std::fmt;
use std::path::Path;

use super::decl;
use super::modules::{self, Module, Package, Text};
use crate::Analysis;
use crate::fxhash::FxSet;
use crate::stdlib::{self, Embedded};
use crate::surface;
use crate::surface::cst::{Child, Node, SyntaxKind as K};
use crate::surface::lex::TokenKind;
use crate::syntax::FileId;

/// Which module a unit is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Origin<'a> {
    /// The buffer: its private members are in reach.
    Buffer,
    /// A module of the embedded std, by its name (`heap` of `std::heap`).
    Std(&'static str),
    /// Another module: by the path a `use` of the buffer writes it with, else (a file of a
    /// dependency the analysis loaded) by its module path.
    Package(&'a [String]),
}

impl Origin<'_> {
    /// Whether it is the module the buffer writes `path`.
    pub(super) fn is(self, path: &[&str]) -> bool {
        match self {
            Origin::Buffer => false,
            Origin::Std(m) => is_std(m, path),
            Origin::Package(p) => same(p, path),
        }
    }
}

fn is_std(module: &str, path: &[&str]) -> bool {
    matches!(path, [std, name] if *std == stdlib::NAME && *name == module)
}

fn same(a: &[String], b: &[&str]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a == b)
}

/// A module's path as a `use` writes it (`std::heap`, `geometry::area`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UsePath<'a> {
    Std(&'static str),
    Package(&'a [String]),
}

impl fmt::Display for UsePath<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UsePath::Std(m) => write!(f, "{}::{m}", stdlib::NAME),
            UsePath::Package(p) => {
                for (i, s) in p.iter().enumerate() {
                    if i > 0 {
                        f.write_str("::")?;
                    }
                    f.write_str(s)?;
                }
                Ok(())
            }
        }
    }
}

/// A unit's text and tree.
enum Body<'a> {
    /// The buffer's, parsed by the caller.
    Buffer(&'a str, Node),
    /// A std module's declarations, parsed once per process.
    Std(&'static str, &'static Node),
    /// A loaded file's or an open document's declarations, parsed when first read.
    Lazy(&'a str, OnceCell<Node>),
    /// A package module's file, read and parsed when first read and kept by its enumeration.
    Disk(&'a Module),
}

/// A surface file declarations are read from.
pub(super) struct Unit<'a> {
    body: Body<'a>,
    /// Its file in the analysis; `None` for the buffer and for a module it did not load.
    pub(super) file: Option<FileId>,
    pub(super) origin: Origin<'a>,
    /// How a `use` of the buffer names it, for a module it may import; `None` for the buffer.
    pub(super) path: Option<UsePath<'a>>,
}

impl<'a> Unit<'a> {
    /// The embedded std module `name` (`heap`), by its file.
    fn std(name: &'static str, file: Embedded) -> Option<Unit<'a>> {
        let tree = surface::std_declarations(file)?.tree();
        Some(Unit {
            body: Body::Std(file.text(), tree),
            file: None,
            origin: Origin::Std(name),
            path: Some(UsePath::Std(name)),
        })
    }

    /// A module of the document's package its analysis did not load, by its path from the root.
    fn package(path: &'a [String], body: Body<'a>) -> Unit<'a> {
        Unit {
            body,
            file: None,
            origin: Origin::Package(path),
            path: Some(UsePath::Package(path)),
        }
    }

    /// The file's text.
    pub(super) fn src(&self) -> &'a str {
        match &self.body {
            Body::Buffer(s, _) | Body::Lazy(s, _) => s,
            Body::Std(s, _) => s,
            Body::Disk(m) => m.text(),
        }
    }

    /// The file's tree.
    pub(super) fn root(&self) -> &Node {
        match &self.body {
            Body::Buffer(_, n) => n,
            Body::Std(_, n) => n,
            Body::Lazy(src, cell) => cell.get_or_init(|| modules::declarations(src)),
            Body::Disk(m) => m.tree(),
        }
    }

    pub(super) fn own(&self) -> bool {
        self.origin == Origin::Buffer
    }

    pub(super) fn visible(&self, n: &Node) -> bool {
        self.own() || decl::is_pub(n, self.src())
    }

    /// Its items named `name` that the buffer can name.
    pub(super) fn items<'u>(&'u self, name: &str) -> impl Iterator<Item = &'u Node> {
        (self.root().child_nodes()).filter(move |n| {
            n.kind != K::Impl
                && n.kind.documented()
                && self.visible(n)
                && decl::name(n, self.src()) == Some(name)
        })
    }
}

/// The buffer, whose tree is `root`, then every other file `an`'s program loaded (`an` with the
/// buffer's file in it), then every other module of `package`, then every std module it did not
/// load.
pub(super) fn units<'a>(
    an: Option<(&'a Analysis, FileId)>,
    root: Node,
    source: &'a str,
    package: Option<&'a Package<'a>>,
) -> Vec<Unit<'a>> {
    let mut units = vec![Unit {
        body: Body::Buffer(source, root),
        file: an.map(|(_, doc)| doc),
        origin: Origin::Buffer,
        path: None,
    }];
    if let Some((an, doc)) = an
        && let Some(e) = an.elaboration()
    {
        let mine = e.files.iter().find(|f| f.id == doc);
        for f in e.files.iter().filter(|f| f.id != doc) {
            let Some(src) = an.sources().text(f.id) else {
                continue;
            };
            // An embedded std module is read below, off the tree parsed once per process.
            if Embedded::of(Path::new(&f.name), src).is_some() {
                continue;
            }
            let path = mine.and_then(|d| package_path(d, f));
            units.push(Unit {
                body: Body::Lazy(src, OnceCell::new()),
                file: Some(f.id),
                origin: Origin::Package(path.unwrap_or(&f.module)),
                path: path.map(UsePath::Package),
            });
        }
    }
    if let Some(p) = package {
        let loaded: FxSet<&[String]> = (units.iter())
            .filter_map(|u| match u.path {
                Some(UsePath::Package(p)) => Some(p),
                _ => None,
            })
            .collect();
        for (m, text) in p.modules.list.iter().zip(&p.texts) {
            let body = match text {
                _ if loaded.contains(m.path.as_slice()) => continue,
                None => continue,
                Some(Text::Disk(m)) => Body::Disk(m),
                Some(Text::Open(src)) => Body::Lazy(src, OnceCell::new()),
            };
            units.push(Unit::package(&m.path, body));
        }
        for (path, src) in &p.unsaved {
            if !loaded.contains(path.as_slice()) {
                units.push(Unit::package(path, Body::Lazy(src, OnceCell::new())));
            }
        }
    }
    for (name, file) in Embedded::modules() {
        if !units.iter().any(|u| u.origin.is(&[stdlib::NAME, name]))
            && let Some(u) = Unit::std(name, file)
        {
            units.push(u);
        }
    }
    units
}

/// The path a `use` in `doc` writes file `f` with, from `f`'s own module path: in a package, a
/// file of `doc`'s package by its path from the package's root (its module path after the
/// package's name, reference.md §8.2), never one of a dependency, whose name is another
/// (R-DepName); outside every package, its path from the entry's directory, its module path.
fn package_path<'a>(doc: &surface::SourceFile, f: &'a surface::SourceFile) -> Option<&'a [String]> {
    match doc.module.split_first() {
        Some((package, _)) => (f.module.split_first())
            .filter(|(name, _)| *name == package)
            .map(|(_, path)| path),
        None => Some(&f.module),
    }
}

/// One `use`: its module path, the names it imports, each with the name it binds (its alias
/// after `as`, else its own), and its node.
pub(super) struct Use<'n, 's> {
    pub(super) module: Vec<&'s str>,
    pub(super) names: Vec<(&'s str, &'s str)>,
    pub(super) node: &'n Node,
}

impl Use<'_, '_> {
    /// Whether it is a `use` of the module `path` names.
    pub(super) fn is(&self, path: UsePath<'_>) -> bool {
        match path {
            UsePath::Std(m) => is_std(m, &self.module),
            UsePath::Package(p) => same(p, &self.module),
        }
    }

    /// Whether it is a `use` of the module `path` names, with a list of names.
    pub(super) fn lists(&self, path: UsePath<'_>) -> bool {
        self.node.child_node(K::UseList).is_some() && self.is(path)
    }
}

/// The `use`s of the file whose tree is `root`.
pub(super) fn uses<'n, 's>(root: &'n Node, src: &'s str) -> Vec<Use<'n, 's>> {
    let idents = |n: &Node| -> Vec<&'s str> {
        (n.tokens().filter(|t| t.kind == TokenKind::Ident))
            .map(|t| t.text(src))
            .collect()
    };
    let alias = |n: &Node| idents(n).pop();
    (root.child_nodes_of(K::Use))
        .map(|u| {
            let mut module = idents(u);
            let names = match u.child_node(K::UseList) {
                Some(list) => {
                    let mut names: Vec<(&str, &str)> = Vec::new();
                    for c in &list.children {
                        match c {
                            Child::Token(t) if t.kind == TokenKind::Ident => {
                                names.push((t.text(src), t.text(src)));
                            }
                            // A list's only nodes are its aliases (`parse::use_alias`).
                            Child::Node(a) => {
                                if let (Some(last), Some(bound)) = (names.last_mut(), alias(a)) {
                                    last.1 = bound;
                                }
                            }
                            _ => {}
                        }
                    }
                    names
                }
                None => {
                    let bound = u.child_node(K::UseAlias).and_then(alias);
                    (module.pop().into_iter())
                        .map(|n| (n, bound.unwrap_or(n)))
                        .collect()
                }
            };
            Use {
                module,
                names,
                node: u,
            }
        })
        .collect()
}

/// The item a `use` of the file whose tree is `root` binds to `name`, with its module's path:
/// `uses` for one name, reading the other `use`s without building them.
pub(super) fn imported<'n, 's: 'n>(
    root: &'n Node,
    src: &'s str,
    name: &str,
) -> Option<(Vec<&'s str>, &'s str)> {
    let idents =
        |n: &'n Node| (n.tokens().filter(|t| t.kind == TokenKind::Ident)).map(move |t| t.text(src));
    let alias = |n: &'n Node| idents(n).next_back();
    for u in root.child_nodes_of(K::Use) {
        let found = match u.child_node(K::UseList) {
            Some(list) => {
                // Each listed item, then its alias when one follows it.
                let mut item: Option<&'s str> = None;
                let mut found = None;
                for c in &list.children {
                    match c {
                        Child::Token(t) if t.kind == TokenKind::Ident => {
                            if item == Some(name) {
                                break;
                            }
                            item = Some(t.text(src));
                        }
                        Child::Node(a) if alias(a) == Some(name) => {
                            found = item;
                            break;
                        }
                        Child::Node(_) => item = None,
                        _ => {}
                    }
                }
                found.or(item.filter(|i| *i == name))
            }
            None => idents(u).next_back().filter(|item| {
                let bound = u.child_node(K::UseAlias).and_then(alias).unwrap_or(item);
                bound == name
            }),
        };
        if let Some(item) = found {
            let mut module: Vec<&'s str> = idents(u).collect();
            if u.child_node(K::UseList).is_none() {
                module.pop();
            }
            return Some((module, item));
        }
    }
    None
}

/// The module path a non-list `use` of `root` (`use std::debug as d;`, `use std::debug;`)
/// binds to `name`.
pub(super) fn module_alias<'n, 's: 'n>(
    root: &'n Node,
    src: &'s str,
    name: &str,
) -> Option<Vec<&'s str>> {
    let idents =
        |n: &'n Node| (n.tokens().filter(|t| t.kind == TokenKind::Ident)).map(move |t| t.text(src));
    let alias = |n: &'n Node| idents(n).next_back();
    for u in (root.child_nodes_of(K::Use)).filter(|u| u.child_node(K::UseList).is_none()) {
        let Some(item) = idents(u).next_back() else {
            continue;
        };
        let bound = u.child_node(K::UseAlias).and_then(alias).unwrap_or(item);
        if bound == name {
            return Some(idents(u).collect());
        }
    }
    None
}

/// `segments` with a first segment a `use` without a list binds (`b::` after
/// `use std::buf as b;`, `heap::` after `use std::heap;`) written as the path it stands for;
/// a name a list binds is a type's, which `typing` resolves.
pub(super) fn unaliased<'s>(uses: &[Use<'_, 's>], segments: Vec<&'s str>) -> Vec<&'s str> {
    let Some((&first, rest)) = segments.split_first() else {
        return segments;
    };
    let named = (uses.iter())
        .filter(|u| u.node.child_node(K::UseList).is_none())
        .flat_map(|u| u.names.iter().map(move |n| (u, n)))
        .find(|(_, (_, bound))| *bound == first);
    match named {
        Some((u, (name, _))) => (u.module.iter().copied())
            .chain([*name])
            .chain(rest.iter().copied())
            .collect(),
        None => segments,
    }
}

/// The unit of the module unit `from` names `path`: the file its `use` of that path loaded (in
/// `an`'s program), else the loaded or embedded module of that path; a std module's paths start
/// at std's root (`use buf::{Buf};`), as every package file's do.
pub(super) fn module_of(
    an: Option<(&Analysis, FileId)>,
    units: &[Unit<'_>],
    from: usize,
    path: &[&str],
) -> Option<usize> {
    if path.is_empty() {
        return None;
    }
    let used = an.zip(units[from].file).and_then(|((an, _), file)| {
        let files = &an.elaboration()?.files;
        let from = files.iter().find(|f| f.id == file)?;
        (from.uses.iter())
            .find(|(p, _)| same(p, path))
            .map(|(_, f)| *f)
    });
    let in_std = matches!(units[from].origin, Origin::Std(_));
    let named = |u: &Unit<'_>| match (u.origin, path) {
        (Origin::Std(m), [name]) if in_std => m == *name,
        (origin, _) => origin.is(path),
    };
    (units.iter())
        .position(|u| used.is_some() && u.file == used && u.origin != Origin::Buffer)
        .or_else(|| units.iter().position(named))
}

/// The unit of the module the buffer names `path`, as `module_of`.
pub(super) fn module_unit<'u, 'a>(
    an: Option<(&Analysis, FileId)>,
    units: &'u [Unit<'a>],
    path: &[&str],
) -> Option<&'u Unit<'a>> {
    module_of(an, units, 0, path).map(|i| &units[i])
}
