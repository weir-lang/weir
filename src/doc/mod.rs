//! `weir doc` (surface.md §15): the API reference of a module, a package or the embedded std,
//! as Markdown and static HTML. Each `pub` item is shown by its declaration as `weir fmt` writes
//! it, its doc comment, and, for a function, the lines of its committed `.iface` entry: the facts
//! its callers are checked against. The reference reads no other fact of the checker and never
//! runs the check, so it documents what callers may rely on.

pub mod doctest;
pub mod html;
pub mod lookup;
pub mod markdown;
mod search;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use crate::Analysis;
use crate::diagnostics::{self, Layout};
use crate::surface::read::ast::ItemAttr;
use crate::surface::read::cst::{Child, Node, SyntaxKind as K};
use crate::surface::read::format;
use crate::surface::read::lex::{Sym, Token, TokenKind};
use crate::surface::{ItemPath, LoadOptions, Loader, StdLoad};
use crate::syntax::{FileId, ItemId, Span, rename};

/// What `weir doc` documents.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// The module of one `.weir` file.
    File(PathBuf),
    /// Every module of the package at or above the directory.
    Package(PathBuf),
    /// The standard library the binary embeds.
    Std,
}

/// Why `weir doc` documented nothing.
pub enum Refusal {
    /// A usage error: no package, an unreadable file (exit 2).
    Usage(String),
    /// The modules do not parse or elaborate: their diagnostics, rendered (exit 1).
    Diagnostics(String),
}

/// The documented modules, in module path order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    /// What the reference is of: the package's name, the file's module, or `std`.
    pub title: String,
    pub modules: Vec<Module>,
    /// For a package's or a file's reference, std's, which its links into std resolve to: pages
    /// `std/<page>`, written beside the reference's own (`STD_DIR`).
    pub std: Option<Box<Reference>>,
}

/// One module's page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    /// Its path, `std::buf` (the file's stem for a file outside every package).
    pub path: String,
    /// The file, as messages show it (std's under `std/`).
    pub source: String,
    /// Its committed `.iface`, when it is in a package and has one.
    pub iface: Option<String>,
    /// Its `//!` doc comment.
    pub doc: Option<String>,
    /// Each path it imports with the name it binds (`std::time::Clock`, `Clock`): what its
    /// links resolve through.
    pub imports: Vec<(String, String)>,
    pub entries: Vec<Entry>,
}

/// What an entry documents.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Effect,
    Op,
    Limit,
    Row,
    Struct,
    Field,
    Enum,
    Variant,
    Fn,
    Extern,
    Handler,
    Clause,
    Trait,
    TraitMethod,
    /// A named impl, an item.
    Impl,
    /// An `impl` block: a member of its type or trait, else an item of its own.
    Block,
    Method,
    Const,
    /// A built-in or prelude type's `#[builtin] type` declaration.
    Type,
}

impl Kind {
    /// The word an entry's heading and anchor start with.
    pub fn word(self) -> &'static str {
        match self {
            Kind::Effect => "effect",
            Kind::Op => "op",
            Kind::Limit => "limit",
            Kind::Row => "row",
            Kind::Struct => "struct",
            Kind::Field => "field",
            Kind::Enum => "enum",
            Kind::Variant => "variant",
            Kind::Fn => "fn",
            Kind::Extern => "extern",
            Kind::Handler => "handler",
            Kind::Clause => "clause",
            Kind::Trait => "trait",
            Kind::TraitMethod | Kind::Method => "method",
            Kind::Impl | Kind::Block => "impl",
            Kind::Const => "const",
            Kind::Type => "type",
        }
    }

    /// Whether a name of this kind is a type, effect, trait, handler or limit: what a
    /// declaration's names link to.
    fn names_a_type(self) -> bool {
        matches!(
            self,
            Kind::Effect
                | Kind::Limit
                | Kind::Row
                | Kind::Struct
                | Kind::Enum
                | Kind::Handler
                | Kind::Trait
                | Kind::Type
        )
    }
}

/// The checker facts an entry shows: its committed `.iface` entry's lines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Facts {
    /// Not a function, or a function of a file in no package.
    None,
    /// The lines of its committed entry, named as its module writes them.
    Committed(Vec<String>),
    /// A `pub fn` its module's committed `.iface` has no entry for.
    Unpublished,
    /// A `#[builtin]` function or method: the compiler implements it, and its own rule types
    /// each call, so it has no `.iface` entry.
    Builtin,
}

/// One documented item or member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub kind: Kind,
    /// Its name: `push`, `Buf`; an `impl` block's is its header.
    pub name: String,
    /// Its id on its page: `method.Buf.push`, an `impl` block's its header's words
    /// (`impl.T.Buf.T`), numbered from `-2` when the page repeats them.
    pub anchor: String,
    /// Its declaration as `weir fmt` writes it, comments removed, cut before a body.
    pub decl: String,
    pub doc: Option<String>,
    /// An op's control kind, written or `tail`.
    pub control: Option<&'static str>,
    pub facts: Facts,
    /// A function's, method's, op's or handler's types, as the reference's search matches them.
    pub sig: Option<Sig>,
    pub members: Vec<Entry>,
    /// Whether a missing doc comment is reported (`Reference::undocumented`): an item, a named
    /// impl, a `pub` method, an op, a trait's method.
    pub required: bool,
}

/// A callable's types, each flattened to the type names it writes in order (`Option<&{self} V>`
/// is `Option`, `_`): a type parameter is `_`, `Self` its owner's name, and references, origins,
/// regions, `Unit` and array lengths are dropped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    /// Each parameter's type; a receiver's is its owner.
    pub inputs: Vec<Vec<String>>,
    /// The result, empty for none; a handler's answer type.
    pub output: Vec<String>,
    /// The effects its row names; an op's effect is in it.
    pub row: Vec<String>,
    /// The effect a handler handles.
    pub handles: Option<String>,
}

/// The program `weir doc` reads for `target`, loaded as a library, and the user files it
/// documents; a program that does not elaborate is refused with its diagnostics in `layout`.
pub fn load(
    target: &Target,
    loader: &dyn Loader,
    layout: Layout,
) -> Result<(Analysis, Vec<FileId>), Refusal> {
    let opts = LoadOptions {
        headers: false,
        library: true,
        imports: false,
        std: StdLoad::Whole,
        partial: crate::surface::Partial::Dropped,
        blessing: false,
    };
    let (path, src) = match target {
        Target::File(p) => {
            let src = std::fs::read_to_string(p)
                .map_err(|e| Refusal::Usage(format!("{}: {e}", p.display())))?;
            (p.to_string_lossy().into_owned(), src)
        }
        Target::Package(dir) => {
            let (entry, src) = crate::package::whole(dir, "doc", loader).map_err(Refusal::Usage)?;
            (entry.to_string_lossy().into_owned(), src)
        }
        Target::Std => {
            let src: String = (crate::stdlib::FILES.iter())
                .filter_map(|(f, _)| f.strip_suffix(".weir"))
                .map(|m| format!("use std::{m}::{{}};\n"))
                .collect();
            ("reference.weir".to_string(), src)
        }
    };
    // std is read from the binary alone: its entry is in no package, whatever the directory.
    let loader = match target {
        Target::Std => &crate::surface::NoFiles,
        _ => loader,
    };
    let an = Analysis::load(&path, &src, loader, opts);
    crate::package::Packages::of(&an).map_err(Refusal::Usage)?;
    if an.program().is_err() {
        let ds = diagnostics::collect(&an, diagnostics::Scope::Elaboration);
        let text = diagnostics::render(&ds, layout, an.sources());
        return Err(Refusal::Diagnostics(text));
    }
    let files = match target {
        Target::File(_) => vec![FileId::ENTRY],
        Target::Package(_) => {
            let entry = an.entry_file();
            let pkg_root = loader.package(Path::new(&path).parent().unwrap_or(Path::new("")));
            (an.user_files())
                .filter(|&(id, name)| {
                    id != entry
                        && pkg_root.as_ref().is_some_and(|p| {
                            loader
                                .package(Path::new(name).parent().unwrap_or(Path::new("")))
                                .is_some_and(|q| q.name == p.name && same_dir(&q.root, &p.root))
                        })
                })
                .map(|(id, _)| id)
                .collect()
        }
        Target::Std => (an.user_files())
            .filter(|&(_, name)| crate::stdlib::is_std(Path::new(name)))
            .map(|(id, _)| id)
            .collect(),
    };
    Ok((an, files))
}

fn same_dir(a: &Path, b: &Path) -> bool {
    a == b
        || matches!(
            (std::fs::canonicalize(a), std::fs::canonicalize(b)),
            (Ok(x), Ok(y)) if x == y
        )
}

/// The reference of `files`, user files of `an`, which elaborated; a file the formatter cannot
/// read is refused with its errors in `layout`.
pub fn reference(
    an: &Analysis,
    target: &Target,
    files: &[FileId],
    layout: Layout,
) -> Result<Reference, Refusal> {
    let el = an.elaboration().expect("a surface program");
    let names = el.names.as_ref().expect("an elaborated program has names");
    let prog = an.program().expect("elaborated");
    let sm = an.sources();
    let mut modules = Vec::new();
    for &file in files {
        let sf = (el.files.iter())
            .find(|f| f.id == file)
            .expect("a user file");
        let text = sm.text(file).expect("a loaded file");
        let formatted = format::format(text).map_err(|e| {
            let ds = diagnostics::surface_errors(sm, &e.errors);
            Refusal::Diagnostics(diagnostics::render(&ds, layout, sm))
        })?;
        let (root, _) = crate::surface::read::parse::parse(file, &formatted);
        let path = match (target, sf.module.is_empty()) {
            (_, false) => sf.module.join("::"),
            (Target::File(p), true) => entry_module(p),
            (_, true) => String::new(),
        };
        let shown = |p: &str| -> String {
            let at = Span {
                file,
                item: ItemId::FILE,
                lo: 0,
                hi: 0,
            };
            rename(sm, at, p).into_owned()
        };
        let in_package = package_of(&sf.name);
        let facts = |item: &[String]| -> Facts {
            if !in_package {
                return Facts::None;
            }
            let at = ItemPath(sf.module.iter().chain(item).cloned().collect());
            // A method of a type no module declares (`Int`, `Option`) is under the type alone.
            let of_built_in = || (item.len() > 1).then(|| names.core(&ItemPath(item.to_vec())))?;
            let Some(core) = names.core(&at).or_else(of_built_in) else {
                return Facts::None;
            };
            match prog.interfaces.entries.get(core) {
                Some(e) => Facts::Committed(e.lines.iter().map(|l| shown(l)).collect()),
                None if prog.interfaces.unpublished.contains_key(core) => Facts::Unpublished,
                None => Facts::None,
            }
        };
        let entries = Builder {
            src: &formatted,
            facts: &facts,
        }
        .entries(&root);
        modules.push(Module {
            path,
            source: shown_file(&sf.name),
            iface: committed_iface(&sf.name),
            doc: root.module_doc(&formatted),
            imports: names.imports_of(file).to_vec(),
            entries,
        });
    }
    modules.sort_by(|a, b| a.path.cmp(&b.path));
    let title = match target {
        Target::Std => "std".to_string(),
        Target::File(_) => modules.first().map(|m| m.path.clone()).unwrap_or_default(),
        Target::Package(dir) => (crate::package::root(dir))
            .map(|p| p.name)
            .unwrap_or_default(),
    };
    let std = match target {
        Target::Std => None,
        _ => Some(Box::new(std_reference())),
    };
    Ok(Reference {
        title,
        modules,
        std,
    })
}

/// The subdirectory of a package's or a file's reference that std's pages are written into.
pub const STD_DIR: &str = "std";

/// The reference of the std the binary embeds, which always elaborates (so the layout of the
/// diagnostics it would refuse with is never used).
fn std_reference() -> Reference {
    let (an, files) = load(&Target::Std, &crate::surface::NoFiles, Layout::Human)
        .unwrap_or_else(|_| panic!("the embedded std elaborates"));
    reference(&an, &Target::Std, &files, Layout::Human)
        .unwrap_or_else(|_| panic!("std's reference builds"))
}

/// The module path of entry file `p`: its package's path to it (`ring::ring`), else its stem.
fn entry_module(p: &Path) -> String {
    let stem = p.file_stem().map(|s| s.to_string_lossy().into_owned());
    let stem = stem.unwrap_or_default();
    let dir = p.parent().unwrap_or(Path::new(""));
    match crate::package::root(dir) {
        Some(pkg) => (std::iter::once(pkg.name).chain(pkg.sub).chain([stem]))
            .collect::<Vec<_>>()
            .join("::"),
        None => stem,
    }
}

/// Whether the file at `name` is in a package (std's files are).
fn package_of(name: &str) -> bool {
    let p = Path::new(name);
    crate::stdlib::is_std(p) || crate::package::root(p.parent().unwrap_or(Path::new(""))).is_some()
}

/// The committed `.iface` beside the module file `name`, as shown, when there is one: std's
/// are the binary's own, any other is a file of its package.
fn committed_iface(name: &str) -> Option<String> {
    let iface = Path::new(name).with_extension("iface");
    let exists = match name.strip_prefix(crate::stdlib::ROOT) {
        Some(rest) => {
            let file = Path::new(rest.trim_start_matches('/')).with_extension("iface");
            (crate::stdlib::FILES.iter()).any(|(f, _)| Path::new(f) == file)
        }
        None => iface.is_file(),
    };
    exists.then(|| shown_file(&iface.to_string_lossy()))
}

/// A file's name as the reference shows it: std's under `std/`.
fn shown_file(name: &str) -> String {
    match name.strip_prefix(crate::stdlib::ROOT) {
        Some(rest) => format!("std{rest}"),
        None => name.to_string(),
    }
}

// ---------------------------------------------------------------------------------------------
// Entries, from a module's formatted tree.

struct Builder<'a> {
    src: &'a str,
    facts: &'a dyn Fn(&[String]) -> Facts,
}

/// An `impl`'s parts: its name (a named impl), trait and type's first name.
struct ImplHead {
    name: Option<String>,
    trait_: Option<String>,
    ty: String,
    header: String,
}

impl Builder<'_> {
    fn entries(&self, root: &Node) -> Vec<Entry> {
        let mut out: Vec<Entry> = Vec::new();
        let mut impls: Vec<(ImplHead, Entry)> = Vec::new();
        // The module's private items: an `impl` whose trait or type names one is no part of the
        // module's interface (`impl Weigh for Blob` of a private test type), as in rustdoc.
        let private: BTreeSet<String> = (root.child_nodes())
            .filter(|n| n.kind != K::Impl && n.kind.documented() && !self.public(n))
            .map(|n| self.name(n))
            .collect();
        let names_private = |n: &Node| {
            let mut hit = false;
            for part in [K::ImplTrait, K::Ty]
                .into_iter()
                .filter_map(|k| n.child_node(k))
            {
                part.each_token(&mut |t| {
                    hit |= t.kind == TokenKind::Ident && private.contains(self.text(t));
                });
            }
            hit
        };
        for n in root.child_nodes() {
            match n.kind {
                K::Impl if names_private(n) => {}
                K::Impl => {
                    let head = self.impl_head(n);
                    let entry = self.impl_entry(n, &head);
                    match &head.name {
                        Some(name) => out.push(Entry {
                            kind: Kind::Impl,
                            anchor: format!("impl.{name}"),
                            name: name.clone(),
                            required: true,
                            ..entry
                        }),
                        None => impls.push((head, entry)),
                    }
                }
                k if k.documented() && self.public(n) => out.push(self.item(n)),
                _ => {}
            }
        }
        // An `impl` block goes under its trait when the module declares it, else under its type,
        // else stays a module-level entry.
        let placed: Vec<(Option<usize>, Entry)> = {
            let owners: BTreeMap<(bool, &str), usize> = (out.iter().enumerate())
                .filter_map(|(i, e)| match e.kind {
                    Kind::Trait => Some(((true, e.name.as_str()), i)),
                    Kind::Struct | Kind::Enum | Kind::Type => Some(((false, e.name.as_str()), i)),
                    _ => None,
                })
                .collect();
            let mut taken: BTreeSet<String> = (out.iter())
                .filter(|e| e.kind == Kind::Impl)
                .map(|e| e.anchor.clone())
                .collect();
            (impls.into_iter())
                .filter(|(head, entry)| head.trait_.is_some() || !entry.members.is_empty())
                .map(|(head, mut entry)| {
                    let words = (entry
                        .name
                        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
                    .filter(|w| !w.is_empty())
                    .collect::<Vec<_>>()
                    .join(".");
                    entry.anchor = words.clone();
                    for n in 2.. {
                        if taken.insert(entry.anchor.clone()) {
                            break;
                        }
                        entry.anchor = format!("{words}-{n}");
                    }
                    let owner = (head.trait_.as_deref())
                        .and_then(|t| owners.get(&(true, t)))
                        .or_else(|| owners.get(&(false, head.ty.as_str())));
                    (owner.copied(), entry)
                })
                .collect()
        };
        for (owner, entry) in placed {
            match owner {
                Some(i) => out[i].members.push(entry),
                None => out.push(entry),
            }
        }
        out
    }

    fn text(&self, t: &Token) -> &str {
        t.text(self.src)
    }

    /// Whether item `n` is written `pub`.
    fn public(&self, n: &Node) -> bool {
        n.tokens().next().is_some_and(|t| self.text(t) == "pub")
    }

    /// The name a member declares: its first identifier token.
    fn name(&self, n: &Node) -> String {
        (n.tokens().find(|t| t.kind == TokenKind::Ident))
            .map_or_else(String::new, |t| self.text(t).to_string())
    }

    fn item(&self, n: &Node) -> Entry {
        let name = self.name(n);
        let kind = match n.kind {
            K::Effect => Kind::Effect,
            K::LimitItem => Kind::Limit,
            K::RowItem => Kind::Row,
            K::Struct => Kind::Struct,
            K::Enum => Kind::Enum,
            K::Fn => Kind::Fn,
            K::BuiltinType => Kind::Type,
            K::Extern => Kind::Extern,
            K::Handler => Kind::Handler,
            K::Trait => Kind::Trait,
            _ => Kind::Const,
        };
        let mut e = self.entry(n, kind, &name, format!("{}.{name}", kind.word()), true);
        match n.kind {
            K::Fn | K::Extern => {
                e.facts = match n.has_attr(self.src, ItemAttr::Builtin) {
                    true => Facts::Builtin,
                    false => (self.facts)(std::slice::from_ref(&name)),
                };
                e.sig = Some(self.sig(n, None, None, &[]));
            }
            K::Effect => e.members = self.members(n, K::Op, Kind::Op, &name, true),
            K::Trait => {
                // The methods an `impl` writes, then those the trait gives it.
                e.members = self.members(n, K::TraitMethod, Kind::TraitMethod, &name, true);
                let given = self.members(n, K::ImplMethod, Kind::TraitMethod, &name, true);
                e.members.extend(given);
            }
            K::Struct => {
                e.members = self.members(n, K::Param, Kind::Field, &name, false);
                e.members.retain(|f| f.decl.starts_with("pub "));
                e.decl = self.struct_decl(n);
            }
            K::Enum => e.members = self.members(n, K::Variant, Kind::Variant, &name, false),
            K::Handler => {
                e.members = self.members(n, K::Clause, Kind::Clause, &name, false);
                if let Some(f) = n.child_node(K::Forward) {
                    let mut rest =
                        self.entry(f, Kind::Clause, "..", format!("clause.{name}.rest"), false);
                    let says = "every other operation, passed on to it.";
                    rest.doc.get_or_insert_with(|| says.to_string());
                    e.members.push(rest);
                }
                e.sig = Some(self.sig(n, None, None, &[]));
            }
            _ => {}
        }
        // A built-in type, or a prelude effect or handler std documents: no `.iface` entry.
        if matches!(n.kind, K::BuiltinType | K::Effect | K::Handler)
            && n.has_attr(self.src, ItemAttr::Builtin)
        {
            e.facts = Facts::Builtin;
        }
        if n.kind == K::Struct
            && let Some(glue) = n.child_node(K::DropGlue)
        {
            let cut = glue.child_node(K::Block).map(|b| b.lo);
            e.decl
                .push_str(&format!(" {}", decl_text(glue, self.src, cut)));
        }
        e
    }

    /// A struct's declaration with only its `pub` fields, and `/* private fields */` where it
    /// has others (surface.md §11, §15), cut before its drop glue.
    fn struct_decl(&self, n: &Node) -> String {
        let whole = decl_text(n, self.src, self.cut(n));
        // A tuple struct's private field is `_`, as rustdoc shows it: `struct N(pub A, _);`.
        let positional: Vec<&Node> = n.child_nodes_of(K::TupleField).collect();
        if !positional.is_empty() {
            let parens = |s| (n.tokens()).find(|t| t.kind == TokenKind::Sym(s));
            let (Some(open), Some(close)) = (parens(Sym::LParen), parens(Sym::RParen)) else {
                return whole;
            };
            if positional.iter().all(|f| self.public(f)) {
                return whole;
            }
            let shown: Vec<String> = (positional.iter())
                .map(|f| match self.public(f) {
                    true => decl_text(f, self.src, None),
                    false => "_".to_string(),
                })
                .collect();
            let end = self.cut(n).unwrap_or(n.hi) as usize;
            let tail = self.src[close.hi as usize..end].trim_end();
            let head = decl_text(n, self.src, Some(open.lo));
            return format!("{head}({}){tail}", shown.join(", "));
        }
        let fields: Vec<&Node> = n.child_nodes_of(K::Param).collect();
        let Some(open) = (n.tokens()).find(|t| t.kind == TokenKind::Sym(Sym::LBrace)) else {
            return whole;
        };
        if fields.iter().all(|f| self.public(f)) {
            return whole;
        }
        let mut out = decl_text(n, self.src, Some(open.lo));
        out.push_str(" {");
        for f in fields.iter().filter(|f| self.public(f)) {
            out.push_str(&format!("\n    {},", decl_text(f, self.src, None)));
        }
        out.push_str("\n    /* private fields */\n}");
        out
    }

    /// The members of kind `of` of `n`, an item named `owner`.
    fn members(&self, n: &Node, of: K, kind: Kind, owner: &str, required: bool) -> Vec<Entry> {
        let outer = self.tparams(n);
        (n.child_nodes_of(of))
            .map(|m| {
                let name = self.name(m);
                let anchor = format!("{}.{owner}.{name}", kind.word());
                let mut e = self.entry(m, kind, &name, anchor, required);
                if kind == Kind::Op {
                    e.control = Some(self.control(m).unwrap_or("tail"));
                }
                if matches!(kind, Kind::Op | Kind::TraitMethod) {
                    e.sig = Some(self.sig(m, Some(owner), None, &outer));
                }
                if kind == Kind::Variant {
                    self.named_fields(m, &format!("{owner}.{name}"), &mut e);
                }
                e
            })
            .collect()
    }

    /// Of a variant `n` whose fields have names, `e` its entry: the declaration on one line,
    /// and each field that has a doc comment as a member.
    fn named_fields(&self, n: &Node, path: &str, e: &mut Entry) {
        let fields: Vec<String> = (n.child_nodes_of(K::Param))
            .map(|f| decl_text(f, self.src, None))
            .collect();
        let brace = n.tokens().find(|t| t.kind == TokenKind::Sym(Sym::LBrace));
        let Some(open) = brace.filter(|_| !fields.is_empty()) else {
            return;
        };
        let head = decl_text(n, self.src, Some(open.lo));
        e.decl = format!("{head} {{ {} }}", fields.join(", "));
        e.members = self.members(n, K::Param, Kind::Field, path, false);
        e.members.retain(|f| f.doc.is_some());
    }

    /// The type parameters `n` declares, regions included.
    fn tparams(&self, n: &Node) -> Vec<String> {
        (n.child_node(K::TParams).into_iter())
            .flat_map(|t| t.child_nodes_of(K::TParam))
            .map(|t| self.name(t))
            .collect()
    }

    /// The types of callable `n` (a function, method, op or handler) of type, trait or effect
    /// `owner`, inside items declaring the type parameters `outer`; a receiver's type is `recv`,
    /// an inherent `impl`'s (`HashMap<K, V>`), else the owner.
    fn sig(&self, n: &Node, owner: Option<&str>, recv: Option<&Node>, outer: &[String]) -> Sig {
        let mut generics = outer.to_vec();
        generics.extend(self.tparams(n));
        let flat = |t: &Node| {
            let mut out = Vec::new();
            self.flatten(t, owner, &generics, &mut out);
            out
        };
        let inputs = (n.child_nodes())
            .filter_map(|c| match c.kind {
                K::Recv => Some(match recv {
                    Some(t) => flat(t),
                    None => owner.map(|o| vec![o.to_string()]).unwrap_or_default(),
                }),
                K::Param | K::OpParam => c.child_node(K::Ty).map(flat),
                _ => None,
            })
            .collect();
        let last_ident = |q: &Node| {
            (q.tokens().rev())
                .find(|t| t.kind == TokenKind::Ident)
                .map(|t| self.text(t).to_string())
        };
        let mut row: Vec<String> = (n.child_node(K::Row).into_iter())
            .flat_map(|r| r.child_nodes_of(K::RowAtom))
            .filter_map(|a| a.child_node(K::QualName).and_then(last_ident))
            .collect();
        if n.kind == K::Op {
            row.extend(owner.map(str::to_string));
        }
        Sig {
            inputs,
            output: n.child_node(K::Ty).map(flat).unwrap_or_default(),
            row,
            handles: (n.kind == K::Handler)
                .then(|| n.child_node(K::QualName).and_then(last_ident))
                .flatten(),
        }
    }

    /// Pushes the type names of type `t` onto `out`, as `Sig` writes them.
    fn flatten(&self, t: &Node, owner: Option<&str>, generics: &[String], out: &mut Vec<String>) {
        let mut after_semi = false;
        let mut path_head = false;
        for c in &t.children {
            match c {
                Child::Node(n) => match n.kind {
                    K::OriginList | K::Region | K::FnRParams | K::Row => {}
                    _ => self.flatten(n, owner, generics, out),
                },
                Child::Token(tok) => match tok.kind {
                    TokenKind::Sym(Sym::Semi) => after_semi = true,
                    // `m::T` names `T`: the path's earlier segments are no type.
                    TokenKind::Sym(Sym::ColonColon) if path_head => {
                        out.pop();
                    }
                    TokenKind::Ident if !after_semi => {
                        let w = self.text(tok);
                        path_head = w != "Self";
                        match w {
                            "Unit" => path_head = false,
                            "Self" => out.extend(owner.map(str::to_string)),
                            w if generics.iter().any(|g| g == w) => out.push("_".to_string()),
                            w => out.push(w.to_string()),
                        }
                    }
                    _ => {}
                },
            }
        }
    }

    /// The control kind written before a member's `fn`.
    fn control(&self, n: &Node) -> Option<&'static str> {
        let first = n.tokens().next()?;
        crate::syntax::Kind::from_name(self.text(first)).map(|k| k.name())
    }

    fn entry(&self, n: &Node, kind: Kind, name: &str, anchor: String, required: bool) -> Entry {
        Entry {
            kind,
            name: name.to_string(),
            anchor,
            decl: decl_text(n, self.src, self.cut(n)),
            doc: n.doc(self.src),
            control: None,
            facts: Facts::None,
            sig: None,
            members: Vec::new(),
            required,
        }
    }

    /// Where a declaration's text is cut: before a function's or clause's body, a struct's drop
    /// glue, a handler's or `impl`'s members.
    fn cut(&self, n: &Node) -> Option<u32> {
        match n.kind {
            K::Fn | K::ImplMethod | K::Extern | K::Clause => {
                n.child_nodes_of(K::Block).last().map(|b| b.lo)
            }
            K::Struct => n.child_node(K::DropGlue).map(|g| g.lo),
            K::Handler | K::Impl => (n.tokens())
                .find(|t| t.kind == TokenKind::Sym(Sym::LBrace))
                .map(|t| t.lo),
            _ => None,
        }
    }

    fn impl_head(&self, n: &Node) -> ImplHead {
        let first_word = |m: &Node| -> Option<String> {
            let mut w = None;
            m.each_token(&mut |t| {
                if w.is_none() && matches!(t.kind, TokenKind::Ident | TokenKind::Kw) {
                    w = Some(self.text(t).to_string());
                }
            });
            w
        };
        ImplHead {
            name: n.child_node(K::ImplName).and_then(first_word),
            trait_: n.child_node(K::ImplTrait).and_then(first_word),
            ty: n
                .child_node(K::Ty)
                .and_then(|ty| {
                    if ty.tokens().next()?.kind == TokenKind::Sym(Sym::LBracket)
                        && !ty.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Semi))
                    {
                        return Some("Slice".into());
                    }
                    first_word(ty)
                })
                .unwrap_or_default(),
            header: decl_text(n, self.src, self.cut(n)),
        }
    }

    /// An `impl`: its header, and the `pub` constants and methods of an inherent one.
    fn impl_entry(&self, n: &Node, head: &ImplHead) -> Entry {
        let inherent = head.trait_.is_none() && head.name.is_none();
        let outer = self.tparams(n);
        let members = (n.child_nodes())
            .filter(|m| inherent && matches!(m.kind, K::Const | K::ImplMethod) && self.public(m))
            .map(|m| {
                let name = self.name(m);
                if m.kind == K::Const {
                    let anchor = format!("const.{}.{name}", head.ty);
                    return self.entry(m, Kind::Const, &name, anchor, true);
                }
                let anchor = format!("method.{}.{name}", head.ty);
                let mut e = self.entry(m, Kind::Method, &name, anchor, true);
                e.facts = match m.has_attr(self.src, ItemAttr::Builtin) {
                    true => Facts::Builtin,
                    false => (self.facts)(&[head.ty.clone(), name]),
                };
                e.sig = Some(self.sig(m, Some(&head.ty), n.child_node(K::Ty), &outer));
                e
            })
            .collect();
        Entry {
            kind: Kind::Block,
            name: head.header.clone(),
            anchor: String::new(),
            decl: head.header.clone(),
            doc: n.doc(self.src),
            control: None,
            facts: Facts::None,
            sig: None,
            members,
            required: false,
        }
    }
}

fn is_comment(t: &Token, src: &str) -> bool {
    matches!(t.kind, TokenKind::Doc(_))
        || (t.kind == TokenKind::Trivia && matches!(t.text(src).get(..2), Some("//" | "/*")))
}

/// The text of `n` in formatted `src` from its first token up to `cut` (else its end), without
/// comments, inline hints (no part of an interface: surface.md §15), lines left blank or
/// trailing whitespace, dedented by its first line's indentation.
fn decl_text(n: &Node, src: &str, cut: Option<u32>) -> String {
    let (lo, hi) = (n.lo as usize, cut.unwrap_or(n.hi) as usize);
    // Its own hints and its members' (a trait's provided methods).
    let attrs = n
        .attrs(src)
        .chain(n.child_nodes().flat_map(|m| m.attrs(src)));
    let mut cuts: Vec<(usize, usize)> = attrs
        .filter(|(k, _)| k.is_hint())
        .map(|(_, a)| (a.lo as usize, a.hi as usize))
        .collect();
    n.each_token(&mut |t| {
        if is_comment(t, src) {
            cuts.push((t.lo as usize, t.hi as usize));
        }
    });
    cuts.sort_unstable();
    let mut text = String::new();
    let mut at = lo;
    for (clo, chi) in cuts {
        if clo >= at && chi <= hi {
            text.push_str(&src[at..clo]);
            at = chi;
        }
    }
    text.push_str(&src[at.min(hi)..hi]);
    let indent = lo - src[..lo].rfind('\n').map_or(0, |i| i + 1);
    let mut out = String::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.trim().is_empty() {
            continue;
        }
        let strip = if i == 0 {
            0
        } else {
            line.len() - line.trim_start().len()
        };
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(&line[strip.min(indent)..]);
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Links.

/// Where every documented module and item is, by its path (`std::buf`, `std::buf::Buf`,
/// `std::buf::Buf::push`). A package's or a file's index holds std's too, on pages under
/// `STD_DIR`.
struct Index<'r> {
    /// Each module's page name, prefixed.
    pages: Vec<String>,
    at: BTreeMap<String, Spot<'r>>,
}

/// Where one path is documented.
struct Spot<'r> {
    /// Its page, in `Index::pages`.
    page: usize,
    /// Its anchor; empty for a module.
    anchor: &'r str,
    /// Whether it names a type, effect, trait, handler or limit.
    ty: bool,
}

impl<'r> Index<'r> {
    fn new(r: &'r Reference) -> Index<'r> {
        let mut ix = Index {
            pages: Vec::new(),
            at: BTreeMap::new(),
        };
        if let Some(std) = &r.std {
            ix.add(std, &format!("{STD_DIR}/"));
        }
        ix.add(r, "");
        ix
    }

    /// Adds the modules of `r` and their entries, each page named with `prefix` before it. A
    /// method is under its type, whatever `impl` block holds it; a block is no path.
    fn add(&mut self, r: &'r Reference, prefix: &str) {
        for m in &r.modules {
            let page = self.pages.len();
            self.pages.push(format!("{prefix}{}", page_name(&m.path)));
            let at = &mut self.at;
            let mut put = |path: String, anchor: &'r str, ty: bool| {
                at.insert(path, Spot { page, anchor, ty });
            };
            put(m.path.clone(), "", false);
            for e in &m.entries {
                let item = (e.kind != Kind::Block).then(|| format!("{}::{}", m.path, e.name));
                if let Some(path) = &item {
                    put(path.clone(), &e.anchor, e.kind.names_a_type());
                }
                each_member(e, &mut |x| {
                    let path = match (x.kind, &item) {
                        (Kind::Block, _) => return,
                        (Kind::Method, _) | (_, None) => {
                            let ty = x.anchor.split('.').nth(1).unwrap_or_default();
                            format!("{}::{ty}::{}", m.path, x.name)
                        }
                        (_, Some(owner)) => format!("{owner}::{}", x.name),
                    };
                    put(path, &x.anchor, false);
                });
            }
        }
    }

    /// The href, from page `here`, of the link `name` written in module `m`, and whether it
    /// names a type: an item of `m`, then one `m` imports under its first segment (`Clock` under
    /// `use time::{Clock};`, std's `HashMap` under `use std::map::{HashMap};`), then a path as
    /// `m`'s `use` lines write it, from its package's root (`cache` for module `lru::cache` in
    /// package `lru`), then a path from the root (`std::task::Pool`, `std::slice`).
    fn resolve(&self, m: &Module, name: &str, here: &str, ext: &str) -> Option<(String, bool)> {
        let (first, rest) = name.split_once("::").unwrap_or((name, ""));
        let imported = || {
            (m.imports.iter())
                .filter(|(_, bound)| bound == first)
                .find_map(|(path, _)| match rest {
                    "" => self.at.get(path),
                    rest => self.at.get(&format!("{path}::{rest}")),
                })
        };
        let from_package = || {
            let package = m.path.split("::").next().unwrap_or_default();
            self.at.get(&format!("{package}::{name}"))
        };
        let spot = (self.at.get(&format!("{}::{name}", m.path)))
            .or_else(imported)
            .or_else(from_package)
            .or_else(|| self.at.get(name))?;
        let page = &self.pages[spot.page];
        let href = match (spot.anchor, page == here) {
            ("", _) => format!("{page}.{ext}"),
            (a, true) => format!("#{a}"),
            (a, false) => format!("{page}.{ext}#{a}"),
        };
        Some((href, spot.ty))
    }
}

/// Calls `f` on every member of `e`, and theirs (an `impl` block's methods under a type).
fn each_member<'a>(e: &'a Entry, f: &mut dyn FnMut(&'a Entry)) {
    for x in &e.members {
        f(x);
        each_member(x, f);
    }
}

/// A module's page name: its path with `.` for `::`.
fn page_name(path: &str) -> String {
    path.replace("::", ".")
}

/// The first paragraph of a doc comment, on one line.
fn summary(doc: Option<&str>) -> String {
    let para = doc
        .unwrap_or_default()
        .split("\n\n")
        .next()
        .unwrap_or_default();
    let mut out = String::with_capacity(para.len());
    for w in para.split_whitespace() {
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(w);
    }
    out
}

/// The number of backticks `s` starts with.
fn ticks(s: &str) -> usize {
    s.len() - s.trim_start_matches('`').len()
}

/// The length of the code span `s` starts with, closed by the first run of exactly as many
/// backticks as open it (CommonMark's rule); none when no run closes it, and the opening run is
/// text.
fn code_span(s: &str) -> Option<usize> {
    let open = ticks(s);
    let mut at = open;
    while let Some(i) = s[at..].find('`') {
        let run = ticks(&s[at + i..]);
        at += i + run;
        if run == open {
            return Some(at);
        }
    }
    None
}

/// Whether `p` is a path: identifiers joined by `::`.
fn is_path(p: &str) -> bool {
    !p.is_empty()
        && p.split("::").all(|s| {
            s.chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

/// `doc` with each `[path]` or ``[`path`]`` outside code that is not already a link made a
/// link to what `resolve` gives for its path; and each written as a link that resolves to
/// nothing, a ``[`path`]`` or a `[a::b]`, which keeps its text.
fn link_doc(doc: &str, resolve: &dyn Fn(&str) -> Option<String>) -> (String, Vec<String>) {
    let mut out = String::with_capacity(doc.len());
    let mut broken = Vec::new();
    // The backticks of the open fence, if a fence is open.
    let mut fence: Option<usize> = None;
    // The prose not yet linked, a paragraph's lines at most: a code span may cross lines, but
    // not a blank line or a fence.
    let mut prose = 0;
    let mut at = 0;
    for line in doc.split_inclusive('\n') {
        let code = match fence {
            Some(ticks) => {
                fence = (!fence_closes(line, ticks)).then_some(ticks);
                true
            }
            None => {
                fence = fence_open(line).map(|(ticks, _)| ticks);
                fence.is_some()
            }
        };
        if code || line.trim().is_empty() {
            link_prose(&doc[prose..at], resolve, &mut out, &mut broken);
            out.push_str(line);
            prose = at + line.len();
        }
        at += line.len();
    }
    link_prose(&doc[prose..], resolve, &mut out, &mut broken);
    (out, broken)
}

/// A doc comment's fence opening at `line` (backticks only: tildes open no fence here): the
/// length of its run of three or more backticks, indented by any white space, and its info
/// string, trimmed; `None` for any other line, and for a run followed by a backtick, which is
/// inline code. At any indentation, so a fence in a list item is one wherever the item puts it:
/// more blocks than CommonMark's are read as code, never fewer. `weir doc`'s rendering
/// (`html::markdown`), its links (`link_doc`) and the doc tests (`test`) read fences alone
/// through it and `fence_closes`.
pub(crate) fn fence_open(line: &str) -> Option<(usize, &str)> {
    let t = line.trim_start();
    let ticks = t.len() - t.trim_start_matches('`').len();
    let info = t[ticks..].trim();
    (ticks >= 3 && !info.contains('`')).then_some((ticks, info))
}

/// Whether `line` closes a fence opened by a run of `ticks` backticks: a run at least as long,
/// at any indentation, with nothing else on the line.
pub(crate) fn fence_closes(line: &str, ticks: usize) -> bool {
    let t = line.trim();
    t.len() >= ticks && t.bytes().all(|b| b == b'`')
}

/// `link_doc`'s work on `text`, prose without a fence, pushed onto `out`.
fn link_prose(
    text: &str,
    resolve: &dyn Fn(&str) -> Option<String>,
    out: &mut String,
    broken: &mut Vec<String>,
) {
    let mut l = text;
    while let Some(at) = l.find(['[', '`']) {
        out.push_str(&l[..at]);
        let rest = &l[at..];
        if rest.starts_with('`') {
            let end = code_span(rest).unwrap_or_else(|| ticks(rest));
            out.push_str(&rest[..end]);
            l = &rest[end..];
            continue;
        }
        let link = rest.find(']').and_then(|close| {
            let inner = &rest[1..close];
            let tail = &rest[close + 1..];
            let ticked = inner.len() > 2 && inner.starts_with('`') && inner.ends_with('`');
            let path = if ticked {
                &inner[1..inner.len() - 1]
            } else {
                inner
            };
            (is_path(path) && !tail.starts_with(['(', '['])).then_some((inner, path, ticked, tail))
        });
        // Not a link: the `[` is text, and what follows it is read on.
        let Some((inner, path, ticked, tail)) = link else {
            out.push('[');
            l = &rest[1..];
            continue;
        };
        match resolve(path) {
            Some(href) => {
                let _ = write!(out, "[{inner}]({href})");
            }
            None => {
                if ticked || path.contains("::") {
                    broken.push(path.to_string());
                }
                out.push_str(&rest[..=inner.len() + 1]);
            }
        }
        l = tail;
    }
    out.push_str(l);
}

// ---------------------------------------------------------------------------------------------
// Rendering.

/// What a `#[builtin]` entry (`Facts::Builtin`) says in place of a committed interface.
pub fn builtin_note(kind: Kind) -> &'static str {
    match kind {
        Kind::Type => {
            "Built-in type: the compiler implements it, and every module names it without a `use`."
        }
        Kind::Effect | Kind::Handler => "The prelude's: every module names it without a `use`.",
        _ => {
            "Built-in: the compiler implements it, and its own rule checks each use, so it has no committed interface."
        }
    }
}

/// What a control kind tells a handler's clause and the code that performs the op.
pub fn control_gloss(kind: &str) -> &'static str {
    match kind {
        "tail" => {
            "the clause's result is the op's, and the performer goes on, never aborted or suspended"
        }
        "fallible" => {
            "the clause resumes at once or aborts the `with` (`abort(v)`), so the perform is an abort edge"
        }
        "raise" => "the clause never resumes, and the perform unwinds to the handler's `with`",
        "terminal" => {
            "the clause halts the process, so nothing after the perform runs or is cleaned up"
        }
        "linear" => {
            "the clause takes the continuation (`cont k`) and resumes it exactly once, so the perform is a suspension"
        }
        "once" => {
            "the clause takes the continuation (`cont k`) and resumes or cancels it, so the perform is a suspension and an abort edge"
        }
        _ => "",
    }
}

/// What renders one page: the links' index, the page's name and the pages' extension (`md`,
/// `html`).
struct Page<'a> {
    ix: &'a Index<'a>,
    here: &'a str,
    ext: &'a str,
}

impl Page<'_> {
    /// `doc`, written in module `m`, with its links made.
    fn link(&self, m: &Module, doc: &str) -> String {
        link_doc(doc, &|p| self.href(m, p)).0
    }

    fn href(&self, m: &Module, path: &str) -> Option<String> {
        self.ix
            .resolve(m, path, self.here, self.ext)
            .map(|(h, _)| h)
    }

    /// The href of `name`, written in module `m`, when it names a type, effect, trait, handler or
    /// limit: the links of a declaration's code.
    fn type_href(&self, m: &Module, name: &str) -> Option<String> {
        (self.ix.resolve(m, name, self.here, self.ext)).and_then(|(h, ty)| ty.then_some(h))
    }
}

/// Each link of a doc comment of `r` written as one (``[`path`]``, `[a::b]`) whose path names no
/// documented module or item, as `module: path`.
pub fn broken_links(r: &Reference) -> Vec<String> {
    let ix = Index::new(r);
    let mut out = Vec::new();
    for m in &r.modules {
        let mut check = |d: &str| {
            let (_, broken) = link_doc(d, &|p| ix.resolve(m, p, "", "md").map(|(h, _)| h));
            out.extend(broken.into_iter().map(|p| format!("{}: {p}", m.path)));
        };
        if let Some(d) = &m.doc {
            check(d);
        }
        for e in &m.entries {
            if let Some(d) = &e.doc {
                check(d);
            }
            each_member(e, &mut |x| {
                if let Some(d) = &x.doc {
                    check(d);
                }
            });
        }
    }
    out
}

impl Reference {
    /// Each required entry without a doc comment, as `module: kind name`, and each module without
    /// a `//!` doc comment.
    pub fn undocumented(&self) -> Vec<String> {
        let mut out = Vec::new();
        for m in &self.modules {
            if m.doc.is_none() {
                out.push(format!("{}: module", m.path));
            }
            let mut check = |x: &Entry| {
                if x.required && x.doc.is_none() {
                    out.push(format!("{}: {} {}", m.path, x.kind.word(), x.anchor));
                }
            };
            for e in &m.entries {
                check(e);
                each_member(e, &mut check);
            }
        }
        out
    }
}

/// The members of `e` that a module's page gives a heading of their own, an `impl` block's
/// taken for the block: what the page's menu lists under `e`.
fn headed_members<'a>(e: &'a Entry, out: &mut Vec<&'a Entry>) {
    for x in &e.members {
        match x.kind {
            Kind::Field | Kind::Variant | Kind::Clause => {}
            Kind::Block => headed_members(x, out),
            _ => out.push(x),
        }
    }
}

const LEGEND: &str = "
## Reading the reference

Each entry shows a declaration as `weir fmt` writes it, then its doc comment. An effect's op has a
control kind, which says what a handler's clause may do with the code that performed it:

- `tail` (an op written without a kind): the clause's result is the op's; the performer is never aborted or suspended.
- `fallible`: the clause resumes at once or aborts the `with` (`abort(v)`).
- `raise`: the clause never resumes; the perform unwinds to the handler's `with`.
- `terminal`: the clause halts the process; nothing is cleaned up.
- `linear`: the clause takes the continuation (`cont k`) and resumes it exactly once: a suspension.
- `once`: the clause takes the continuation and resumes or cancels it: a suspension and an abort edge.

A function of a package lists its committed interface: the lines of its entry in the module's
`.iface`, which every caller outside the module is checked against (and its body must stay
within). `bound C: …` lines give each capability parameter's bound (what the function may do
through it); fact lines say what a call may do beyond its signature, among them `aborts:` (the
ops it may abort at), `may diverge`, `scheduling point:` (where it may suspend), `writes
through`, `writes regions`, `stores`, `destroys values of` and `loan of`; `callback` lines give
each callback parameter's envelope (the capabilities it may use) and what the function does
with it.
";

/// Writes `pages` into `dir`, which is made if missing.
pub fn write(dir: &Path, pages: &[(String, String)]) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    for (name, text) in pages {
        std::fs::write(dir.join(name), text)?;
    }
    Ok(())
}

/// The doc comment of the member whose declaration holds byte `offset` of surface file `src`
/// (surface.md §15): what an editor's hover shows.
pub fn doc_at(src: &str, offset: u32) -> Option<String> {
    let (root, _) = crate::surface::read::parse::parse(FileId::ENTRY, src);
    root.documented_at(offset)?.doc(src)
}
