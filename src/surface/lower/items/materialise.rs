//! Which std items the declaration passes take (surface.md §11 "What a program elaborates of
//! std", decision 11180): of a std file, only what the program's own files can reach by name,
//! read off tokens as rule L reads them (`lazy`), to the least fixpoint. An item is reached by
//! its name; an inherent method or const by its name once its type is; a trait impl once its
//! trait is (every impl of a reached trait, as `demand` keeps every `canon` of one); a token the
//! lowerer turns into a call of std (a comparison, a view, a `for`, a closure, a tuple, an
//! interpolation) by the names it calls. Everything else costs its tokens' scan alone: no
//! declaration pass reads it, and `demand` then cuts what they declared to what the program's
//! Core W reaches, which this over-approximates.

use crate::fxhash::{FxMap, FxSet};
use std::path::Path;

use super::super::super::cst::{Node, SyntaxKind as K};
use super::super::super::lazy::Written;
use super::super::super::lex::{Sym, TokenKind};
use super::super::super::{SourceFile, StdDeclarations, ast};
use super::super::env::{Env, handler_foreign};
use crate::stdlib::Embedded;
use crate::syntax::{FileId, Kind, Span};

/// The names the lowerer writes for a form that writes none (src/surface/lower/expr:
/// compare.rs, views.rs, array.rs, control.rs, interp.rs; closure.rs, ty.rs), by the form's key
/// (`trigger`). A name `n` reached also reaches `n_checked`, the function a view or a `Buf`
/// call takes under `Panic` (`lower_slice_fn_call`).
const SUGAR: &[(&str, &[&str])] = &[
    // Passing a buffer borrow as a slice can involve no indexing syntax at all.
    ("Buf", &["as_slice", "as_mut_slice"]),
    ("==", &["Eq", "eq"]),
    ("<", &["Ord", "Order", "cmp", "Eq", "eq"]),
    (
        "[",
        &[
            "Buf",
            "get",
            "get_ref",
            "get_mut",
            "index",
            "index_ref",
            "index_mut",
            "replace_at",
            "range",
            "range_mut",
            "slice",
            "slice_mut",
            "copy_from_slice",
            "as_slice",
            "as_bytes",
            "len",
            "iter",
            "iter_mut",
            "insert",
            "remove",
            "swap",
            "swap_remove",
        ],
    ),
    ("..", &["range", "range_inclusive", "range_mut"]),
    (
        "for",
        &[
            "Iterator",
            "next",
            "iter",
            "iter_mut",
            "len",
            "range",
            "range_inclusive",
            "as_slice",
            "as_bytes",
        ],
    ),
    // A closure-trait bound `F: Fn(A) -> R` (ty.rs), which names `Fn` alone. A closure literal
    // is a closure trait's only where such a bound (or the trait's name) expects one.
    ("Fn", &["Fn0", "Fn1", "Fn2", "Fn3"]),
    ("(", &["Tuple2", "Tuple3", "Tuple4", "Tuple5", "Tuple6"]),
    (
        "f\"",
        &[
            "formatted",
            "formatted_then",
            "int_fmt",
            "float_fmt",
            "padded",
            "debugged",
        ],
    ),
    // `event(e)` of a `String` or a `Buf<u8>`, traced as `e.as_bytes()` (calls.rs
    // `event_bytes_arg`): the key is the written name `event` itself.
    ("event", &["String", "as_bytes"]),
    // An effect-generic handler's instances' glue (generic.rs), which passes an op's arguments
    // as a tuple (the key `(`).
    ("<effect>", &["Op", "Forward", "("]),
];

/// The key of a token that makes the lowerer call std (`SUGAR`), by the node holding it and its
/// text: a comparison but one Core W makes itself (`builtin_comparison`), a string literal
/// pattern (tested by `==`), an index or an array, a range, a `for`, a closure-trait bound, a
/// tuple's parenthesis (in an expression, a type or a pattern), an interpolated literal and an
/// effect parameter's bound (`handler H<E: effect>`).
pub(crate) fn trigger(node: &Node, token: TokenKind, text: &str) -> Option<&'static str> {
    Some(match (node.kind, token) {
        (K::ExprBinary, TokenKind::Sym(Sym::EqEq | Sym::Ne)) if !builtin_comparison(node, true) => {
            "=="
        }
        (K::PatternAlt, TokenKind::Str | TokenKind::ByteStr) => "==",
        (K::ExprBinary, TokenKind::Sym(Sym::Lt | Sym::Gt | Sym::Le | Sym::Ge))
            if !builtin_comparison(node, false) =>
        {
            "<"
        }
        (
            K::IndexArg | K::ExprIndex | K::ExprArray | K::ExprArrayList | K::Pattern,
            TokenKind::Sym(Sym::LBracket),
        ) => "[",
        // A counted `for` over a range is a Core W loop (control.rs `lower_for`), which calls
        // nothing of std, and its `..` is its own separator, no range value.
        (K::ExprFor, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)) => return None,
        (K::ExprFor, TokenKind::Kw) if counted(node) => return None,
        (_, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)) => "..",
        (K::ExprFor, TokenKind::Kw) => "for",
        // A closure-trait bound `F: Fn(A) -> R`, whose one keyword is a `Fn` no identifier writes.
        (K::FnBound, TokenKind::Kw) => "Fn",
        (K::ExprTuple | K::PatternAlt | K::Ty, TokenKind::Sym(Sym::LParen)) if tuple(node) => "(",
        (_, TokenKind::Interp(_)) => "f\"",
        (K::TBound, TokenKind::Kw) if text == "effect" => "<effect>",
        _ => return None,
    })
}

/// Whether comparison `node` is one Core W makes itself, whatever the other operand's type
/// (src/surface/lower/expr/compare.rs, `Compared::Number` and `Compared::Bool`): an operand is
/// an integer, byte, `char` or float literal, negated or not, or for `==` and `!=` (`eq`) a
/// `Bool` one. An operand of another type than the literal's is an error, which names no trait.
fn builtin_comparison(node: &Node, eq: bool) -> bool {
    fn literal(n: &Node, eq: bool) -> bool {
        match n.kind {
            K::ExprLit => n.tokens().next().is_some_and(|t| match t.kind {
                TokenKind::Int(..) | TokenKind::Char(_) | TokenKind::Float(_) => true,
                // `true` and `false`, the literals the parser makes keywords.
                TokenKind::Kw => eq,
                _ => false,
            }),
            K::ExprUnary => {
                let minus = n.tokens().next().map(|t| t.kind) == Some(TokenKind::Sym(Sym::Minus));
                minus && n.child_nodes().next().is_some_and(|l| literal(l, false))
            }
            _ => false,
        }
    }
    node.child_nodes().any(|operand| literal(operand, eq))
}

/// Whether `for` loop `node` iterates a range, `for i in lo..hi` (`..=`), whose `..` the
/// parser keeps as the loop's own token (`allow_range`).
fn counted(node: &Node) -> bool {
    (node.tokens()).any(|t| matches!(t.kind, TokenKind::Sym(Sym::DotDot | Sym::DotDotEq)))
}

/// Whether expression, type or pattern `node`, whose own tokens hold a `(`, is a tuple
/// (`std::tuple`'s `TupleN`): one opening with `(` (an `ExprTuple` always does), but a type so
/// written with no `,` (`()`, `(T)`), which is no tuple.
fn tuple(node: &Node) -> bool {
    let mut toks = node.tokens();
    let opens = toks
        .next()
        .is_some_and(|t| t.kind == TokenKind::Sym(Sym::LParen));
    match node.kind {
        K::Ty => opens && toks.any(|t| t.kind == TokenKind::Sym(Sym::Comma)),
        _ => opens,
    }
}

/// What the declaration passes take of the program's items (`Decls::collect`).
pub(super) enum Materialised {
    /// Every item: `Std::Whole`.
    All,
    /// Per file, in the order of the lowered files: `None` when it is taken whole (a file
    /// outside std), else per item what is taken.
    Reached(Vec<Option<Vec<Taken>>>),
}

/// What is taken of one item of a std file whose bodies were skipped (`ast::Bodies::Skip`):
/// the item, built whole, and of a trait its provided methods, of an inherent impl its methods
/// then its consts, each by its position. A part is taken only with its item.
pub(super) struct Taken {
    whole: Option<ast::Item>,
    parts: Box<[bool]>,
}

impl Materialised {
    /// Item `item` of file `file` (of `files`) as the passes lower it, when they take it: a file
    /// outside std's own item; a std file's item built whole by the reach.
    pub(super) fn whole<'a>(
        &'a self,
        files: &'a [ast::File],
        file: usize,
        item: usize,
    ) -> Option<&'a ast::Item> {
        match (self, &files[file].bodies) {
            (Materialised::Reached(taken), ast::Bodies::Skip) => {
                let taken = taken[file]
                    .as_ref()
                    .expect("a std file's items are reached");
                taken[item].whole.as_ref()
            }
            (Materialised::All, ast::Bodies::Skip) => {
                unreachable!("a file of declarations alone is lowered by its reach")
            }
            (_, ast::Bodies::Parse) => Some(&files[file].items[item]),
        }
    }

    /// Each item of `files` the passes take, whole, with its index and its file.
    pub(super) fn items<'a>(
        &'a self,
        files: &'a [ast::File],
    ) -> impl Iterator<Item = ((usize, usize), crate::syntax::FileId, &'a ast::Item)> + Clone {
        (files.iter().enumerate()).flat_map(move |(fi, f)| {
            (0..f.items.len())
                .filter_map(move |ii| Some(((fi, ii), f.file, self.whole(files, fi, ii)?)))
        })
    }

    /// Whether part `part` of item `item` of file `file` is taken (`Taken`).
    pub(super) fn part(&self, file: usize, item: usize, part: usize) -> bool {
        match self {
            Materialised::All => true,
            Materialised::Reached(files) => {
                (files[file].as_ref()).is_none_or(|t| t[item].parts[part])
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct UnitId(u32);

/// What reaching a unit reaches beyond the names its text writes.
enum Role<'a> {
    Plain,
    /// A struct or enum, by its name: the inherent members waiting for it, and its constructors
    /// (`Decls::constructors` names a struct's in a message).
    Type(&'a str),
    /// A trait's own declaration: its impls.
    Trait(&'a str),
    /// A provided method, or an inherent member: the trait's declaration or the impl's head.
    Part(UnitId),
}

/// An item, or a part of one the passes take alone.
struct Unit<'a> {
    role: Role<'a>,
    /// The byte ranges of its own text, in its item's words.
    text: Vec<(u32, u32)>,
    /// A function a header's committed entry may declare: its text then ends where its body
    /// starts (`Declared`).
    declared: Option<Declared>,
    /// Its file's declarations and where its item starts, whose words it reads once taken.
    item: (&'static StdDeclarations, u32),
}

/// A function of a header file (surface.md §11 "Headers"), not generic in an associated row,
/// whose body names nothing when its committed entry declares it: its file, its Core W name and
/// where its body starts. The entry is looked up once the function is taken (`Reach::run`), so a
/// program reads the `.iface` of no file it takes nothing of.
struct Declared {
    file: FileId,
    core: String,
    body: u32,
}

/// An item's own unit and its parts' units.
type ItemUnits = (Option<UnitId>, Vec<UnitId>);

/// The reach over the std files' units, by name.
#[derive(Default)]
struct Reach<'a> {
    units: Vec<Unit<'a>>,
    /// The units each name reaches.
    by_name: FxMap<&'a str, Vec<UnitId>>,
    /// The inherent members each name reaches once their type, by its name, is.
    members: FxMap<&'a str, Vec<(UnitId, &'a str)>>,
    /// Each trait's impls, by the trait's name.
    impls: FxMap<&'a str, Vec<UnitId>>,
    /// The names of std's structs and enums: a member of any other type waits for nothing.
    types: FxSet<&'a str>,
    /// Each struct's or enum's `pub` inherent members without a receiver, by its name.
    ctors: FxMap<&'a str, Vec<UnitId>>,
    taken: Vec<bool>,
    written: FxSet<&'a str>,
    heads: FxSet<&'a str>,
    traits: FxSet<&'a str>,
    waiting: FxMap<&'a str, Vec<UnitId>>,
    queue: Vec<UnitId>,
}

impl<'a> Reach<'a> {
    fn add(&mut self, unit: Unit<'a>, names: impl IntoIterator<Item = &'a str>) -> UnitId {
        let id = UnitId(self.units.len() as u32);
        self.units.push(unit);
        self.taken.push(false);
        for n in names {
            self.by_name.entry(n).or_default().push(id);
            if let Some(base) = n.strip_suffix("_checked") {
                self.by_name.entry(base).or_default().push(id);
            }
        }
        id
    }

    fn member(&mut self, unit: Unit<'a>, name: &'a str, head: &'a str, ctor: bool) -> UnitId {
        let id = self.add(unit, []);
        self.members.entry(name).or_default().push((id, head));
        if let Some(base) = name.strip_suffix("_checked") {
            self.members.entry(base).or_default().push((id, head));
        }
        if ctor {
            self.ctors.entry(head).or_default().push(id);
        }
        id
    }

    fn open(&self, head: &str) -> bool {
        !self.types.contains(head) || self.heads.contains(head)
    }

    fn mark(&mut self, u: UnitId) {
        if std::mem::replace(&mut self.taken[u.0 as usize], true) {
            return;
        }
        self.queue.push(u);
        match self.units[u.0 as usize].role {
            Role::Plain => {}
            Role::Type(name) => {
                if self.heads.insert(name) {
                    for w in self.waiting.remove(name).unwrap_or_default() {
                        self.mark(w);
                    }
                }
                for c in self.ctors.get(name).cloned().unwrap_or_default() {
                    self.mark(c);
                }
            }
            Role::Trait(name) => {
                if self.traits.insert(name) {
                    for i in self.impls.get(name).cloned().unwrap_or_default() {
                        self.mark(i);
                    }
                }
            }
            Role::Part(owner) => self.mark(owner),
        }
    }

    fn write(&mut self, n: &'a str) {
        if !self.written.insert(n) {
            return;
        }
        if let Some(&(_, names)) = SUGAR.iter().find(|(k, _)| *k == n) {
            names.iter().for_each(|&s| self.write(s));
        }
        for u in self.by_name.get(n).cloned().unwrap_or_default() {
            self.mark(u);
        }
        for (u, head) in self.members.get(n).cloned().unwrap_or_default() {
            match self.open(head) {
                true => self.mark(u),
                false => self.waiting.entry(head).or_default().push(u),
            }
        }
    }

    fn run(&mut self, opaque: &super::super::Opaque) {
        while let Some(u) = self.queue.pop() {
            let (decls, item) = self.units[u.0 as usize].item;
            let words = &decls.item(item).words;
            let mut text = std::mem::take(&mut self.units[u.0 as usize].text);
            if let Some(d) = self.units[u.0 as usize].declared.take()
                && opaque.get(d.file, &d.core).is_some()
            {
                text = vec![(text[0].0, d.body)];
            }
            for &(lo, hi) in &text {
                let from = words.partition_point(|&(at, _)| at < lo);
                for &(at, n) in &words[from..] {
                    if at >= hi {
                        break;
                    }
                    self.write(n);
                }
            }
        }
    }
}

/// The name of the type an impl is for, when it is a named type other than one of the impl's
/// own type parameters: what its inherent members wait for.
fn head<'a>(ty: &'a ast::Ty, tparams: &[ast::TParam]) -> Option<&'a str> {
    let ast::TyKind::Named { path, .. } = &ty.kind else {
        return None;
    };
    let last = path.last()?;
    let param = path.len() == 1 && tparams.iter().any(|t| t.name.name == last.name);
    (!param).then_some(last.name.as_str())
}

/// The byte ranges of `whole` without the ranges `parts` (in order, inside it).
fn without(whole: (u32, u32), parts: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut out = Vec::with_capacity(parts.len() + 1);
    let mut at = whole.0;
    for &(lo, hi) in parts {
        out.push((at, lo));
        at = hi;
    }
    out.push((at, whole.1));
    out
}

/// What the declaration passes take of `files` (`source_files`' trees), whose files outside std
/// write `written`: every item of those, and of each std file whose bodies were skipped
/// (`ast::Bodies::Skip`) what they reach, built whole. Any other std file, one whose text is
/// not the embedded one, is taken whole.
pub(super) fn materialise<'a>(
    env: &Env,
    source_files: &[SourceFile],
    files: &'a [ast::File],
    opaque: &super::super::Opaque,
    written: &'a Written,
) -> Materialised {
    let mut r = Reach::default();
    // Each std file's declarations, `None` for a file taken whole, and whether it is read as a
    // header.
    let decls: Vec<Option<(&'static StdDeclarations, bool)>> = (files.iter())
        .map(|f| {
            if f.bodies == ast::Bodies::Parse {
                return None;
            }
            let sf = (source_files.iter().find(|s| s.id == f.file)).expect("a loaded file");
            let std = Embedded::at(Path::new(&sf.name)).expect("an embedded std file");
            let decls = crate::surface::std_declarations(std).expect("read when loaded");
            Some((decls, sf.header))
        })
        .collect();
    let std_items = || {
        (files.iter().zip(&decls))
            .filter(|(_, d)| d.is_some())
            .flat_map(|(f, _)| &f.items)
    };
    let std_effects: FxMap<&str, &ast::Effect> = std_items()
        .filter_map(|i| match &i.kind {
            ast::ItemKind::Effect(e) => Some((e.name.name.as_str(), e)),
            _ => None,
        })
        .collect();
    let std_traits: FxSet<&str> = std_items()
        .filter_map(|i| match &i.kind {
            ast::ItemKind::Trait(t) => Some(t.name.name.as_str()),
            _ => None,
        })
        .collect();
    // A function generic in a trait's associated row is lowered whole, its copies' bodies
    // being its own; any other a header declares, its committed entry stands for (§11
    // "Headers"), so only its signature names anything.
    let row_traits: FxSet<&str> = std_items()
        .filter_map(|i| match &i.kind {
            ast::ItemKind::Trait(t) if !t.rows.is_empty() => Some(t.name.name.as_str()),
            _ => None,
        })
        .collect();
    let row_generic = |tps: &[&ast::TParam]| {
        tps.iter().any(|tp| {
            match &tp.kind {
            ast::TParamKind::Type(bs) => bs.iter().any(|b| {
                matches!(b, ast::TBound::Trait(q, ..) if row_traits.contains(q.name.name.as_str()))
            }),
            ast::TParamKind::Region => false,
        }
        })
    };
    let declares = |header: bool, tps: &[&ast::TParam]| header && !row_generic(tps);
    // A std handler whose answer its clauses may infer is lowered in its place (`demand`): it
    // is taken whatever names it, as any whose effect's ops it cannot see.
    let infers = |h: &ast::Handler| {
        let eager = |k: Kind| matches!(k, Kind::Fallible | Kind::Raise | Kind::Linear | Kind::Once);
        let effect = h.effect.name.name.as_str();
        h.answer.is_none()
            && h.clauses.iter().any(|c| match c.kind {
                Some((k, _)) => eager(k),
                None => match std_effects.get(effect) {
                    Some(e) => (e.ops.iter())
                        .filter(|o| o.name.name == c.op.name)
                        .any(|o| o.kind.is_some_and(|(k, _)| eager(k))),
                    None => (env.decls.effect(effect))
                        .is_none_or(|e| e.ops.iter().any(|o| o.name == c.op.name && eager(o.kind))),
                },
            })
    };
    let mut roots = Vec::new();
    let mut taken: Vec<Option<Vec<ItemUnits>>> = Vec::new();
    for (file, decls) in files.iter().zip(&decls) {
        let Some((decls, header)) = *decls else {
            taken.push(None);
            continue;
        };
        let mut of_file = Vec::with_capacity(file.items.len());
        for item in &file.items {
            let span = (item.span.lo, item.span.hi);
            let unit = |role, text| Unit {
                role,
                text,
                declared: None,
                item: (decls, item.span.lo),
            };
            let whole = vec![span];
            let core = |name: &str| env.scope.mangle(file.file, name);
            let entry = match &item.kind {
                ast::ItemKind::Fn(f) => {
                    let tps: Vec<&ast::TParam> = f.tparams.iter().collect();
                    let declared = declares(header, &tps).then(|| Declared {
                        file: file.file,
                        core: core(&f.name.name),
                        body: f.body.span.lo,
                    });
                    let unit = Unit {
                        declared,
                        ..unit(Role::Plain, whole)
                    };
                    (Some(r.add(unit, [f.name.name.as_str()])), Vec::new())
                }
                // A lifted default has no item node of its own. Its struct's text includes
                // all of its dependencies; building that node produces the constant too.
                ast::ItemKind::Const(c)
                    if matches!(
                        c.lifted.as_ref().map(|l| &l.from),
                        Some(ast::LiftedFrom::Default)
                    ) =>
                {
                    (None, Vec::new())
                }
                ast::ItemKind::Const(c) => (
                    Some(r.add(unit(Role::Plain, whole), [c.name.name.as_str()])),
                    Vec::new(),
                ),
                // A built-in's declaration lowers to nothing: no declaration pass reads it.
                ast::ItemKind::Builtin(_) => (None, Vec::new()),
                ast::ItemKind::Extern(x) => (
                    Some(r.add(unit(Role::Plain, whole), [x.name.name.as_str()])),
                    Vec::new(),
                ),
                ast::ItemKind::Limit(b) => (
                    Some(r.add(unit(Role::Plain, whole), [b.name.name.as_str()])),
                    Vec::new(),
                ),
                ast::ItemKind::Effect(e) => {
                    let names = std::iter::once(e.name.name.as_str())
                        .chain(e.ops.iter().map(|o| o.name.name.as_str()));
                    (Some(r.add(unit(Role::Plain, whole), names)), Vec::new())
                }
                ast::ItemKind::Struct(s) => {
                    let name = s.name.name.as_str();
                    r.types.insert(name);
                    (
                        Some(r.add(unit(Role::Type(name), whole), [name])),
                        Vec::new(),
                    )
                }
                ast::ItemKind::Enum(e) => {
                    let name = e.name.name.as_str();
                    r.types.insert(name);
                    let names = std::iter::once(name)
                        .chain(e.variants.iter().map(|v| v.name.name.as_str()));
                    (
                        Some(r.add(unit(Role::Type(name), whole), names)),
                        Vec::new(),
                    )
                }
                ast::ItemKind::Handler(h) => {
                    let foreign = handler_foreign(&h.attrs).is_some();
                    let effect = h.effect.name.name.as_str();
                    let role = Role::Plain;
                    let by_effect = foreign.then_some(effect);
                    let names = std::iter::once(h.name.name.as_str()).chain(by_effect);
                    let id = r.add(unit(role, whole), names);
                    // A `link` or `model` handler of an effect no std file declares (the
                    // prelude's) serves it from the root (W-Root clause 6).
                    if (h.effect_param.is_none() && infers(h))
                        || (foreign && !std_effects.contains_key(effect))
                    {
                        roots.push(id);
                    }
                    (Some(id), Vec::new())
                }
                ast::ItemKind::Trait(t) => {
                    let parts: Vec<(u32, u32)> = t.provided.iter().map(fn_text).collect();
                    let names = std::iter::once(t.name.name.as_str())
                        .chain(t.methods.iter().map(|m| m.name.name.as_str()))
                        .chain(t.consts.iter().map(|c| c.name.name.as_str()));
                    let role = Role::Trait(t.name.name.as_str());
                    let own = r.add(unit(role, without(span, &parts)), names);
                    let trait_core = core(&t.name.name);
                    let mut provided = Vec::with_capacity(parts.len());
                    for m in &t.provided {
                        let tps: Vec<&ast::TParam> = t.tparams.iter().chain(&m.tparams).collect();
                        let header = header && t.rows.is_empty();
                        let declared = declares(header, &tps).then(|| Declared {
                            file: file.file,
                            core: format!("{trait_core}__{}", m.name.name),
                            body: m.body.span.lo,
                        });
                        let unit = Unit {
                            declared,
                            ..unit(Role::Part(own), vec![fn_text(m)])
                        };
                        provided.push(r.add(unit, [m.name.name.as_str()]));
                    }
                    (Some(own), provided)
                }
                ast::ItemKind::Impl(imp) => match (&imp.trait_, &imp.name) {
                    // A named impl is a handler other impls name (`= H`).
                    (Some(_), Some(h)) => (
                        Some(r.add(unit(Role::Plain, whole), [h.name.as_str()])),
                        Vec::new(),
                    ),
                    (Some((tr, _)), None) => {
                        let trait_ = tr.name.name.as_str();
                        let id = r.add(unit(Role::Plain, whole), []);
                        match std_traits.contains(trait_) {
                            true => r.impls.entry(trait_).or_default().push(id),
                            // An impl of the prelude's trait serves it from the root.
                            false => roots.push(id),
                        }
                        (Some(id), Vec::new())
                    }
                    (None, _) => {
                        let mut parts: Vec<(u32, u32)> =
                            (imp.methods.iter().map(|(_, m)| fn_text(m)))
                                .chain(imp.consts.iter().map(|(_, c)| (c.span.lo, c.span.hi)))
                                .collect();
                        parts.sort_unstable();
                        let own = r.add(unit(Role::Plain, without(span, &parts)), []);
                        let ty = head(&imp.ty, &imp.tparams).unwrap_or("");
                        // An inherent impl is in its type's module, or of a prelude or built-in type.
                        let own_type = file.items.iter().any(|i| match &i.kind {
                            ast::ItemKind::Struct(s) => s.name.name == ty,
                            ast::ItemKind::Enum(e) => e.name.name == ty,
                            _ => false,
                        });
                        let head_core = if own_type { core(ty) } else { ty.to_string() };
                        let mut members = Vec::with_capacity(parts.len());
                        for (public, m) in &imp.methods {
                            let ctor = *public && m.recv.is_none();
                            let tps: Vec<&ast::TParam> =
                                imp.tparams.iter().chain(&m.tparams).collect();
                            let declared = declares(header, &tps).then(|| Declared {
                                file: file.file,
                                core: format!("{head_core}__{}", m.name.name),
                                body: m.body.span.lo,
                            });
                            let unit = Unit {
                                declared,
                                ..unit(Role::Part(own), vec![fn_text(m)])
                            };
                            let id = r.member(unit, &m.name.name, ty, ctor);
                            members.push(id);
                        }
                        for (_, c) in &imp.consts {
                            let text = vec![(c.span.lo, c.span.hi)];
                            let id = r.member(unit(Role::Part(own), text), &c.name.name, ty, false);
                            members.push(id);
                        }
                        (Some(own), members)
                    }
                },
            };
            of_file.push(entry);
        }
        taken.push(Some(of_file));
    }
    for n in &written.idents {
        r.write(n);
    }
    for &t in &written.triggers {
        r.write(t);
    }
    for u in roots {
        r.mark(u);
    }
    r.run(opaque);
    let taken = (files.iter().zip(&decls).zip(taken))
        .map(|((file, decls), t)| {
            let (decls, _) = (*decls)?;
            let mut lifted = FxMap::default();
            let items = (file.items.iter().zip(t?))
                .map(|(item, (own, parts))| Taken {
                    whole: if own.is_some_and(|u| r.taken[u.0 as usize]) {
                        let (built, extra) = decls.build(file.file, item.span.lo);
                        lifted.extend(extra.into_iter().map(|c| (c.span.lo, c)));
                        Some(as_declared(built, item))
                    } else {
                        lifted.remove(&item.span.lo)
                    },
                    parts: parts.iter().map(|u| r.taken[u.0 as usize]).collect(),
                })
                .collect();
            Some(items)
        })
        .collect();
    Materialised::Reached(taken)
}

/// `whole`, built from the text of the item `declared` declares, with the members `declared`
/// has: a lazy line not followed drops an impl's methods and consts from its file's items
/// (`lazy::drop_items`).
fn as_declared(mut whole: ast::Item, declared: &ast::Item) -> ast::Item {
    if let (ast::ItemKind::Impl(w), ast::ItemKind::Impl(d)) = (&mut whole.kind, &declared.kind)
        && (w.methods.len(), w.consts.len()) != (d.methods.len(), d.consts.len())
    {
        let methods: Vec<Span> = d.methods.iter().map(|(_, m)| m.name.span).collect();
        let consts: Vec<Span> = d.consts.iter().map(|(_, c)| c.name.span).collect();
        w.methods.retain(|(_, m)| methods.contains(&m.name.span));
        w.consts.retain(|(_, c)| consts.contains(&c.name.span));
    }
    whole
}

/// The text of a method: from its name to its body's end.
fn fn_text(m: &ast::Fn) -> (u32, u32) {
    (m.name.span.lo, m.body.span.hi)
}

#[cfg(test)]
mod tests {
    use super::SUGAR;

    /// Every std item the lowerer names by its Core W name (`"Item__std__module"`, a member
    /// `"Type__std__module__m"`) is one `SUGAR` reaches, or a name the program writes: a
    /// lowering that calls std where the program wrote no name of it needs its declaration.
    #[test]
    fn sugar_names_every_std_item_the_lowerer_writes() {
        fn files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for e in std::fs::read_dir(dir).expect("a directory").flatten() {
                let p = e.path();
                match p.is_dir() {
                    true => files(&p, out),
                    false if p.extension().is_some_and(|x| x == "rs") => out.push(p),
                    false => {}
                }
            }
        }
        let reached = |n: &str| {
            let n = n.strip_suffix("_checked").unwrap_or(n);
            SUGAR.iter().any(|(_, names)| names.contains(&n))
        };
        let mut paths = Vec::new();
        files(std::path::Path::new("src/surface/lower"), &mut paths);
        let mut missed = Vec::new();
        let own = std::path::Path::new(file!());
        for p in paths
            .iter()
            .filter(|p| !p.ends_with("tests.rs") && !own.ends_with(p))
        {
            let text = std::fs::read_to_string(p).expect("readable");
            for lit in text.split('"').skip(1).step_by(2) {
                let Some((item, rest)) = lit.split_once("__std__") else {
                    continue;
                };
                if item.is_empty() || item.starts_with('{') {
                    // `{m}__std__slice`: the method the program writes.
                    continue;
                }
                let member = rest.split_once("__").map(|(_, m)| m);
                for n in std::iter::once(item).chain(member) {
                    if !reached(n) {
                        missed.push(format!("{}: {lit}", p.display()));
                    }
                }
            }
        }
        assert!(missed.is_empty(), "not in `SUGAR`: {missed:#?}");
    }
}
