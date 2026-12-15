//! What the declarations a buffer reaches say its expressions' types are, without the check:
//! what is in scope at a position (`Scope`), and a type (`Ty`) as a declaration writes it, a
//! type name resolved through the scope of the file that writes it (its own items, its `use`s,
//! the prelude) to the declaration it names, `Self` and the callee's type parameters substituted
//! from the receiver and the arguments, a parameter nothing fixes left unknown. Completion types
//! a receiver with it where no check did, and lists the members of the declaration a type names
//! (`Typer::sources`); hover shows a local's type with it.

use std::fmt;

use super::completion;
use super::decl::{self, Binder};
use super::units::{self, Unit, Use};
use crate::Analysis;
use crate::stdlib;
use crate::surface::cst::{Node, SyntaxKind as K};
use crate::surface::lex::{Sym, Token, TokenKind};
use crate::syntax::FileId;

/// The innermost node of `root` spanning bytes `lo..hi` exactly.
pub(super) fn node_at(root: &Node, lo: u32, hi: u32) -> Option<&Node> {
    let (mut at, mut found) = (root, None);
    loop {
        if (at.lo, at.hi) == (lo, hi) {
            found = Some(at);
        }
        match at.child_nodes().find(|c| c.lo <= lo && hi <= c.hi) {
            Some(c) => at = c,
            None => return found,
        }
    }
}

// ---------------------------------------------------------------- scope

/// A local in scope: its name, how its declaration types it, the byte its scope starts at, and
/// the text of its declaration.
pub(super) struct Local<'a> {
    pub(super) name: &'a str,
    pub(super) binder: Binder,
    pub(super) from: u32,
    pub(super) written: &'a str,
}

/// What `Self` is at a position: the type of the `impl` around it, or the implementor of the
/// trait around it; each by its node's bytes.
#[derive(Clone, Copy)]
enum SelfAt {
    Impl(u32, u32),
    Trait(u32, u32),
}

/// What is in scope at a position of the buffer besides items: the locals, outermost first,
/// the type parameters, and what `Self` is.
#[derive(Default)]
pub(super) struct Scope<'a> {
    pub(super) locals: Vec<Local<'a>>,
    pub(super) tparams: Vec<&'a str>,
    /// The type of the `impl` around the position, as written.
    pub(super) self_written: Option<&'a str>,
    self_at: Option<SelfAt>,
}

impl<'a> Scope<'a> {
    /// The innermost local named `name` in scope at byte `at`.
    pub(super) fn local(&self, name: &str, at: u32) -> Option<&Local<'a>> {
        (self.locals.iter().rev()).find(|l| l.name == name && l.from <= at)
    }
}

fn bind<'a>(
    locals: &mut Vec<Local<'a>>,
    name: &'a str,
    binder: Binder,
    from: u32,
    written: &'a str,
) {
    locals.push(Local {
        name,
        binder,
        from,
        written,
    });
}

/// What is in scope at byte `offset` of `src`, whose tree is `root`.
pub(super) fn scope<'a>(root: &Node, src: &'a str, offset: u32) -> Scope<'a> {
    let mut scope = Scope::default();
    let mut at = Some(root);
    while let Some(n) = at {
        enter(n, src, offset, &mut scope);
        at = n
            .child_nodes()
            .find(|c| c.lo < offset && (offset < c.hi || (offset == c.hi && !decl::closed(c))));
    }
    scope
}

/// Adds what node `n`, which holds `offset`, binds before it.
fn enter<'a>(n: &Node, src: &'a str, offset: u32, scope: &mut Scope<'a>) {
    for p in (n.child_node(K::TParams).iter()).flat_map(|t| t.child_nodes_of(K::TParam)) {
        scope.tparams.extend(decl::name(p, src));
    }
    match n.kind {
        K::Impl => {
            scope.self_written = decl::impl_type(n, src);
            scope.self_at = Some(SelfAt::Impl(n.lo, n.hi));
        }
        K::Trait => scope.self_at = Some(SelfAt::Trait(n.lo, n.hi)),
        _ => {}
    }
    let binds_params = matches!(
        n.kind,
        K::Fn | K::ImplMethod | K::TraitMethod | K::Clause | K::ExprClosure
    );
    let locals = &mut scope.locals;
    for c in n.child_nodes().filter(|c| c.hi <= offset) {
        match c.kind {
            K::Param if binds_params => {
                if let Some(name) = decl::name(c, src) {
                    bind(locals, name, decl::param_binder(c), c.hi, name);
                }
            }
            K::Recv => {
                let recv = decl::written(c, src);
                bind(locals, "self", Binder::Recv(c.lo, c.hi), c.hi, recv);
            }
            K::StmtLet => match c.child_node(K::Pattern) {
                Some(pattern) => pattern_binders(pattern, src, c.hi, locals),
                None => {
                    if let Some((name, binder)) = decl::let_binder(c) {
                        bind(locals, name.text(src), binder, c.hi, decl::written(c, src));
                    }
                }
            },
            // An `if let` or `while let` binds its pattern's names in the block after it.
            K::Pattern | K::LetCond => pattern_binders(c, src, c.hi, locals),
            _ => {}
        }
    }
    // `for x in …`: the loop's name is a token of its node.
    if n.kind == K::ExprFor
        && let Some(t) = n.tokens().find(|t| t.kind == TokenKind::Ident)
        && t.hi <= offset
    {
        bind(locals, t.text(src), Binder::Unknown, t.hi, "for");
    }
    if n.kind == K::Error {
        broken_lets(n, src, locals);
    }
}

/// The `let`s of `n`, a statement that did not parse, whose initializer parsed, each in scope
/// from its initializer's end and typed by it, its `;` there or not (`let h = f()` above the
/// line being written). One after the place asked about is out of its scope by that.
fn broken_lets<'a>(n: &Node, src: &'a str, locals: &mut Vec<Local<'a>>) {
    use crate::surface::cst::Child;
    // The `let` being read: its name once seen, and whether its `=` was.
    let mut open: Option<(Option<&'a str>, bool)> = None;
    for c in &n.children {
        match (c, &mut open) {
            (Child::Token(t), _) if t.text(src) == "let" => open = Some((None, false)),
            // `mut`, which a `let` takes no more, is a keyword token.
            (Child::Token(t), Some((name @ None, _))) if t.kind == TokenKind::Ident => {
                *name = Some(t.text(src));
            }
            (Child::Token(t), Some((Some(_), eq))) if t.kind == TokenKind::Sym(Sym::Assign) => {
                *eq = true;
            }
            (Child::Node(e), Some((Some(name), true))) => {
                bind(locals, name, Binder::Init(e.lo, e.hi), e.hi, "let");
                open = None;
            }
            _ => {}
        }
    }
}

/// The names a pattern binds, in scope from byte `from`: each alternative or field that is one
/// lower-case name.
fn pattern_binders<'a>(pattern: &Node, src: &'a str, from: u32, locals: &mut Vec<Local<'a>>) {
    for c in pattern.child_nodes() {
        pattern_binders(c, src, from, locals);
    }
    if !matches!(pattern.kind, K::PatternAlt | K::PatField) || pattern.child_nodes().count() > 0 {
        return;
    }
    let mut tokens = pattern.tokens();
    if let (Some(t), None) = (tokens.next(), tokens.next())
        && t.kind == TokenKind::Ident
        && t.text(src).starts_with(|c: char| c.is_ascii_lowercase())
    {
        bind(
            locals,
            t.text(src),
            Binder::Unknown,
            from,
            "pattern binding",
        );
    }
}

// ---------------------------------------------------------------- types

/// What a type name names: a struct, enum or trait of a unit (its index and node), or a type
/// no surface file declares, a built-in or prelude one, by its name alone.
#[derive(Clone, Copy, Debug)]
pub(super) enum Decl<'u> {
    Item(usize, &'u Node),
    Builtin,
}

/// Whether `a` and `b`, each a declaration with its name, are one type.
fn same(a: (Decl<'_>, &str), b: (Decl<'_>, &str)) -> bool {
    match (a.0, b.0) {
        (Decl::Item(_, n), Decl::Item(_, m)) => std::ptr::eq(n, m),
        (Decl::Builtin, Decl::Builtin) => a.1 == b.1,
        _ => false,
    }
}

/// A type the declarations give an expression.
#[derive(Clone, Debug)]
pub(super) enum Ty<'u> {
    Named {
        decl: Decl<'u>,
        name: &'u str,
        args: Vec<Ty<'u>>,
    },
    Ref {
        mutable: bool,
        to: Box<Ty<'u>>,
    },
    /// `Self` in a trait: whatever implements it (the trait's unit and node).
    Implementor(usize, &'u Node),
    /// What the declarations do not tell: a callee's type parameter nothing fixed.
    Unknown,
}

impl Ty<'_> {
    /// The type of the value behind its references and boxes.
    fn deref(&self) -> &Self {
        match self {
            Ty::Ref { to, .. } => to.deref(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Box",
                args,
            } => args.first().map_or(self, Ty::deref),
            ty => ty,
        }
    }

    fn known(self) -> Option<Self> {
        (!matches!(self, Ty::Unknown)).then_some(self)
    }
}

/// As hover shows it: `_` for what the declarations do not tell.
impl fmt::Display for Ty<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Named { name, args, .. } => {
                f.write_str(name)?;
                for (k, a) in args.iter().enumerate() {
                    f.write_str(if k == 0 { "<" } else { ", " })?;
                    write!(f, "{a}")?;
                }
                if args.is_empty() {
                    Ok(())
                } else {
                    f.write_str(">")
                }
            }
            Ty::Ref { mutable, to } => write!(f, "&{}{to}", if *mutable { "mut " } else { "" }),
            Ty::Implementor(..) => f.write_str("Self"),
            Ty::Unknown => f.write_str("_"),
        }
    }
}

/// Where members of a type are declared: a struct's fields, an `impl`'s methods, a trait's.
pub(super) enum Source<'u> {
    Fields(usize, &'u Node),
    Impl(usize, &'u Node),
    Trait(usize, &'u Node),
}

/// The type parameters node `n` declares (regions too: no type names one).
fn tparams<'n, 's>(n: &'n Node, src: &'s str) -> impl Iterator<Item = &'s str> + 'n
where
    's: 'n,
{
    (n.child_node(K::TParams).into_iter())
        .flat_map(|t| t.child_nodes_of(K::TParam))
        .filter_map(move |p| decl::name(p, src))
}

/// The number of type arguments a type node `n` takes: its upper-case parameters.
fn arity(n: &Node, src: &str) -> usize {
    tparams(n, src)
        .filter(|p| p.starts_with(|c: char| c.is_ascii_uppercase()))
        .count()
}

/// The identifiers among `n`'s own tokens: a path's segments.
fn idents<'s>(n: &Node, src: &'s str) -> Vec<&'s str> {
    (n.tokens().filter(|t| t.kind == TokenKind::Ident))
        .map(|t| t.text(src))
        .collect()
}

fn has_recv(m: &Node) -> bool {
    m.child_node(K::Recv).is_some()
}

fn is_type(n: &Node) -> bool {
    matches!(n.kind, K::Struct | K::Enum | K::Trait)
}

/// The type of literal token `t`, when its text alone decides it.
fn literal_type(t: &Token) -> Option<Ty<'static>> {
    let name = match t.kind {
        TokenKind::Int(_, Some(ty)) => ty.name(),
        TokenKind::Int(_, None) => "Int",
        TokenKind::Float(Some(ty)) => ty.name(),
        TokenKind::Char(_) => "char",
        TokenKind::Str => "Str",
        // `true` and `false`, the literals the parser makes keywords.
        TokenKind::Kw => "Bool",
        _ => return None,
    };
    Some(Ty::Named {
        decl: Decl::Builtin,
        name,
        args: Vec::new(),
    })
}

/// The name of the type whose members a value of type `ty`, as the check writes it, has: `ty`'s
/// own path behind its borrows and boxes (`buf::Buf` of `&mut Box<buf::Buf<Int>> in r`).
pub(super) fn type_head(ty: &str) -> &str {
    let mut t = ty.trim();
    loop {
        let inner = (t.strip_prefix('&'))
            .map(|o| {
                let o = o.trim_start();
                (o.strip_prefix("mut"))
                    .filter(|m| m.starts_with(char::is_whitespace))
                    .unwrap_or(o)
            })
            .or_else(|| t.strip_prefix("Box<"))
            .or_else(|| {
                t.strip_prefix('{')
                    .and_then(|o| Some(&o[o.find('}')? + 1..]))
            });
        match inner {
            Some(inner) => t = inner.trim_start(),
            None => break,
        }
    }
    let end = t
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
        .unwrap_or(t.len());
    &t[..end]
}

/// What the names of a callee's types stand for: its type parameters, each `Unknown` until a
/// receiver or an argument fixes it, and `Self`.
#[derive(Default)]
struct Env<'u> {
    params: Vec<(&'u str, Ty<'u>)>,
    self_ty: Option<Ty<'u>>,
}

/// The longest chain of initializers, calls and fields `Typer::typed` follows.
const DEPTH: u32 = 32;

/// What the declarations the buffer (unit 0 of `units`) reaches say its expressions are.
pub(super) struct Typer<'u, 'a> {
    pub(super) program: Option<(&'a Analysis, FileId)>,
    pub(super) units: &'u [Unit<'a>],
    /// The buffer's `use`s, its tree and what is in scope at the position asked.
    pub(super) uses: &'u [Use<'u, 'a>],
    pub(super) root: &'u Node,
    pub(super) scope: &'u Scope<'a>,
    /// The buffer's type parameters in scope, unknown, and its `Self`.
    env: Env<'u>,
}

impl<'u, 'a: 'u> Typer<'u, 'a> {
    pub(super) fn new(
        program: Option<(&'a Analysis, FileId)>,
        units: &'u [Unit<'a>],
        uses: &'u [Use<'u, 'a>],
        scope: &'u Scope<'a>,
    ) -> Self {
        let root = units[0].root();
        let params = scope.tparams.iter().map(|p| (*p, Ty::Unknown)).collect();
        let mut typer = Typer {
            program,
            units,
            uses,
            root,
            scope,
            env: Env {
                params,
                self_ty: None,
            },
        };
        typer.env.self_ty = match scope.self_at {
            Some(SelfAt::Impl(lo, hi)) => (node_at(root, lo, hi))
                .and_then(|i| i.child_node(K::Ty))
                .and_then(|ty| typer.ty(0, ty, &typer.env).known()),
            Some(SelfAt::Trait(lo, hi)) => node_at(root, lo, hi).map(|t| Ty::Implementor(0, t)),
            None => None,
        };
        typer
    }

    /// The module unit `from` names `path` (through an alias of its `use`s).
    fn module(&self, from: usize, path: &[&str]) -> Option<usize> {
        match from {
            0 => {
                let path = units::unaliased(self.uses, path.to_vec());
                units::module_of(self.program, self.units, 0, &path)
            }
            _ => {
                let (&first, rest) = path.split_first()?;
                let u = &self.units[from];
                if let Some(mut base) = units::module_alias(u.root(), u.src(), first) {
                    base.extend_from_slice(rest);
                    return units::module_of(self.program, self.units, from, &base);
                }
                units::module_of(self.program, self.units, from, path)
            }
        }
    }

    /// The declaration the type path `path` names in unit `from`: its own type of that name, one
    /// its `use`s import, the one of the module the leading segments name; else a built-in or
    /// prelude type of that name.
    fn resolve(&self, from: usize, path: &[&str]) -> Option<Decl<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        let (&name, module) = path.split_last()?;
        if !module.is_empty() {
            let i = self.module(from, module)?;
            return units[i]
                .items(name)
                .find(|n| is_type(n))
                .map(|n| Decl::Item(i, n));
        }
        let u = &units[from];
        let own =
            (u.root().child_nodes()).find(|n| is_type(n) && decl::name(n, u.src()) == Some(name));
        if let Some(n) = own {
            return Some(Decl::Item(from, n));
        }
        let imported = units::imported(u.root(), u.src(), name);
        let found = imported.and_then(|(module, item)| {
            let i = self.module(from, &module)?;
            Some(Decl::Item(i, units[i].items(item).find(|n| is_type(n))?))
        });
        found.or(Some(Decl::Builtin))
    }

    /// The type `decl`, written `written`, with `args` and the arguments it takes beyond them
    /// unknown; named as its declaration names it (an alias names the item it imports).
    fn filled(&self, decl: Decl<'u>, written: &'u str, mut args: Vec<Ty<'u>>) -> Ty<'u> {
        let units: &'u [Unit<'a>] = self.units;
        let mut name = written;
        if let Decl::Item(i, n) = decl {
            args.resize(arity(n, units[i].src()).max(args.len()), Ty::Unknown);
            name = decl::name(n, units[i].src()).unwrap_or(written);
        }
        Ty::Named { decl, name, args }
    }

    /// The type the type node `n` of unit `i` writes, its names read in `i`'s scope and `env`.
    fn ty(&self, i: usize, n: &Node, env: &Env<'u>) -> Ty<'u> {
        let src: &'a str = self.units[i].src();
        let Some(first) = n.tokens().next() else {
            return Ty::Unknown;
        };
        if first.kind == TokenKind::Sym(Sym::Amp) {
            let mutable = n.tokens().any(|t| t.text(src) == "mut");
            return match n.child_node(K::Ty) {
                Some(to) => Ty::Ref {
                    mutable,
                    to: Box::new(self.ty(i, to, env)),
                },
                None => Ty::Unknown,
            };
        }
        if first.kind != TokenKind::Ident {
            return Ty::Unknown;
        }
        let path = idents(n, src);
        if path[0] == "Self" {
            return match (path.len(), &env.self_ty) {
                (1, Some(ty)) => ty.clone(),
                _ => Ty::Unknown,
            };
        }
        if let [p] = path[..]
            && let Some((_, ty)) = env.params.iter().find(|(q, _)| *q == p)
        {
            return ty.clone();
        }
        let Some(decl) = self.resolve(i, &path) else {
            return Ty::Unknown;
        };
        let args = (n.child_node(K::TArgs).into_iter())
            .flat_map(|a| a.child_nodes_of(K::Ty))
            .map(|t| self.ty(i, t, env))
            .collect();
        self.filled(decl, path[path.len() - 1], args)
    }

    /// Fixes the parameters of `params` that the type node `pattern` of unit `i` names where
    /// `actual` has a type.
    fn bind(&self, i: usize, pattern: &Node, actual: &Ty<'u>, params: &mut [(&'u str, Ty<'u>)]) {
        let src = self.units[i].src();
        let Some(first) = pattern.tokens().next() else {
            return;
        };
        if first.kind == TokenKind::Sym(Sym::Amp) {
            if let Some(inner) = pattern.child_node(K::Ty) {
                let actual = match actual {
                    Ty::Ref { to, .. } => to,
                    actual => actual,
                };
                self.bind(i, inner, actual, params);
            }
            return;
        }
        if let [p] = idents(pattern, src)[..]
            && let Some((_, slot)) = params.iter_mut().find(|(q, _)| *q == p)
        {
            if matches!(slot, Ty::Unknown) {
                *slot = actual.clone();
            }
            return;
        }
        if let (Some(targs), Ty::Named { args, .. }) =
            (pattern.child_node(K::TArgs), actual.deref())
        {
            for (p, a) in targs.child_nodes_of(K::Ty).zip(args) {
                self.bind(i, p, a, params);
            }
        }
    }

    /// What `impl` node `imp` of unit `i` is for, when that is a named type whose last segment
    /// is `name`: so no type parameter is looked up, as no type the typer gives is one.
    fn impl_for(&self, i: usize, imp: &Node, name: &str) -> Option<Decl<'u>> {
        let src = self.units[i].src();
        let ty = imp.child_node(K::Ty)?;
        let last = ty.tokens().rfind(|t| t.kind == TokenKind::Ident)?;
        if last.text(src) != name {
            return None;
        }
        self.resolve(i, &idents(ty, src))
    }

    /// The trait that trait `impl` node `imp` of unit `i` implements, if it resolves to one.
    fn impl_trait(&self, i: usize, imp: &Node) -> Option<(usize, &'u Node)> {
        let qn = imp.child_node(K::ImplTrait)?.child_node(K::QualName)?;
        let path = idents(qn, self.units[i].src());
        match self.resolve(i, &path)? {
            Decl::Item(ti, t) if t.kind == K::Trait => Some((ti, t)),
            _ => None,
        }
    }

    /// Where the members of a value of type `ty` are declared: the struct's fields, then each
    /// `impl` of the type its declaration's module holds (and the traits its trait impls
    /// implement, for derived impls and provided methods), then those of the others; a trait's
    /// methods for its implementor.
    pub(super) fn sources(&self, ty: &Ty<'u>) -> Vec<Source<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        match ty.deref() {
            Ty::Implementor(i, t) => vec![Source::Trait(*i, t)],
            Ty::Named { decl, name, .. } => {
                let mut out = Vec::new();
                let home = match *decl {
                    Decl::Item(i, n) => {
                        if n.kind == K::Struct {
                            out.push(Source::Fields(i, n));
                        }
                        Some(i)
                    }
                    Decl::Builtin => None,
                };
                let order = home
                    .into_iter()
                    .chain((0..units.len()).filter(|&i| Some(i) != home));
                for i in order {
                    let mut traits: Vec<(usize, &'u Node)> = Vec::new();
                    for imp in units[i].root().child_nodes_of(K::Impl) {
                        // A named generic impl (`impl H<T> Tr for T`) is not canonical on its own.
                        if imp.child_node(K::ImplName).is_some() {
                            continue;
                        }
                        let of = self.impl_for(i, imp, name);
                        if of.is_some_and(|d| same((d, name), (*decl, name))) {
                            let tr = self.impl_trait(i, imp);
                            // A private trait of another module cannot be called from the buffer.
                            if tr.is_some_and(|(ti, t)| !units[ti].visible(t)) {
                                continue;
                            }
                            out.push(Source::Impl(i, imp));
                            if let Some((ti, t)) = tr
                                && !traits.iter().any(|(_, seen)| std::ptr::eq(*seen, t))
                            {
                                traits.push((ti, t));
                            }
                        }
                    }
                    out.extend(traits.into_iter().map(|(ti, tr)| Source::Trait(ti, tr)));
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// The method or associated function `name` of type `ty` (`recv`: one taking `self`), with
    /// its unit and the `impl` or trait holding it.
    fn method(&self, ty: &Ty<'u>, name: &str, recv: bool) -> Option<(usize, &'u Node, &'u Node)> {
        let units: &'u [Unit<'a>] = self.units;
        self.sources(ty).into_iter().find_map(|s| {
            let (i, owner) = match s {
                Source::Impl(i, imp) => (i, imp),
                Source::Trait(i, t) => (i, t),
                Source::Fields(..) => return None,
            };
            let u = &units[i];
            // Typing reads the program as written: a method it calls is the one it names.
            let m = (owner.child_nodes()).find(|m| {
                matches!(m.kind, K::ImplMethod | K::TraitMethod)
                    && has_recv(m) == recv
                    && decl::name(m, u.src()) == Some(name)
            })?;
            Some((i, m, owner))
        })
    }

    /// The type of field `name` of a value of type `ty`, its struct's parameters read as `ty`'s
    /// arguments.
    fn field(&self, ty: &Ty<'u>, name: &str) -> Option<Ty<'u>> {
        let Ty::Named {
            decl: Decl::Item(i, s),
            args,
            ..
        } = ty.deref()
        else {
            return None;
        };
        let u = &self.units[*i];
        let f = (s.child_nodes_of(K::Param))
            .find(|f| u.visible(f) && decl::name(f, u.src()) == Some(name))?;
        let types = tparams(s, u.src()).filter(|p| p.starts_with(|c: char| c.is_ascii_uppercase()));
        let env = Env {
            params: types.zip(args.iter().cloned()).collect(),
            self_ty: Some(ty.deref().clone()),
        };
        self.ty(*i, f.child_node(K::Ty)?, &env).known()
    }

    /// What a call of function or method `f` of unit `i` gives: its declared result, with `Self`
    /// and the type parameters of `f` and of `owner` (its `impl` or trait) read as the receiver
    /// type `recv` and the arguments `args` of the buffer fix them.
    fn call(
        &self,
        i: usize,
        f: &'u Node,
        owner: Option<&'u Node>,
        recv: Option<Ty<'u>>,
        args: &[&Node],
        depth: u32,
    ) -> Option<Ty<'u>> {
        let src: &'a str = self.units[i].src();
        let result = f.child_node(K::Ty)?;
        let mut env = Env {
            params: (owner.into_iter().chain([f]))
                .flat_map(|n| tparams(n, src))
                .map(|p| (p, Ty::Unknown))
                .collect(),
            self_ty: None,
        };
        match owner {
            Some(t) if t.kind == K::Trait => env.self_ty = recv.or(Some(Ty::Implementor(i, t))),
            Some(imp) => {
                let of = imp.child_node(K::Ty)?;
                if let Some(recv) = &recv {
                    self.bind(i, of, recv, &mut env.params);
                }
                env.self_ty = self.ty(i, of, &env).known();
            }
            None => {}
        }
        if f.child_node(K::TParams).is_some() {
            for (p, a) in f.child_nodes_of(K::Param).zip(args) {
                if let (Some(pattern), Some(actual)) = (p.child_node(K::Ty), self.typed(a, depth)) {
                    self.bind(i, pattern, &actual, &mut env.params);
                }
            }
        }
        self.ty(i, result, &env).known()
    }

    /// The function or `const` the buffer names by `path` that `keep` keeps: its own or one it
    /// imports for a bare name, else the one of the module the leading segments name.
    fn item(&self, path: &[&str], keep: impl Fn(&Node) -> bool) -> Option<(usize, &'u Node)> {
        let units: &'u [Unit<'a>] = self.units;
        let (&name, module) = path.split_last()?;
        if !module.is_empty() {
            let i = self.module(0, module)?;
            return Some((i, units[i].items(name).find(|n| keep(n))?));
        }
        let own = units[0].items(name).find(|n| keep(n));
        own.map(|n| (0, n)).or_else(|| {
            self.uses.iter().find_map(|u| {
                let (item, _) = u.names.iter().find(|(_, bound)| *bound == name)?;
                let i = self.module(0, &u.module)?;
                Some((i, units[i].items(item).find(|n| keep(n))?))
            })
        })
    }

    /// The type the buffer names by `path`: `Self`, else the declaration it resolves to.
    pub(super) fn path_type(&self, path: &[&'u str]) -> Option<Ty<'u>> {
        match path {
            ["Self"] => self.env.self_ty.clone(),
            _ => {
                let decl = self.resolve(0, path)?;
                Some(self.filled(decl, path[path.len() - 1], Vec::new()))
            }
        }
    }

    /// The type the check wrote as `head` (`type_head`): the declaration the buffer names by it,
    /// else std's item of that name, else a built-in or prelude type.
    pub(super) fn checked_head(&self, head: &str) -> Option<Ty<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        let path: Vec<&str> = head.split("::").collect();
        let named = |i: usize, n: &'u Node| {
            let name = decl::name(n, units[i].src())?;
            Some(self.filled(Decl::Item(i, n), name, Vec::new()))
        };
        match self.resolve(0, &path)? {
            Decl::Item(i, n) => named(i, n),
            Decl::Builtin => {
                let name = path[path.len() - 1];
                let std = stdlib::module_of(name)
                    .and_then(|m| self.module(0, &[stdlib::NAME, m]))
                    .and_then(|i| Some((i, units[i].items(name).find(|n| is_type(n))?)));
                match std {
                    Some((i, n)) => named(i, n),
                    None => Some(self.filled(
                        Decl::Builtin,
                        completion::static_type_name(name)?,
                        Vec::new(),
                    )),
                }
            }
        }
    }

    /// The enum a variant the buffer names by `path` (`Sq`, `Shape::Sq`, `None`) belongs to.
    fn variant(&self, path: &[&'u str]) -> Option<Ty<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        let (&name, owner) = path.split_last()?;
        let has = |i: usize, e: &Node| {
            e.kind == K::Enum
                && (e.child_nodes_of(K::Variant))
                    .any(|v| decl::name(v, units[i].src()) == Some(name))
        };
        if !owner.is_empty() {
            return match self.path_type(owner)? {
                ty @ Ty::Named {
                    decl: Decl::Item(i, e),
                    ..
                } if has(i, e) => Some(ty),
                ty @ Ty::Named {
                    decl: Decl::Builtin,
                    name: e,
                    ..
                } if completion::prelude_enum(name) == Some(e) => Some(ty),
                _ => None,
            };
        }
        let own = (units[0].root().child_nodes_of(K::Enum)).find(|e| has(0, e));
        let imported = || {
            (self.uses.iter().flat_map(|u| &u.names)).find_map(|(_, bound)| {
                match self.resolve(0, &[bound])? {
                    Decl::Item(i, e) if has(i, e) => Some((i, e)),
                    _ => None,
                }
            })
        };
        if let Some((i, e)) = own.map(|e| (0, e)).or_else(imported) {
            return Some(self.filled(Decl::Item(i, e), decl::name(e, units[i].src())?, Vec::new()));
        }
        let e = completion::prelude_enum(name)?;
        Some(self.filled(Decl::Builtin, e, Vec::new()))
    }

    /// The type the declarations give expression `n` of the buffer: a literal's, a struct
    /// literal's, a local's written or initializer's type, what a function, constructor or
    /// method is declared to return, a field's declared type, the `T` `?` takes of a
    /// `Result<T, E>`. `None` where only inference would tell.
    pub(super) fn type_of(&self, n: &Node) -> Option<Ty<'u>> {
        self.typed(n, 0)
    }

    /// The type of the local or `const` named `name` read at byte `at` of the buffer.
    pub(super) fn local_type(&self, name: &'u str, at: u32) -> Option<Ty<'u>> {
        self.name_type(name, at, 0)
    }

    fn typed(&self, n: &Node, depth: u32) -> Option<Ty<'u>> {
        if depth == DEPTH {
            return None;
        }
        let (src, deeper): (&'a str, u32) = (self.units[0].src(), depth + 1);
        let first = || n.child_nodes().next();
        let args = || -> Vec<&Node> {
            (n.child_node(K::Args).into_iter())
                .flat_map(Node::child_nodes)
                .collect()
        };
        match n.kind {
            K::ExprParen => self.typed(first()?, deeper),
            K::ExprLit => literal_type(n.tokens().next()?),
            K::ExprStructLit => {
                let path: Vec<&'a str> = (n.tokens())
                    .take_while(|t| t.kind != TokenKind::Sym(Sym::LBrace))
                    .filter(|t| t.kind == TokenKind::Ident)
                    .map(|t| t.text(src))
                    .collect();
                self.path_type(&path)
            }
            K::ExprName => self.name_type(decl::written(n, src), n.lo, deeper),
            K::ExprPath => self.variant(&idents(n, src)),
            K::ExprCall => {
                let callee = first()?;
                if !matches!(callee.kind, K::ExprName | K::ExprPath) {
                    return None;
                }
                let path = units::unaliased(self.uses, idents(callee, src));
                self.call_path(&path, &args(), deeper)
            }
            K::ExprMethodCall => {
                let name = n.tokens().find(|t| t.kind == TokenKind::Ident)?.text(src);
                let recv = self.typed(first()?, deeper)?;
                let (i, m, owner) = self.method(&recv, name, true)?;
                self.call(
                    i,
                    m,
                    Some(owner),
                    Some(recv.deref().clone()),
                    &args(),
                    deeper,
                )
            }
            K::ExprField => {
                let name = n.tokens().find(|t| t.kind == TokenKind::Ident)?.text(src);
                self.field(&self.typed(first()?, deeper)?, name)
            }
            K::ExprTry => match self.typed(first()?, deeper)? {
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Result" | "Option",
                    args,
                } => args.into_iter().next()?.known(),
                _ => None,
            },
            _ => None,
        }
    }

    /// The type of the name `name` read at byte `at`, an initializer typed at `depth`: a
    /// local's, else a `const`'s, else a variant's enum.
    fn name_type(&self, name: &'u str, at: u32, depth: u32) -> Option<Ty<'u>> {
        match self.scope.local(name, at).map(|l| l.binder) {
            Some(Binder::Typed(lo, hi)) => {
                self.ty(0, node_at(self.root, lo, hi)?, &self.env).known()
            }
            Some(Binder::Recv(..)) => self.env.self_ty.clone(),
            Some(Binder::Init(lo, hi)) => self.typed(node_at(self.root, lo, hi)?, depth),
            Some(Binder::Unknown) => None,
            None => match self.item(&[name], |n| n.kind == K::Const) {
                Some((i, c)) => self.ty(i, c.child_node(K::Ty)?, &Env::default()).known(),
                None => self.variant(&[name]),
            },
        }
    }

    /// What a call of the path `path` gives: a function's declared result, an associated
    /// function's, an enum variant's enum.
    fn call_path(&self, path: &[&'a str], args: &[&Node], depth: u32) -> Option<Ty<'u>> {
        if let Some((i, f)) = self.item(path, |n| matches!(n.kind, K::Fn | K::Extern)) {
            return self.call(i, f, None, None, args, depth);
        }
        if let [owner @ .., name] = path
            && !owner.is_empty()
            && let Some(ty) = self.path_type(owner)
            && let Some((i, m, impl_)) = self.method(&ty, name, false)
        {
            let self_ty = (impl_.kind == K::Trait).then_some(ty);
            return self.call(i, m, Some(impl_), self_ty, args, depth);
        }
        self.variant(path)
    }
}

/// The type hover shows for the local whose initializer is bytes `lo..hi` of `source`, whose
/// tree is `root`, when no check typed it: what the declarations that initializer reaches say,
/// `_` where they do not tell. `program` is the analysis with the buffer's file in it.
pub(super) fn init_type(
    program: Option<(&Analysis, FileId)>,
    root: Node,
    source: &str,
    lo: u32,
    hi: u32,
) -> Option<String> {
    let units = units::units(program, root, source, None);
    let root = units[0].root();
    let uses = units::uses(root, source);
    let scope = scope(root, source, lo);
    let typer = Typer::new(program, &units, &uses, &scope);
    Some(typer.type_of(node_at(root, lo, hi)?)?.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::FileId;

    /// The type hover shows a local no check typed: `_` for each type parameter nothing fixes,
    /// a borrow's `mut` kept. Hover's protocol tests run `weir lsp` as a child process, which
    /// the mutation pass cannot credit.
    #[test]
    fn a_local_shows_the_type_its_initializer_declares() {
        let cases = [
            (
                "struct Pair<A, B> { a: A, b: B }\nfn main() {\n    let p = Pair { a: 1, b: 2 };\n}\n",
                "Pair { a: 1, b: 2 }",
                "Pair<_, _>",
            ),
            (
                "struct S {}\nfn f(s: &mut S) -> &mut S {\n    s\n}\nfn main() {\n    let r = f(x);\n}\n",
                "f(x)",
                "&mut S",
            ),
            (
                "struct S {}\nfn f(s: &S) -> &S {\n    s\n}\nfn main() {\n    let r = f(x);\n}\n",
                "f(x)",
                "&S",
            ),
        ];
        for (src, init, shown) in cases {
            let (root, _) = crate::surface::parse::parse(FileId::ENTRY, src);
            let lo = src.find(init).expect("the initializer") as u32;
            let hi = lo + init.len() as u32;
            assert_eq!(
                init_type(None, root, src, lo, hi).as_deref(),
                Some(shown),
                "{src}"
            );
        }
    }
}
