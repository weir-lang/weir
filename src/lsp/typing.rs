//! What the declarations a buffer reaches say its expressions' types are, without the check:
//! what is in scope at a position (`Scope`), and a type (`Ty`) as a declaration writes it, a
//! type name resolved through the scope of the file that writes it (its own items, its `use`s,
//! the prelude) to the declaration it names, `Self` and the callee's type parameters substituted
//! from the receiver and the arguments, a parameter nothing fixes left unknown. Completion types
//! a receiver with it where no check did, and lists the members of the declaration a type names
//! (`Typer::sources`); hover shows a local's type with it.

use std::cell::{Cell, RefCell};
use std::fmt;

use super::completion;
use super::decl::{self, Binder};
use super::units::{self, Origin, Unit, Use};
use crate::Analysis;
use crate::fxhash::FxMap;
use crate::stdlib;
use crate::surface::cst::{Node, SyntaxKind as K};
use crate::surface::lex::{Sym, Token, TokenKind};
use crate::surface::{ROUTES, Route, RouteKind};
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
    /// Fixed-size array `[T; N]` (including `[u8; N]`).
    Array(Box<Ty<'u>>),
    /// `Self` in a trait: whatever implements it (the trait's unit and node).
    Implementor(usize, &'u Node),
    /// A type parameter in scope at the position asked, by its name: rigid, it has no members
    /// of its own and matches no concrete type.
    Param(&'u str),
    /// What the declarations do not tell: a callee's type parameter nothing fixed. It may be any
    /// type, so it matches every pattern.
    Unknown,
}

impl<'u> Ty<'u> {
    fn builtin(name: &'static str, args: Vec<Ty<'u>>) -> Self {
        Ty::Named {
            decl: Decl::Builtin,
            name,
            args,
        }
    }

    fn is_u8(&self) -> bool {
        matches!(
            self,
            Ty::Named {
                decl: Decl::Builtin,
                name: "u8",
                ..
            }
        )
    }

    /// The type of the value behind its references and smart pointers (`Box`, `Rc`, `Arc`).
    fn deref(&self) -> &Self {
        match self {
            Ty::Ref { to, .. } => to.deref(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Box" | "Rc" | "Arc",
                args,
            } => args.first().map_or(self, Ty::deref),
            ty => ty,
        }
    }

    /// One dereference (`*x`) through `&`, `Box`, `Rc`, or `Arc`.
    fn peel_one(&self) -> Option<Self> {
        match self {
            Ty::Ref { to, .. } => (**to).clone().known(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Box" | "Rc" | "Arc",
                args,
            } => args.first().cloned().and_then(Ty::known),
            _ => None,
        }
    }

    fn known(self) -> Option<Self> {
        (!matches!(self, Ty::Unknown)).then_some(self)
    }

    /// Whether the innermost borrow around a `Bytes`/`Slice` view in `self` is shared (`&[u8]`,
    /// `&mut &[T]`, `Rc<&[u8]>`): the receivers the compiler looks borrowed-view impls up at
    /// (`innermost_shared_unsized`), a `Box`, `Rc` or `Arc` dereferenced as `method_on` does.
    fn is_shared_view(&self) -> bool {
        let mut at = self;
        loop {
            at = match at {
                Ty::Ref { mutable, to } => match &**to {
                    Ty::Named {
                        decl: Decl::Builtin,
                        name: "Bytes" | "Slice",
                        ..
                    } => return !mutable,
                    inner => inner,
                },
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Box" | "Rc" | "Arc",
                    args,
                } => match args.first() {
                    Some(inner) => inner,
                    None => return false,
                },
                _ => return false,
            };
        }
    }

    /// Which borrowed-view `impl`s a value of this type has (`is_shared_view`).
    fn views(&self) -> RefViews {
        match self.is_shared_view() {
            true => RefViews::Shared,
            false => RefViews::Excluded,
        }
    }
}

/// Each type argument node of `targs` with the argument of `args` at its place, unknown past
/// those `args` holds (a built-in written with none: `None`'s `Option`).
fn with_args<'n, 't, 'u>(
    targs: &'n Node,
    args: &'t [Ty<'u>],
) -> impl Iterator<Item = (&'n Node, &'t Ty<'u>)> {
    (targs.child_nodes_of(K::Ty).enumerate()).map(|(k, p)| (p, args.get(k).unwrap_or(&Ty::Unknown)))
}

/// Which `impl`s for a borrowed view (`impl Eq for &[u8]`) a type's members come from: those
/// of a value whose innermost borrow around the view is shared, or none (a type path, an owned
/// or a `&mut` view).
#[derive(Clone, Copy, PartialEq, Eq)]
enum RefViews {
    Shared,
    Excluded,
}

/// As hover shows it: `_` for what the declarations do not tell.
impl fmt::Display for Ty<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Named {
                decl: Decl::Builtin,
                name: "Bytes",
                args,
            } if args.is_empty() => f.write_str("[u8]"),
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
            Ty::Array(elem) => write!(f, "[{elem}; _]"),
            Ty::Implementor(..) => f.write_str("Self"),
            Ty::Param(name) => f.write_str(name),
            Ty::Unknown => f.write_str("_"),
        }
    }
}

/// A method `lower_array_method` (src/surface/lower/expr/array.rs) takes on a `Buf`, a slice
/// view or an array before any routed lookup, on the receivers its own rule names: `len` and
/// an array's views compiler-wired, the others `std::slice`'s function of that name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ViewMethod {
    Len,
    Iter,
    IterMut,
    AsSlice,
    AsMutSlice,
    CopyFromSlice,
}

/// The receivers `lower_array_method` tells apart: a `Buf<T>`, a slice view and an array
/// `[T; N]` whose `T` is no `u8` (a byte array is a byte view, which takes none of them).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ViewShape {
    Buf,
    Slice,
    Array,
}

impl ViewMethod {
    const ALL: [ViewMethod; 6] = [
        ViewMethod::Len,
        ViewMethod::Iter,
        ViewMethod::IterMut,
        ViewMethod::AsSlice,
        ViewMethod::AsMutSlice,
        ViewMethod::CopyFromSlice,
    ];

    pub(super) fn name(self) -> &'static str {
        match self {
            ViewMethod::Len => "len",
            ViewMethod::Iter => "iter",
            ViewMethod::IterMut => "iter_mut",
            ViewMethod::AsSlice => "as_slice",
            ViewMethod::AsMutSlice => "as_mut_slice",
            ViewMethod::CopyFromSlice => "copy_from_slice",
        }
    }

    pub(super) fn signature(self) -> &'static str {
        match self {
            ViewMethod::Len => "fn len(&self) -> usize",
            ViewMethod::Iter => "fn iter(&self) -> SliceIter<T>",
            ViewMethod::IterMut => "fn iter_mut(&mut self) -> IterMut<T>",
            ViewMethod::AsSlice => "fn as_slice(&self) -> &[T]",
            ViewMethod::AsMutSlice => "fn as_mut_slice(&mut self) -> &mut [T]",
            ViewMethod::CopyFromSlice => "fn copy_from_slice(&mut self, src: &[T])",
        }
    }

    fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|v| v.name() == name)
    }

    /// Whether a receiver of shape `shape` has this method.
    fn on(self, shape: ViewShape) -> bool {
        use ViewShape::{Array, Buf, Slice};
        let shapes: &[ViewShape] = match self {
            ViewMethod::Len | ViewMethod::IterMut => &[Buf, Slice, Array],
            // A `Buf`'s `iter` is its own method; its range has `copy_from_slice`, it has none.
            ViewMethod::Iter | ViewMethod::CopyFromSlice => &[Slice, Array],
            ViewMethod::AsSlice | ViewMethod::AsMutSlice => &[Array],
        };
        shapes.contains(&shape)
    }

    /// What `recv.m(args)` gives, `m` this method.
    fn result<'u, 'a: 'u>(
        self,
        typer: &Typer<'u, 'a>,
        recv: &Ty<'u>,
        args: &[&Node],
        depth: u32,
    ) -> Option<Ty<'u>> {
        let elem = || typer.slice_elem(recv.deref()).cloned();
        match self {
            ViewMethod::Len => Some(Ty::builtin("usize", Vec::new())),
            ViewMethod::AsSlice | ViewMethod::AsMutSlice => Some(Ty::Ref {
                mutable: self == ViewMethod::AsMutSlice,
                to: Box::new(Ty::builtin("Slice", vec![elem().unwrap_or(Ty::Unknown)])),
            }),
            ViewMethod::Iter | ViewMethod::IterMut | ViewMethod::CopyFromSlice => {
                let (route, unit) =
                    (ROUTES.iter().zip(typer.routed)).find(|(r, _)| r.kind == RouteKind::Slice)?;
                let i = unit?;
                let units: &'u [Unit<'a>] = typer.units;
                let f = units[i].items(self.name()).find(|n| n.kind == K::Fn)?;
                typer.routed_call(i, f, route.kind, recv, args, depth)
            }
        }
    }
}

/// The `impl` through which a trait's methods reach a type (its unit and node); none for a
/// trait's own implementor.
type Via<'u> = Option<(usize, &'u Node)>;

/// Where members of a type are declared: a struct's fields, an `impl`'s methods, a trait's
/// (through the `impl` of it for the type), a routed std function (`std::slice`, `std::bytes`,
/// `std::iter`) by the kind of receiver it takes, or a view method.
pub(super) enum Source<'u> {
    Fields(usize, &'u Node),
    Impl(usize, &'u Node),
    Trait(usize, &'u Node, Via<'u>),
    RoutedFn(usize, &'u Node, RouteKind),
    ViewMethod(ViewMethod),
}

/// What declares a function a call reaches: nothing (a free function), an `impl`, or a trait
/// with the `impl` of it the receiver's type reaches it through.
#[derive(Clone, Copy)]
enum Owner<'u> {
    Free,
    Impl(&'u Node),
    Trait(&'u Node, Via<'u>),
}

/// What `RouteKind::takes` reads off a routed function's lowered first parameter, read off
/// `f`'s first parameter as written: whether it takes `kind` and as an `&mut`, with the
/// element type a slice parameter writes (`T` of `&[T]` or `&Slice<T>`).
fn routed_param<'n>(kind: RouteKind, src: &str, f: &'n Node) -> Option<(bool, Option<&'n Node>)> {
    let p0 = f.child_nodes_of(K::Param).next()?.child_node(K::Ty)?;
    if p0.tokens().next()?.kind != TokenKind::Sym(Sym::Amp) {
        return None;
    }
    let mutable = p0.tokens().any(|t| t.text(src) == "mut");
    let inner = p0.child_node(K::Ty)?;
    let bracket = inner.tokens().next()?.kind == TokenKind::Sym(Sym::LBracket)
        && !inner.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Semi));
    let bytes = bracket && (inner.child_node(K::Ty)).is_some_and(|t| is_path(t, src, &["u8"]));
    let elem = match kind {
        RouteKind::Slice if bracket && !bytes => inner.child_node(K::Ty),
        RouteKind::Slice if is_path(inner, src, &["Slice"]) => {
            (inner.child_node(K::TArgs)).and_then(|a| a.child_nodes_of(K::Ty).next())
        }
        RouteKind::Bytes if bytes => None,
        // `it: &mut I`, `I` the function's type parameter.
        RouteKind::Iter if mutable && tparams(f, src).any(|q| is_path(inner, src, &[q])) => None,
        _ => return None,
    };
    Some((mutable, elem))
}

/// Whether there are type parameters among `params` nothing fixed yet.
fn open(params: &[(&str, Ty<'_>)]) -> bool {
    (params.iter())
        .any(|(p, ty)| p.starts_with(|c: char| c.is_ascii_uppercase()) && matches!(ty, Ty::Unknown))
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

/// Whether `n`'s own identifiers are the path `path`.
fn is_path(n: &Node, src: &str, path: &[&str]) -> bool {
    let mut ids = (n.tokens().filter(|t| t.kind == TokenKind::Ident)).map(|t| t.text(src));
    path.iter().all(|p| ids.next() == Some(*p)) && ids.next().is_none()
}

/// Whether node `owner` (an `impl` or a function) declares a type parameter `name`.
fn declares(owner: &Node, src: &str, name: &str) -> bool {
    tparams(owner, src).any(|p| p == name)
}

fn has_recv(m: &Node) -> bool {
    m.child_node(K::Recv).is_some()
}

/// The method or associated function `name` of `impl` or trait node `owner` (`recv`: one taking
/// `self`).
fn owner_method<'u>(owner: &'u Node, src: &str, name: &str, recv: bool) -> Option<&'u Node> {
    // Typing reads the program as written: a method it calls is the one it names.
    owner.child_nodes().find(|m| {
        matches!(m.kind, K::ImplMethod | K::TraitMethod)
            && has_recv(m) == recv
            && decl::name(m, src) == Some(name)
    })
}

fn is_type(n: &Node) -> bool {
    matches!(n.kind, K::Struct | K::Enum | K::Trait)
}

/// The type of literal token `t`, when its text alone decides it.
fn literal_type(t: &Token) -> Option<Ty<'static>> {
    if t.kind == TokenKind::ByteStr {
        return Some(Ty::Ref {
            mutable: false,
            to: Box::new(Ty::builtin("Bytes", Vec::new())),
        });
    }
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
    Some(Ty::builtin(name, Vec::new()))
}

/// Updates bracket nesting depth across `<>`, `[]`, `()`, `{}` (ignoring `->`).
fn step_depth(depth: &mut usize, b: &[u8], i: usize) {
    match b[i] {
        b'<' | b'[' | b'(' | b'{' => *depth += 1,
        b'>' if i > 0 && b[i - 1] == b'-' => {}
        b'>' | b']' | b')' | b'}' => *depth = depth.saturating_sub(1),
        _ => {}
    }
}

/// Byte index in `s` of the `close` matching an already-consumed opener.
fn matching_delim(s: &str, close: u8) -> Option<usize> {
    let b = s.as_bytes();
    let mut depth = 1usize;
    for i in 0..b.len() {
        step_depth(&mut depth, b, i);
        if depth == 0 && b[i] == close {
            return Some(i);
        }
    }
    None
}

/// First top-level byte `target` in `s`, outside nested brackets.
fn find_top_level(s: &str, target: u8) -> Option<usize> {
    let b = s.as_bytes();
    let mut depth = 0usize;
    for i in 0..b.len() {
        if depth == 0 && b[i] == target {
            return Some(i);
        }
        step_depth(&mut depth, b, i);
    }
    None
}

/// Top-level `sep`-separated slices of `s`, outside nested brackets.
fn split_top_level(s: &str, sep: u8) -> Vec<&str> {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for i in 0..b.len() {
        if depth == 0 && b[i] == sep {
            out.push(&s[start..i]);
            start = i + 1;
        } else {
            step_depth(&mut depth, b, i);
        }
    }
    if start < s.len() || !out.is_empty() {
        out.push(&s[start..]);
    }
    out
}

/// What the names of a callee's types stand for: its type parameters, each `Unknown` until a
/// receiver or an argument fixes it (the buffer's own: each its `Param`), `Self`, and each
/// `Self::Name` the `impl` it is read through declares.
#[derive(Default)]
struct Env<'u> {
    params: Vec<(&'u str, Ty<'u>)>,
    self_ty: Option<Ty<'u>>,
    assoc: Vec<(&'u str, Ty<'u>)>,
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
    /// The buffer's type parameters in scope, each its `Param`, and its `Self`.
    env: Env<'u>,
    /// Each local's initializer typed so far, by its bytes: its type, and the depth it was typed
    /// at when `DEPTH` cut it (it then answers only reads at that depth or deeper).
    inits: RefCell<FxMap<(u32, u32), InitType<'u>>>,
    /// Whether `DEPTH` cut the typing of the current initializer.
    cut: Cell<bool>,
    /// The unit of each row of `ROUTES`, its module, where one was loaded.
    routed: [Option<usize>; ROUTES.len()],
}

/// A local initializer's type, and the depth it was typed at when `DEPTH` cut it.
type InitType<'u> = (Option<Ty<'u>>, Option<u32>);

#[cfg(test)]
thread_local! {
    /// How many expressions `Typer::typed` typed on this thread.
    static TYPED: Cell<usize> = const { Cell::new(0) };
}

impl<'u, 'a: 'u> Typer<'u, 'a> {
    pub(super) fn new(
        program: Option<(&'a Analysis, FileId)>,
        units: &'u [Unit<'a>],
        uses: &'u [Use<'u, 'a>],
        scope: &'u Scope<'a>,
    ) -> Self {
        let root = units[0].root();
        let params = scope.tparams.iter().map(|p| (*p, Ty::Param(p))).collect();
        let mut typer = Typer {
            program,
            units,
            uses,
            root,
            scope,
            env: Env {
                params,
                ..Env::default()
            },
            inits: RefCell::default(),
            cut: Cell::new(false),
            routed: std::array::from_fn(|k| {
                (units.iter()).position(|u| u.origin == Origin::Std(ROUTES[k].module))
            }),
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
        let path = match from {
            0 => units::unaliased(self.uses, path.to_vec()),
            _ => {
                let u = &self.units[from];
                units::unaliased(&units::uses(u.root(), u.src()), path.to_vec())
            }
        };
        units::module_of(self.program, self.units, from, &path)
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
        if first.kind == TokenKind::Sym(Sym::LBracket) {
            let inner = n.child_node(K::Ty);
            let elem = inner.map_or(Ty::Unknown, |t| self.ty(i, t, env));
            if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Semi)) {
                return Ty::Array(Box::new(elem));
            }
            // Only literal `[u8]` is `Bytes`; `[T]` with `T = u8` is `Slice<u8>`.
            let literal_u8 = inner.is_some_and(|t| is_path(t, src, &["u8"]));
            return match literal_u8 {
                true => Ty::builtin("Bytes", Vec::new()),
                false => Ty::builtin("Slice", vec![elem]),
            };
        }
        if first.kind != TokenKind::Ident {
            return Ty::Unknown;
        }
        let path = idents(n, src);
        if path[0] == "Self" {
            return match (&path[1..], &env.self_ty) {
                ([], Some(ty)) => ty.clone(),
                ([name], _) => (env.assoc.iter())
                    .find(|(q, _)| q == name)
                    .map_or(Ty::Unknown, |(_, ty)| ty.clone()),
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
        if first.kind == TokenKind::Sym(Sym::LBracket) {
            let Some(inner) = pattern.child_node(K::Ty) else {
                return;
            };
            let array = pattern
                .tokens()
                .any(|t| t.kind == TokenKind::Sym(Sym::Semi));
            // Only literal `[u8]` is `Bytes`, with no parameter to fix; `[T]` takes no `Bytes`.
            if !array && is_path(inner, src, &["u8"]) {
                return;
            }
            match actual.deref() {
                // `[T; N]` (`T != u8`) unsizes to `[T]`.
                Ty::Array(elem) if array || !elem.is_u8() => self.bind(i, inner, elem, params),
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Slice",
                    args,
                } if !array => {
                    if let Some(elem) = args.first() {
                        self.bind(i, inner, elem, params);
                    }
                }
                _ => {}
            }
            return;
        }
        let path = idents(pattern, src);
        if let [p] = path[..]
            && let Some((_, slot)) = params.iter_mut().find(|(q, _)| *q == p)
        {
            if matches!(slot, Ty::Unknown) {
                *slot = actual.clone();
            }
            return;
        }
        let Some(targs) = pattern.child_node(K::TArgs) else {
            return;
        };
        let Some(pat_decl) = self.resolve(i, &path) else {
            return;
        };
        let pat_name = path[path.len() - 1];
        // The actual as given first (`Rc<T>` binds `Rc<Point>`), a layer peeled only on a mismatch.
        let mut at = actual;
        loop {
            match at {
                // `&[T; N]` (`T != u8`) unsizes to `&Slice<T>` (e.g. `Buf::from_slice(&[1, 2, 3])`).
                Ty::Array(elem)
                    if !elem.is_u8()
                        && matches!((pat_decl, pat_name), (Decl::Builtin, "Slice")) =>
                {
                    if let Some(p) = targs.child_nodes_of(K::Ty).next() {
                        self.bind(i, p, elem, params);
                    }
                    return;
                }
                Ty::Named { decl, name, args } if same((pat_decl, pat_name), (*decl, name)) => {
                    for (p, a) in with_args(targs, args) {
                        self.bind(i, p, a, params);
                    }
                    return;
                }
                Ty::Ref { to, .. } => at = to,
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Box" | "Rc" | "Arc",
                    args,
                } => match args.first() {
                    Some(inner) => at = inner,
                    None => return,
                },
                _ => return,
            }
        }
    }

    /// Whether type pattern node `pat` of unit `i`, read in the type parameters of node `owner`
    /// (an `impl` or a function), matches concrete or partially-known type `actual`.
    fn pattern_matches(&self, i: usize, pat: &Node, actual: &Ty<'u>, owner: &Node) -> bool {
        if matches!(actual, Ty::Unknown) {
            return true;
        }
        let src = self.units[i].src();
        let Some(first) = pat.tokens().next() else {
            return true;
        };
        if first.kind == TokenKind::Sym(Sym::Amp) {
            let Ty::Ref { mutable, to } = actual else {
                return false;
            };
            let pat_mut = pat.tokens().any(|t| t.text(src) == "mut");
            if pat_mut != *mutable {
                return false;
            }
            return pat
                .child_node(K::Ty)
                .is_none_or(|inner| self.pattern_matches(i, inner, to, owner));
        }
        if first.kind == TokenKind::Sym(Sym::LBracket) {
            let inner = pat.child_node(K::Ty);
            if pat.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Semi)) {
                let Ty::Array(elem) = actual else {
                    return false;
                };
                return inner.is_none_or(|p| self.pattern_matches(i, p, elem, owner));
            }
            let is_bytes_pat =
                inner.is_some_and(|p| is_path(p, src, &["u8"]) && !declares(owner, src, "u8"));
            if is_bytes_pat {
                return matches!(
                    actual,
                    Ty::Named {
                        decl: Decl::Builtin,
                        name: "Bytes",
                        ..
                    }
                );
            }
            let Ty::Named {
                decl: Decl::Builtin,
                name: "Slice",
                args,
            } = actual
            else {
                return false;
            };
            let elem = args.first().unwrap_or(&Ty::Unknown);
            return inner.is_none_or(|p| self.pattern_matches(i, p, elem, owner));
        }
        if first.kind != TokenKind::Ident {
            return true;
        }
        let path = idents(pat, src);
        if let [p] = path[..]
            && declares(owner, src, p)
        {
            return true;
        }
        let Some(pat_decl) = self.resolve(i, &path) else {
            return false;
        };
        let pat_name = path[path.len() - 1];
        let Ty::Named { decl, name, args } = actual else {
            return false;
        };
        if !same((pat_decl, pat_name), (*decl, name)) {
            return false;
        }
        (pat.child_node(K::TArgs)).is_none_or(|targs| {
            with_args(targs, args).all(|(p, a)| self.pattern_matches(i, p, a, owner))
        })
    }

    /// Whether `impl` node `imp` of unit `i` applies to named type `target`, a shared borrowed
    /// view impl (`impl Eq for &[u8]`, `impl<T: Debug> Debug for &[T]`) only for `RefViews::Shared`.
    fn impl_matches(&self, i: usize, imp: &Node, target: &Ty<'u>, views: RefViews) -> bool {
        let Ty::Named { decl, name, args } = target else {
            return false;
        };
        let src = self.units[i].src();
        let Some(ty) = imp.child_node(K::Ty) else {
            return false;
        };
        let Some(first) = ty.tokens().next() else {
            return false;
        };
        if first.kind == TokenKind::Sym(Sym::Amp) {
            let shared = !ty.tokens().any(|t| t.text(src) == "mut");
            if views != RefViews::Shared
                || !shared
                || !matches!((*decl, *name), (Decl::Builtin, "Bytes" | "Slice"))
            {
                return false;
            }
            let Some(inner) = ty.child_node(K::Ty) else {
                return false;
            };
            return self.pattern_matches(i, inner, target, imp);
        }
        let Some(last) = ty.tokens().rfind(|t| t.kind == TokenKind::Ident) else {
            return false;
        };
        if last.text(src) != *name {
            return false;
        }
        let path = idents(ty, src);
        if let [p] = path[..]
            && declares(imp, src, p)
        {
            return false;
        }
        let Some(of) = self.resolve(i, &path) else {
            return false;
        };
        if !same((of, path[path.len() - 1]), (*decl, name)) {
            return false;
        }
        (ty.child_node(K::TArgs)).is_none_or(|targs| {
            with_args(targs, args).all(|(p, a)| self.pattern_matches(i, p, a, imp))
        })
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

    /// Fields, impls and implemented traits for named type `target`: every `impl` before every
    /// trait, so a method an `impl` declares wins over a trait's default of that name, and each
    /// trait once, through the first `impl` of it met. An `impl` of a trait that does not
    /// resolve, or of a private trait of another module, gives nothing, as the check refuses it.
    fn impl_sources(&self, target: &Ty<'u>, views: RefViews) -> Vec<Source<'u>> {
        let Ty::Named { decl, .. } = target else {
            return Vec::new();
        };
        let units: &'u [Unit<'a>] = self.units;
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
        let mut traits: Vec<Source<'u>> = Vec::new();
        for i in order {
            for imp in units[i].root().child_nodes_of(K::Impl) {
                // A named generic impl (`impl H<T> Tr for T`) is not canonical on its own.
                if imp.child_node(K::ImplName).is_some()
                    || !self.impl_matches(i, imp, target, views)
                {
                    continue;
                }
                let tr = match self.impl_trait(i, imp) {
                    None if imp.child_node(K::ImplTrait).is_some() => continue,
                    Some((ti, t)) if !units[ti].visible(t) => continue,
                    tr => tr,
                };
                out.push(Source::Impl(i, imp));
                if let Some((ti, t)) = tr
                    && !(traits.iter())
                        .any(|s| matches!(s, Source::Trait(_, seen, _) if std::ptr::eq(*seen, t)))
                {
                    traits.push(Source::Trait(ti, t, Some((i, imp))));
                }
            }
        }
        out.extend(traits);
        out
    }

    /// Which receiver of `lower_array_method` `base` is, if any.
    fn view_shape(&self, base: &Ty<'u>) -> Option<ViewShape> {
        match base {
            Ty::Named {
                decl: Decl::Builtin,
                name: "Slice",
                ..
            } => Some(ViewShape::Slice),
            Ty::Array(elem) if !elem.is_u8() => Some(ViewShape::Array),
            Ty::Named { decl, name, .. } if self.is_std_buf(*decl, name) => Some(ViewShape::Buf),
            _ => None,
        }
    }

    /// Whether `(decl, name)` is `std::buf::Buf`.
    fn is_std_buf(&self, decl: Decl<'_>, name: &str) -> bool {
        name == "Buf"
            && matches!(decl, Decl::Item(i, _) if self.units[i].origin == Origin::Std("buf"))
    }

    /// The element type of a slice-routed receiver (`Slice<T>`, `[T; N]` for `T != u8`, or
    /// `std::buf::Buf<T>`).
    fn slice_elem<'t>(&self, base: &'t Ty<'u>) -> Option<&'t Ty<'u>> {
        match base {
            Ty::Named {
                decl: Decl::Builtin,
                name: "Slice",
                args,
            } => Some(args.first().unwrap_or(&Ty::Unknown)),
            Ty::Array(elem) if !elem.is_u8() => Some(elem),
            Ty::Named { decl, name, args } if self.is_std_buf(*decl, name) => {
                Some(args.first().unwrap_or(&Ty::Unknown))
            }
            _ => None,
        }
    }

    /// Whether `base` is a receiver for `std::bytes` routed methods (`&[u8]`, `[u8; N]`,
    /// `Buf<u8>`, or `Slice<u8>`).
    fn is_bytes_recv(&self, base: &Ty<'u>) -> bool {
        match base {
            Ty::Named {
                decl: Decl::Builtin,
                name: "Bytes",
                ..
            } => true,
            Ty::Array(elem) => elem.is_u8(),
            Ty::Named {
                decl: Decl::Builtin,
                name: "Slice",
                args,
            } => args.first().is_some_and(Ty::is_u8),
            Ty::Named { decl, name, args } if self.is_std_buf(*decl, name) => {
                args.first().is_some_and(Ty::is_u8)
            }
            _ => false,
        }
    }

    /// Appends each `pub fn` of unit `i`, `route`'s module, that `route` routes, whose first
    /// parameter takes `route`'s kind, and that `keep` keeps (given the function, its name and
    /// the element type its slice parameter writes).
    fn push_routed_from(
        &self,
        route: &Route,
        i: usize,
        out: &mut Vec<Source<'u>>,
        keep: impl Fn(&'u Node, &str, Option<&'u Node>) -> bool,
    ) {
        let units: &'u [Unit<'a>] = self.units;
        let u = &units[i];
        let src = u.src();
        for f in u.root().child_nodes_of(K::Fn) {
            let Some((_, elem)) = routed_param(route.kind, src, f) else {
                continue;
            };
            if let Some(name) = decl::name(f, src)
                && u.visible(f)
                && route.routes(name)
                && keep(f, name, elem)
            {
                out.push(Source::RoutedFn(i, f, route.kind));
            }
        }
    }

    /// Appends the view methods of `base` (`lower_array_method`'s) and the routed std functions
    /// of each row of `ROUTES` that takes it.
    fn push_routed(&self, base: &Ty<'u>, out: &mut Vec<Source<'u>>) {
        let units: &'u [Unit<'a>] = self.units;
        if let Some(shape) = self.view_shape(base) {
            let on = ViewMethod::ALL.into_iter().filter(|v| v.on(shape));
            out.extend(on.map(Source::ViewMethod));
        }
        // `lower_array_method` takes a view method's name before a slice or byte row is read.
        let routed = |name: &str| ViewMethod::named(name).is_none();
        for (route, unit) in ROUTES.iter().zip(self.routed) {
            let Some(i) = unit else {
                continue;
            };
            match route.kind {
                RouteKind::Slice => {
                    let Some(elem) = self.slice_elem(base) else {
                        continue;
                    };
                    self.push_routed_from(route, i, out, |f, name, pat| {
                        routed(name) && pat.is_none_or(|p| self.pattern_matches(i, p, elem, f))
                    });
                }
                RouteKind::Bytes => {
                    if self.is_bytes_recv(base) {
                        self.push_routed_from(route, i, out, |_, name, _| routed(name));
                    }
                }
                RouteKind::Iter => {
                    let iterator = out.iter().any(|s| {
                        matches!(s, Source::Trait(ti, t, _)
                            if *ti == i && decl::name(t, units[i].src()) == Some("Iterator"))
                    });
                    if iterator {
                        self.push_routed_from(route, i, out, |_, _, _| true);
                    }
                }
            }
        }
    }

    /// Where the members of a value of type `ty` are declared: the struct's fields, then each
    /// `impl` of the type its declaration's module holds (and the traits its trait impls
    /// implement, for derived impls and provided methods), then those of the others, then routed
    /// std functions (`std::slice`, `std::bytes`, `std::iter`) and compiler-wired view methods; a
    /// trait's methods for its implementor. A borrowed view's impl (`impl Eq for &[u8]`) counts
    /// only where the innermost borrow around the view is shared, as the compiler decides it
    /// from the type before any deref.
    pub(super) fn sources(&self, ty: &Ty<'u>) -> Vec<Source<'u>> {
        let base = ty.deref();
        let mut out = match base {
            Ty::Implementor(i, t) => vec![Source::Trait(*i, t, None)],
            t @ Ty::Named { .. } => self.impl_sources(t, ty.views()),
            Ty::Array(elem) if elem.is_u8() => {
                self.impl_sources(&Ty::builtin("Bytes", Vec::new()), RefViews::Excluded)
            }
            _ => Vec::new(),
        };
        self.push_routed(base, &mut out);
        out
    }

    /// Where the associated items of the type a path names are declared (`T::`): its `impl`s and
    /// the traits they implement, a trait's own for its implementor; no routed function or view
    /// method, which no path reaches. A borrowed view's impl only for `Self` inside one (`Self`
    /// is `&[u8]` there): a path naming a type is no borrow (`Bytes::eq` does not resolve).
    pub(super) fn type_sources(&self, ty: &Ty<'u>) -> Vec<Source<'u>> {
        match ty.deref() {
            Ty::Implementor(i, t) => vec![Source::Trait(*i, t, None)],
            t @ Ty::Named { .. } => self.impl_sources(t, ty.views()),
            _ => Vec::new(),
        }
    }

    /// The associated function `name` (taking no `self`) of type `ty`, with its unit and what
    /// declares it.
    fn assoc_fn(&self, ty: &Ty<'u>, name: &str) -> Option<(usize, &'u Node, Owner<'u>)> {
        let units: &'u [Unit<'a>] = self.units;
        self.type_sources(ty).into_iter().find_map(|s| match s {
            Source::Impl(i, imp) => Some((
                i,
                owner_method(imp, units[i].src(), name, false)?,
                Owner::Impl(imp),
            )),
            Source::Trait(i, t, via) => Some((
                i,
                owner_method(t, units[i].src(), name, false)?,
                Owner::Trait(t, via),
            )),
            Source::Fields(..) | Source::RoutedFn(..) | Source::ViewMethod(..) => None,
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
            assoc: Vec::new(),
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
        owner: Owner<'u>,
        recv: Option<Ty<'u>>,
        args: &[&Node],
        depth: u32,
    ) -> Option<Ty<'u>> {
        let src: &'a str = self.units[i].src();
        let result = f.child_node(K::Ty)?;
        let declared = match owner {
            Owner::Free => None,
            Owner::Impl(n) | Owner::Trait(n, _) => Some(n),
        };
        let mut env = Env {
            params: (declared.into_iter().chain([f]))
                .flat_map(|n| tparams(n, src))
                .map(|p| (p, Ty::Unknown))
                .collect(),
            ..Env::default()
        };
        match owner {
            Owner::Trait(t, via) => {
                if let Some((ii, imp)) = via {
                    self.through_impl(i, t, ii, imp, recv.as_ref(), &mut env);
                }
                env.self_ty = recv.or(Some(Ty::Implementor(i, t)));
            }
            Owner::Impl(imp) => {
                let of = imp.child_node(K::Ty)?;
                if let Some(recv) = &recv {
                    self.bind(i, of, recv, &mut env.params);
                }
                env.self_ty = self.ty(i, of, &env).known();
            }
            Owner::Free => {}
        }
        if open(&env.params) {
            for (p, a) in f.child_nodes_of(K::Param).zip(args) {
                if !open(&env.params) {
                    break;
                }
                if let (Some(pattern), Some(actual)) = (p.child_node(K::Ty), self.typed(a, depth)) {
                    self.bind(i, pattern, &actual, &mut env.params);
                }
            }
            if let Owner::Impl(imp) = owner
                && let Some(of) = imp.child_node(K::Ty)
            {
                env.self_ty = self.ty(i, of, &env).known();
            }
        }
        if let Owner::Impl(imp) = owner {
            env.assoc = self.assoc_types(i, imp, &env);
        }
        self.ty(i, result, &env).known()
    }

    /// Reads trait `t` of unit `ti` into `env` as `impl` node `imp` of unit `ii` implements it
    /// for the receiver type `recv`: the trait's type parameters as the impl's arguments to it,
    /// `Self::Name` as the impl's `type Name`, both in the impl's own type parameters as `recv`
    /// fixes them.
    fn through_impl(
        &self,
        ti: usize,
        t: &Node,
        ii: usize,
        imp: &'u Node,
        recv: Option<&Ty<'u>>,
        env: &mut Env<'u>,
    ) {
        let isrc: &'a str = self.units[ii].src();
        let mut own = Env {
            params: tparams(imp, isrc).map(|p| (p, Ty::Unknown)).collect(),
            self_ty: recv.cloned(),
            assoc: Vec::new(),
        };
        if let (Some(of), Some(recv)) = (imp.child_node(K::Ty), recv) {
            self.bind(ii, of, recv, &mut own.params);
        }
        let targs = (imp.child_node(K::ImplTrait)).and_then(|tr| tr.child_node(K::TArgs));
        let names = tparams(t, self.units[ti].src()).filter(|p| p.starts_with(char::is_uppercase));
        for (p, a) in names.zip(targs.iter().flat_map(|a| a.child_nodes_of(K::Ty))) {
            let ty = self.ty(ii, a, &own);
            if let Some((_, slot)) = env.params.iter_mut().find(|(q, _)| *q == p) {
                *slot = ty;
            }
        }
        env.assoc = self.assoc_types(ii, imp, &own);
    }

    /// Each `type Name = …` `impl` node `imp` of unit `i` declares, read in `env`.
    fn assoc_types(&self, i: usize, imp: &'u Node, env: &Env<'u>) -> Vec<(&'u str, Ty<'u>)> {
        let src: &'a str = self.units[i].src();
        (imp.child_nodes_of(K::AssocType))
            .filter_map(|a| Some((decl::name(a, src)?, self.ty(i, a.child_node(K::Ty)?, env))))
            .collect()
    }

    /// What a call of routed std function `f` of unit `i`, of a row of `kind`, gives when
    /// invoked as `recv.f(args)`.
    fn routed_call(
        &self,
        i: usize,
        f: &'u Node,
        kind: RouteKind,
        recv: &Ty<'u>,
        args: &[&Node],
        depth: u32,
    ) -> Option<Ty<'u>> {
        let src: &'a str = self.units[i].src();
        let result = f.child_node(K::Ty)?;
        let mut env = Env {
            params: tparams(f, src).map(|p| (p, Ty::Unknown)).collect(),
            ..Env::default()
        };
        let mut params = f.child_nodes_of(K::Param);
        if let Some(p0) = params.next().and_then(|p| p.child_node(K::Ty)) {
            let adapted = match kind {
                RouteKind::Slice => {
                    let elem = self.slice_elem(recv.deref()).cloned();
                    Ty::builtin("Slice", vec![elem.unwrap_or(Ty::Unknown)])
                }
                RouteKind::Bytes => Ty::builtin("Bytes", Vec::new()),
                RouteKind::Iter => recv.deref().clone(),
            };
            let adapted = Ty::Ref {
                mutable: kind == RouteKind::Iter,
                to: Box::new(adapted),
            };
            self.bind(i, p0, &adapted, &mut env.params);
        }
        for (p, a) in params.zip(args) {
            if !open(&env.params) {
                break;
            }
            if let (Some(pattern), Some(actual)) = (p.child_node(K::Ty), self.typed(a, depth)) {
                self.bind(i, pattern, &actual, &mut env.params);
            }
        }
        self.ty(i, result, &env).known()
    }

    /// What a method call `recv.name(args)` gives: an inherent or trait method, a routed std
    /// function, or a view method.
    fn method_call(&self, recv: &Ty<'u>, name: &str, args: &[&Node], depth: u32) -> Option<Ty<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        let declared = |i: usize, n: &'u Node, owner: Owner<'u>| {
            let m = owner_method(n, units[i].src(), name, true)?;
            Some(self.call(i, m, owner, Some(recv.deref().clone()), args, depth))
        };
        for s in self.sources(recv) {
            let found = match s {
                Source::Impl(i, imp) => declared(i, imp, Owner::Impl(imp)),
                Source::Trait(i, t, via) => declared(i, t, Owner::Trait(t, via)),
                Source::RoutedFn(i, f, kind) if decl::name(f, units[i].src()) == Some(name) => {
                    Some(self.routed_call(i, f, kind, recv, args, depth))
                }
                Source::ViewMethod(v) if v.name() == name => {
                    Some(v.result(self, recv, args, depth))
                }
                _ => None,
            };
            if let Some(ty) = found {
                return ty;
            }
        }
        None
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

    /// Parses a type string formatted by the checker (`SurfaceTy` / `SurfaceTyPartial`) into a
    /// `Ty`, preserving references, arrays, slices, byte views, and generic type arguments.
    pub(super) fn checked_ty(&self, ty: &str) -> Option<Ty<'u>> {
        let parsed = self.parse_checked(ty);
        (!matches!(parsed.deref(), Ty::Unknown)).then_some(parsed)
    }

    fn parse_checked(&self, ty: &str) -> Ty<'u> {
        let t = ty.trim();
        if let Some(rest) = t.strip_prefix('&') {
            let mut r = rest.trim_start();
            let mut mutable = false;
            loop {
                if let Some(after) = r.strip_prefix("mut")
                    && after.starts_with(|c: char| c.is_whitespace() || c == '{')
                {
                    mutable = true;
                    r = after.trim_start();
                } else if let Some(after) = r.strip_prefix('{')
                    && let Some(close) = matching_delim(after, b'}')
                {
                    r = after[close + 1..].trim_start();
                } else {
                    break;
                }
            }
            return Ty::Ref {
                mutable,
                to: Box::new(self.parse_checked(r)),
            };
        }
        if let Some(rest) = t.strip_prefix('[') {
            let Some(close) = matching_delim(rest, b']') else {
                return Ty::Unknown;
            };
            let inside = &rest[..close];
            if let Some(semi) = find_top_level(inside, b';') {
                return Ty::Array(Box::new(self.parse_checked(&inside[..semi])));
            }
            let elem = self.parse_checked(inside);
            return match elem.is_u8() {
                true => Ty::builtin("Bytes", Vec::new()),
                false => Ty::builtin("Slice", vec![elem]),
            };
        }
        let head_end = t
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
            .unwrap_or(t.len());
        let head = &t[..head_end];
        if head.is_empty() || matches!(head, "_" | "fn" | "dyn" | "for") {
            return Ty::Unknown;
        }
        let tail = t[head_end..].trim_start();
        let args = match tail.strip_prefix('<') {
            Some(rest) => match matching_delim(rest, b'>') {
                Some(close) => split_top_level(&rest[..close], b',')
                    .into_iter()
                    .map(|a| self.parse_checked(a))
                    .collect(),
                None => Vec::new(),
            },
            None => Vec::new(),
        };
        self.checked_named(head, args).unwrap_or(Ty::Unknown)
    }

    /// Resolves a named type `head` from a checked type string with type arguments `args`: the
    /// buffer's type parameter of that name in scope, else the declaration the buffer names by
    /// it, else std's item of that name, else a built-in or prelude type.
    fn checked_named(&self, head: &str, args: Vec<Ty<'u>>) -> Option<Ty<'u>> {
        let units: &'u [Unit<'a>] = self.units;
        if let Some((_, param)) = self.env.params.iter().find(|(p, _)| *p == head) {
            return Some(param.clone());
        }
        let path: Vec<&str> = head.split("::").collect();
        let named = |i: usize, n: &'u Node, args: Vec<Ty<'u>>| {
            let name = decl::name(n, units[i].src())?;
            Some(self.filled(Decl::Item(i, n), name, args))
        };
        match self.resolve(0, &path)? {
            Decl::Item(i, n) => named(i, n, args),
            Decl::Builtin => {
                let name = path[path.len() - 1];
                let std = stdlib::module_of(name)
                    .and_then(|m| self.module(0, &[stdlib::NAME, m]))
                    .and_then(|i| Some((i, units[i].items(name).find(|n| is_type(n))?)));
                match std {
                    Some((i, n)) => named(i, n, args),
                    None => {
                        Some(self.filled(Decl::Builtin, completion::static_type_name(name)?, args))
                    }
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
        #[cfg(test)]
        TYPED.with(|k| k.set(k.get() + 1));
        if depth == DEPTH {
            self.cut.set(true);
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
                self.method_call(&recv, name, &args(), deeper)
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
            K::ExprBorrow => {
                let mutable = n.tokens().any(|t| matches!(t.text(src), "mut" | "out"));
                Some(Ty::Ref {
                    mutable,
                    to: Box::new(self.typed(first()?, deeper)?),
                })
            }
            K::ExprUnary => {
                let op = n.tokens().next()?.kind;
                let inner = self.typed(first()?, deeper)?;
                match op {
                    TokenKind::Sym(Sym::Star) => inner.peel_one(),
                    TokenKind::Sym(Sym::Minus | Sym::Bang) => Some(inner),
                    _ => None,
                }
            }
            K::ExprArray | K::ExprArrayList => {
                let elem = first()
                    .and_then(|e| self.typed(e, deeper))
                    .unwrap_or(Ty::Unknown);
                Some(Ty::Array(Box::new(elem)))
            }
            K::ExprIndex => {
                let base = self.typed(first()?, deeper)?;
                let arg = n.child_node(K::IndexArg)?;
                let range = arg.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDot));
                self.index_type(&base, range)
            }
            K::ExprRange => {
                let inclusive = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDotEq));
                let name = if inclusive { "RangeInclusive" } else { "Range" };
                let elem = n
                    .child_nodes()
                    .find_map(|e| self.typed(e, deeper))
                    .unwrap_or(Ty::Unknown);
                let i = self.module(0, &[stdlib::NAME, "iter"])?;
                let decl = self.units[i].items(name).find(|n| is_type(n))?;
                Some(self.filled(Decl::Item(i, decl), name, vec![elem]))
            }
            _ => None,
        }
    }

    /// The type of indexing `base` by a range (`base[lo..hi]`) or an element (`base[i]`).
    fn index_type(&self, base: &Ty<'u>, range: bool) -> Option<Ty<'u>> {
        if range {
            match base.deref() {
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Bytes",
                    ..
                } => Some(Ty::builtin("Bytes", Vec::new())),
                Ty::Array(elem) if elem.is_u8() => Some(Ty::builtin("Bytes", Vec::new())),
                Ty::Array(elem) => Some(Ty::builtin("Slice", vec![(**elem).clone()])),
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Slice",
                    args,
                } => Some(Ty::builtin("Slice", args.clone())),
                Ty::Named { decl, name, args } if self.is_std_buf(*decl, name) => {
                    Some(Ty::builtin("Slice", args.clone()))
                }
                _ => None,
            }
        } else {
            match base.deref() {
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Bytes",
                    ..
                } => Some(Ty::builtin("u8", Vec::new())),
                Ty::Array(elem) => (**elem).clone().known(),
                Ty::Named {
                    decl: Decl::Builtin,
                    name: "Slice",
                    args,
                } => args.first().cloned().and_then(Ty::known),
                Ty::Named { decl, name, args } if self.is_std_buf(*decl, name) => {
                    args.first().cloned().and_then(Ty::known)
                }
                _ => None,
            }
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
            Some(Binder::Init(lo, hi)) => {
                if let Some((ty, cut_at)) = self.inits.borrow().get(&(lo, hi))
                    && cut_at.is_none_or(|d| depth >= d)
                {
                    if cut_at.is_some() {
                        self.cut.set(true);
                    }
                    return ty.clone();
                }
                let init = node_at(self.root, lo, hi)?;
                let outer = self.cut.replace(false);
                let ty = self.typed(init, depth);
                let cut = self.cut.get();
                self.cut.set(outer || cut);
                let cut_at = cut.then_some(depth);
                self.inits
                    .borrow_mut()
                    .insert((lo, hi), (ty.clone(), cut_at));
                ty
            }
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
            return self.call(i, f, Owner::Free, None, args, depth);
        }
        if let [owner @ .., name] = path
            && !owner.is_empty()
            && let Some(ty) = self.path_type(owner)
            && let Some((i, m, declared)) = self.assoc_fn(&ty, name)
        {
            let self_ty = matches!(declared, Owner::Trait(..)).then_some(ty);
            return self.call(i, m, declared, self_ty, args, depth);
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

    /// `checked_ty` reads each form `surface_fmt` writes for a user expression's type (the text
    /// `query::editor_type` hands completion) as the type it is, or `None` where completion
    /// falls back to the declarations: nothing else pins the string route against that format.
    #[test]
    fn checked_ty_reads_what_the_check_writes() {
        use crate::syntax::{
            self as sx, Count, DynHolds, FactTerm, FnTy, IntTy, Len, Mutability, OriginPath,
            SurfaceTy, SurfaceTyPartial,
        };
        let src = "use std::buf::{Buf};\nstruct Point { x: Int }\nstruct Pair<A> { a: A }\nfn f<T>(v: Buf<T>) {\n    v\n}\n";
        let (root, _) = crate::surface::parse::parse(FileId::ENTRY, src);
        let units = units::units(None, root, src, None);
        let uses = units::uses(units[0].root(), src);
        let scope = scope(
            units[0].root(),
            src,
            src.rfind("v\n").expect("the body") as u32,
        );
        let typer = Typer::new(None, &units, &uses, &scope);
        let named = |n: &str, args: Vec<sx::Ty>| sx::Ty::Named(n.into(), None, args);
        let int = || sx::Ty::Int;
        let u8_ = || sx::Ty::Fixed(IntTy::U8);
        let point = || named("Point", vec![]);
        let term = |p: &str| FactTerm {
            path: vec![p.to_string()],
            offset: 0,
            consts: vec![],
        };
        let window = OriginPath {
            path: vec!["self".to_string()],
            range: Some((term("lo"), term("hi"))),
        };
        let field = OriginPath {
            path: vec!["v".to_string(), "data".to_string()],
            range: None,
        };
        let borrow = |m: Mutability, t: sx::Ty, os: Option<Vec<OriginPath>>| {
            sx::Ty::Borrow(m, Box::new(t), os)
        };
        let slice = |t: sx::Ty| sx::Ty::Slice("_".to_string(), Box::new(t));
        let fn_ty = || FnTy {
            rparams: vec![],
            caps: vec![],
            params: vec![int()],
            ret: sx::Ty::Bool,
            limit: None,
            portable: false,
        };
        let two_params = || FnTy {
            params: vec![int(), sx::Ty::Bool],
            ..fn_ty()
        };
        let opt = |t: sx::Ty| named("Option", vec![t]);
        let cases: Vec<(sx::Ty, Option<&str>)> = vec![
            (point(), Some("Point")),
            (named("Pair", vec![int()]), Some("Pair<Int>")),
            (
                sx::Ty::Named("Pair".into(), Some("r".into()), vec![point()]),
                Some("Pair<Point>"),
            ),
            (named("Buf", vec![u8_()]), Some("Buf<u8>")),
            (
                sx::Ty::Boxed("r".to_string(), Box::new(point())),
                Some("Box<Point>"),
            ),
            (borrow(Mutability::Shared, point(), None), Some("&Point")),
            (borrow(Mutability::Mut, point(), None), Some("&mut Point")),
            (
                borrow(Mutability::Shared, slice(int()), Some(vec![window.clone()])),
                Some("&Slice<Int>"),
            ),
            (
                borrow(
                    Mutability::Mut,
                    slice(int()),
                    Some(vec![window, field.clone()]),
                ),
                Some("&mut Slice<Int>"),
            ),
            (
                borrow(
                    Mutability::Mut,
                    named("Buf", vec![u8_()]),
                    Some(vec![field]),
                ),
                Some("&mut Buf<u8>"),
            ),
            (
                sx::Ty::Slice("r".to_string(), Box::new(point())),
                Some("Slice<Point>"),
            ),
            (
                sx::Ty::Rc(Count::Plain, "_".to_string(), Box::new(point())),
                Some("Rc<Point>"),
            ),
            (
                sx::Ty::Rc(Count::Atomic, "r".to_string(), Box::new(point())),
                Some("Arc<Point>"),
            ),
            (
                borrow(Mutability::Shared, sx::Ty::Bytes(None), None),
                Some("&[u8]"),
            ),
            (sx::Ty::Bytes(Some(Len::Lit(4))), Some("[u8; _]")),
            (
                sx::Ty::Array(Len::Lit(3), Box::new(int())),
                Some("[Int; _]"),
            ),
            (
                sx::Ty::Array(Len::Const("N".into(), Some(2)), Box::new(point())),
                Some("[Point; _]"),
            ),
            (
                opt(named("Result", vec![point(), sx::Ty::Str])),
                Some("Option<Result<Point, Str>>"),
            ),
            (
                opt(borrow(Mutability::Shared, point(), None)),
                Some("Option<&Point>"),
            ),
            (sx::Ty::Fn(Box::new(fn_ty())), None),
            (
                sx::Ty::Dyn(
                    "_".to_string(),
                    Mutability::Shared,
                    DynHolds::Owned,
                    Box::new(fn_ty()),
                ),
                None,
            ),
            (sx::Ty::Param("T".to_string()), Some("T")),
            (
                named("Buf", vec![sx::Ty::Param("T".to_string())]),
                Some("Buf<T>"),
            ),
            (
                sx::Ty::Named("Pair".into(), Some("__r1".into()), vec![int()]),
                Some("Pair<Int>"),
            ),
            (
                named(
                    "Result",
                    vec![sx::Ty::Fn(Box::new(two_params())), sx::Ty::Str],
                ),
                Some("Result<_, Str>"),
            ),
            (
                opt(sx::Ty::Dyn(
                    "r".to_string(),
                    Mutability::Mut,
                    DynHolds::Borrows,
                    Box::new(fn_ty()),
                )),
                Some("Option<Box<_>>"),
            ),
            (sx::Ty::Unit, Some("Unit")),
            (sx::Ty::Never, None),
        ];
        let partial = [
            (sx::Ty::Error, None),
            (named("Buf", vec![sx::Ty::Error]), Some("Buf<_>")),
            (
                opt(named("Pair", vec![sx::Ty::Error])),
                Some("Option<Pair<_>>"),
            ),
        ];
        let texts = (cases.iter()).map(|(ty, want)| (SurfaceTy(ty).to_string(), *want));
        let partial_texts =
            (partial.iter()).map(|(ty, want)| (SurfaceTyPartial(ty).to_string(), *want));
        let wrong: Vec<String> = (texts.chain(partial_texts))
            .filter_map(|(text, want)| {
                let got = typer.checked_ty(&text).map(|t| t.to_string());
                (got.as_deref() != want).then(|| format!("{text}: {got:?}, want {want:?}"))
            })
            .collect();
        assert!(wrong.is_empty(), "{wrong:#?}");
        // A buffer's type parameter is its `Param`, never a declaration's of that name.
        assert!(matches!(typer.checked_ty("T"), Some(Ty::Param("T"))));
        let buf = typer.checked_ty("Buf<u8>");
        assert!(
            matches!(
                &buf,
                Some(Ty::Named {
                    decl: Decl::Item(..),
                    ..
                })
            ),
            "{buf:?}"
        );
    }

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
            (
                "struct S {}\nfn g<T>(p: T) -> T {\n    p\n}\nfn main() {\n    let s: S;\n    let r = g(&out s);\n}\n",
                "g(&out s)",
                "&mut S",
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

    /// Each local of a chain passes the one before twice to a generic call: each initializer is
    /// typed once and the second argument not at all once the first fixed `T`, so the expressions
    /// typed grow linearly with the chain (they grew as 2^n), past where `DEPTH` cuts it too.
    #[test]
    fn a_chain_of_generic_calls_types_each_link_once() {
        let typed = |head: &str, call: &str, n: usize| {
            let mut src = format!("struct W<T> {{ v: T }}\n{head}fn f(a0: W<Int>) {{\n");
            for k in 1..=n {
                src.push_str(&format!("    let a{k} = {call}(a{}, a{});\n", k - 1, k - 1));
            }
            let last = format!("a{n}");
            src.push_str(&format!("    {last}\n}}\n"));
            let (root, _) = crate::surface::parse::parse(FileId::ENTRY, &src);
            let lo = src.rfind(&last).expect("the tail") as u32;
            TYPED.with(|k| k.set(0));
            let shown = init_type(None, root, &src, lo, lo + last.len() as u32);
            (TYPED.with(Cell::get), shown)
        };
        let forms = [
            (
                "impl<T> W<T> {\n    fn pair(a: W<T>, b: W<T>) -> W<T> { todo }\n}\n",
                "W::pair",
            ),
            ("fn pair<T>(a: W<T>, b: W<T>) -> W<T> { todo }\n", "pair"),
        ];
        for (head, call) in forms {
            let (short, shown) = typed(head, call, 8);
            assert_eq!(shown.as_deref(), Some("W<Int>"), "{call}");
            let (long, _) = typed(head, call, 16);
            assert!(
                short <= 3 * 8 + 2 && long <= 3 * 16 + 2,
                "{call}: {short}, {long}"
            );
        }
    }

    /// For every `pub fn` of each row's module, what completion reads off its first parameter as
    /// written is what the lowering's `RouteKind::takes` reads off its lowered signature: whether
    /// the row takes it, and as what borrow.
    #[test]
    fn a_routed_first_parameter_reads_as_the_lowering_reads_it() {
        let src = "use std::slice;\nuse std::bytes;\nuse std::iter;\nfn main() {}\n";
        let every_item = crate::surface::LoadOptions {
            std: crate::surface::StdLoad::Named,
            ..Default::default()
        };
        let an = Analysis::load("t.weir", src, &crate::surface::NoFiles, every_item);
        let index = an.unchecked_index().expect("the program resolves");
        let (root, _) = crate::surface::parse::parse(FileId::ENTRY, src);
        let units = units::units(None, root, src, None);
        for route in &ROUTES {
            let u = (units.iter())
                .find(|u| u.origin == Origin::Std(route.module))
                .expect("the row's module");
            let mut taken = 0;
            for f in (u.root().child_nodes_of(K::Fn)).filter(|f| u.visible(f)) {
                let name = decl::name(f, u.src()).expect("a name");
                let lowered = (index.fn_decl(&format!("{name}__std__{}", route.module)))
                    .unwrap_or_else(|| panic!("std::{}::{name} is loaded", route.module));
                let takes = (lowered.params.first()).and_then(|p| route.kind.takes(&p.ty));
                let read = routed_param(route.kind, u.src(), f).map(|(m, _)| m);
                assert_eq!(read, takes, "std::{}::{name}", route.module);
                taken += usize::from(takes.is_some());
            }
            assert!(taken > 2, "std::{} routes {taken}", route.module);
        }
    }

    /// `ViewMethod` names exactly the methods the lowering takes before any routed lookup.
    #[test]
    fn view_methods_are_the_lowerings() {
        assert_eq!(
            ViewMethod::ALL.map(ViewMethod::name),
            crate::surface::VIEW_METHODS
        );
    }

    /// A routed call types its later arguments only while a type parameter is open: the
    /// receiver fixes `T` of `binary_search_by_key` and `&k` fixes `K`, so `key`, however
    /// deep, is never typed.
    #[test]
    fn a_routed_call_types_no_argument_once_its_parameters_are_fixed() {
        let deep = format!("{}k{}", "(".repeat(16), ")".repeat(16));
        let src = format!(
            "fn f(s: &[Int], k: Int) {{\n    let r = s.binary_search_by_key(&k, {deep});\n}}\n"
        );
        let init = format!("s.binary_search_by_key(&k, {deep})");
        let (root, _) = crate::surface::parse::parse(FileId::ENTRY, &src);
        let lo = src.find(&init).expect("the initializer") as u32;
        TYPED.with(|k| k.set(0));
        let shown = init_type(None, root, &src, lo, lo + init.len() as u32);
        assert_eq!(shown.as_deref(), Some("Result<usize, usize>"));
        let typed = TYPED.with(Cell::get);
        assert!(typed <= 6, "{typed}");
    }
}
