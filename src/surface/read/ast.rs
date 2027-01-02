//! The surface AST (docs/surface.md §3–§5): a typed view of one file's lossless tree, built by
//! `parse::build`, read by `lower`. Every span is absolute in its file: `Span { file:
//! FileId::User(k), item: ItemId::FILE, lo, hi }` with `lo..hi` the construct's bytes.

use crate::syntax::{
    Abi, BoundDecl, Builtin, CapArg, Count, Destr, Edges, FactOp, FactTerm, FileId, FloatTy,
    GroundSpec, InlineHint, IntTy, Kind, Sign, Span,
};

named_enum! {
    /// An attribute, `#[name …]`, before an item or a member (surface.md §3), each kind at most
    /// once; `weir fmt` writes several in this order.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub enum ItemAttr {
        /// `#[test]`: a root of `weir test` (S-Test).
        Test => "test",
        /// `#[builtin]`: a compiler built-in's declaration in std.
        Builtin => "builtin",
        /// `#[on_abort = f]`: a linear struct's canonical abort consumer.
        OnAbort => "on_abort",
        /// `#[inline]`, `#[inline(always)]` or `#[inline(never)]`: a hint native code alone reads
        /// (S-Inline).
        Inline => "inline",
        /// `#[cold]`: the hint `InlineHint::Cold`.
        Cold => "cold",
        /// `#[thread_local]`: a `static` each thread has its own of (W-Static).
        ThreadLocal => "thread_local",
    }
}

/// An inline hint as written: its form and the attribute's span.
pub type Hint = Option<(InlineHint, Span)>;

impl ItemAttr {
    /// Whether it writes an `InlineHint`.
    pub fn is_hint(self) -> bool {
        matches!(self, ItemAttr::Inline | ItemAttr::Cold)
    }
}

/// A name as written, with its span.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

/// A comparison of two fact terms (surface.md §2 `fact`), each split once, at the parse, into
/// what it reads and a constant part.
#[derive(Clone, Debug, PartialEq)]
pub struct Fact {
    pub lhs: Term,
    pub op: FactOp,
    pub rhs: Term,
    pub span: Span,
}

/// A fact term: an optional place, plus an integer and signed `const`s, in written order.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Term {
    pub place: Option<Place>,
    pub offset: i128,
    pub consts: Vec<(Sign, TermConst)>,
}

/// An operand of a fact term's constant part.
#[derive(Clone, Debug, PartialEq)]
pub enum TermConst {
    /// A `const` by its path as written: `N`, `m::N`, `S::N`.
    Named(Vec<Ident>),
    /// The `fact__k` any other operand elaborates to (surface.md §10), at the operand.
    Lifted(Ident),
    /// A name no constant may read where it stands: a name the clause binds, added a second
    /// time or subtracted (`i + j`, `N - i`), or a type parameter (`T::N`).
    Unreachable(Ident),
}

/// What a fact term reads: a root, then fields (`v.len`, `p.0` as `_0`).
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub root: PlaceRoot,
    pub fields: Vec<Ident>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PlaceRoot {
    /// A parameter or `self`; in an `invariant`, a field.
    Value(Ident),
    /// `result`, in `ensures`.
    Result(Span),
    /// A name the chain's guard binds; `fields` are those read after it.
    Payload(Ident),
}

/// One comma-separated item of `ensures`: `[V(pat) =>] fact { && fact }`.
#[derive(Clone, Debug, PartialEq)]
pub struct EnsureChain {
    /// `V(pat)` as written.
    pub guard: Option<Pattern>,
    pub facts: Vec<Fact>,
}

/// One parsed file: a module (surface.md §11).
#[derive(Clone, Debug, PartialEq)]
pub struct File {
    pub file: FileId,
    pub uses: Vec<Use>,
    pub items: Vec<Item>,
    /// Whether its items' bodies were built: `Skip` for a std file whose program declares only
    /// what it reaches (§11 "What a program declares of std"), whose items hold their
    /// declarations, each body empty, until the reach builds the ones it takes.
    pub bodies: Bodies,
    /// The `S-Inline` errors of its inline hints, each at its attribute: a hint where native
    /// code compiles no call, a second one, an unknown form. Lowering reports them.
    pub refused: Vec<super::super::SurfaceError>,
}

/// How a parse reads the bodies of its items (a function's, a method's, a clause's, a
/// `finally`'s, a drop glue's, an extern's model): parsed, or kept as unparsed tokens
/// (`cst::SyntaxKind::Skipped`), which the builder makes an empty block of.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Bodies {
    #[default]
    Parse,
    Skip,
}

/// `use a::b;` (`names: Module(None)`), `use a::b as m;` (`Module(Some(m))`), `use a::b::c;`
/// and `use a::b::c as d;` (`One`), `use a::b::{c, d as e};` (`List`): `path` is the module
/// path (`a::b`).
#[derive(Clone, Debug, PartialEq)]
pub struct Use {
    pub path: Vec<Ident>,
    pub names: UseNames,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum UseNames {
    /// The module, bound by its last segment or by the alias after `as`.
    Module(Option<Ident>),
    One(UseName),
    List(Vec<UseName>),
}

/// One item a `use` imports: its name in its module, and the alias after `as` that binds it
/// instead (reference.md §8.1).
#[derive(Clone, Debug, PartialEq)]
pub struct UseName {
    pub name: Ident,
    pub alias: Option<Ident>,
}

impl UseName {
    /// The name the import binds: its alias, else its own.
    pub fn bound(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.name)
    }
}

/// An item named where only an item can be (a row, a bound, `for`, an effect's parents, a
/// bound's `names`): `name`, or `m::name`, `a::b::name` through a module the file `use`s.
#[derive(Clone, Debug, PartialEq)]
pub struct QualName {
    /// The module segments before the item's name; empty when it is written bare.
    pub module: Vec<Ident>,
    pub name: Ident,
}

impl QualName {
    pub fn bare(name: Ident) -> Self {
        QualName {
            module: Vec::new(),
            name,
        }
    }

    /// From its first segment to its name.
    pub fn span(&self) -> Span {
        match self.module.first() {
            Some(first) => Span {
                hi: self.name.span.hi,
                ..first.span
            },
            None => self.name.span,
        }
    }
}

impl std::fmt::Display for QualName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for m in &self.module {
            write!(f, "{}::", m.name)?;
        }
        f.write_str(&self.name.name)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub public: bool,
    /// `#[test]` before the item (systems.md §13.1, S-Test): where it is written.
    pub test: Option<Span>,
    pub kind: ItemKind,
    /// From `pub` (or the item keyword, or an attribute's `#[`) to the closing `}` or `;`; a
    /// leading inline hint is outside it, as Core W's is.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Effect(Effect),
    Limit(Limit),
    Row(RowItem),
    Struct(Struct),
    Enum(Enum),
    Fn(Fn),
    Extern(Extern),
    Handler(Handler),
    Trait(Trait),
    Impl(Impl),
    Const(Const),
    Builtin(BuiltinDecl),
}

/// `#[builtin] pub fn name(…) -> R with Row;` or `#[builtin] pub type Name<…>;` in std, or a
/// `#[builtin]` method of an inherent `impl` (surface.md §3 "Built-in declarations"): the home,
/// documentation and signature of a compiler built-in, whose own rule types its calls. It lowers
/// to no Core W; a function's binds its name in its module.
#[derive(Clone, Debug, PartialEq)]
pub struct BuiltinDecl {
    pub name: Ident,
    pub form: BuiltinForm,
    /// The `#[builtin]` attribute.
    pub attr: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinForm {
    /// A function or method, with its value parameters, the receiver not counted.
    Fn {
        recv: bool,
        params: usize,
    },
    Type,
    /// A prelude effect, with its ops.
    Effect,
    /// A prelude handler's head, `handler H for E;`.
    Handler,
}

/// `[pub] const NAME: ty = init;` (surface.md §3): a compile-time value; also an associated
/// const of an `impl` (§10).
#[derive(Clone, Debug, PartialEq)]
pub struct Const {
    pub name: Ident,
    /// As written; `None` for a fact's lifted `const` (`LiftedFrom::Fact`), whose type its
    /// initialiser's is.
    pub ty: Option<Ty>,
    pub init: Expr,
    /// Through the `;`.
    pub span: Span,
    /// For a `const` named by elaboration, no name the program writes: what it was.
    pub lifted: Option<Lifted>,
}

/// A `const` elaboration names: one it adds to the file's module for an expression written in
/// place, which is read at module scope (surface.md §10), a `const _` (§3), or a `const` of a
/// block (§5). No expression outside its block names it, only a block's is reported unused, and
/// `weir interface` lists none.
#[derive(Clone, Debug, PartialEq)]
pub struct Lifted {
    /// The expression as written (`_` for a `const _`, a block's `const`'s name), which messages
    /// show for its name.
    pub shown: String,
    pub from: LiftedFrom,
}

#[derive(Clone, Debug, PartialEq)]
pub enum LiftedFrom {
    /// `len__k: usize`: a `[T; e]` or `[x; e]` whose `e` is neither a literal nor a `const`
    /// path.
    Len,
    /// `fact__k`, of its initialiser's integer type: an operand of a fact term's constant part
    /// that is neither a literal nor a `const` path. `unreachable` are the spans in it of names
    /// module scope cannot read that the clause or the item binds (`a` of `a * N`, `T` of
    /// `T::N * 2`), where an `S-Name` says why.
    Fact { unreachable: Vec<Span> },
    /// `check__k`: a `const _`, a compile-time check (`build::item`'s `const_decl`).
    Check,
    /// `default__S__0f`, of the field's type: struct `S`'s field `f` written `f: τ = e`.
    Default,
    /// `N__kb`: a `const N` among a block's statements, which the names it is in scope of are
    /// written as (`Builder::const_name`).
    Block,
}

/// `effect Name<tparams> [: Parent (+ Parent)*] [default battr+] { ops }`.
#[derive(Clone, Debug, PartialEq)]
pub struct Effect {
    pub name: Ident,
    pub tparams: Vec<TParam>,
    /// `effect E : P + Q`: the effects `E` includes, in written order (surface.md §3, design
    /// decision 52).
    pub parents: Vec<QualName>,
    /// `default battr+`: the policy attributes a bare capability atom of `E` takes (surface.md
    /// §3); its `span` covers `default` and the attributes.
    pub default: Option<BoundDecl>,
    pub ops: Vec<Op>,
}

/// The six bound attributes an effect's `default` writes, its receiver (`shared`, `portable`),
/// migration (`any`, `migrates`) and dispatch (`local`, `cross`): an atom that writes one of
/// them takes exactly what it writes for the three components (surface.md §3).
pub const POLICY_ATTRS: [&str; 6] = ["shared", "portable", "any", "migrates", "local", "cross"];

/// Whether `b` writes one of `POLICY_ATTRS`.
pub fn writes_policy(b: &BoundDecl) -> bool {
    let attr = |w: &str| POLICY_ATTRS.contains(&w);
    b.attrs.iter().any(|a| attr(a.keyword())) || b.opt_in.iter().any(|o| attr(o.keyword()))
}

/// `[kind] fn name(params) [-> ty] [ensures A, …];`
#[derive(Clone, Debug, PartialEq)]
pub struct Op {
    pub kind: Option<(Kind, Span)>,
    pub name: Ident,
    pub params: Vec<OpParam>,
    pub ret: Option<Ty>,
    /// `ensures A, B, …`, the result facts each handler's clause owes (R-EnsureFact).
    pub ensures: Vec<EnsureChain>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OpParam {
    pub name: Ident,
    pub held: bool,
    /// `name: held(g) fn()`: the op's parameter `g: &Group` whose group the task joins (core.md
    /// R-Held clause 11); `None` for a plain `held` one and any other parameter.
    pub group: Option<Ident>,
    /// `name: keep &T`: a borrow parameter its clause may store past the perform (R-HandOut).
    pub keep: bool,
    pub ty: Ty,
    pub span: Span,
}

/// `limit name = BEXPR;` (effect-bounds.md §4.2).
#[derive(Clone, Debug, PartialEq)]
pub struct Limit {
    pub name: Ident,
    pub expr: BoundExpr,
}

/// `row Name = atoms;`: a name a `with` row may write for them (surface.md §3 "Named rows").
#[derive(Clone, Debug, PartialEq)]
pub struct RowItem {
    pub name: Ident,
    pub atoms: Vec<RowAtom>,
}

/// `within BEXPR` written before an item's row: a function's limit, refused at every other site.
#[derive(Clone, Debug, PartialEq)]
pub struct Within {
    /// The `within` keyword.
    pub at: Span,
    pub expr: BoundExpr,
}

/// A bound expression as written (`limit N = B;`, `fn(…) -> T within B`, `within B { … }`): terms
/// joined by `+`, which meets them.
#[derive(Clone, Debug, PartialEq)]
pub struct BoundExpr {
    pub terms: Vec<BoundTerm>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum BoundTerm {
    /// A `limit` item's name.
    Named(QualName),
    /// Written components, at least one; an omitted one is unconstrained.
    Parts {
        names: Option<BoundNames>,
        ground: Option<GroundSpec>,
        edges: Option<Edges>,
    },
}

/// `names any`, `names only {E, …}` or `names except {E, …}`: effects as named.
#[derive(Clone, Debug, PartialEq)]
pub enum BoundNames {
    Any,
    Only(Vec<QualName>),
    Except(Vec<QualName>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Attr {
    Forget,
    Destruct,
    Linear,
    Fix,
    Affine,
    Copy,
}

impl Attr {
    /// The attribute a `struct` or `enum` declaration writes as `name`.
    pub fn from_name(name: &str) -> Option<Attr> {
        Some(match name {
            "forget" => Attr::Forget,
            "destruct" => Attr::Destruct,
            "linear" => Attr::Linear,
            "fix" => Attr::Fix,
            "affine" => Attr::Affine,
            "copy" => Attr::Copy,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Struct {
    /// `export "C"`.
    pub exported: bool,
    /// `#[on_abort = name]`.
    pub on_abort: Option<Ident>,
    pub name: Ident,
    pub tparams: Vec<TParam>,
    pub attrs: Vec<(Attr, Span)>,
    pub fields: Vec<Param>,
    pub drop: Option<DropGlue>,
    /// `invariant A, B, …` (R-Invariant): atoms over the fields, assumed by every reader and
    /// proved by every writer; empty when there is no clause.
    pub invariant: Vec<Fact>,
    /// `unsafe portable(T, …)` (U3): the type parameters named, and where the attribute is.
    pub unsafe_portable: Option<(Vec<Ident>, Span)>,
    /// `align(N)` (systems.md §19).
    pub align: Option<crate::syntax::Align>,
}

/// `drop [within B] [with row] { … }`.
#[derive(Clone, Debug, PartialEq)]
pub struct DropGlue {
    /// Refused in lowering: drop glue takes no limit.
    pub within: Option<Within>,
    pub row: Vec<RowAtom>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Enum {
    /// `export "C"`.
    pub exported: bool,
    pub name: Ident,
    pub tparams: Vec<TParam>,
    pub attrs: Vec<(Attr, Span)>,
    pub variants: Vec<Variant>,
    /// `align(N)` (systems.md §19).
    pub align: Option<crate::syntax::Align>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub name: Ident,
    pub payload: Payload,
    /// `from V(X)`: `?` on a `Result<_, X>` wraps its error by this variant (surface.md §3).
    pub converts: bool,
    pub span: Span,
}

/// What a variant holds, in declared order.
#[derive(Clone, Debug, PartialEq)]
pub enum Payload {
    /// `V` or `V(A, B)`.
    Positional(Vec<Ty>),
    /// `V { f: A, g: B = e }`: one field or more.
    Named(Vec<Param>),
}

/// A function, or a method of an `impl` (then `recv` may be set).
#[derive(Clone, Debug, PartialEq)]
pub struct Fn {
    /// `const fn` (R-Comptime clause 8).
    pub evaluable: crate::syntax::Evaluable,
    /// `unsafe fn` (R-UnsafeScope clause 12).
    pub is_unsafe: bool,
    /// `export "C" fn`: its C symbol, its name where `link` gives none (W-Export).
    pub export: Option<String>,
    pub name: Ident,
    pub tparams: Vec<TParam>,
    pub recv: Option<Recv>,
    pub params: Vec<Param>,
    pub ret: Option<Ty>,
    /// Its return type ends in a `fn` type written without parentheses, which takes a `within`
    /// after it, so a fix giving the function a limit parenthesises the type.
    pub ret_ends_fn: bool,
    /// `within B` before the row: the function's limit (refused on a trait impl's method).
    pub limit: Option<Within>,
    pub row: Vec<RowAtom>,
    /// `requires A, B, …`, the entry facts.
    pub requires: Vec<Fact>,
    /// `ensures A, B, …`, the result facts (R-EnsureFact).
    pub ensures: Vec<EnsureChain>,
    /// `where X::A: bounds, …`: bounds on associated types, or `X: bounds` on a type parameter
    /// (surface.md §10).
    pub wheres: Vec<WherePred>,
    pub body: Block,
    /// Its inline hint, carried to the Core W `fn` or clause it lowers to.
    pub inline: Hint,
}

/// `owner::name: bounds` of a `where`: `owner` is `Self` or a type parameter; `owner: bounds`
/// (no `name`) bounds the type parameter itself.
#[derive(Clone, Debug, PartialEq)]
pub struct WherePred {
    pub owner: Ident,
    pub name: Option<Ident>,
    pub bounds: Vec<TBound>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecvKind {
    /// `self`
    Value,
    /// `&self`
    Shared,
    /// `&mut self`
    Mut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recv {
    pub kind: RecvKind,
    pub span: Span,
}

/// `name: ty`; `ty` is `None` only for a closure parameter written without a type.
#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
    pub ty: Option<Ty>,
    /// `true` for `name: &out ty` (a fn parameter the callee must initialise); `ty` is then `&mut T`.
    pub out: bool,
    /// `mut name: ty`: a handler field its clauses and `finally` may write (R-SharedState).
    pub mutable: bool,
    /// `pub name: ty`: a struct field visible outside the struct's module (surface.md §11).
    pub public: bool,
    /// `name: ty = e`: a struct field's default, the name of the `const` `e` is lifted to
    /// (`LiftedFrom::Default`), which a literal not giving the field reads (surface.md §3).
    pub default: Option<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Extern {
    pub abi: Abi,
    pub name: Ident,
    pub params: Vec<Param>,
    pub ret: Option<Ty>,
    /// `with { atom, … }`; `None` is the top row, or `{}` under a bare `link`.
    pub row: Option<Vec<QualName>>,
    /// `link "sym"`: the C symbol native code calls (W-Link); with no row written the row is
    /// `{}`.
    pub link: Option<String>,
    /// `link *p`: the call is of the C function at `p`, its first parameter (W-Link clause 7).
    pub through: Option<Ident>,
    /// Of a `static`, which has no parameters, row or model: `ret` is what it holds.
    pub storage: Option<Storage>,
    /// The model; `None` (`;`) only after `link`: an authority extern, whose model is its
    /// effect's `model` handler (W-Link clause 2).
    pub body: Option<Block>,
}

/// How a `static` is stored (W-Static).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Storage {
    /// `#[thread_local]`.
    pub thread: bool,
    /// `extern static`: C defines it.
    pub external: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum HandlerAttr {
    Shared,
    Strict,
    Cross,
    Fix,
    Destruct,
    /// The foreign effect's linked handler, which only the root installs (W-Root clause 6).
    Link,
    /// The foreign effect's model, which the interpreter's root installs (W-Root clause 6).
    Model,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Handler {
    pub name: Ident,
    pub tparams: Vec<TParam>,
    /// `handler H<E: effect>`: the effect parameter of an effect-generic handler (surface.md
    /// §3), which its one clause `_` handles every op of.
    pub effect_param: Option<Box<Ident>>,
    /// Instance state: `handler H(q: Q) …`.
    pub fields: Vec<Param>,
    pub effect: QualName,
    pub effect_args: Vec<Ty>,
    /// `for Alloc in c`: the capability whose region an `Alloc`/`Free` handler serves.
    pub serves: Option<Ident>,
    /// `-> T` after the effect: the answer type of every `with` of the handler.
    pub answer: Option<Ty>,
    /// Refused in lowering: a handler takes no limit.
    pub within: Option<Within>,
    pub row: Vec<RowAtom>,
    pub attrs: Vec<(HandlerAttr, Span)>,
    /// Where an attribute is added (the `shared` fix): after the last attribute, else before `for`.
    pub attr_at: AttrAt,
    pub clauses: Vec<Clause>,
    pub finally: Option<Finally>,
    pub forward: Option<Box<Forward>>,
}

/// `..c`: each op the handler writes no clause for is performed on capability `c` of its row.
#[derive(Clone, Debug, PartialEq)]
pub struct Forward {
    /// Its name, or its effect's, a path.
    pub cap: QualName,
    /// `..c` whole.
    pub span: Span,
}

/// The point a handler attribute is inserted at.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum AttrAt {
    /// After the last written attribute (an empty span at its end): insert ` attr`.
    After(Span),
    /// Before the `for` keyword (an empty span at its start), with no `:` yet: insert `: attr `.
    BeforeFor(Span),
}

/// `[kind] fn op(params) [cont k] { … }`, or an effect-generic handler's generic clause `fn
/// _<tparams>(op: Op, args: A) -> R { … }`, the one clause that writes type parameters and a
/// result.
#[derive(Clone, Debug, PartialEq)]
pub struct Clause {
    pub kind: Option<(Kind, Span)>,
    /// Its inline hint, carried to the Core W clause (or, for the generic clause `_`, the
    /// function it elaborates to).
    pub inline: Hint,
    pub op: Ident,
    pub tparams: Vec<TParam>,
    pub params: Vec<Param>,
    pub ret: Option<Ty>,
    pub cont: Option<Ident>,
    pub body: Block,
    pub span: Span,
}

/// `finally [[c]] { … }`
#[derive(Clone, Debug, PartialEq)]
pub struct Finally {
    pub cap: Option<Ident>,
    pub body: Block,
    pub span: Span,
}

/// `trait Tr<τ̄> { type X; const N: T [= e]; fn m(…); fn p(…) { … } }`.
#[derive(Clone, Debug, PartialEq)]
pub struct Trait {
    pub name: Ident,
    pub tparams: Vec<TParam>,
    /// `type X;`: associated types, the trait's trailing effect parameters, in order.
    pub types: Vec<Ident>,
    /// `row E;`: the associated row, at most one, which the methods name as `Self::E`.
    pub rows: Vec<Ident>,
    /// `const N: T [= e];`: associated consts, receiver-less `terminates` ops.
    pub consts: Vec<TraitConst>,
    pub methods: Vec<TraitMethod>,
    /// Methods with a body: provided, generic free functions `Tr__m`.
    pub provided: Vec<Fn>,
}

/// `const N: T [= e];` in a trait.
#[derive(Clone, Debug, PartialEq)]
pub struct TraitConst {
    pub name: Ident,
    pub ty: Ty,
    /// `= e`: the value of every impl that writes no `const N`.
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TraitMethod {
    pub name: Ident,
    /// `fn m<I: Tr>(…)`: a method generic in its own types is no op of the trait's effect (Core
    /// W ops take no type parameters): each impl's is a function of its type, called on it.
    pub tparams: Vec<TParam>,
    pub recv: Option<Recv>,
    pub params: Vec<Param>,
    pub ret: Option<Ty>,
    /// Refused in lowering: a trait method takes no limit.
    pub within: Option<Within>,
    pub row: Vec<RowAtom>,
    /// `terminates`, written before the row: the method's canonical impls may not diverge.
    pub terminates: bool,
    /// `ensures A, B, …` of a required method: the result facts each impl owes (R-EnsureFact).
    pub ensures: Vec<EnsureChain>,
    pub span: Span,
}

/// `impl<σ̄> [Trait<τ̄> for] Ty { methods }`, a named generic impl `impl H<σ̄> Trait<τ̄> for Ty
/// { methods }`, or `impl<σ̄> Trait<τ̄> for Ty = H;`.
#[derive(Clone, Debug, PartialEq)]
pub struct Impl {
    /// The type parameters, written after `impl` or, for a named impl, after its name.
    pub tparams: Vec<TParam>,
    /// `H` of a named generic impl: a handler canonical for no type until an `impl … = H` names it.
    pub name: Option<Ident>,
    pub trait_: Option<(QualName, Vec<Ty>)>,
    pub ty: Ty,
    /// `= H`: the canonical impl is the named impl `H` at `ty`.
    pub alias: Option<QualName>,
    /// Each method with whether it is written `pub`.
    pub methods: Vec<(bool, Fn)>,
    /// Those of a trait impl its trait provides, which `lower::assoc::expand_impls` takes out of
    /// `methods`; empty as read.
    pub overrides: Vec<Fn>,
    /// `#[builtin]` methods (surface.md §3 "Built-in declarations"), each written `pub`.
    pub builtins: Vec<BuiltinDecl>,
    /// `type X = U;`: the associated types of a trait impl.
    pub types: Vec<(Ident, Ty)>,
    /// `[pub] const N: T = e;`: an inherent impl's associated consts, or a trait impl's (whose
    /// `pub` is ignored, as its methods' is), each with whether it is written `pub`.
    pub consts: Vec<(bool, Const)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TParam {
    pub name: Ident,
    pub kind: TParamKind,
    /// `= ty` (effects only).
    pub default: Option<Ty>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TParamKind {
    /// `r`: a lowercase name, a region
    Region,
    /// `T: b + b + …` (empty when unbounded)
    Type(Vec<TBound>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum TBound {
    Destr(Destr, Span),
    Copy(Span),
    Portable(Span),
    Fix(Span),
    /// `owned`: no value of the type holds a borrow (R-TypeBound clause 5).
    Owned(Span),
    /// `drops { atom, … }`
    Drops(Vec<QualName>, Span),
    /// A trait: `Ord`, `Ord<Int>`, `Iterator<Item = Int>` (the last field: the associated
    /// types bound, `X = U`).
    Trait(QualName, Vec<Ty>, Vec<(Ident, Ty)>),
    /// `reflect [struct] [(Tr, …)]` (R-Reflect): a struct or enum (only a struct with `struct`)
    /// whose every field type has a canonical impl of each trait.
    Reflect {
        structs_only: bool,
        traits: Vec<QualName>,
        span: Span,
    },
}

/// One atom of a `with` row: `[name:] atom [<τ̄>] [in r] bound`. A bare `atom` with nothing else
/// may also name a `limit` item; `lower` decides by resolution.
#[derive(Clone, Debug, PartialEq)]
pub struct RowAtom {
    pub name: Option<Ident>,
    pub atom: QualName,
    pub targs: Vec<Ty>,
    pub region: Option<Region>,
    /// Core W's bound grammar, verbatim (`{ op: kind }`, attributes, `row { … }`).
    pub bound: BoundDecl,
    /// `reserve E`: a capability the code need not use yet (R-UnusedCap clause 4).
    pub reserve: bool,
    pub span: Span,
    /// Its row's `with` keyword.
    pub with: Span,
    /// The spaces between it and the token ahead of it, when no line break is among them:
    /// what a fix taking the atom out of its row deletes with it.
    pub gap: Option<Span>,
    /// The comma after it.
    pub comma: Option<Span>,
    /// Where it stands for a named row's atom: which row, and the Core W effect it names there.
    pub by: Option<ByRow>,
}

/// The named row an atom comes from: its spans are the use's.
#[derive(Clone, Debug, PartialEq)]
pub struct ByRow {
    /// The Core W name of the `row` item written.
    pub row: String,
    /// The atom's effect, resolved where the atom is written.
    pub effect: String,
    /// The atom where it is written.
    pub written: Span,
}

/// A region name: `_`, `caller`, `home`, `heap`, or a binder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ty {
    pub kind: TyKind,
    pub span: Span,
}

/// The length of a `[T; N]`, or the lane count of a `Simd<T, N>`: a literal, or a `usize`
/// `const` (`N`, `m::N`).
#[derive(Clone, Debug, PartialEq)]
pub enum ByteLen {
    Lit(u64),
    Const(Vec<Ident>),
}

/// A declared origin of a borrow type (`&{v.f[i]} T`): a parameter (or `self`) and fields, and
/// optionally the element range of the buffer they name, `[i]` being `[i, i + 1)` and
/// `[lo..hi]` itself, as Core W writes it (core.md R-HandOut).
#[derive(Clone, Debug, PartialEq)]
pub struct Origin {
    pub path: Vec<Ident>,
    pub range: Option<(FactTerm, FactTerm)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TyKind {
    Unit,
    Int,
    Bool,
    /// `char`: a Unicode scalar value (R-Char).
    Char,
    Str,
    Never,
    Fixed(IntTy),
    Float(FloatTy),
    /// `[T; N]`: an inline array (R-Array); `[T]` (`None`) is the unsized view, a type only
    /// behind `&` or `&mut`.
    Array(Box<Ty>, Option<ByteLen>),
    /// `Simd<T, N>` (`mask`: `Mask<T, N>`): `N` lanes of the scalar `T` (systems.md §18.1).
    Simd {
        mask: bool,
        lane: Box<Ty>,
        lanes: ByteLen,
    },
    Waker,
    /// `Fd`: a linear OS descriptor, made by device ops (`op_listen`, `op_connect`, `op_accept`, `op_openat`).
    Fd,
    Arena,
    /// `Self` in a trait or impl.
    SelfTy,
    /// `Name`, `m::Name`, a type parameter: `path` has one segment unless qualified.
    Named {
        path: Vec<Ident>,
        args: Vec<Ty>,
        region: Option<Region>,
    },
    Box(Box<Ty>, Option<Region>),
    Ref(Box<Ty>, Option<Region>),
    Gen(Box<Ty>, Option<Region>),
    /// `Ptr<T> [in r]`: a raw pointer to `T` slots of region `r` (`_` unwritten).
    Ptr(Box<Ty>, Option<Region>),
    /// `Mem [in r]`: one storage block an `alloc` handed out (an allocator clause's, region `_`);
    /// linear, consumed by `free` (decision 653).
    Mem(Option<Region>),
    /// `&[{origins}] [mut] ty`; each origin is a path `v.f.g`, optionally an element range.
    Borrow {
        mutable: bool,
        ty: Box<Ty>,
        origins: Option<Vec<Origin>>,
    },
    /// `Rc<T> [in r]` or `Arc<T> [in r]` (decision 775).
    Rc(Count, Box<Ty>, Option<Region>),
    Atomic(Box<Ty>),
    Mutex(Box<Ty>),
    Cont(Box<Ty>, Kind),
    Queue(Box<Ty>, Kind),
    Slots(Box<Ty>, Kind),
    Tracked(Vec<Ty>),
    Pool(Vec<Ty>),
    /// `[for<r, …>] fn(τ̄) [-> τ] [within BEXPR] [portable] [with row]`
    Fn {
        rparams: Vec<Ident>,
        params: Vec<Ty>,
        ret: Option<Box<Ty>>,
        row: Vec<RowAtom>,
        limit: Option<BoundExpr>,
        /// The type's own `portable`, written before its row.
        portable: Option<Span>,
        /// A closure literal's return type ends in this type, unparenthesised: its limit slot is
        /// closed (a `within B {` after it is the closure's body).
        closed: bool,
    },
    /// `dyn Fn(τ̄) [-> τ] [with row]` (`mutable`: `dyn FnMut`): unsized, only `Box<…>`'s argument.
    DynFn {
        mutable: bool,
        params: Vec<Ty>,
        ret: Option<Box<Ty>>,
        row: Vec<RowAtom>,
        /// `+ &`: the box may hold borrows (Core W `dyn &`, R-Dyn clause 3).
        borrows: bool,
    },
    /// `(A, B, …)`: a tuple, `std::tuple`'s `TupleN` (decision 4486); one component is `(A,)`.
    Tuple(Vec<Ty>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    /// `{` to `}`.
    pub span: Span,
    /// The closing `}`.
    pub end: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    /// `let name [: ty] = init;` (`span` is the whole statement)
    Let {
        name: Ident,
        ty: Option<Ty>,
        init: Expr,
        span: Span,
    },
    /// `let pattern [: ty] = init;` for a pattern that is no name (decision 4487): the rest of
    /// the block is the one arm of a `match` on `init`. With `els`, `let pattern [: ty] = init
    /// else { … };` for any pattern (decision 4825): that block is a second arm, `_`.
    LetPat {
        pattern: Pattern,
        ty: Option<Ty>,
        init: Expr,
        els: Option<Block>,
        span: Span,
    },
    /// `e;`, or a block-like expression (`if`, `match`, `loop`, `while`, `for`, `with`, block)
    /// written without `;` that is not the block's tail.
    Expr(Expr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Deref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    WrapAdd,
    WrapSub,
    WrapMul,
    /// `+|`, `-|`, `*|`: saturating (decision 4303).
    SatAdd,
    SatSub,
    SatMul,
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    Ne,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    /// `=`
    Set,
    /// `+=`
    Add,
    /// `-=`
    Sub,
    /// `*=`
    Mul,
    /// `/=`
    Div,
    /// `%=`
    Rem,
    /// `+%=`
    WrapAdd,
    /// `-%=`
    WrapSub,
    /// `*%=`
    WrapMul,
    /// `+|=`
    SatAdd,
    /// `-|=`
    SatSub,
    /// `*|=`
    SatMul,
    /// `&=`
    BitAnd,
    /// `|=`
    BitOr,
    /// `^=`
    BitXor,
    /// `<<=`: two adjacent tokens, `<` and `<=`, as `<<` is two `<`.
    Shl,
    /// `>>=`: `>` and `>=`, adjacent.
    Shr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
}

/// The braces of a literal: the fields given, as written, and `..base`, which gives the others.
#[derive(Clone, Debug, PartialEq)]
pub struct FieldInits {
    pub fields: Vec<FieldInit>,
    pub base: Option<Box<Expr>>,
}

/// A `match` pattern (surface.md §5). A name starting with an uppercase letter is a variant, any
/// other name a binder.
#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    /// `_`
    Wildcard(Span),
    /// `x`: binds the value matched here.
    Binder(Ident),
    /// `[E::]V` or `[E::]V(p, …)`: `args` is `None` without parentheses.
    Variant {
        path: Vec<Ident>,
        args: Option<Vec<Pattern>>,
        span: Span,
    },
    /// `[m::]S { f: p, g, .. }`, a struct's or a variant's with named fields: each named field's
    /// pattern (`g` alone is the binder `g`), and whether `..` stands for the others.
    Struct {
        path: Vec<Ident>,
        fields: Vec<(Ident, Pattern)>,
        rest: bool,
        span: Span,
    },
    /// An integer literal, a byte literal included, with its optional width suffix; negative
    /// when written `-k` (decision 4302).
    Int(i128, Option<IntTy>, Span),
    /// `'a'`: a `char` literal, compared by scalar value.
    Char(char, Span),
    /// `"…"`: a string literal, matched at a `Str` by equality.
    Str(String, Span),
    /// `b"…"`: a byte-string literal, matched at a `&[u8]` by equality.
    ByteStr(Vec<u8>, Span),
    /// `true`, `false`
    Bool(bool, Span),
    /// `p | q | …`: at least two alternatives.
    Or(Vec<Pattern>, Span),
    /// `[v]` or `[v](p)`: the variant the variant-loop binder `v` stands for, the matched place
    /// borrowed as `p` (systems.md §12.5). `[v]` alone, `v` no variant binder, is the array
    /// pattern `[v]` (`Array`).
    Reflect {
        variant: Ident,
        binder: Option<Ident>,
        span: Span,
    },
    /// `(p, q, …)`: a tuple's components (decision 4486).
    Tuple(Vec<Pattern>, Span),
    /// `[p, q, …]`: an array's elements, as many as its length, or a slice's, among which one
    /// `Rest` stands for any number of elements.
    Array(Vec<Pattern>, Span),
    /// `..` or `x @ ..`, an element of an array pattern: the elements between those before it
    /// and those after it, `x` binding them as a view (`&[T]`).
    Rest(Option<Ident>, Span),
    /// `..[n]` or `x @ ..[n]`, an element of an array pattern: the next `width` elements, `x`
    /// binding them as a view (`&[T]`), each matched as `_` (surface.md §5 "Patterns").
    Segment {
        binder: Option<Ident>,
        width: u64,
        span: Span,
    },
    /// `lo..=hi` (`inclusive`) or `lo..hi`, either end left open (`lo..`, `..=hi`, `..hi`):
    /// each endpoint an `Int` or a `Char` pattern.
    Range {
        lo: Option<Box<Pattern>>,
        hi: Option<Box<Pattern>>,
        inclusive: bool,
        span: Span,
    },
    /// `x @ p`: binds the value `p` matches.
    At(Ident, Box<Pattern>, Span),
    /// `&p`: matches a borrow (`&T` or `&mut T`), `p` the `T` it points to; each name `p` binds
    /// is bound to its value read through the borrow, which must be `copy` (surface.md §5).
    Ref(Box<Pattern>, Span),
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Wildcard(s)
            | Pattern::Int(_, _, s)
            | Pattern::Char(_, s)
            | Pattern::Bool(_, s)
            | Pattern::Str(_, s)
            | Pattern::ByteStr(_, s)
            | Pattern::Or(_, s)
            | Pattern::Tuple(_, s)
            | Pattern::Array(_, s)
            | Pattern::Range { span: s, .. }
            | Pattern::At(_, _, s)
            | Pattern::Ref(_, s)
            | Pattern::Variant { span: s, .. }
            | Pattern::Struct { span: s, .. }
            | Pattern::Reflect { span: s, .. }
            | Pattern::Segment { span: s, .. }
            | Pattern::Rest(_, s) => *s,
            Pattern::Binder(id) => id.span,
        }
    }

    /// The names `p` binds, in written order, each where it is bound.
    pub fn binders<'p>(&'p self, out: &mut Vec<&'p Ident>) {
        match self {
            Pattern::Binder(id)
            | Pattern::Rest(Some(id), _)
            | Pattern::Segment {
                binder: Some(id), ..
            } => out.push(id),
            Pattern::At(id, p, _) => {
                out.push(id);
                p.binders(out);
            }
            Pattern::Ref(p, _) => p.binders(out),
            Pattern::Variant { args, .. } => args.iter().flatten().for_each(|a| a.binders(out)),
            Pattern::Struct { fields, .. } => fields.iter().for_each(|(_, a)| a.binders(out)),
            Pattern::Or(alts, _) | Pattern::Tuple(alts, _) | Pattern::Array(alts, _) => {
                alts.iter().for_each(|a| a.binders(out))
            }
            // `[v]` where `v` is no variant binder: the array pattern binding `v`.
            Pattern::Reflect {
                variant,
                binder: None,
                ..
            } => out.push(variant),
            Pattern::Wildcard(_)
            | Pattern::Int(..)
            | Pattern::Char(..)
            | Pattern::Bool(..)
            | Pattern::Str(..)
            | Pattern::ByteStr(..)
            | Pattern::Range { .. }
            | Pattern::Rest(None, _)
            | Pattern::Segment { binder: None, .. }
            | Pattern::Reflect {
                binder: Some(_), ..
            } => {}
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pattern: Pattern,
    /// `if e` between the pattern and `=>`.
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

/// What a `Match` was written as: a `match`, or a form that is one (decision 4825).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchForm {
    Match,
    /// `let p = e;` and the rest of its block, the one arm: `p` must match every value.
    Let,
    /// `if let p = [&|&mut] e { a } [else b]`: `p => { a }` and `_ => b`; `b` is a `Block`, an
    /// `If` or a `Match` of this form, and `()` when no `else` is written. A `WhileLet`'s arms
    /// are of this form too.
    IfLet,
    /// `let p = e else { d };` and the rest of its block: `p =>` the rest and `_ => { d }`,
    /// which must diverge.
    LetElse,
    /// `e is p`: `p => true` and `_ => false`, `p` binding nothing and `e`, a place, only read.
    Is,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Guard {
    Block(Block),
    /// `on_abort x`: `x`'s canonical consumer.
    Canonical(Ident),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// How the label of the one round starts that the tests of a condition's `let` chain share their
/// `else` by: `'__elseN: loop { if … { break '__elseN { then } } break '__elseN { els } }`.
pub const ELSE: &str = "__else";

/// The bracket contents of `base[...]`: each expression but a literal with no suffix an `AsIndex`.
#[derive(Clone, Debug, PartialEq)]
pub enum IndexArg {
    /// `base[i]`: one byte.
    Elem(Box<Expr>),
    /// `base[lo..hi]`: a range, with a missing bound as `None` (`[..]`, `[lo..]`, `[..hi]`).
    Range {
        lo: Option<Box<Expr>>,
        hi: Option<Box<Expr>>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Unit,
    Bool(bool),
    /// A literal with its optional width suffix.
    Int(u64, Option<IntTy>),
    /// `b'a'`: an integer literal that is `u8` where no type is expected (surface.md §8).
    Byte(u8),
    /// `'a'`: a `char` literal (R-Char).
    Char(char),
    /// A float literal: its digits as written and its optional suffix.
    Float(Box<str>, Option<FloatTy>),
    Str(String),
    /// `b"…"`: its bytes (decision 4298).
    ByteStr(Vec<u8>),
    /// `f"…{e}…"` (decision 4042): its text, decoded, and its holes' expressions, in order.
    Interp(Vec<InterpPart>),
    /// A local, an item, a nullary variant, or `self`.
    Name(Ident),
    /// `E::V`, `m::f`, `T::m` (not called).
    Path(Vec<Ident>),
    /// `(a, b, …)`: a tuple of two or more (decision 4486).
    Tuple(Vec<Expr>),
    /// `callee[::<τ̄>][[caps]](args)`: `callee` is a `Name` or `Path`. Also `event(e)`,
    /// `abort(v)` and the built-ins, which `lower` recognises by name.
    Call {
        callee: Box<Expr>,
        targs: Option<Vec<Ty>>,
        caps: Option<Vec<CapArg>>,
        args: Vec<Expr>,
    },
    /// `recv.m[::<τ̄>](args)`: a perform when `recv` names a capability, else a method call.
    MethodCall {
        recv: Box<Expr>,
        method: Ident,
        targs: Option<Vec<Ty>>,
        args: Vec<Expr>,
    },
    Field(Box<Expr>, Ident),
    /// `Path[::<τ̄>] { f: e, …, ..base }`: a struct, or a variant with named fields.
    StructLit {
        path: Vec<Ident>,
        targs: Option<Vec<Ty>>,
        init: FieldInits,
    },
    /// `new[[c]] Path[::<τ̄>] { … }`, `new[[c]] Path[::<τ̄>](…)` or a nullary `new[[c]] Path`
    New {
        cap: Option<CapArg>,
        path: Vec<Ident>,
        targs: Option<Vec<Ty>>,
        init: NewInit,
    },
    Unary(UnOp, Box<Expr>),
    /// `&e` (false), `&mut e` (true).
    Borrow(bool, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `e?`
    Try(Box<Expr>),
    /// `a ?? b`: `match a { Some(v) => v, None => b }` (surface.md §5).
    Coalesce {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        /// The `??`, and the blanks around it where nothing else stands between the operands.
        op: Span,
        /// `lhs` is written in parentheses, which its span leaves out.
        grouped: bool,
    },
    /// `base[i]` (one byte), or `base[lo..hi]` (a range, only under `&` or `&mut`).
    Index {
        base: Box<Expr>,
        index: IndexArg,
    },
    /// What stands in an index's brackets, as a `usize`: a narrower unsigned integer widens.
    AsIndex(Box<Expr>),
    /// `lo..hi` (`inclusive`: `..=`) as a value: `std::iter::Range<T>` (`RangeInclusive<T>`).
    Range {
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
    },
    /// `[elem; len]` (decision 4299).
    ArrayRepeat {
        elem: Box<Expr>,
        len: Box<Expr>,
    },
    /// `[a, b, …]` (decision 4299).
    ArrayList(Vec<Expr>),
    /// `place op value`; a statement, or a block's tail.
    Assign {
        op: AssignOp,
        place: Box<Expr>,
        value: Box<Expr>,
    },
    /// `if c { … } [else …]`: `els` is a `Block`, an `If`, a `Match` of form `IfLet`, or a `Loop`
    /// labelled `ELSE`, which a condition of several tests is where one of them is a `let`.
    If {
        cond: Box<Expr>,
        then: Block,
        els: Option<Box<Expr>>,
    },
    /// `match [&|&mut] e { … }`: `borrow` is `Some(mutable)` for a borrowing match.
    Match {
        borrow: Option<bool>,
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
        form: MatchForm,
    },
    Loop {
        label: Option<Ident>,
        body: Block,
    },
    While {
        label: Option<Ident>,
        cond: Box<Expr>,
        body: Block,
    },
    /// `while let p = [&|&mut] e { b }` (decision 4825): `loop { match [&|&mut] e { p => { b },
    /// _ => break } }`, `arms` those two.
    WhileLet {
        label: Option<Ident>,
        borrow: Option<bool>,
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    /// `for var in lo..hi` (`inclusive`: `..=`)
    For {
        label: Option<Ident>,
        var: Ident,
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
        body: Block,
    },
    /// `comptime for var in domain { body }` (W-FieldLoop): `body` once per variant or field.
    FieldLoop {
        var: Ident,
        domain: FieldDomain,
        body: Block,
    },
    /// `x.[f]`: the place of the field the field-loop binder `f` stands for.
    ReflectField(Box<Expr>, Ident),
    /// `T { [f]: e }` (`Fields(T)`) or `[v] { [f]: e }` (`VariantFields(v)`): a value of struct
    /// `T`, or of variant `v`, from `e` evaluated once per field with `f` bound to it
    /// (W-FieldLoop clause 5); `[v] {}` has no clause `(f, e)`.
    ReflectLit {
        domain: FieldDomain,
        clause: Option<(Ident, Box<Expr>)>,
    },
    /// `comptime match [&|&mut] x { [v](p) => e }`: `arm` once, for the variant `x` holds, `v`
    /// bound as a variant loop over `x`'s type binds it (W-FieldLoop clause 6).
    ReflectMatch {
        borrow: Option<bool>,
        scrutinee: Box<Expr>,
        arm: Box<Arm>,
    },
    /// `for var in iter`: over a `Buf<T>` or `[T]` borrow (`&v`, `&mut v`, or a `v` of
    /// borrow type; never by value), `s.chunks_exact::<N>()`, or an `Iterator` value.
    ForEach {
        label: Option<Ident>,
        var: Ident,
        iter: Box<Expr>,
        body: Block,
    },
    /// `for x in a, i in 0.., y in &mut b { body }` (lockstep): one counted loop over the
    /// sources together, each evaluated once, left to right.
    ForZip {
        label: Option<Ident>,
        clauses: Vec<ZipClause>,
        body: Block,
    },
    Block(Block),
    Wrapping(Block),
    Shield(Block),
    /// `within BEXPR { … }`: the block bounded as a call of a local function bounded by it.
    Within(BoundExpr, Block),
    /// `unsafe { … }` (systems.md §3; S-Unsafe).
    Unsafe(Block),
    /// `with [binder =] target[::<τ̄>][[caps]][(args)] { body }`. With no binder, type arguments,
    /// capabilities or arguments and a single-segment target, it may be an activation of a
    /// region owner; `lower` decides by resolution.
    With {
        binder: Option<Ident>,
        target: Vec<Ident>,
        targs: Option<Vec<Ty>>,
        caps: Option<Vec<CapArg>>,
        args: Option<Vec<Expr>>,
        body: Block,
    },
    /// `[for<r, …>] |params| [-> ty] [with row] body`, or `move(x, y on_abort g) |…| …`
    /// with the locals it moves into its task (a `held` argument; core.md R-Held clause 4).
    Closure {
        rparams: Vec<Ident>,
        params: Vec<Param>,
        ret: Option<Ty>,
        row: Vec<RowAtom>,
        body: Box<Expr>,
        moves: Vec<(Ident, Option<Guard>)>,
    },
    /// `dyn [mut] closure`: the closure boxed (Core W `dyn[a] [mut] …`).
    Dyn {
        mutable: bool,
        closure: Box<Expr>,
    },
    OnAbort(Box<Expr>, Guard),
    /// `destroy[[caps]] x`, `destroy x.f`: `place` a name or a path of fields from one.
    Destroy {
        caps: Option<Vec<CapArg>>,
        place: Box<Expr>,
    },
    Forget(Ident),
    Discard(Ident),
    /// `resume k(v)`
    Resume(Ident, Box<Expr>),
    Cancel(Ident),
    /// `par[th] var in 0..n { body }`, `n` an integer expression
    Par {
        cap: Ident,
        var: Ident,
        n: Box<Expr>,
        body: Block,
    },
    Return(Option<Box<Expr>>),
    Break(Option<Ident>, Option<Box<Expr>>),
    Continue(Option<Ident>),
    /// `?name`: a typed hole (the name without `?`).
    Hole(String),
    /// `uninit`: the initialiser of `let x: T;` (elaborated from the written form; never written).
    Uninit,
    /// A `const` by its Core W name: the end of a `[u8; N]` range (elaborated; never written).
    Const(String),
    /// A call of a built-in or a std function that sugar elaborates to (never written): its
    /// callee is not looked up, so no local or item shadows it.
    Prim(Prim, Vec<Expr>),
    /// An operand lowered before the sugar passing it on was chosen (elaborated; never written):
    /// a method call's receiver, lowered once and handed to the built-in its type picks. Its
    /// index among the body lowerer's `lowered` operands.
    Lowered(usize),
}

/// One clause `var in source` of a lockstep `for`.
#[derive(Clone, Debug, PartialEq)]
pub struct ZipClause {
    pub pattern: Pattern,
    pub source: ZipSource,
}

/// What a lockstep `for` clause iterates.
#[derive(Clone, Debug, PartialEq)]
pub enum ZipSource {
    /// A `Buf<T>`, `[T]` or array borrow: each element's borrow.
    Items(Box<Expr>),
    /// `lo..` counts from `lo`; `lo..hi` (`lo..=hi`, `inclusive`) is the integers between.
    Range {
        lo: Box<Expr>,
        hi: Option<Box<Expr>>,
        inclusive: bool,
    },
}

/// A part of an interpolated literal.
#[derive(Clone, Debug, PartialEq)]
pub enum InterpPart {
    /// Text, decoded, with the span of the piece token holding it.
    Text(String, Span),
    /// A hole's expression, and its format specification with the span of its token (`:` on);
    /// none for `{e}` and for `{e:}`, which writes the same.
    Expr(
        Box<Expr>,
        Option<(crate::surface::read::fmt_spec::Spec, Span)>,
    ),
}

/// The callee of an elaborated `ExprKind::Prim` call.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Prim {
    Builtin(Builtin),
    /// A built-in written without capabilities: its proved form, whose entry facts the
    /// elaboration guarantees (an array literal's `byte_set`s, decision 4299).
    Proved(Builtin),
    /// A std function, by its Core W name (`Buf__std__buf__replace_at`).
    Std(&'static str),
}

/// What a `comptime for` ranges over.
#[derive(Clone, Debug, PartialEq)]
pub enum FieldDomain {
    /// `variants::<T>()`
    Variants(Ty),
    /// `fields::<T>()`
    Fields(Ty),
    /// `v.fields()`, `v` a variant-loop binder.
    VariantFields(Ident),
}

/// What `new` allocates: a literal's braces (a struct's, or a variant's with named fields), or a
/// variant's positional payload (`None` for a nullary variant written without parentheses).
#[derive(Clone, Debug, PartialEq)]
pub enum NewInit {
    Named(FieldInits),
    Variant(Option<Vec<Expr>>),
}
