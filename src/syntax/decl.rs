//! Declarations: `Program`, the items it holds (functions, effects, handlers, structs, enums,
//! `const`s) and the interfaces read from other packages.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    C,
    CUnwind,
}

impl Abi {
    pub const ALL: [Abi; 2] = [Abi::C, Abi::CUnwind];

    /// The ABI string an `extern` declaration writes.
    pub fn name(self) -> &'static str {
        match self {
            Abi::C => "C",
            Abi::CUnwind => "C-unwind",
        }
    }

    pub fn from_name(s: &str) -> Option<Abi> {
        Abi::ALL.into_iter().find(|a| a.name() == s)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct OpDecl {
    pub kind: Kind,
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub ret_span: Span,
    /// `row { E, … }`: the effects a canonical handler's clause for the op may perform
    /// (R-Canon clause 2); `None` when unwritten.
    pub row: Option<Vec<(String, Span)>>,
    /// `terminates`: a canonical handler's clause for the op may not diverge, so the trait
    /// bound's clause for it does not (R-Canon clauses 2–4).
    pub terminates: bool,
    /// `ensures A, B, …`: result facts of a `tail` or `fallible` op over its parameters and
    /// `result`, which each clause's returns owe and each perform assumes (R-EnsureFact
    /// clause 7); empty when absent.
    pub ensures: Vec<Ensure>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EffectDecl {
    pub name: String,
    /// `effect E : P + Q { … }`: the effects `E` includes, in written order (design decision
    /// 52): its capabilities are each one's, and its first ops are theirs, copied when it is
    /// parsed (`included_ops`); its own follow.
    pub parents: Vec<EffectParent>,
    pub ops: Vec<OpDecl>,
    pub span: Span,
    pub tparams: Vec<TypeParam>,
}

/// One effect an `effect E : … + P + …` includes, at `span`: `ops` of `E`'s ops, after those the
/// parents before it brought, came with it (its lineage's, but those an earlier parent brought).
#[derive(Clone, Debug, PartialEq)]
pub struct EffectParent {
    pub name: String,
    pub span: Span,
    pub ops: usize,
}

impl EffectDecl {
    /// How many of `ops` are included ones: those before the effect's own.
    pub fn inherited(&self) -> usize {
        self.parents.iter().map(|p| p.ops).sum()
    }
    /// The ops the effect declares itself.
    pub fn own_ops(&self) -> &[OpDecl] {
        &self.ops[self.inherited()..]
    }
    /// The effects whose own ops make up `ops`, in their order: each parent's lineage in turn,
    /// an effect reached already skipped (a diamond's top contributes once), then this one.
    /// `get` finds an effect by name; a cycle in an ill-formed program stops where it closes.
    pub fn lineage<'a>(
        &'a self,
        get: &impl Fn(&str) -> Option<&'a EffectDecl>,
    ) -> Vec<&'a EffectDecl> {
        fn visit<'a>(
            e: &'a EffectDecl,
            get: &impl Fn(&str) -> Option<&'a EffectDecl>,
            entered: &mut Vec<&'a str>,
            out: &mut Vec<&'a EffectDecl>,
        ) {
            if entered.contains(&e.name.as_str()) {
                return;
            }
            entered.push(&e.name);
            for p in &e.parents {
                if let Some(pe) = get(&p.name) {
                    visit(pe, get, entered, out);
                }
            }
            out.push(e);
        }
        let mut out = Vec::new();
        visit(self, get, &mut Vec::new(), &mut out);
        out
    }
}

/// The ops an effect including `parents`, in written order, starts with (design decision 52),
/// and how many each parent brought: each parent's lineage in turn, an effect an earlier parent
/// brought skipped, each effect's own ops. `get` finds an effect by name.
pub fn included_ops<'a>(
    parents: &[&'a EffectDecl],
    get: &impl Fn(&str) -> Option<&'a EffectDecl>,
) -> (Vec<OpDecl>, Vec<usize>) {
    let mut ops = Vec::new();
    let mut counts = Vec::with_capacity(parents.len());
    let mut brought: Vec<&str> = Vec::new();
    for p in parents {
        let before = ops.len();
        for e in p.lineage(get) {
            if !brought.contains(&e.name.as_str()) {
                brought.push(&e.name);
                ops.extend(e.own_ops().iter().cloned());
            }
        }
        counts.push(ops.len() - before);
    }
    (ops, counts)
}

/// Whether `pred` holds of effect `e` or of an effect it includes, transitively (design decision
/// 52); `get` finds an effect by name. The walk descends at most `bound` inclusions (the number
/// of effects), so a cycle in an ill-formed program ends.
pub fn effect_reaches<'a>(
    get: &impl Fn(&str) -> Option<&'a EffectDecl>,
    bound: usize,
    e: &str,
    pred: &mut impl FnMut(&str) -> bool,
) -> bool {
    pred(e)
        || bound > 0
            && get(e).is_some_and(|d| {
                (d.parents.iter()).any(|p| effect_reaches(get, bound - 1, &p.name, pred))
            })
}

/// `limit NAME = BEXPR;`: a named limit (effect-bounds.md §4.2).
#[derive(Clone, Debug, PartialEq)]
pub struct LimitItem {
    pub name: String,
    pub expr: BoundExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DropDecl {
    pub caps: Vec<CapParam>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructDecl {
    /// `export "C"`: C has its values by handles (R-ExportHandle).
    pub exported: bool,
    pub name: String,
    /// `as N`: the name the program wrote, which reflection yields (`type_name<T>()`, the one
    /// variant's `v.name`), when the surface's elaboration gave the item another (`Door__m`).
    pub shown: Option<String>,
    pub destr: Destr,
    /// `fix`: may not be relocated after construction (R-NoMove).
    pub fix: bool,
    /// `affine`: the mode is not portable.
    pub affine: bool,
    /// `copy`: duplication is a bitwise copy.
    pub copy: bool,
    /// `align(N)`: aligned to at least `N` bytes (systems.md §19, W-Align).
    pub align: Option<Align>,
    /// `unsafe portable(T, …)` (systems.md §3.2 U3): portable exactly when the named type
    /// parameters are, whatever its fields hold; the `unsafe` code's obligation.
    pub unsafe_portable: Option<Vec<String>>,
    /// `invariant a <= b, …` over its integer fields (R-Invariant, design decision 45): every
    /// literal establishes it and every field write keeps it, so any value of the type has it.
    pub invariant: Vec<Require>,
    pub fields: Vec<Param>,
    pub on_abort: Option<String>,
    pub drop: Option<DropDecl>,
    pub span: Span,
    pub tparams: Vec<TypeParam>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct VariantDecl {
    pub name: String,
    /// `as N`: the name the program wrote, which `v.name` yields (`StructDecl::shown`).
    pub shown: Option<String>,
    pub fields: Vec<(Ty, Span)>,
    /// Each field's name, which a field binder's `f.name` yields and nothing else reads: a
    /// payload is built and matched by position. Empty where the fields have none.
    pub names: Vec<String>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumDecl {
    /// `export "C"`: C has its values by handles (R-ExportHandle).
    pub exported: bool,
    pub name: String,
    /// `as N`: the name the program wrote, which `type_name<T>()` yields (`StructDecl::shown`).
    pub shown: Option<String>,
    pub destr: Destr,
    pub fix: bool,
    pub affine: bool,
    pub copy: bool,
    /// `align(N)`: aligned to at least `N` bytes, as if each value were wrapped in a struct of
    /// that alignment (systems.md §19, W-Align).
    pub align: Option<Align>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
    pub tparams: Vec<TypeParam>,
}

impl StructDecl {
    /// The name reflection yields: the one the program wrote.
    pub fn shown_name(&self) -> &str {
        self.shown.as_deref().unwrap_or(&self.name)
    }
}

impl VariantDecl {
    /// The name `v.name` yields: the one the program wrote.
    pub fn shown_name(&self) -> &str {
        self.shown.as_deref().unwrap_or(&self.name)
    }
}

impl VariantDecl {
    /// What `f.name` yields of field `i`: its name, else its position in decimal.
    pub fn field_name(&self, i: usize) -> String {
        self.names.get(i).cloned().unwrap_or_else(|| i.to_string())
    }
}

impl EnumDecl {
    /// The name `type_name<T>()` yields: the one the program wrote.
    pub fn shown_name(&self) -> &str {
        self.shown.as_deref().unwrap_or(&self.name)
    }
}

/// A struct's or enum's `align(N)` (systems.md §19): its alignment is `max(N, natural)` and its
/// size a multiple of that.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Align {
    pub n: u64,
    /// The whole attribute, `align(N)`.
    pub span: Span,
}

impl Align {
    /// The largest alignment W-Align admits: the page.
    pub const MAX: u64 = 4096;

    /// `N` when W-Align admits it (a power of two from 1 to `MAX`).
    pub fn bytes(self) -> Option<u64> {
        (self.n.is_power_of_two() && self.n <= Self::MAX).then_some(self.n)
    }

    /// The alignment `align` raises a type to at least: `N` when admitted, else 1 (an ill-formed
    /// `N` is W-Align and raises nothing in an unchecked run).
    pub fn floor(align: Option<Align>) -> u64 {
        align.and_then(Align::bytes).unwrap_or(1)
    }
}

/// The comparison of an entry fact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
}

impl FactOp {
    pub fn symbol(self) -> &'static str {
        match self {
            FactOp::Lt => "<",
            FactOp::Le => "<=",
            FactOp::Gt => ">",
            FactOp::Ge => ">=",
            FactOp::Eq => "==",
            FactOp::Ne => "!=",
        }
    }
}

/// One entry fact (R-EntryFact): `lhs op rhs` over the parameters, assumed at entry and
/// entailed at each call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Require {
    pub lhs: FactTerm,
    pub op: FactOp,
    pub rhs: FactTerm,
    pub span: Span,
}

impl Require {
    /// Whether it holds of zeros, each path it names reading 0; not where a `const` it names has
    /// no value.
    pub fn holds_of_zeros(&self) -> bool {
        let (Some(a), Some(b)) = (self.lhs.constant(), self.rhs.constant()) else {
            return false;
        };
        match self.op {
            FactOp::Lt => a < b,
            FactOp::Le => a <= b,
            FactOp::Gt => a > b,
            FactOp::Ge => a >= b,
            FactOp::Eq => a == b,
            FactOp::Ne => a != b,
        }
    }

    /// The fact with each term's `const` replaced by its value (`FactTerm::folded`).
    pub fn folded(&self) -> Require {
        Require {
            lhs: self.lhs.folded(),
            rhs: self.rhs.folded(),
            ..self.clone()
        }
    }
}

impl SpansMut for Require {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Require {
            lhs: _,
            op: _,
            rhs: _,
            span,
        } = self;
        span.spans_mut(f);
    }
}

/// One declared result fact (R-EnsureFact): `fact` over the parameters and `result`, or, under
/// a guard `V(x) =>`, over the parameters and `x`, the payload of a result of variant `V`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ensure {
    pub guard: Option<PayloadGuard>,
    /// The atom; its span covers the guard too.
    pub fact: Require,
}

/// `V(x) =>` before a result fact: the fact speaks of `x`, the one payload a result of variant
/// `V` holds, and says nothing of a result of another variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadGuard {
    pub variant: String,
    pub binder: String,
}

impl SpansMut for Ensure {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Ensure { guard: _, fact } = self;
        fact.spans_mut(f);
    }
}

/// Whether other packages' compile-time code may call a function (R-Comptime clause 8): within
/// its package every function may run at compile time as its row allows (clause 1); `pub const
/// fn` declares it in the interface, so a `const` of another package may call it too.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Evaluable {
    #[default]
    Implied,
    /// Written `const fn`: its body is a compile-time root of its package (clause 8).
    Declared,
}

impl Evaluable {
    /// The keyword Core W and the surface write before `fn`.
    pub fn prefix(self) -> &'static str {
        match self {
            Evaluable::Implied => "",
            Evaluable::Declared => "const ",
        }
    }
}

named_enum! {
    /// An inlining hint (`#[inline]`, `#[inline(always)]`, `#[inline(never)]`) on a function or
    /// a handler clause: native lowering's alone. The checker, the interpreter, the memo's
    /// identity of a unit and the Kernel W export never read it, so a hint changes no verdict
    /// and no run. Its name is the attribute's text between `#[` and `]`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum InlineHint {
        /// `#[inline]`: LLVM's `inlinehint`.
        Hint => "inline",
        /// `#[inline(always)]`: `alwaysinline`, demoted to `Hint` past lowering's budget.
        Always => "inline(always)",
        /// `#[inline(never)]`: `noinline`.
        Never => "inline(never)",
        /// `#[cold]`: seldom called, so also `noinline`, and the branches that lead to a call of
        /// it are laid out as not taken (LLVM's `cold`).
        Cold => "cold",
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDecl {
    pub public: bool,
    pub evaluable: Evaluable,
    /// `unsafe fn`: called only inside `unsafe`, whose block answers for what the function asks
    /// of its caller (R-UnsafeScope clause 12).
    pub is_unsafe: bool,
    /// `export "C" fn … link "sym"`: the C symbol C calls it by, a root as `main` is (W-Export).
    pub export: Option<String>,
    /// `#[test]`: a root, checked under the root's signatures as `main` is (W-Root), and an
    /// entry of `weir test`.
    pub test: bool,
    /// `#[inline]`, `#[inline(always)]` or `#[inline(never)]`, when written.
    pub inline: Option<InlineHint>,
    pub name: String,
    pub caps: Vec<CapParam>,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub ret_span: Span,
    /// `within B`: the function's limit (R-Residual), when there is one.
    pub limit: Option<BoundExpr>,
    /// `within B`'s span, when there is one.
    pub limit_span: Span,
    /// `requires A, B, …`, the entry facts; empty when the clause is absent.
    pub requires: Vec<Require>,
    /// `ensures A, B, …`, the declared result facts over the parameters and `result` (or a
    /// guarded payload); empty when the clause is absent (R-EnsureFact).
    pub ensures: Vec<Ensure>,
    pub body: Block,
    pub span: Span,
    pub tparams: Vec<TypeParam>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ExternDecl {
    pub abi: Abi,
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub ret_span: Span,
    /// Declared effect row; `None` is the top row `*` (R-NoAmbient).
    pub row: Option<Vec<String>>,
    /// What native code has in the body's place: the body stays the model the checker and the
    /// interpreter run (W-Link).
    pub link: Option<ExternLink>,
    /// Simulated foreign code: interpreted in a frame marked foreign. `None` (`;`) only on a
    /// linked extern with authority, whose model is its effect's model handler (W-Link clause 2),
    /// and on a `static`.
    pub body: Option<Block>,
    pub span: Span,
}

impl FnDecl {
    /// Whether the root supplies its capabilities: `main`, a `#[test]` or an export (W-Root).
    pub fn is_root(&self) -> bool {
        self.test || self.export.is_some() || self.name == "main"
    }
}

/// What an extern is to native code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternLink {
    /// `link "sym"`: the C function `sym`.
    Symbol(String),
    /// `link *p`: the C function at the address the first parameter, `p`, is handed.
    Pointer(String),
    /// A `static` (W-Static): storage, whose address a call of no arguments answers. The
    /// extern's result is `Ptr[foreign] T`, its row `{}`.
    Static(StaticStore),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticStore {
    /// Each thread has its own.
    pub thread: bool,
    /// `link "sym"`: its name in C.
    pub sym: Option<String>,
    /// `extern static`: defined by C, which `sym` names.
    pub external: bool,
}

impl ExternDecl {
    /// The C function it links.
    pub fn symbol(&self) -> Option<&str> {
        match &self.link {
            Some(ExternLink::Symbol(s)) => Some(s),
            _ => None,
        }
    }

    /// The storage it is and that storage's type, of a `static`.
    pub fn as_static(&self) -> Option<(&StaticStore, &Ty)> {
        match (&self.link, &self.ret) {
            (Some(ExternLink::Static(s)), Ty::Ptr(_, t)) => Some((s, t)),
            _ => None,
        }
    }

    /// Of an `extern static`, the `static` of `externs` that defines its symbol, if one does.
    pub fn defined_in<'a>(&self, externs: &'a [ExternDecl]) -> Option<&'a ExternDecl> {
        let (s, _) = self.as_static().filter(|(s, _)| s.external)?;
        externs.iter().find(|x| {
            x.as_static()
                .is_some_and(|(d, _)| !d.external && d.sym == s.sym)
        })
    }

    /// An extern for the `static` `name: ty` of storage `s`, whose `_` is `heap`, as `main`'s is:
    /// no code unit around it has another.
    pub fn of_static(name: String, s: StaticStore, ty: Ty, ty_span: Span, span: Span) -> Self {
        let ty = ty.map_regions(&|r| match r {
            AMBIENT => crate::prelude::HEAP.to_string(),
            r => r.to_string(),
        });
        ExternDecl {
            abi: Abi::C,
            name,
            params: Vec::new(),
            ret: Ty::Ptr(FOREIGN_REGION.into(), Box::new(ty)),
            ret_span: ty_span,
            row: Some(Vec::new()),
            link: Some(ExternLink::Static(s)),
            body: None,
            span,
        }
    }
}

/// `[pub] const NAME: τ = e;` (systems.md §12.3): a compile-time value of a frozen type
/// (W-Const), computed by running the initialiser under the compile-time root (R-Comptime).
#[derive(Clone, Debug, PartialEq)]
pub struct ConstDecl {
    pub public: bool,
    pub name: String,
    pub ty: Ty,
    pub ty_span: Span,
    /// The capabilities the initialiser names after root effects, bound as the compile-time
    /// root supplies them: `Alloc` and `Free` over `ct`, `Panic`, and any other root effect it
    /// names (R-Bound at the `const`; R-Comptime clause 1). Not written: `derive_tables`.
    pub caps: Vec<CapParam>,
    /// The initialiser: a block whose tail is the written expression.
    pub body: Block,
    pub span: Span,
    /// What `comptime` decided of its value (`fill_values`).
    pub eval: ConstEval,
}

/// `canon<σ̄> E<τ̄> = H<ā> { f = g, … };` (R-Canon): `H` at `ā` is the canonical handler of `E`
/// at every instance of `τ̄`, where a call of each `f` runs its `g` (R-Override).
#[derive(Clone, Debug, PartialEq)]
pub struct CanonDecl {
    pub tparams: Vec<TypeParam>,
    pub effect: String,
    pub effect_span: Span,
    pub effect_args: Vec<(Ty, Span)>,
    pub handler: String,
    pub handler_span: Span,
    pub targs: Vec<(Ty, Span)>,
    pub overrides: Vec<Override>,
    pub span: Span,
}

/// `f = g` in a `canon` declaration's braces (R-Override): function `f`, generic in the trait's
/// arguments, runs as `g` where the declaration serves them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Override {
    pub provided: String,
    pub by: String,
    pub span: Span,
}

/// The evaluations `comptime` decided, by `const` name (`fill_values`); one it lacks is
/// `Pending`.
pub type ConstTable = std::collections::HashMap<String, ConstEval>;

/// What is known of a `const`'s value: the parse knows none, then `comptime` writes each value
/// it computes in (`fill_values`), so a program holds every value it uses and no check looks
/// one up.
#[derive(Clone, Debug, PartialEq)]
pub enum ConstEval {
    /// Not computed: a parse before evaluation. The checker reports it (R-Comptime).
    Pending,
    Value(Arc<ConstValue>),
    /// No value (R-Comptime clause 2): `Some` holds why evaluation stopped, reported at the
    /// `const`; `None` when what stopped it is another diagnostic (a check of the initialiser
    /// or of what it reaches, a cycle, or a `const` it uses that has no value).
    Failed(Option<Arc<Stopped>>),
}

impl ConstEval {
    pub fn value(&self) -> Option<&Arc<ConstValue>> {
        match self {
            ConstEval::Value(v) => Some(v),
            ConstEval::Pending | ConstEval::Failed(_) => None,
        }
    }
}

/// Why a `const`'s evaluation gave no value (R-Comptime clause 5): the message, a note at the
/// site that stopped it (a panic site), and whose fault it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stopped {
    pub msg: String,
    pub note: Option<(Span, String)>,
    pub fault: Fault,
}

/// Whose fault a stopped evaluation is: the program's (a halt, a limit, foreign code, a `raw`
/// obligation, a value too wide), or the checker's, which passed an initialiser that then broke
/// a monitor or ran ill-formed (an internal error: a soundness bug).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Program,
    Checker,
}

/// A name read as a `const` (`role`) in item `item` (`derive_tables`). W-Const, R-Comptime
/// clause 2 and the order of evaluation read them: a length's or fact term's `const` may have no
/// value, which neither the type nor the fact shows.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstRef {
    pub name: String,
    pub item: ItemId,
    pub span: Span,
    pub role: ConstRole,
}

/// Where a `const` is read: as a value in an expression, as a type length, or as a fact term
/// (`requires`, `invariant`, an element range), where the parse writes its value as the term's
/// constant (W-Const clause 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstRole {
    Value,
    Len,
    Fact,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Clause {
    pub kind: Kind,
    /// `#[inline]`, `#[inline(always)]` or `#[inline(never)]`, when written.
    pub inline: Option<InlineHint>,
    pub op: String,
    pub params: Vec<Param>,
    /// The continuation binder of a suspending clause.
    pub cont: Option<String>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Recv {
    #[default]
    Excl,
    Shared,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Policy {
    #[default]
    Any,
    Strict,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Dispatch {
    #[default]
    Same,
    Cross,
}

/// Handler properties that live in the capability's signature (core.md §1.2).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HandlerAttrs {
    pub recv: Recv,
    pub policy: Policy,
    pub dispatch: Dispatch,
    /// The token's instance is `fix` (a nursery).
    pub fix: bool,
    /// Destruction kind of the instance (`forget` for ordinary tokens).
    pub destr: Destr,
    /// `region c`: an `Alloc`/`Free` handler that serves the region of capability `c`.
    pub region_from: Option<String>,
}

/// What a handler is to the root (W-Root clause 6): a foreign effect's linked handler, which only
/// the root installs, or its model, which the interpreter's root supplies in its place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Foreign {
    Link,
    Model,
}

impl Foreign {
    pub const fn keyword(self) -> &'static str {
        match self {
            Foreign::Link => "link",
            Foreign::Model => "model",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct HandlerDecl {
    pub name: String,
    pub effect: String,
    pub caps: Vec<CapParam>,
    /// Instance state, initialised from the `with` arguments.
    pub fields: Vec<Param>,
    pub attrs: HandlerAttrs,
    /// `link` or `model`: the handler the root supplies for a foreign effect (W-Root clause 6).
    pub foreign: Option<Foreign>,
    pub clauses: Vec<Clause>,
    /// Runs when the `with` completes normally, with the handler still installed.
    pub finally: Option<Block>,
    /// `finally[c]`: the name `finally` binds the handler's own capability to.
    pub finally_cap: Option<String>,
    pub span: Span,
    /// The `{` opening the handler's body (`Span::default()` for a lowered handler).
    pub open: Span,
    pub tparams: Vec<TypeParam>,
    pub effect_args: Vec<(Ty, Span)>,
}

impl HandlerDecl {
    /// No state its clauses could see: no fields, and no foreign library behind it (a `link` or
    /// `model` handler's library keeps state the declaration does not show). Its token may be
    /// portable whatever its receiver (R-ShareCap clauses 1, 6).
    pub fn stateless(&self) -> bool {
        self.fields.is_empty() && self.foreign.is_none()
    }
    /// An exclusive receiver with state: its instance is entered under a receiver loan and stays
    /// on the thread that created it (the receiver-loan and migration monitors, core.md §8.9,
    /// §8.12). A stateless one runs as a `shared` one whatever it declares (R-ShareCap clause 6).
    pub fn exclusive_state(&self) -> bool {
        self.attrs.recv == Recv::Excl && !self.stateless()
    }
    /// A `cross` handler with a `Slots` field (it has at most one): its table may hand its
    /// tasks and its `with` body's continuation to any thread, so each runs on a strand of its
    /// own (core.md §4, data-race, "task"), whose base is a *strand base*.
    pub fn strand_bases(&self) -> bool {
        self.attrs.dispatch == Dispatch::Cross
            && (self.fields.iter()).any(|f| matches!(f.ty, Ty::Slots(..)))
    }
}

/// `use std::m::{A, A::f as g};` heading a Core W file: loads module `m` of the embedded std
/// (syntax.md "Modules") and binds a Core W name to each item it lists.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    /// The module's path as written, `std` first.
    pub path: Vec<String>,
    /// The items it imports, in written order.
    pub items: Vec<UseItem>,
    /// The whole line, file-absolute (`ItemId::FILE`).
    pub span: Span,
}

/// One entry of a `use` line's list: the item at `path` in the module, bound to `name` (the
/// path's last segment unless `as` renames it). The parse resolves the binding to the item's
/// Core W name, `core`, and the file's items hold that name: the checker never sees `name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseItem {
    pub path: Vec<String>,
    pub name: String,
    /// Whether the binding is written `r#name`: then only `r#name` reads as the item.
    pub raw: bool,
    /// The elaborated item's Core W name; empty until resolved.
    pub core: String,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    /// The Core W file's `use` lines (empty for the prelude and an elaborated program).
    pub uses: Vec<Use>,
    /// The std modules the program loads beside its own files (not the entry when it is one):
    /// their items name only std's and the prelude's, so their binders are std's suite's to
    /// judge (W-Name, `check_binders`), and their units are checked only where reached
    /// (decision 2440).
    pub std_files: Vec<FileId>,
    /// The std modules every surface program loads, which hold the prelude types' methods
    /// (surface.md §11, decision 4230): among `std_files`, and printed only when the rest of the
    /// program names one of their items (`print::program`).
    pub implicit_files: Vec<FileId>,
    /// The package of each loaded user file, std's included (R-Comptime clause 8).
    pub packages: PackageOf,
    pub effects: Vec<EffectDecl>,
    pub limits: Vec<LimitItem>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    pub fns: Vec<FnDecl>,
    pub externs: Vec<ExternDecl>,
    pub handlers: Vec<HandlerDecl>,
    pub consts: Vec<ConstDecl>,
    pub canons: Vec<CanonDecl>,
    /// Per trait effect (one a `canon` names), the handler a `canon` installation is checked
    /// as: its trait bound (R-Canon clauses 2–4), named `canon E`. Not written: `derive_tables`.
    pub canon_bounds: Vec<HandlerDecl>,
    /// Every name read as a `const` (`ConstRef`, `derive_tables`).
    pub const_refs: Vec<ConstRef>,
    /// Each `unsafe` keyword's span, in parse order: R-UnsafePackage (package.rs) reads them.
    pub unsafes: Vec<Span>,
    /// The `pub` functions whose undeclared `Panic` must halt for `unsafe` code they reach in
    /// their own file (R-Bound clause 4; `derive_tables`).
    pub unsafe_panics: Vec<String>,
    /// Per `ItemId` (index 0 is `ItemId::FILE`, which has none): the nodes the item numbered.
    pub items: Vec<ItemNodes>,
    /// What the program's packages commit (R-Interface): read from `.iface` files beside the
    /// program's files, never written in Core W.
    pub interfaces: Interfaces,
    /// What a rejected surface program's elaboration left out. Empty in every program that
    /// elaborated.
    pub absent: Absent,
    /// The std items elaboration left out because nothing the program's own files reach names
    /// them (surface.md §11): empty for every other program.
    pub unreached: Arc<Unreached>,
}

/// What an `S-` error left out of a rejected surface program (surface.md §1 "Errors of every
/// phase"), which the check of the rest does not report again.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Absent {
    /// The functions left without a body, as a header's are: the error stands in the body, so
    /// the check takes each by its signature alone, never checks it, and its callers assume
    /// what they would of a header's.
    pub fns: BTreeSet<String>,
    /// The trait impls left out, each by its trait effect and its target without arguments
    /// (`Ty::erase_args`): a requirement only they would meet is no error of its own.
    pub impls: BTreeSet<(String, Ty)>,
}

/// What a demand-driven elaboration left out of a program (surface.md §11, decision 11040):
/// the std items its own files do not reach. Every lookup of one by name is an internal error
/// (`assert_reached`): the reach, not the program, is wrong.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Unreached {
    /// Each one's Core W name, every variant of an enum among them included.
    pub names: UnreachedNames,
    /// The trait effects their `canon` declarations and their type parameters' `canon` and
    /// `reflect` bounds name: `derive_canon_bounds` reads them as the whole program's.
    pub traits: BTreeSet<String>,
}

/// The names `Unreached` holds, under the Fx hash: every lookup of an item by name asks them
/// (`assert_reached`).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct UnreachedNames(crate::fxhash::FxSet<String>);

impl UnreachedNames {
    pub fn insert(&mut self, name: String) -> bool {
        self.0.insert(name)
    }

    pub fn contains(&self, name: &str) -> bool {
        self.0.contains(name)
    }

    /// Every name, in no order.
    pub fn iter(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(String::as_str)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl Extend<String> for UnreachedNames {
    fn extend<I: IntoIterator<Item = String>>(&mut self, names: I) {
        self.0.extend(names);
    }
}

impl Unreached {
    /// Panics when item `name` was left out: a check, run or lowering needs it, so the reach
    /// that left it out missed an edge.
    pub fn assert_reached(&self, name: &str) {
        if let Err(l) = self.reached(name) {
            panic!(
                "internal error: `{}` is needed but was left out as unreached (demand-driven \
                 elaboration of std, surface.md §11)",
                l.name()
            );
        }
    }

    /// `Err` when item `name` was left out: a lookup that missed it misses an item the
    /// program has, which only the whole-std load of the program holds.
    pub fn reached(&self, name: &str) -> Result<(), LeftOut<'_>> {
        match self.names.0.get(name) {
            Some(n) => Err(LeftOut(n)),
            None => Ok(()),
        }
    }

    /// Whether the elaboration left nothing out: the program is the whole-std load's.
    pub fn is_empty(&self) -> bool {
        self.names.is_empty() && self.traits.is_empty()
    }
}

/// A lookup's miss on an item a demand-driven elaboration left out (`Unreached::reached`): not
/// "no such item", but one the whole-std load of the program answers for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeftOut<'u>(&'u str);

impl<'u> LeftOut<'u> {
    /// The left-out item's Core W name.
    pub fn name(self) -> &'u str {
        self.0
    }
}

/// One written item of a program, of any kind: what every pass reading all items filters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ItemRef<'p> {
    Effect(&'p EffectDecl),
    Limit(&'p LimitItem),
    Struct(&'p StructDecl),
    Enum(&'p EnumDecl),
    Fn(&'p FnDecl),
    Extern(&'p ExternDecl),
    Handler(&'p HandlerDecl),
    Const(&'p ConstDecl),
    Canon(&'p CanonDecl),
}

impl<'p> ItemRef<'p> {
    /// The name it declares; a `canon` declares none.
    pub fn name(self) -> Option<&'p str> {
        Some(match self {
            ItemRef::Effect(d) => &d.name,
            ItemRef::Limit(d) => &d.name,
            ItemRef::Struct(d) => &d.name,
            ItemRef::Enum(d) => &d.name,
            ItemRef::Fn(d) => &d.name,
            ItemRef::Extern(d) => &d.name,
            ItemRef::Handler(d) => &d.name,
            ItemRef::Const(d) => &d.name,
            ItemRef::Canon(_) => return None,
        })
    }

    pub fn span(self) -> Span {
        match self {
            ItemRef::Effect(d) => d.span,
            ItemRef::Limit(d) => d.span,
            ItemRef::Struct(d) => d.span,
            ItemRef::Enum(d) => d.span,
            ItemRef::Fn(d) => d.span,
            ItemRef::Extern(d) => d.span,
            ItemRef::Handler(d) => d.span,
            ItemRef::Const(d) => d.span,
            ItemRef::Canon(d) => d.span,
        }
    }
}

impl Program {
    /// Whether `file` is library code, the prelude or a std module, not the user's own: a run
    /// reports a root panic at the user's code that reached it (decision 4441).
    pub fn library(&self, file: FileId) -> bool {
        file == FileId::Prelude || self.std_files.contains(&file)
    }

    /// Whether `span` is library code: in a library file, or in a row copy of a library item,
    /// whose spans are the user's site that instantiates it (surface.md §10), so a root panic
    /// in std's `sum` names the user's call that reached it, not the copy's first call.
    pub fn library_at(&self, span: Span) -> bool {
        self.library(span.file)
            || (self.packages.copy_file(span.item)).is_some_and(|f| self.library(f))
    }

    /// Every written item, kind by kind. The destructure names every field, so a new item kind
    /// does not compile until it is decided here.
    pub fn items(&self) -> impl Iterator<Item = ItemRef<'_>> {
        let Program {
            uses: _,
            std_files: _,
            implicit_files: _,
            packages: _,
            effects,
            limits: bounds,
            structs,
            enums,
            fns,
            externs,
            handlers,
            consts,
            canons,
            // Derived from the effects and canons, never written.
            canon_bounds: _,
            const_refs: _,
            unsafes: _,
            unsafe_panics: _,
            items: _,
            interfaces: _,
            absent: _,
            unreached: _,
        } = self;
        (effects.iter().map(ItemRef::Effect))
            .chain(bounds.iter().map(ItemRef::Limit))
            .chain(structs.iter().map(ItemRef::Struct))
            .chain(enums.iter().map(ItemRef::Enum))
            .chain(fns.iter().map(ItemRef::Fn))
            .chain(externs.iter().map(ItemRef::Extern))
            .chain(handlers.iter().map(ItemRef::Handler))
            .chain(consts.iter().map(ItemRef::Const))
            .chain(canons.iter().map(ItemRef::Canon))
    }
}

/// How many leading entries of each of a program's item lists something holds of: those an
/// earlier set of files lowered (`surface::lower::Lowering`), which a later set's passes leave
/// alone, or those whose implicit drops are elaborated (`surface::lower::Lowered::elaborated`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Prefix {
    pub bounds: usize,
    pub enums: usize,
    pub effects: usize,
    pub canons: usize,
    pub structs: usize,
    pub fns: usize,
    pub externs: usize,
    pub handlers: usize,
    pub consts: usize,
}

impl Prefix {
    /// Every entry of `prog`'s lists.
    pub fn of(prog: &Program) -> Prefix {
        Prefix {
            bounds: prog.limits.len(),
            enums: prog.enums.len(),
            effects: prog.effects.len(),
            canons: prog.canons.len(),
            structs: prog.structs.len(),
            fns: prog.fns.len(),
            externs: prog.externs.len(),
            handlers: prog.handlers.len(),
            consts: prog.consts.len(),
        }
    }
}

/// The committed interfaces of a program's `pub` functions (R-Interface, surface.md §11): a
/// `pub fn` of a file in a package whose committed `.iface` has an entry for it is *declared*:
/// every caller reads the entry, not what its body infers, and the body must stay within it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interfaces {
    /// Per declared `pub fn`, by Core W name: its committed entry.
    pub entries: BTreeMap<String, IfaceEntry>,
    /// Per item a committed `.iface` states the row of though it is not `pub` (a struct for its
    /// drop glue, a handler, an abort consumer), by Core W name: its entry's lines.
    pub rows: BTreeMap<String, Vec<String>>,
    /// The `pub fn`s of package files whose committed `.iface` has no entry for them (a new
    /// `pub` item, or a private one made `pub`), each with its `.iface` path as shown.
    pub unpublished: BTreeMap<String, String>,
    /// Checked as a library (`weir check --lib`): no `main` is required.
    pub lib: bool,
    /// The files read by their committed entries alone, a module's imports (surface.md §11 "One
    /// module"): their units are checked only where a check reads them.
    pub imports: BTreeSet<FileId>,
    /// The `pub fn`s of `imports` the program calls that their `.iface` has no entry for: no
    /// body was loaded, and callers assume their declared bounds alone, as `Absent::fns`'.
    pub unentered: BTreeSet<String>,
    /// The functions of `imports` a `const`'s run may enter (R-Comptime), whose bodies are
    /// loaded beside their entries.
    pub run: BTreeSet<String>,
}

impl Interfaces {
    /// Whether function `f` is a header's with no body loaded.
    pub fn bodiless(&self, f: &str) -> bool {
        self.entries.get(f).is_some_and(|e| e.opaque) || self.unentered.contains(f)
    }
}

/// A `pub fn`'s entry in its file's committed `.iface`: the header and the indented lines as
/// `weir interface` prints them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IfaceEntry {
    /// The `.iface` file, as diagnostics show it.
    pub iface: String,
    pub header: String,
    pub lines: Vec<String>,
    /// Its header declares the function `const` (R-Comptime clause 8).
    pub evaluable: Evaluable,
    /// Its file is a header (another package's module, surface.md §11): the body was not
    /// loaded, and the function has no body to check.
    pub opaque: bool,
}

/// Whose code each loaded file is (surface.md §11), as the boundary R-Comptime clause 8 reads:
/// a package is identified by the root it was loaded from, never by its declared name. A row
/// copy (surface.md §10) is its origin's code, though its spans are the instantiating site's.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackageOf {
    /// Each package's name, as messages show it, by number.
    names: Vec<String>,
    files: BTreeMap<FileId, u32>,
    /// Each row copy of a function or handler, by its Core W name: what it copies.
    copies: BTreeMap<String, Copied>,
    /// Each row copy's item, whose spans were moved to the site that instantiates it: the file
    /// of what it copies.
    copy_items: BTreeMap<ItemId, FileId>,
}

/// What a row copy copies: the function or handler, by Core W name, and its file.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Copied {
    of: String,
    file: FileId,
}

/// Whose code a file's items are, as a package boundary reads it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Whose {
    /// The prelude: the language's own, in no package.
    Prelude,
    /// A user file outside every package: one group with every other such file.
    Loose,
    /// The package of that number (`PackageOf::name`).
    Package(u32),
}

impl PackageOf {
    /// Each `(file, root, name)`: `file` is in the package loaded from `root`, named `name`.
    pub fn new<K: Ord>(files: impl IntoIterator<Item = (FileId, K, String)>) -> PackageOf {
        let mut out = PackageOf::default();
        let mut roots: BTreeMap<K, u32> = BTreeMap::new();
        for (file, root, name) in files {
            let next = out.names.len() as u32;
            let n = *roots.entry(root).or_insert(next);
            if n == next {
                out.names.push(name);
            }
            out.files.insert(file, n);
        }
        out
    }

    /// The files' places of `by`, keeping the row copies recorded here.
    pub fn placed(self, by: &PackageOf) -> PackageOf {
        PackageOf {
            names: by.names.clone(),
            files: by.files.clone(),
            copies: self.copies,
            copy_items: self.copy_items,
        }
    }

    /// Records `copy` as a row copy of `of`, declared in `file`.
    pub fn copied(&mut self, copy: String, of: String, file: FileId) {
        self.copies.insert(copy, Copied { of, file });
    }

    /// Records `item` as a row copy of an item declared in `file`.
    pub fn copied_item(&mut self, item: ItemId, file: FileId) {
        self.copy_items.insert(item, file);
    }

    /// The file of what the row copy `item` copies, when it is one.
    pub fn copy_file(&self, item: ItemId) -> Option<FileId> {
        self.copy_items.get(&item).copied()
    }

    /// What function or handler `name` copies, when it is a row copy.
    pub fn origin(&self, name: &str) -> Option<&str> {
        self.copies.get(name).map(|c| c.of.as_str())
    }

    pub fn whose(&self, file: FileId) -> Whose {
        match file {
            FileId::Prelude => Whose::Prelude,
            FileId::User(_) => (self.files.get(&file)).map_or(Whose::Loose, |&n| Whose::Package(n)),
        }
    }

    /// Whose code item `i` is: its file's, or, for a row copy, its origin's.
    pub fn whose_item(&self, i: ItemRef) -> Whose {
        let copied = match i {
            ItemRef::Fn(f) => self.copies.get(&f.name),
            ItemRef::Handler(h) => self.copies.get(&h.name),
            ItemRef::Canon(c) => self.copies.get(&c.handler),
            _ => None,
        };
        self.whose(copied.map_or(i.span().file, |c| c.file))
    }

    pub fn name(&self, n: u32) -> &str {
        &self.names[n as usize]
    }
}

impl IfaceEntry {
    /// Whether the entry says the function destroys values of a type parameter.
    pub fn destroys(&self) -> bool {
        self.lines.iter().any(|l| l.starts_with(DESTROYS_VALUES))
    }
}

/// The atom of divergence, which rows and bounds name like an effect.
pub const DIVERGE: &str = "diverge";
/// The interface line of a unit that may perform `diverge`.
pub const MAY_DIVERGE: &str = "may diverge";
/// The interface line of a unit that may run foreign code no row declares (R-NoAmbient).
pub const RUNS_FOREIGN: &str = "runs foreign code";
/// The prefix of the interface line listing the atoms a unit may perform with no capability
/// other than `foreign`: declared extern row atoms, and `Alloc` of `task` (R-NoAmbient).
pub const PERFORMS_AMBIENT: &str = "performs with no capability: ";
/// The prefix of the interface line listing the type parameters a function destroys values of
/// (R-TypeBound clause 9): its callers destroy what they instantiate them with.
pub const DESTROYS_VALUES: &str = "destroys values of ";
/// The prefix of the interface line listing the parameters through whose owners a function
/// allocates or which it releases (R-Owner clause 5): its callers enter their arguments'
/// backings.
pub const ENTERS_BACKINGS: &str = "enters the backing of ";

impl SpansMut for EffectDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let EffectDecl {
            name: _,
            parents,
            ops,
            span,
            tparams,
        } = self;
        for p in parents {
            let EffectParent {
                name: _,
                span,
                ops: _,
            } = p;
            span.spans_mut(f);
        }
        for op in ops {
            let OpDecl {
                kind: _,
                name: _,
                params,
                ret,
                ret_span,
                row,
                terminates: _,
                ensures,
                span,
            } = op;
            params.spans_mut(f);
            ret.spans_mut(f);
            ret_span.spans_mut(f);
            row.spans_mut(f);
            ensures.spans_mut(f);
            span.spans_mut(f);
        }
        span.spans_mut(f);
        tparams.spans_mut(f);
    }
}

impl SpansMut for LimitItem {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let LimitItem {
            name: _,
            expr: _,
            span,
        } = self;
        span.spans_mut(f);
    }
}

impl SpansMut for StructDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let StructDecl {
            exported: _,
            name: _,
            shown: _,
            destr: _,
            fix: _,
            affine: _,
            copy: _,
            align,
            unsafe_portable: _,
            invariant,
            fields,
            on_abort: _,
            drop,
            span,
            tparams,
        } = self;
        align.spans_mut(f);
        invariant.spans_mut(f);
        fields.spans_mut(f);
        if let Some(DropDecl { caps, body }) = drop {
            caps.spans_mut(f);
            body.spans_mut(f);
        }
        span.spans_mut(f);
        tparams.spans_mut(f);
    }
}

impl SpansMut for EnumDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let EnumDecl {
            exported: _,
            name: _,
            shown: _,
            destr: _,
            fix: _,
            affine: _,
            copy: _,
            align,
            variants,
            span,
            tparams,
        } = self;
        align.spans_mut(f);
        for v in variants {
            let VariantDecl {
                name: _,
                shown: _,
                fields,
                names: _,
                span,
            } = v;
            fields.spans_mut(f);
            span.spans_mut(f);
        }
        span.spans_mut(f);
        tparams.spans_mut(f);
    }
}

impl SpansMut for Align {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Align { n: _, span } = self;
        span.spans_mut(f);
    }
}

impl SpansMut for FnDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let FnDecl {
            public: _,
            evaluable: _,
            is_unsafe: _,
            export: _,
            test: _,
            inline: _,
            name: _,
            caps,
            params,
            ret,
            ret_span,
            limit: _,
            limit_span: bound_span,
            requires,
            ensures,
            body,
            span,
            tparams,
        } = self;
        caps.spans_mut(f);
        params.spans_mut(f);
        ret.spans_mut(f);
        ret_span.spans_mut(f);
        bound_span.spans_mut(f);
        requires.spans_mut(f);
        ensures.spans_mut(f);
        body.spans_mut(f);
        span.spans_mut(f);
        tparams.spans_mut(f);
    }
}

impl SpansMut for ExternDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let ExternDecl {
            abi: _,
            name: _,
            params,
            ret,
            ret_span,
            row: _,
            link: _,
            body,
            span,
        } = self;
        params.spans_mut(f);
        ret.spans_mut(f);
        ret_span.spans_mut(f);
        body.spans_mut(f);
        span.spans_mut(f);
    }
}

impl SpansMut for ConstDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        // An evaluation's note is written after the spans are final; values hold no span.
        let ConstDecl {
            public: _,
            name: _,
            ty,
            ty_span,
            caps,
            body,
            span,
            eval: _,
        } = self;
        ty.spans_mut(f);
        ty_span.spans_mut(f);
        caps.spans_mut(f);
        body.spans_mut(f);
        span.spans_mut(f);
    }
}

impl SpansMut for HandlerDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let HandlerDecl {
            name: _,
            effect: _,
            caps,
            fields,
            attrs: _,
            foreign: _,
            clauses,
            finally,
            finally_cap: _,
            span,
            open,
            tparams,
            effect_args,
        } = self;
        caps.spans_mut(f);
        fields.spans_mut(f);
        for c in clauses {
            let Clause {
                kind: _,
                inline: _,
                op: _,
                params,
                cont: _,
                body,
                span,
            } = c;
            params.spans_mut(f);
            body.spans_mut(f);
            span.spans_mut(f);
        }
        finally.spans_mut(f);
        span.spans_mut(f);
        open.spans_mut(f);
        tparams.spans_mut(f);
        effect_args.spans_mut(f);
    }
}

impl SpansMut for CanonDecl {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let CanonDecl {
            tparams,
            effect: _,
            effect_span,
            effect_args,
            handler: _,
            handler_span,
            targs,
            overrides,
            span,
        } = self;
        tparams.spans_mut(f);
        effect_span.spans_mut(f);
        effect_args.spans_mut(f);
        handler_span.spans_mut(f);
        targs.spans_mut(f);
        overrides.iter_mut().for_each(|o| o.span.spans_mut(f));
        span.spans_mut(f);
    }
}
