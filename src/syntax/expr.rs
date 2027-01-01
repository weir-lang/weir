//! Expressions and blocks: `Expr`, `ExprKind`, `Block`, `Stmt`, their identities, the
//! capability arguments a call or `with` passes (`CapArg`), the `const` values `fill_values`
//! writes in (`ConstValue`), and the child walk (`Child::try_children`).

use std::fmt;
use std::ops::ControlFlow;
use std::sync::Arc;

use super::*;

/// Expression identity, assigned by the parser: the item, and a number dense within it, so an
/// edit inside one item renumbers no other item's nodes. Index per-node tables with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ExprId {
    pub item: ItemId,
    pub local: u32,
}

/// Block identity, numbered like `ExprId`; `(BlockId, statement index)` keys per-statement facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct BlockId {
    pub item: ItemId,
    pub local: u32,
}

/// How many `ExprId`s and `BlockId`s one item has handed out: every local number is below them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ItemNodes {
    pub exprs: u32,
    pub blocks: u32,
}

/// A `const`'s value with its declared type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ConstValue {
    pub ty: Ty,
    pub value: Frozen,
}

impl ConstValue {
    /// The value as a fact term's constant: an integer of any type (W-Const clause 3).
    pub fn as_int(&self) -> Option<i128> {
        match self.value {
            Frozen::Int(n) => Some(n),
            _ => None,
        }
    }

    /// The value as a type's length: a `usize` (W-Const clause 3).
    pub fn as_len(&self) -> Option<u64> {
        match (&self.ty, &self.value) {
            (Ty::Fixed(IntTy::Usize), Frozen::Int(n)) => u64::try_from(*n).ok(),
            _ => None,
        }
    }
}

/// A value of a frozen type (W-Const clause 1): it reaches no storage, so it is the same
/// wherever it is used.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Frozen {
    Unit,
    Bool(bool),
    /// An `Int` or a fixed-width integer, of the type that holds it.
    Int(i128),
    /// An `f32` or `f64` by its bits, of the type that holds it.
    Float(u64),
    Char(char),
    Str(String),
    /// An `Array[n] u8`'s elements, held as bytes (R-Array: a byte array's store).
    Bytes(Vec<u8>),
    /// A shared `&Slice u8` view's bytes: a use is a static view of them, as a byte string is.
    View(Vec<u8>),
    /// An `Array[n] T`'s elements, in index order.
    Array(Vec<Frozen>),
    /// A struct's fields, in declaration order.
    Struct(Vec<Frozen>),
    /// An enum value: its variant's name and payloads.
    Variant(String, Vec<Frozen>),
}

/// A capability argument with its source range.
#[derive(Clone, Debug, PartialEq)]
pub struct CapArg {
    pub kind: CapArgKind,
    pub span: Span,
}

/// A named token, or the `alloc`/`free` capability of a region owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CapArgKind {
    Name(String),
    Region(String, RegionCap),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionCap {
    Alloc,
    Free,
}

impl fmt::Display for CapArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.kind.fmt(f)
    }
}

impl fmt::Display for CapArgKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapArgKind::Name(n) => Name::plain(n).fmt(f),
            CapArgKind::Region(r, RegionCap::Alloc) => emit!(f; Name::plain(r), ".alloc"),
            CapArgKind::Region(r, RegionCap::Free) => emit!(f; Name::plain(r), ".free"),
        }
    }
}

impl SpansMut for CapArg {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let CapArg { kind: _, span } = self;
        span.spans_mut(f);
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
    /// The closing `}`: where the block's scope ends.
    pub end: Span,
    pub id: BlockId,
}

impl Block {
    /// Whether the first call it makes is `slot_next`, as an executor's worker's is: a `par`
    /// branch that has not begun may then be handed the run by a thread whose tasks yield
    /// (core.md §4 *Device turn*).
    pub fn begins_at_next(&self) -> bool {
        match (self.stmts.first(), &self.tail) {
            (Some(Stmt::Let { init: e, .. } | Stmt::Expr(e)), _) => e.begins_at_next(),
            (None, Some(e)) => e.begins_at_next(),
            (None, None) => false,
        }
    }
}

impl Block {
    /// Whether it is an executor's worker and no more: `loop { if slot_next(self.s) { … } else if
    /// slot_inflight(self.s) > 0 { … } else { break } }`, on one table of the handler's. Begun where
    /// that has nothing ready, running or in flight it does nothing, so a `par` of such branches that
    /// do not read which they are may start one once there is work for it (rt.c `WeirCrew`).
    pub fn is_worker(&self) -> bool {
        let Some(ExprKind::Loop(None, b)) = self.only() else {
            return false;
        };
        let Some(ExprKind::If(ready, _, rest)) = b.only() else {
            return false;
        };
        let Some(ExprKind::If(flying, _, none)) = rest.only() else {
            return false;
        };
        let ExprKind::Binary(BinOp::Gt, n, zero) = &flying.kind else {
            return false;
        };
        let table = ready.table_of(SlotOp::Next);
        table.is_some()
            && table == n.table_of(SlotOp::Inflight)
            && matches!(zero.kind, ExprKind::Int(0) | ExprKind::IntLit(0, _))
            && matches!(none.only(), Some(ExprKind::Break(None, None)))
    }

    /// Its one expression, if that is all it has.
    fn only(&self) -> Option<&ExprKind> {
        match (&self.stmts[..], &self.tail) {
            ([], Some(e)) => Some(&e.kind),
            ([Stmt::Expr(e)], None) => Some(&e.kind),
            _ => None,
        }
    }
}

impl Expr {
    /// The field `s` where it is `op(self.s)`.
    fn table_of(&self, op: SlotOp) -> Option<&str> {
        let ExprKind::Call { callee, args, .. } = &self.kind else {
            return None;
        };
        match &args[..] {
            [e] if Builtin::from_name(callee) == Some(Builtin::Slot(op)) => match &e.kind {
                ExprKind::Field(of, s) => {
                    matches!(&of.kind, ExprKind::Var(v) if v == "self").then_some(s.as_str())
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn begins_at_next(&self) -> bool {
        match &self.kind {
            ExprKind::Loop(_, b)
            | ExprKind::Block(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b) => b.begins_at_next(),
            ExprKind::If(c, ..) => c.begins_at_next(),
            ExprKind::Call { callee, .. } => {
                Builtin::from_name(callee) == Some(Builtin::Slot(SlotOp::Next))
            }
            _ => false,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<Ty>,
        /// The written type, when there is one.
        ty_span: Span,
        init: Expr,
        span: Span,
    },
    Expr(Expr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Lt,
    Gt,
    Le,
    Ge,
    Eq,
    WrapAdd,
    WrapSub,
    WrapMul,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Guard {
    Block(Block),
    /// `e on_abort x`: the canonical consumer of `x`'s type (R-Canonical); the span is `x`'s.
    Canonical(String, Span),
}

/// One capture of a `held` argument's `move(…)` list (R-Held clauses 4 and 9): local `name`
/// (at `span`) moves into the task, and `guard`, if written, consumes it where the task is
/// cancelled before it starts.
#[derive(Clone, Debug, PartialEq)]
pub struct Moved {
    pub name: String,
    pub span: Span,
    pub guard: Option<Guard>,
}

/// `f: e` in a struct literal or `new`; the span is the field name's.
#[derive(Clone, Debug, PartialEq)]
pub struct FieldInit {
    pub name: String,
    pub span: Span,
    pub value: Expr,
}

/// What `new` places in its allocation: a struct literal's fields, a variant's payload
/// (`None` for a nullary variant written without parentheses), or, `new[c] (e)`, the value of
/// any expression, moved in (the `New`'s `name` and `targs` are then empty).
#[derive(Clone, Debug, PartialEq)]
pub enum NewInit {
    Struct(Vec<FieldInit>),
    Variant(Option<Vec<Expr>>),
    Value(Box<Expr>),
}

impl NewInit {
    /// The operands in evaluation order.
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let (fields, args) = match self {
            NewInit::Struct(fs) => (fs.as_slice(), &[][..]),
            NewInit::Variant(a) => (&[][..], a.as_deref().unwrap_or(&[])),
            NewInit::Value(e) => (&[][..], std::slice::from_ref(&**e)),
        };
        fields.iter().map(|f| &f.value).chain(args)
    }

    pub fn exprs_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        let (fields, args) = match self {
            NewInit::Struct(fs) => (fs.as_mut_slice(), &mut [][..]),
            NewInit::Variant(a) => (&mut [][..], a.as_deref_mut().unwrap_or(&mut [])),
            NewInit::Value(e) => (&mut [][..], std::slice::from_mut(&mut **e)),
        };
        fields.iter_mut().map(|f| &mut f.value).chain(args)
    }
}

/// One variant a `match` arm tests: `V`, `V()` or `V(b₁, …)`.
#[derive(Clone, Debug, PartialEq)]
pub struct VariantPat {
    pub variant: String,
    pub variant_span: Span,
    pub binders: Vec<(String, Span)>,
    pub has_parens: bool,
}

/// `V₁(…) | V₂(…) | … => body`: an arm with several variants binds only `_` (the parser
/// rejects a name there), so its body is the same code for each.
#[derive(Clone, Debug, PartialEq)]
pub struct MatchArm {
    pub pats: Vec<VariantPat>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    pub id: ExprId,
}

impl ExprKind {
    /// The length an argument expression writes (`array_repeat(x, n)`): an integer literal, or a
    /// `const`, unvalued while it has no value; `None` for any other expression or a value that
    /// is no `usize`.
    pub fn as_len(&self) -> Option<Len> {
        match self {
            ExprKind::Int(n) => u64::try_from(*n).ok().map(Len::Lit),
            ExprKind::IntLit(n, _) => Some(Len::Lit(*n)),
            ExprKind::Const(c, Some(v)) => {
                v.as_len().map(|n| Len::Const(c.as_str().into(), Some(n)))
            }
            ExprKind::Const(c, None) => Some(Len::Const(c.as_str().into(), None)),
            _ => None,
        }
    }
}

impl Expr {
    /// Whether `self` denotes storage; anything else is evaluated into a temporary.
    pub fn is_place(&self) -> bool {
        match &self.kind {
            ExprKind::Var(_) => true,
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
                b.is_place()
            }
            _ => false,
        }
    }

    /// Whether `self` is `array_empty<T>()`, a constant whatever `T` is (W-Const clause 7).
    pub fn is_empty_array(&self) -> bool {
        matches!(&self.kind, ExprKind::Call { callee, .. } if callee == ArrayOp::Empty.name())
    }

    /// Whether `self` is written as a constant (W-Const clause 7): a literal, a negative one, a
    /// `const` or a field of one, an empty array, or an array, struct or variant (`variant`
    /// answers for a name) of constants. It runs no code.
    pub fn is_constant(&self, variant: &impl Fn(&str) -> bool) -> bool {
        fn const_path(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Const(..) => true,
                ExprKind::Field(b, _) => const_path(b),
                _ => false,
            }
        }
        let all = |es: &[Expr]| es.iter().all(|x| x.is_constant(variant));
        match &self.kind {
            ExprKind::Var(n) => variant(n),
            ExprKind::ArrayLit(es) => all(es),
            ExprKind::StructLit(_, _, fs) => fs.iter().all(|f| f.value.is_constant(variant)),
            ExprKind::Call {
                callee, caps, args, ..
            } => {
                caps.is_empty()
                    && match Builtin::from_name(callee) {
                        Some(
                            Builtin::Array(ArrayOp::Empty | ArrayOp::Repeat)
                            | Builtin::Proved(ProvedOp::Sub)
                            | Builtin::Float(FloatOp::Neg),
                        ) => true,
                        Some(_) => false,
                        None => variant(callee),
                    }
                    && all(args)
            }
            _ => self.is_literal() || const_path(self),
        }
    }

    /// Whether `self` is a constant whose borrow, at a frozen type, is of the one read-only copy
    /// the program keeps (W-Const clause 7): any but one whose `array_repeat`s make a table of
    /// more than `STATIC_REPEAT` elements, or of `const`s, or of a length that is a name.
    pub fn is_static(&self, variant: &impl Fn(&str) -> bool) -> bool {
        self.is_constant(variant) && self.repeats_fit(1)
    }

    /// Whether constant `self`, written `times` times, stays within `STATIC_REPEAT`.
    fn repeats_fit(&self, times: u64) -> bool {
        match &self.kind {
            ExprKind::Const(..) | ExprKind::Field(..) => times == 1,
            ExprKind::ArrayLit(es) => es.iter().all(|x| x.repeats_fit(times)),
            ExprKind::StructLit(_, _, fs) => fs.iter().all(|f| f.value.repeats_fit(times)),
            ExprKind::Call { callee, args, .. } if callee == ArrayOp::Repeat.name() => {
                let [x, n] = &args[..] else {
                    return false;
                };
                let n = match n.kind {
                    ExprKind::IntLit(n, _) => Some(n),
                    ExprKind::Int(n) => u64::try_from(n).ok(),
                    _ => None,
                };
                n.map(|n| n.saturating_mul(times))
                    .is_some_and(|n| n <= STATIC_REPEAT && x.repeats_fit(n.max(2)))
            }
            ExprKind::Call { args, .. } => args.iter().all(|x| x.repeats_fit(times)),
            _ => true,
        }
    }

    /// Whether `self` is a literal: a value written out, which runs no code and reads nothing.
    pub fn is_literal(&self) -> bool {
        matches!(
            self.kind,
            ExprKind::Unit
                | ExprKind::Int(_)
                | ExprKind::IntLit(..)
                | ExprKind::FloatLit(..)
                | ExprKind::Bool(_)
                | ExprKind::Char(_)
                | ExprKind::Str(_)
                | ExprKind::ByteStr(_)
        )
    }
}

/// The most elements the `array_repeat`s of one static make (W-Const clause 7).
const STATIC_REPEAT: u64 = 1 << 16;

/// A node of a body: a block or an expression (`Child::try_children`).
#[derive(Clone, Copy)]
pub enum Child<'a> {
    Expr(&'a Expr),
    Block(&'a Block),
}

/// `Child`, mutably.
pub enum ChildMut<'a> {
    Expr(&'a mut Expr),
    Block(&'a mut Block),
}

impl ChildMut<'_> {
    pub fn reborrow(&mut self) -> ChildMut<'_> {
        match self {
            ChildMut::Expr(e) => ChildMut::Expr(e),
            ChildMut::Block(b) => ChildMut::Block(b),
        }
    }
}

/// `children!(Child, ref-mutability, iter, exprs)`: the one exhaustive walk over a node's direct
/// children, one body for both reference kinds. A walker matches the kinds it treats apart and
/// leaves the rest to it.
macro_rules! children {
    ($node:ident, ($($m:tt)?), $iter:ident, $exprs:ident) => {
        impl<'a> $node<'a> {
            /// The node's direct children in evaluation order, passed to `f` until it breaks: a
            /// block's statement expressions (a `let`'s initialiser) and tail; an expression's
            /// operands and blocks, a closure's `move(…)` guards before its body (they run at
            /// the task's start, R-Held).
            pub fn try_children<B>(
                self,
                f: &mut impl FnMut($node<'a>) -> ControlFlow<B>,
            ) -> ControlFlow<B> {
                use $node::{Block as B_, Expr as E};
                let e = match self {
                    B_(b) => {
                        for s in &$($m)? b.stmts {
                            match s {
                                Stmt::Let { init: x, .. } | Stmt::Expr(x) => f(E(x))?,
                            }
                        }
                        return match &$($m)? b.tail {
                            Some(t) => f(E(t)),
                            None => ControlFlow::Continue(()),
                        };
                    }
                    E(e) => e,
                };
                match &$($m)? e.kind {
                    ExprKind::Unit
                    | ExprKind::Int(_)
                    | ExprKind::IntLit(..)
                    | ExprKind::FloatLit(..)
                    | ExprKind::Bool(_)
                    | ExprKind::Char(_)
                    | ExprKind::Str(_)
                    | ExprKind::ByteStr(_)
                    | ExprKind::Const(..)
                    | ExprKind::Var(_)
                    | ExprKind::Discard(_)
                    | ExprKind::Forget(_)
                    | ExprKind::Destroy { .. }
                    | ExprKind::Cancel(_)
                    | ExprKind::Return(None)
                    | ExprKind::Break(_, None)
                    | ExprKind::Continue(_)
                    | ExprKind::Hole(..)
                    | ExprKind::Reflect(_)
                    | ExprKind::ReflectLit { clause: None, .. }
                    | ExprKind::Uninit => ControlFlow::Continue(()),
                    ExprKind::StructLit(_, _, fs) => {
                        fs.$iter().try_for_each(|v| f(E(&$($m)? v.value)))
                    }
                    ExprKind::New { init, .. } => init.$exprs().try_for_each(|x| f(E(x))),
                    ExprKind::Field(x, _)
                    | ExprKind::ReflectField(x, _)
                    | ExprKind::Borrow(_, x)
                    | ExprKind::Deref(x, _)
                    | ExprKind::Event(x)
                    | ExprKind::Resume(_, x)
                    | ExprKind::Abort(x)
                    | ExprKind::Return(Some(x))
                    | ExprKind::Break(_, Some(x))
                    | ExprKind::Dyn { closure: x, .. } => f(E(x)),
                    ExprKind::Assign(a, b) | ExprKind::Binary(_, a, b) => {
                        f(E(a))?;
                        f(E(b))
                    }
                    ExprKind::Call { args, .. }
                    | ExprKind::Perform { args, .. }
                    | ExprKind::ArrayLit(args) => args.$iter().try_for_each(|x| f(E(x))),
                    ExprKind::If(c, t, el) => {
                        f(E(c))?;
                        f(B_(t))?;
                        f(B_(el))
                    }
                    ExprKind::With { args, body, .. } => {
                        args.$iter().try_for_each(|x| f(E(x)))?;
                        f(B_(body))
                    }
                    ExprKind::Par { n: x, body, .. } => {
                        f(E(x))?;
                        f(B_(body))
                    }
                    ExprKind::For { lo, hi, body, .. } => {
                        f(E(lo))?;
                        f(E(hi))?;
                        f(B_(body))
                    }
                    ExprKind::Activate { body, .. }
                    | ExprKind::Loop(_, body)
                    | ExprKind::Block(body)
                    | ExprKind::Shield(body)
                    | ExprKind::Within(_, body)
                    | ExprKind::Unsafe(body)
                    | ExprKind::WithCanon { body, .. }
                    | ExprKind::FieldLoop { body, .. }
                    | ExprKind::ReflectLit {
                        clause: Some(FieldClause { value: body, .. }),
                        ..
                    } => f(B_(body)),
                    ExprKind::Closure { body, moves, .. } => {
                        for m in moves.$iter() {
                            if let Some(Guard::Block(b)) = &$($m)? m.guard {
                                f(B_(b))?;
                            }
                        }
                        f(B_(body))
                    }
                    ExprKind::OnAbort(x, g) => {
                        f(E(x))?;
                        match g {
                            Guard::Block(b) => f(B_(b)),
                            Guard::Canonical(..) => ControlFlow::Continue(()),
                        }
                    }
                    ExprKind::Match {
                        scrutinee, arms, ..
                    } => {
                        f(E(scrutinee))?;
                        arms.$iter().try_for_each(|a| f(E(&$($m)? a.body)))
                    }
                    ExprKind::VariantMatch {
                        scrutinee,
                        then,
                        otherwise,
                        ..
                    } => {
                        f(E(scrutinee))?;
                        f(E(then))?;
                        f(E(otherwise))
                    }
                    ExprKind::ReflectMatch { scrutinee, arm, .. } => {
                        f(E(scrutinee))?;
                        f(E(arm))
                    }
                }
            }

            /// `try_children`, every child.
            pub fn children(self, mut f: impl FnMut($node<'a>)) {
                let ControlFlow::Continue(()) = self.try_children(&mut |c| {
                    f(c);
                    ControlFlow::<std::convert::Infallible>::Continue(())
                });
            }
        }
    };
}

children!(Child, (), iter, exprs);
children!(ChildMut, (mut), iter_mut, exprs_mut);

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Unit,
    Int(i64),
    Bool(bool),
    /// `'a'`: a `char` literal, a scalar value by construction (R-Char).
    Char(char),
    Str(String),
    /// `b"…"`: a shared `&Slice u8` view of static bytes, borrowing nothing (decision 4298).
    ByteStr(Vec<u8>),
    Var(String),
    StructLit(String, Vec<(Ty, Span)>, Vec<FieldInit>),
    /// `new[c] N<T> { … }`, `new[c] V<T>(…)` or `new[c] (e)`: allocates through `c`; the type is
    /// `Box[region(c)] N<T>`, `Box[region(c)] E<T>` for a variant of enum `E`, or
    /// `Box[region(c)] τ` for an `e` of type `τ`.
    New {
        cap: CapArg,
        name: String,
        targs: Vec<(Ty, Span)>,
        init: NewInit,
    },
    /// `[e1, …, en]`: an `Array[n] T` of its operands in order, each moved in (R-Array).
    ArrayLit(Vec<Expr>),
    Field(Box<Expr>, String),
    Borrow(Mutability, Box<Expr>),
    /// `*e`, or `*[pa] g`: a `Gen[r] T` handle's node in place, under the generation check
    /// against the `Panic` capability `pa` (R-GenCheck); empty for every other dereference.
    Deref(Box<Expr>, Vec<CapArg>),
    Assign(Box<Expr>, Box<Expr>),
    Call {
        callee: String,
        targs: Vec<(Ty, Span)>,
        caps: Vec<CapArg>,
        args: Vec<Expr>,
    },
    Perform {
        cap: String,
        op: String,
        args: Vec<Expr>,
    },
    If(Box<Expr>, Block, Block),
    With {
        cap: String,
        handler: String,
        /// The handler's name, where it is written.
        handler_span: Span,
        targs: Vec<(Ty, Span)>,
        caps: Vec<CapArg>,
        args: Vec<Expr>,
        body: Block,
    },
    /// `with r { … }`: activation; `r.alloc` is available inside (R-Owner).
    Activate {
        region: String,
        body: Block,
    },
    Discard(String),
    Forget(String),
    Destroy {
        caps: Option<Vec<CapArg>>,
        var: String,
    },
    Event(Box<Expr>),
    Loop(Option<String>, Block),
    /// `for ['l] x in lo..hi { body }` (`..=` when `inclusive`): a counted loop. `lo` and `hi`
    /// are evaluated once, at entry, and the body runs once per integer from `lo` up to `hi`
    /// (exclusive, or inclusive), with `x` bound fresh to it; nothing the body does changes
    /// the trip count, so the loop performs no `diverge` (R-NoAmbient clause 1).
    For {
        label: Option<String>,
        var: String,
        var_span: Span,
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
        body: Block,
    },
    Block(Block),
    Shield(Block),
    /// `within B { … }`: the block, checked as a call of a local function bounded by `B`
    /// (R-Residual); the `effect-row` monitor pushes a bounded frame for it.
    Within(BoundExpr, Block),
    /// `unsafe { … }`: the block, in which the U1/U2 raw built-ins are allowed (R-UnsafeScope).
    Unsafe(Block),
    OnAbort(Box<Expr>, Guard),
    /// `move(m̄) fn[c̄] |x̄: T̄| -> U { … }`: `moves` empty for a closure without a `move(…)`
    /// list, which only a `held` argument has (R-Held).
    Closure {
        rparams: Vec<String>,
        caps: Vec<CapParam>,
        params: Vec<Param>,
        ret: Ty,
        body: Block,
        moves: Vec<Moved>,
    },
    /// `dyn[c] fn[c̄] |x̄: T̄| -> U { … }` (or `dyn[c] mut …`, `dyn[c] [mut] & …`): boxes the
    /// closure literal (always an `ExprKind::Closure`) through allocator `c`, its captures
    /// copied or moved into the box; the type is `Box[region(c)] dyn [mut] [&] fn[c̄](T̄) -> U`
    /// (R-Dyn), `&` (`DynHolds::Borrows`) where it may capture a borrow.
    Dyn {
        cap: CapArg,
        mutability: Mutability,
        holds: DynHolds,
        closure: Box<Expr>,
    },
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Resume(String, Box<Expr>),
    Cancel(String),
    /// `abort(v)` in a `fallible` clause: the `with` evaluates to `v`.
    Abort(Box<Expr>),
    /// `par[th] i in 0..n { b }`: evaluates the width `n`, an integer expression, once, runs
    /// `b` on that many simulated threads, `i` (of `n`'s type) bound to the branch index, and
    /// joins them (R-Par). `cap_span` is `th`'s.
    Par {
        cap: String,
        cap_span: Span,
        var: String,
        n: Box<Expr>,
        body: Block,
    },
    Match {
        mode: MatchMode,
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Return(Option<Box<Expr>>),
    Break(Option<String>, Option<Box<Expr>>),
    Continue(Option<String>),
    /// A fixed-width or large integer literal (R-IntLit); `None` when unsuffixed and > `i64::MAX`.
    IntLit(u64, Option<IntTy>),
    /// A float literal's digits as written, without its suffix (R-FloatLit), rounded to its
    /// type where it is typed, so an `f32` literal is rounded once.
    FloatLit(Box<str>, Option<FloatTy>),
    /// `?name` or `?name: T`: a typed hole (W-Hole). It types as `T`, or as anything untyped.
    Hole(String, Option<(Ty, Span)>),
    /// `uninit`: the initializer of `let x: T = uninit;` (R-Init). The local starts with no value;
    /// its fields are initialised one by one, and it is usable once every field is.
    Uninit,
    /// A use of `const` `name` (systems.md §12.3): a fresh copy of its value, which
    /// `fill_values` writes in; `None` while the `const` has none (R-Comptime clause 2).
    Const(String, Option<Arc<ConstValue>>),
    /// `with c = canon E<τ̄>[caps] { … }`: installs the canonical handler of `E` at `τ̄`, found
    /// in the `canon` table where the types are known (R-Canon).
    WithCanon {
        cap: String,
        effect: String,
        effect_span: Span,
        targs: Vec<(Ty, Span)>,
        caps: Vec<CapArg>,
        body: Block,
    },
    /// `comptime for x in d { … }`: the block once per variant or field of a reflected type,
    /// checked once for an abstract one (W-FieldLoop); a field binder also names its type.
    FieldLoop {
        var: String,
        var_span: Span,
        domain: LoopDomain,
        body: Block,
    },
    /// `x.[f]`: the place of the field the loop binder `f` stands for, under `x`.
    ReflectField(Box<Expr>, String),
    /// `f.name`, `f.index`, `v.name`, `v.index`, `type_name<T>()`.
    Reflect(ReflectQuery),
    /// `match &x { [v](p) => e₁, _ => e₂ }`: `e₁` when `x` holds the variant the loop binder
    /// `v` stands for, its payload borrowed as `p` (usable only as `p.[f]`), else `e₂`.
    VariantMatch {
        mutability: Mutability,
        scrutinee: Box<Expr>,
        variant: String,
        variant_span: Span,
        binder: Option<(String, Span)>,
        then: Box<Expr>,
        otherwise: Box<Expr>,
    },
    /// `T { [f]: e }` (domain `Fields(T)`) or `[v] { [f]: e }` (`VariantFields(v)`): a value of
    /// struct `T`, or of variant `v`, built from `e` evaluated once per field in declaration
    /// order with `f` bound to it (W-FieldLoop clause 5); the literal owns the fields it has
    /// evaluated, destroyed last first by an abort or exit out of `e`. `[v] {}` has no clause:
    /// variant `v` of a type whose variants have no payload field, evaluating nothing.
    ReflectLit {
        domain: LoopDomain,
        clause: Option<FieldClause>,
    },
    /// `comptime match &x { [v](p) => e }` (or `&mut x`): `v` bound to the variant `x` holds,
    /// as a variant loop over `x`'s type binds it, and `e` run once for it with `p` its view
    /// (W-FieldLoop clause 6); no other arm.
    ReflectMatch {
        mutability: Mutability,
        scrutinee: Box<Expr>,
        variant: String,
        variant_span: Span,
        binder: Option<(String, Span)>,
        arm: Box<Expr>,
    },
}

/// What a `comptime for` ranges over.
#[derive(Clone, Debug, PartialEq)]
pub enum LoopDomain {
    /// `variants<T>()`: each variant of an enum, or a struct's one variant.
    Variants(Ty, Span),
    /// `fields<T>()`: each field of a struct.
    Fields(Ty, Span),
    /// `v.fields()`: each payload field of the variant loop binder `v`.
    VariantFields(String, Span),
}

/// A reflected literal's `[f]: e`: the field binder and `e` as a one-expression block, checked
/// once as a field loop's body.
#[derive(Clone, Debug, PartialEq)]
pub struct FieldClause {
    pub field: String,
    pub field_span: Span,
    pub value: Block,
}

/// A compile-time constant of a reflected declaration.
#[derive(Clone, Debug, PartialEq)]
pub enum ReflectQuery {
    /// `b.name`: the field's or variant's name (`Str`).
    Name(String),
    /// `b.index`: its position in declaration order (`usize`).
    Index(String),
    /// `type_name<T>()`: the type's name as written in its declaration (`Str`).
    TypeName(Ty, Span),
}

/// How a `match` reads its scrutinee: by value (`match x`), or through a borrow it makes
/// (`match &x`, `match &mut x`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchMode {
    Value,
    Borrow(Mutability),
}

impl MatchMode {
    /// The scrutinee's written prefix: none, `&` or `&mut `.
    pub fn prefix(self) -> &'static str {
        match self {
            MatchMode::Value => "",
            MatchMode::Borrow(m) => m.prefix(),
        }
    }
}

impl SpansMut for Block {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Block {
            stmts,
            tail,
            span,
            end,
            id: _,
        } = self;
        for s in stmts {
            match s {
                Stmt::Let {
                    name: _,
                    ty,
                    ty_span,
                    init,
                    span,
                } => {
                    ty.spans_mut(f);
                    ty_span.spans_mut(f);
                    init.spans_mut(f);
                    span.spans_mut(f);
                }
                Stmt::Expr(e) => e.spans_mut(f),
            }
        }
        tail.spans_mut(f);
        span.spans_mut(f);
        end.spans_mut(f);
    }
}

impl SpansMut for Expr {
    fn spans_mut(&mut self, f: &mut dyn FnMut(&mut Span)) {
        let Expr { kind, span, id: _ } = self;
        span.spans_mut(f);
        match kind {
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Var(_)
            | ExprKind::Discard(_)
            | ExprKind::Forget(_)
            | ExprKind::Cancel(_)
            | ExprKind::Continue(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Uninit
            | ExprKind::Const(..) => {}
            ExprKind::StructLit(_, targs, fields) => {
                targs.spans_mut(f);
                field_inits(fields, f);
            }
            ExprKind::New {
                cap,
                name: _,
                targs,
                init,
            } => {
                cap.spans_mut(f);
                targs.spans_mut(f);
                match init {
                    NewInit::Struct(fields) => field_inits(fields, f),
                    NewInit::Variant(args) => args.spans_mut(f),
                    NewInit::Value(x) => x.spans_mut(f),
                }
            }
            ExprKind::Deref(x, caps) => {
                caps.spans_mut(f);
                x.spans_mut(f);
            }
            ExprKind::Dyn { cap, closure, .. } => {
                cap.spans_mut(f);
                closure.spans_mut(f);
            }
            ExprKind::Field(x, _)
            | ExprKind::Borrow(_, x)
            | ExprKind::Event(x)
            | ExprKind::Resume(_, x)
            | ExprKind::Abort(x) => x.spans_mut(f),
            ExprKind::Assign(a, b) | ExprKind::Binary(_, a, b) => {
                a.spans_mut(f);
                b.spans_mut(f);
            }
            ExprKind::Call {
                callee: _,
                targs,
                caps,
                args,
            } => {
                targs.spans_mut(f);
                caps.spans_mut(f);
                args.spans_mut(f);
            }
            ExprKind::Perform {
                cap: _,
                op: _,
                args,
            } => args.spans_mut(f),
            ExprKind::ArrayLit(args) => args.spans_mut(f),
            ExprKind::If(c, t, e) => {
                c.spans_mut(f);
                t.spans_mut(f);
                e.spans_mut(f);
            }
            ExprKind::With {
                cap: _,
                handler: _,
                handler_span,
                targs,
                caps,
                args,
                body,
            } => {
                handler_span.spans_mut(f);
                targs.spans_mut(f);
                caps.spans_mut(f);
                args.spans_mut(f);
                body.spans_mut(f);
            }
            ExprKind::Activate { region: _, body }
            | ExprKind::Loop(_, body)
            | ExprKind::Block(body)
            | ExprKind::Shield(body)
            | ExprKind::Within(_, body)
            | ExprKind::Unsafe(body) => body.spans_mut(f),
            ExprKind::Destroy { caps, var: _ } => caps.spans_mut(f),
            ExprKind::OnAbort(x, g) => {
                x.spans_mut(f);
                match g {
                    Guard::Block(b) => b.spans_mut(f),
                    Guard::Canonical(_, s) => s.spans_mut(f),
                }
            }
            ExprKind::Closure {
                rparams: _,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                for Moved {
                    name: _,
                    span,
                    guard,
                } in moves
                {
                    span.spans_mut(f);
                    match guard {
                        Some(Guard::Block(b)) => b.spans_mut(f),
                        Some(Guard::Canonical(_, s)) => s.spans_mut(f),
                        None => {}
                    }
                }
                caps.spans_mut(f);
                params.spans_mut(f);
                ret.spans_mut(f);
                body.spans_mut(f);
            }
            ExprKind::Par {
                cap: _,
                cap_span,
                var: _,
                n,
                body,
            } => {
                cap_span.spans_mut(f);
                n.spans_mut(f);
                body.spans_mut(f);
            }
            ExprKind::Match {
                mode: _,
                scrutinee,
                arms,
            } => {
                scrutinee.spans_mut(f);
                for a in arms {
                    let MatchArm { pats, body, span } = a;
                    for VariantPat {
                        variant: _,
                        variant_span,
                        binders,
                        has_parens: _,
                    } in pats
                    {
                        variant_span.spans_mut(f);
                        binders.spans_mut(f);
                    }
                    body.spans_mut(f);
                    span.spans_mut(f);
                }
            }
            ExprKind::Return(x) | ExprKind::Break(_, x) => x.spans_mut(f),
            ExprKind::WithCanon {
                cap: _,
                effect: _,
                effect_span,
                targs,
                caps,
                body,
            } => {
                effect_span.spans_mut(f);
                targs.spans_mut(f);
                caps.spans_mut(f);
                body.spans_mut(f);
            }
            ExprKind::For {
                label: _,
                var: _,
                var_span,
                lo,
                hi,
                inclusive: _,
                body,
            } => {
                var_span.spans_mut(f);
                lo.spans_mut(f);
                hi.spans_mut(f);
                body.spans_mut(f);
            }
            ExprKind::FieldLoop {
                var: _,
                var_span,
                domain,
                body,
            } => {
                var_span.spans_mut(f);
                match domain {
                    LoopDomain::Variants(t, s) | LoopDomain::Fields(t, s) => {
                        t.spans_mut(f);
                        s.spans_mut(f);
                    }
                    LoopDomain::VariantFields(_, s) => s.spans_mut(f),
                }
                body.spans_mut(f);
            }
            ExprKind::ReflectField(x, _) => x.spans_mut(f),
            ExprKind::Reflect(q) => match q {
                ReflectQuery::Name(_) | ReflectQuery::Index(_) => {}
                ReflectQuery::TypeName(t, s) => {
                    t.spans_mut(f);
                    s.spans_mut(f);
                }
            },
            ExprKind::VariantMatch {
                mutability: _,
                scrutinee,
                variant: _,
                variant_span,
                binder,
                then,
                otherwise,
            } => {
                scrutinee.spans_mut(f);
                variant_span.spans_mut(f);
                binder.spans_mut(f);
                then.spans_mut(f);
                otherwise.spans_mut(f);
            }
            ExprKind::ReflectLit { domain, clause } => {
                match domain {
                    LoopDomain::Variants(t, s) | LoopDomain::Fields(t, s) => {
                        t.spans_mut(f);
                        s.spans_mut(f);
                    }
                    LoopDomain::VariantFields(_, s) => s.spans_mut(f),
                }
                if let Some(FieldClause {
                    field: _,
                    field_span,
                    value,
                }) = clause
                {
                    field_span.spans_mut(f);
                    value.spans_mut(f);
                }
            }
            ExprKind::ReflectMatch {
                mutability: _,
                scrutinee,
                variant: _,
                variant_span,
                binder,
                arm,
            } => {
                scrutinee.spans_mut(f);
                variant_span.spans_mut(f);
                binder.spans_mut(f);
                arm.spans_mut(f);
            }
            ExprKind::Hole(_, ty) => ty.spans_mut(f),
        }
    }
}

fn field_inits(fields: &mut [FieldInit], f: &mut dyn FnMut(&mut Span)) {
    for fi in fields {
        let FieldInit {
            name: _,
            span,
            value,
        } = fi;
        span.spans_mut(f);
        value.spans_mut(f);
    }
}
