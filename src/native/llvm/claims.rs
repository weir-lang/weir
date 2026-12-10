//! What the checker proved of a function's values, and what every `Bool` holds, stated to LLVM
//! (design decision 94): `range` on an integer parameter, a view's length and an integer result
//! at a definition and at each direct call, and `!range` on a `Bool`'s load; under
//! `ClaimMode::Assumed` also `llvm.assume` of a relation between two of those values at entry
//! and after a call. Under `ClaimMode::Checked` each, relations included, is tested where it
//! would be stated instead (a result at each return too), a false one halting `a native claim
//! failed`: a run of the native differential's programs so built is the claims' regression gate.

use super::*;
use crate::check::{ClaimCmp, ClaimRange, ClaimValue, Claims, Relation};
use crate::native::ClaimMode;
use crate::native::mir::Claimed;

/// The halt of a claim found false under `ClaimMode::Checked`.
pub(super) const CLAIM_FAILED: &str = "a native claim failed";
/// The helper a checked claim calls with its test's result and its site (`claim_helper`).
const CLAIM_FN: &str = "weir.claim";

/// `[lo, hi)` of integer type `ty`, taken modulo the type's width as LLVM reads a range: not
/// empty and not the whole type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Range {
    pub ty: IntTy,
    pub lo: i128,
    pub hi: i128,
}

impl Range {
    fn of_claim(c: &ClaimRange) -> Range {
        Range {
            ty: c.ty(),
            lo: c.lo(),
            hi: c.hi() + 1,
        }
    }

    /// `v` as an `N`-bit constant: its residue modulo `2^N`, spelled signed.
    fn spelled(self, v: i128) -> i128 {
        let bits = self.ty.bits();
        let m = 1i128 << bits;
        let r = v.rem_euclid(m);
        if r >= m / 2 { r - m } else { r }
    }
}

/// The `!range` metadata tuple, `!{i8 0, i8 2}`.
impl Display for Range {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let t = llvm_int_ty(self.ty);
        write!(
            f,
            "!{{{t} {}, {t} {}}}",
            self.spelled(self.lo),
            self.spelled(self.hi)
        )
    }
}

/// The attribute form, ` range(i64 0, 32)`, of a parameter's or a result's range; nothing
/// for none.
#[derive(Clone, Copy)]
pub(super) struct RangeAttr(Option<Range>);

impl RangeAttr {
    pub(super) const NONE: RangeAttr = RangeAttr(None);
}

impl Display for RangeAttr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(r) = self.0 else {
            return Ok(());
        };
        let t = llvm_int_ty(r.ty);
        write!(f, " range({t} {}, {})", r.spelled(r.lo), r.spelled(r.hi))
    }
}

/// The range a load of `p` yields, when that is less than its type holds: a stored tag is one
/// of its variants, and a `Bool` is 0 or 1 wherever it is stored, since every store of one
/// writes an `icmp`'s `zext` or a constant, and a C call's is normalised there.
pub(super) fn load_range(p: &Place) -> Option<Range> {
    match p.proj.last() {
        Some(&PlaceElem::EnumTag(tag)) => tag_range(tag),
        _ => (p.ty == MirTy::Bool).then_some(Range {
            ty: IntTy::U8,
            lo: 0,
            hi: 2,
        }),
    }
}

/// The values a stored tag holds, `0..variants`: none when that is every value of its integer,
/// a range LLVM refuses.
pub(super) fn tag_range(tag: StoredTag) -> Option<Range> {
    let ty = tag.int.int_ty();
    let hi = i128::from(tag.variants);
    (hi < 1 << ty.bits()).then_some(Range { ty, lo: 0, hi })
}

/// Where a claimed value is in the IR being written: a parameter as received, or an operand
/// as a call passes or returns it.
enum Held<'v, 'a> {
    Arg(u32),
    ArgLen(u32),
    Val(&'v Val<'a>),
}

impl Display for Held<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Held::Arg(l) => write!(f, "%arg.{l}"),
            Held::ArgLen(l) => write!(f, "%arg.{l}.len"),
            Held::Val(v) => v.fmt(f),
        }
    }
}

/// The claims of `f` its definition and calls state: none for a step function, whose values
/// cross in its frame.
pub(super) fn claimed(f: &MirFn) -> Option<&Claimed> {
    f.claims.as_ref().filter(|_| f.step.is_none())
}

/// The claims of `f` whose result claims hold where it returns: a function that cannot unwind,
/// so its result is always the value it returns (claimed integer results return in a register).
fn claimed_result(f: &MirFn) -> Option<&Claimed> {
    claimed(f).filter(|_| f.shape == FnShape::Plain)
}

impl<'a> Emitter<'a> {
    /// Whether ranges are stated as attributes and `!range`, not tested.
    fn states_ranges(&self) -> bool {
        match self.claim_mode {
            ClaimMode::Stated | ClaimMode::Assumed => true,
            ClaimMode::Checked => false,
        }
    }

    /// The ` range(…)` attribute of `f`'s parameter `params[k]` (its value, or a view's length,
    /// the one word of it an integer claim can name).
    pub(super) fn param_range(&self, f: &MirFn, k: usize) -> RangeAttr {
        let found = (claimed(f).filter(|_| self.states_ranges())).and_then(|c| {
            let i = k.checked_sub(c.first)?;
            (c.of.entry.ranges.iter())
                .find(|r| matches!(r.value(), ClaimValue::Param(j) | ClaimValue::Len(j) if j == i))
        });
        RangeAttr(found.map(Range::of_claim))
    }

    /// The ` range(…)` attribute of `f`'s result: a plain function's integer result, returned
    /// in a register.
    pub(super) fn result_range(&self, f: &MirFn) -> RangeAttr {
        let found = (claimed_result(f).filter(|_| self.states_ranges()))
            .and_then(|c| (c.of.result.ranges.iter()).find(|r| r.value() == ClaimValue::Result));
        RangeAttr(found.map(Range::of_claim))
    }

    /// At the entry of `b`'s function, of its parameters as passed: assumed, each relation;
    /// checked, each range and relation tested.
    pub(super) fn emit_entry_claims(&mut self, b: &mut Body<'a>) {
        let f = b.f;
        let Some(c) = claimed(f) else {
            return;
        };
        let held = |v: ClaimValue| match v {
            ClaimValue::Param(i) => Held::Arg(f.params[c.first + i].local.0),
            ClaimValue::Len(i) => Held::ArgLen(f.params[c.first + i].local.0),
            ClaimValue::Result => unreachable!("an entry claim names no result"),
        };
        self.emit_claims(b, &c.of.entry, held, &f.name);
    }

    /// Checked, at a return of `b`'s function of `result`: its result claims tested over the
    /// result and the parameters as received, so none rests on every call being direct.
    pub(super) fn emit_return_claims(&mut self, b: &mut Body<'a>, result: &Val<'a>) {
        let f = b.f;
        let Some(c) = claimed_result(f).filter(|_| self.claim_mode == ClaimMode::Checked) else {
            return;
        };
        let held = |v: ClaimValue| match v {
            ClaimValue::Param(i) => Held::Arg(f.params[c.first + i].local.0),
            ClaimValue::Len(i) => Held::ArgLen(f.params[c.first + i].local.0),
            ClaimValue::Result => Held::Val(result),
        };
        self.emit_claims(b, &c.of.result, held, &f.name);
    }

    /// After a plain call of `g` returning `result`, of the result and the arguments passed
    /// (`arg_vals`, by parameter): assumed, each relation; checked, each range and relation
    /// tested. A fallible call's value is only defined where it did not unwind, so it gets none.
    pub(super) fn emit_result_claims(
        &mut self,
        b: &mut Body<'a>,
        g: &'a MirFn,
        result: &Val<'a>,
        args: &[Val<'a>],
    ) {
        let Some(c) = claimed_result(g) else {
            return;
        };
        let held = |v: ClaimValue| match v {
            ClaimValue::Param(i) | ClaimValue::Len(i) => Held::Val(&args[c.first + i]),
            ClaimValue::Result => Held::Val(result),
        };
        self.emit_claims(b, &c.of.result, held, &g.name);
    }

    /// `claims` over the values `held` finds. Stated, nothing here (the ranges are attributes);
    /// assumed, the relations as `llvm.assume`s; checked, every range and relation tested.
    fn emit_claims<'v>(
        &mut self,
        b: &mut Body<'a>,
        claims: &Claims,
        held: impl Fn(ClaimValue) -> Held<'v, 'a>,
        owner: &str,
    ) where
        'a: 'v,
    {
        match self.claim_mode {
            ClaimMode::Stated => {}
            ClaimMode::Assumed => {
                for rel in &claims.relations {
                    let ok = Self::emit_relation(b, rel, &held);
                    self.intrinsics.insert(Intrinsic::Assume);
                    ir!(b, "  call void @{}(i1 {ok})", Intrinsic::Assume);
                }
            }
            ClaimMode::Checked => {
                for r in &claims.ranges {
                    let ok = self.emit_in_range(b, Range::of_claim(r), &held(r.value()));
                    self.emit_check(b, ok, format_args!("{owner}: {r:?}"));
                }
                for rel in &claims.relations {
                    let ok = Self::emit_relation(b, rel, &held);
                    self.emit_check(b, ok, format_args!("{owner}: {rel:?}"));
                }
            }
        }
    }

    /// Whether relation `rel` holds of the values `held` finds.
    fn emit_relation<'v>(
        b: &mut Body<'a>,
        rel: &Relation,
        held: &impl Fn(ClaimValue) -> Held<'v, 'a>,
    ) -> Tmp
    where
        'a: 'v,
    {
        let s = rel.ty.signed();
        let pred = match rel.cmp {
            ClaimCmp::Lt if s => "slt",
            ClaimCmp::Lt => "ult",
            ClaimCmp::Le if s => "sle",
            ClaimCmp::Le => "ule",
            ClaimCmp::Eq => "eq",
            ClaimCmp::Ne => "ne",
        };
        let (l, r) = (held(rel.lhs), held(rel.rhs));
        let ok = b.tmp();
        ir!(b, "  {ok} = icmp {pred} {} {l}, {r}", llvm_int_ty(rel.ty));
        ok
    }

    /// Whether `v` lies in `r`: `v - lo <u hi - lo`, which holds a range that wraps too.
    fn emit_in_range(&mut self, b: &mut Body<'a>, r: Range, v: &dyn Display) -> Tmp {
        let t = llvm_int_ty(r.ty);
        let (d, ok) = (b.tmp(), b.tmp());
        ir!(b, "  {d} = sub {t} {v}, {}", r.spelled(r.lo));
        ir!(b, "  {ok} = icmp ult {t} {d}, {}", r.spelled(r.hi - r.lo));
        ok
    }

    /// A load's range, stated as `!range` or, checked, tested on `loaded`.
    pub(super) fn emit_load_claim(&mut self, b: &mut Body<'a>, r: Range, loaded: Tmp) {
        let f = b.f;
        let ok = self.emit_in_range(b, r, &loaded);
        self.emit_check(b, ok, format_args!("{}: load {r}", f.name));
    }

    /// Halts naming `what` unless `ok`: the site is the text of its `@.claim.N` global, past the
    /// length word a `Str` starts with.
    fn emit_check(&mut self, b: &mut Body<'a>, ok: Tmp, what: fmt::Arguments<'_>) {
        let id = self.claim_sites.len();
        self.claim_sites.push(what.to_string());
        ir!(
            b,
            "  call void @{CLAIM_FN}(i1 {ok}, ptr getelementptr inbounds (i8, ptr @.claim.{id}, i64 8))"
        );
    }

    /// The checked claims' sites as `Str` globals and the helper their tests call, which halts
    /// through `weir_rt_fatal`; nothing when no claim was checked.
    pub(super) fn claim_helper(&mut self, out: &mut String) {
        if self.claim_sites.is_empty() {
            return;
        }
        for (id, s) in self.claim_sites.iter().enumerate() {
            let len = s.len() + 1;
            let _ = write!(
                out,
                "@.claim.{id} = private unnamed_addr constant {{ i64, [{len} x i8] }} {{ i64 {}, [{len} x i8] c\"",
                s.len()
            );
            write_llvm_bytes(out, s.as_bytes());
            ir!(out, "\\00\" }}, align 8");
        }
        let msg = self.intern_str(CLAIM_FAILED);
        self.runtime.insert(RtFn::Fatal);
        // Never inlined and not `willreturn`, so no claim's own statement folds its test.
        ir!(
            out,
            "define internal void @{CLAIM_FN}(i1 %ok, ptr %at) noinline nounwind {{\n  br i1 %ok, label %held, label %failed\nfailed:\n  call void @{}(ptr {msg}, ptr %at)\n  unreachable\nheld:\n  ret void\n}}",
            RtFn::Fatal.name()
        );
    }
}
