//! Local bidirectional type and region inference (surface.md §8).

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::convert::Infallible;

use super::super::{SRule, SurfaceError};
use super::ity::{IRegion, ITy, RegVar, TyVar};
use crate::syntax::{AMBIENT, AnswerKind, Destr, FloatTy, HOME, IntTy, Len, Span, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unsolved(pub TyVar);

#[derive(Debug)]
struct TypeVarEntry {
    solution: Option<ITy>,
    span: Span,
    /// Whether this variable must be emitted in Core W (an omitted type argument, closure parameter/return, queue/slots element, `?` error type).
    must_solve: bool,
    /// An unsuffixed literal's type (surface.md §8): an integer's binds only to `Int`, a
    /// fixed-width type, or another such variable, and defaults to `Int` (a byte literal's to `u8`); a float's binds only to
    /// `f32`, `f64` or another such variable, and defaults to `f64`.
    literal: Option<Lit>,
    /// When `solution` was set, on the table's `clock`: a solution set before the outermost open
    /// snapshot (or with none open) is never undone.
    bound_at: u64,
    /// Path compression for `shallow_resolve`: a variable on this one's chain of variable
    /// solutions, whose `solution` the walk may continue from (itself when none is known). Set
    /// only across solutions no open snapshot can undo, so it stays true; the chain's end, and so
    /// every resolution, is unchanged.
    skip: Cell<u32>,
    /// What to report instead of "annotate" when the variable is left unsolved: the error that
    /// left it so (an argument passed by value to an `&T` parameter).
    instead: Option<Box<SurfaceError>>,
}

/// Which unsuffixed literal a type variable is the type of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lit {
    Int,
    /// A byte literal's: an integer literal defaulting to `u8`.
    Byte,
    Float,
}

impl Lit {
    fn default_ty(self) -> ITy {
        match self {
            Lit::Int => ITy::Int,
            Lit::Byte => ITy::Fixed(IntTy::U8),
            Lit::Float => ITy::Float(FloatTy::F64),
        }
    }
}

#[derive(Debug)]
struct RegVarEntry {
    solution: Option<IRegion>,
    default: String,
}

/// A write to an existing variable made while a snapshot is open, with the value it replaced.
enum Undo {
    Solution(u32, Option<ITy>),
    Literal(u32, Option<Lit>),
    RegSolution(u32, Option<IRegion>),
}

/// The table's state at `InferTable::snapshot`, for `rollback_to` or `commit`.
#[must_use]
pub struct Snapshot {
    vars: usize,
    reg_vars: usize,
    undo: usize,
}

/// Unification table for one body (a function, a handler's clauses and `finally`, drop glue).
pub struct InferTable {
    vars: Vec<TypeVarEntry>,
    reg_vars: Vec<RegVarEntry>,
    /// Writes to variables older than the innermost open snapshot; empty when none is open.
    undo: Vec<Undo>,
    open_snapshots: u32,
    /// The variables `check_unsolved` has judged: each is reported at the first finish after it.
    checked: usize,
    /// Counts the solutions set (`TypeVarEntry::bound_at`).
    clock: u64,
    /// `clock` when the outermost open snapshot was taken; `u64::MAX` when none is open.
    horizon: u64,
}

impl Default for InferTable {
    fn default() -> Self {
        Self {
            vars: Vec::new(),
            reg_vars: Vec::new(),
            undo: Vec::new(),
            open_snapshots: 0,
            checked: 0,
            clock: 0,
            horizon: u64::MAX,
        }
    }
}

impl InferTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Starts a trial: every solution recorded from here on is undone by `rollback_to`.
    pub fn snapshot(&mut self) -> Snapshot {
        if self.open_snapshots == 0 {
            self.horizon = self.clock;
        }
        self.open_snapshots += 1;
        Snapshot {
            vars: self.vars.len(),
            reg_vars: self.reg_vars.len(),
            undo: self.undo.len(),
        }
    }

    /// Restores the table to `s`: variables created since are dropped, solutions recorded since undone.
    pub fn rollback_to(&mut self, s: Snapshot) {
        while self.undo.len() > s.undo {
            match self.undo.pop().expect("undo entry") {
                Undo::Solution(i, old) => self.vars[i as usize].solution = old,
                Undo::Literal(i, old) => self.vars[i as usize].literal = old,
                Undo::RegSolution(i, old) => self.reg_vars[i as usize].solution = old,
            }
        }
        self.vars.truncate(s.vars);
        self.reg_vars.truncate(s.reg_vars);
        self.close_snapshot();
    }

    /// Keeps everything recorded since `s`.
    pub fn commit(&mut self, s: Snapshot) {
        let _ = s;
        self.close_snapshot();
    }

    fn close_snapshot(&mut self) {
        self.open_snapshots -= 1;
        if self.open_snapshots == 0 {
            self.undo.clear();
            self.horizon = u64::MAX;
        }
    }

    /// Runs `f`, keeping its solutions only when it returns `true`.
    pub fn trial(&mut self, f: impl FnOnce(&mut Self) -> bool) -> bool {
        let s = self.snapshot();
        if f(self) {
            self.commit(s);
            true
        } else {
            self.rollback_to(s);
            false
        }
    }

    /// Unifies each pair up to regions, all or nothing (a capability's effect arguments).
    pub fn trial_unify_up_to_regions(&mut self, want: &[ITy], got: &[ITy]) -> bool {
        self.trial(|t| {
            want.iter()
                .zip(got)
                .all(|(w, g)| t.unify_up_to_regions(w, g))
        })
    }

    fn set_solution(&mut self, idx: u32, t: ITy) {
        let v = &mut self.vars[idx as usize];
        let old = v.solution.replace(t);
        v.bound_at = self.clock;
        self.clock += 1;
        if self.open_snapshots > 0 {
            self.undo.push(Undo::Solution(idx, old));
        }
    }

    fn set_literal(&mut self, idx: u32, lit: Lit) {
        let old = self.vars[idx as usize].literal.replace(lit);
        if self.open_snapshots > 0 {
            self.undo.push(Undo::Literal(idx, old));
        }
    }

    fn set_reg_solution(&mut self, idx: u32, r: IRegion) {
        let old = self.reg_vars[idx as usize].solution.replace(r);
        if self.open_snapshots > 0 {
            self.undo.push(Undo::RegSolution(idx, old));
        }
    }

    /// Creates a fresh unification variable. If `must_solve` is true, leaving it unsolved
    /// at the end of the body reports `S-Type` ("annotate") at `span`.
    pub fn fresh_var(&mut self, span: Span, must_solve: bool) -> ITy {
        self.push_var(span, must_solve, None)
    }

    /// Creates the type of an unsuffixed integer literal (see `TypeVarEntry::literal`).
    pub fn fresh_literal(&mut self, span: Span, byte: bool) -> ITy {
        let lit = if byte { Lit::Byte } else { Lit::Int };
        self.push_var(span, false, Some(lit))
    }

    /// Creates the type of an unsuffixed float literal (see `TypeVarEntry::literal`).
    pub fn fresh_float_literal(&mut self, span: Span) -> ITy {
        self.push_var(span, false, Some(Lit::Float))
    }

    fn push_var(&mut self, span: Span, must_solve: bool, literal: Option<Lit>) -> ITy {
        let idx = self.vars.len() as u32;
        self.vars.push(TypeVarEntry {
            solution: None,
            span,
            must_solve,
            literal,
            bound_at: 0,
            skip: Cell::new(idx),
            instead: None,
        });
        ITy::Var(TyVar(idx))
    }

    /// The unsolved literal variable `ty` resolves to, if any, and its kind.
    fn literal_var(&self, ty: &ITy) -> Option<(u32, Lit)> {
        match self.shallow_resolve(ty) {
            ITy::Var(TyVar(idx)) => Some((*idx, self.vars[*idx as usize].literal?)),
            _ => None,
        }
    }

    /// Whether `ty` is an unsolved integer literal's variable.
    pub fn is_literal(&self, ty: &ITy) -> bool {
        matches!(self.literal_var(ty), Some((_, Lit::Int | Lit::Byte)))
    }

    /// Whether `ty` is an unsolved float literal's variable.
    pub fn is_float_literal(&self, ty: &ITy) -> bool {
        matches!(self.literal_var(ty), Some((_, Lit::Float)))
    }

    /// The default type (`Int`, `u8`, `f64`) `ty` would settle to if it is still an unsuffixed
    /// literal's type, without settling it.
    pub fn literal_default(&self, ty: &ITy) -> Option<ITy> {
        self.literal_var(ty).map(|(_, lit)| lit.default_ty())
    }

    /// Solves every unsolved literal's variable to its default, `Int` or `f64`: run once the
    /// body is lowered.
    pub fn default_literals(&mut self) {
        for idx in 0..self.vars.len() as u32 {
            let v = &self.vars[idx as usize];
            if let (Some(lit), None) = (v.literal, &v.solution) {
                self.set_solution(idx, lit.default_ty());
            }
        }
    }

    /// Settles `ty` to its default (`Int`, `f64`) if it is still an unsuffixed literal's type. A
    /// capability or bound that must name a concrete type calls this on its arguments before it
    /// resolves.
    pub fn default_literal(&mut self, ty: &ITy) -> ITy {
        if let Some((idx, lit)) = self.literal_var(ty) {
            let t = lit.default_ty();
            self.set_solution(idx, t.clone());
            t
        } else {
            ty.clone()
        }
    }

    /// Creates a fresh region unification variable that defaults to `default` (usually the ambient region).
    pub fn fresh_reg(&mut self, default: &str) -> IRegion {
        let idx = self.reg_vars.len() as u32;
        self.reg_vars.push(RegVarEntry {
            solution: None,
            default: default.to_string(),
        });
        IRegion::Var(RegVar(idx))
    }

    fn shallow_reg<'a>(&'a self, r: &'a IRegion) -> &'a IRegion {
        let mut cur = r;
        while let IRegion::Var(RegVar(idx)) = cur
            && let Some(sol) = &self.reg_vars[*idx as usize].solution
        {
            cur = sol;
        }
        cur
    }

    pub fn resolve_reg(&self, r: &IRegion) -> IRegion {
        self.shallow_reg(r).clone()
    }

    pub fn finalize_reg(&self, r: &IRegion) -> String {
        match self.shallow_reg(r) {
            IRegion::Named(s) => s.clone(),
            IRegion::Var(RegVar(idx)) => self.reg_vars[*idx as usize].default.clone(),
        }
    }

    /// Shallowly resolves a top-level unification variable. A chain of variables solved by
    /// variables is walked once: every variable on its lasting prefix then skips to that prefix's
    /// last solved variable (`TypeVarEntry::skip`), so resolving it again costs a step.
    pub fn shallow_resolve<'a>(&'a self, ty: &'a ITy) -> &'a ITy {
        let ITy::Var(TyVar(start)) = ty else {
            return ty;
        };
        let mut cur = ty;
        // The last variable of the lasting prefix walked, and how many steps it took.
        let mut lasting = None;
        let mut steps = 0u32;
        let mut prefix = true;
        while let ITy::Var(TyVar(idx)) = cur
            && self.vars[*idx as usize].solution.is_some()
        {
            let at = self.vars[*idx as usize].skip.get();
            let e = &self.vars[at as usize];
            // A skip only ever crosses lasting solutions; the solution read from `at` lasts when
            // `at` was reached by a skip, or when it was set outside every open snapshot.
            if prefix && (at != *idx || e.bound_at < self.horizon) {
                lasting = Some(at);
                steps += 1;
            } else {
                prefix = false;
            }
            cur = e
                .solution
                .as_ref()
                .expect("a skip ends on a solved variable");
        }
        if let Some(last) = lasting
            && steps > 1
        {
            let mut v = *start;
            while v != last {
                let next = self.vars[v as usize].skip.get();
                self.vars[v as usize].skip.set(last);
                match self.vars[next as usize].solution.as_ref() {
                    Some(ITy::Var(TyVar(w))) if next != last => v = *w,
                    _ => break,
                }
            }
        }
        cur
    }

    /// Deeply resolves solved type and region unification variables (leaving unsolved `TyVar` and `RegVar` intact).
    pub fn resolve(&self, ty: &ITy) -> ITy {
        (self.shallow_resolve(ty)).map_children(|t| self.resolve(t), |r| self.resolve_reg(r))
    }

    /// Finalizes an `ITy` into a Core W `Ty`: unsolved region variables take their recorded default;
    /// an unsolved type variable returns `Err(Unsolved)`.
    pub fn zonk(&self, ty: &ITy) -> Result<Ty, Unsolved> {
        let reg = |r: &IRegion| self.finalize_reg(r);
        ty.to_ty(&|t| self.shallow_resolve(t), &|v| Err(Unsolved(v)), &reg)
    }

    /// Zonks `ty` to `Ty`, mapping any remaining unsolved variable (such as an unfixed handler
    /// answer type) to an opaque destructible answer type.
    pub fn zonk_lossy(&self, ty: &ITy) -> Ty {
        let answer = |_| {
            Ok::<_, Infallible>(Ty::Answer(AnswerKind {
                destr: Destr::Destruct,
                copy: false,
                portable: false,
                quiet: false,
            }))
        };
        let reg = |r: &IRegion| self.finalize_reg(r);
        match ty.to_ty(&|t| self.shallow_resolve(t), &answer, &reg) {
            Ok(t) => t,
            Err(e) => match e {},
        }
    }

    /// Zonks `ty` to `Ty` as a failed body leaves it, each unsolved variable `Error`: the type
    /// inference had settled, which no later step reads (`surface::PartialTypes`).
    pub fn zonk_partial(&self, ty: &ITy) -> Ty {
        let unknown = |_| Ok::<_, Infallible>(Ty::Error);
        let reg = |r: &IRegion| self.finalize_reg(r);
        match ty.to_ty(&|t| self.shallow_resolve(t), &unknown, &reg) {
            Ok(t) => t,
            Err(e) => match e {},
        }
    }

    /// `zonk_lossy`, with an unsolved literal's variable shown at its default (`Int`, `f64`): a
    /// type as a message names it before the body settles its literals.
    pub fn zonk_shown(&self, ty: &ITy) -> Ty {
        let var = |v: TyVar| {
            let shown = match self.vars[v.0 as usize].literal {
                Some(lit) => lit.default_ty(),
                None => ITy::Var(v),
            };
            Ok::<_, Infallible>(self.zonk_lossy(&shown))
        };
        let reg = |r: &IRegion| self.finalize_reg(r);
        match ty.to_ty(&|t| self.shallow_resolve(t), &var, &reg) {
            Ok(t) => t,
            Err(e) => match e {},
        }
    }

    pub fn unify_reg(&mut self, a: &IRegion, b: &IRegion) -> bool {
        let ra = self.shallow_reg(a);
        let rb = self.shallow_reg(b);
        if ra == rb {
            return true;
        }
        match (ra, rb) {
            (IRegion::Var(RegVar(idx)), _) => {
                let (idx, rb) = (*idx, rb.clone());
                self.set_reg_solution(idx, rb);
            }
            (_, IRegion::Var(RegVar(idx))) => {
                let (idx, ra) = (*idx, ra.clone());
                self.set_reg_solution(idx, ra);
            }
            (IRegion::Named(_), IRegion::Named(_)) => return false,
        }
        true
    }

    /// Whether `ty`, once solutions are followed, names a region variable nothing solved: a
    /// home or a pointer's region, as a call leaves a region parameter only its result names.
    pub fn holds_open_region(&self, ty: &ITy) -> bool {
        let t = self.shallow_resolve(ty);
        let here = match t {
            ITy::Named(_, Some(r), _)
            | ITy::Boxed(r, _)
            | ITy::RRef(r, _)
            | ITy::Ptr(r, _)
            | ITy::Mem(r)
            | ITy::Slice(r, _)
            | ITy::Gen(r, _)
            | ITy::Rc(_, r, _)
            | ITy::Dyn(r, ..) => matches!(self.shallow_reg(r), IRegion::Var(_)),
            _ => false,
        };
        here || t.any_child(|c| self.holds_open_region(c))
    }

    /// Whether `ty`, once solutions are followed, holds an unsolved variable satisfying `pred`.
    fn any_unsolved(&self, ty: &ITy, pred: &dyn Fn(TyVar) -> bool) -> bool {
        match self.shallow_resolve(ty) {
            ITy::Var(v) => pred(*v),
            t => t.any_child(|c| self.any_unsolved(c, pred)),
        }
    }

    fn occurs(&self, var: TyVar, ty: &ITy) -> bool {
        self.any_unsolved(ty, &|v| v == var)
    }

    /// Unifies `a` and `b`. Returns `true` if they match (or one is `!`/`Error`).
    /// Does not bind a unification variable to `ITy::Never` (`!`), since `!` is a bottom type.
    pub fn unify(&mut self, a: &ITy, b: &ITy) -> bool {
        self.unify_inner(a, b, true)
    }

    /// Unifies `a` and `b` up to regions (for capability effect arguments).
    pub fn unify_up_to_regions(&mut self, a: &ITy, b: &ITy) -> bool {
        self.unify_inner(a, b, false)
    }

    /// `ty` with its top-level solved variables followed, copied out of the table only when one was.
    fn resolved<'a>(&self, ty: &'a ITy) -> Cow<'a, ITy> {
        match self.shallow_resolve(ty) {
            r if std::ptr::eq(r, ty) => Cow::Borrowed(ty),
            r => Cow::Owned(r.clone()),
        }
    }

    fn unify_inner(&mut self, a: &ITy, b: &ITy, check_regions: bool) -> bool {
        let a = self.resolved(a);
        let b = self.resolved(b);

        if matches!(*a, ITy::Error | ITy::Never) || matches!(*b, ITy::Error | ITy::Never) {
            return true;
        }

        match (&*a, &*b) {
            (ITy::Var(va), ITy::Var(vb)) if va == vb => return true,
            (ITy::Var(va), _) => return self.bind_var(*va, b.into_owned()),
            (_, ITy::Var(vb)) => return self.bind_var(*vb, a.into_owned()),
            _ => {}
        }

        match (&*a, &*b) {
            (ITy::Unit, ITy::Unit)
            | (ITy::Int, ITy::Int)
            | (ITy::Bool, ITy::Bool)
            | (ITy::Char, ITy::Char)
            | (ITy::Str, ITy::Str)
            | (ITy::Waker, ITy::Waker)
            | (ITy::Fd, ITy::Fd)
            | (ITy::Group, ITy::Group)
            | (ITy::NewQueue, ITy::NewQueue)
            | (ITy::NewSlots, ITy::NewSlots) => true,
            (ITy::Fixed(x), ITy::Fixed(y)) => x == y,
            (ITy::Float(x), ITy::Float(y)) => x == y,
            // A `const` lane count's value is the checker's to compare.
            (ITy::Simd(n1, l1), ITy::Simd(n2, l2)) | (ITy::Mask(n1, l1), ITy::Mask(n2, l2)) => {
                l1 == l2
                    && (n1 == n2 || matches!((n1, n2), (Len::Const(..), _) | (_, Len::Const(..))))
            }
            // The unsized view is one type; a `const` length's value is the checker's to compare.
            (ITy::Bytes(n1), ITy::Bytes(n2)) => match (n1, n2) {
                (None, None) => true,
                (Some(n1), Some(n2)) => {
                    n1 == n2 || matches!((n1, n2), (Len::Const(..), _) | (_, Len::Const(..)))
                }
                _ => false,
            },
            // A `const` length's value is the checker's to compare, as a vector's lane count.
            (ITy::Array(n1, t1), ITy::Array(n2, t2)) => {
                (n1 == n2 || matches!((n1, n2), (Len::Const(..), _) | (_, Len::Const(..))))
                    && self.unify_inner(t1, t2, check_regions)
            }
            (ITy::Param(x), ITy::Param(y)) => x == y,
            (ITy::Named(n1, h1, args1), ITy::Named(n2, h2, args2)) => {
                if n1 != n2 || args1.len() != args2.len() {
                    return false;
                }
                if check_regions && let (Some(r1), Some(r2)) = (h1, h2) {
                    self.unify_reg(r1, r2);
                }
                // The first argument that fails ends it, binding nothing past it.
                args1
                    .iter()
                    .zip(args2)
                    .all(|(x, y)| self.unify_inner(x, y, check_regions))
            }
            (ITy::Mem(r1), ITy::Mem(r2)) => {
                if check_regions {
                    self.unify_reg(r1, r2);
                }
                true
            }
            (ITy::Boxed(r1, t1), ITy::Boxed(r2, t2))
            | (ITy::RRef(r1, t1), ITy::RRef(r2, t2))
            | (ITy::Ptr(r1, t1), ITy::Ptr(r2, t2))
            | (ITy::Slice(r1, t1), ITy::Slice(r2, t2))
            | (ITy::Gen(r1, t1), ITy::Gen(r2, t2)) => {
                if check_regions {
                    self.unify_reg(r1, r2);
                }
                self.unify_inner(t1, t2, check_regions)
            }
            (ITy::Rc(c1, r1, t1), ITy::Rc(c2, r2, t2)) if c1 == c2 => {
                if check_regions {
                    self.unify_reg(r1, r2);
                }
                self.unify_inner(t1, t2, check_regions)
            }
            // Whether a box is `dyn mut` is the checker's to compare, as a borrow's mutability.
            (ITy::Dyn(r1, _, _, f1), ITy::Dyn(r2, _, _, f2)) => {
                if check_regions {
                    self.unify_reg(r1, r2);
                }
                self.unify_inner(f1, f2, check_regions)
            }
            // Mutability, continuation kinds and origins are the checker's to compare.
            (ITy::Borrow(_, t1, _), ITy::Borrow(_, t2, _))
            | (ITy::Atomic(t1), ITy::Atomic(t2))
            | (ITy::Mutex(t1), ITy::Mutex(t2))
            | (ITy::Cont(t1, _), ITy::Cont(t2, _))
            | (ITy::Queue(t1, _), ITy::Queue(t2, _))
            | (ITy::Slots(t1, _), ITy::Slots(t2, _)) => self.unify_inner(t1, t2, check_regions),
            (ITy::Owner(c1, _), ITy::Owner(c2, _)) => c1 == c2,
            (ITy::Fn(rps1, caps1, ps1, ret1, _, _), ITy::Fn(rps2, _, ps2, _, _, _)) => {
                if ps1.len() != ps2.len() {
                    return false;
                }
                let b_rebound = if rps1 != rps2 && rps1.len() == rps2.len() {
                    b.rebind_to(&a)
                } else {
                    Cow::Borrowed(&*b)
                };
                let ITy::Fn(_, caps2, ps2, ret2, _, _) = &*b_rebound else {
                    unreachable!("rebinding keeps a function type")
                };
                for (c1, c2) in caps1.iter().zip(caps2) {
                    if c1.effect == c2.effect {
                        for ((x, _), (y, _)) in c1.effect_args.iter().zip(&c2.effect_args) {
                            self.unify_inner(x, y, check_regions);
                        }
                    }
                }
                let mut ok = true;
                for (p1, p2) in ps1.iter().zip(ps2) {
                    ok &= self.unify_inner(p1, p2, check_regions);
                }
                ok &= self.unify_inner(ret1, ret2, check_regions);
                ok
            }
            // A different constructor on the right; listed by the left one, so a new `ITy`
            // variant must choose how it unifies.
            (
                ITy::Var(_)
                | ITy::Unit
                | ITy::Int
                | ITy::Bool
                | ITy::Char
                | ITy::Str
                | ITy::Never
                | ITy::Error
                | ITy::Named(..)
                | ITy::Boxed(..)
                | ITy::Borrow(..)
                | ITy::RRef(..)
                | ITy::Ptr(..)
                | ITy::Mem(_)
                | ITy::Slice(..)
                | ITy::Gen(..)
                | ITy::Rc(..)
                | ITy::Cont(..)
                | ITy::Queue(..)
                | ITy::NewQueue
                | ITy::Waker
                | ITy::Fd
                | ITy::Group
                | ITy::Atomic(_)
                | ITy::Mutex(_)
                | ITy::Slots(..)
                | ITy::NewSlots
                | ITy::Owner(..)
                | ITy::Fn(..)
                | ITy::Dyn(..)
                | ITy::Param(_)
                | ITy::Fixed(_)
                | ITy::Float(_)
                | ITy::Bytes(_)
                | ITy::Array(..)
                | ITy::Simd(..)
                | ITy::Mask(..),
                _,
            ) => false,
        }
    }

    /// Solves `v` to `t` (not occurring in it). A literal's variable takes only a type of its kind
    /// (`Int` or a fixed-width type; `f32` or `f64`) or another variable, which then becomes a
    /// literal of that kind too.
    fn bind_var(&mut self, v: TyVar, t: ITy) -> bool {
        if self.occurs(v, &t) {
            return false;
        }
        if let Some(lit) = self.vars[v.0 as usize].literal {
            match (&t, lit) {
                (ITy::Var(w), _) => match (self.vars[w.0 as usize].literal, lit) {
                    (None, _) | (Some(Lit::Int), Lit::Byte) => self.set_literal(w.0, lit),
                    (Some(Lit::Byte), Lit::Int) => {}
                    (Some(other), _) if other != lit => return false,
                    (Some(_), _) => {}
                },
                (ITy::Int | ITy::Fixed(_), Lit::Int | Lit::Byte) | (ITy::Float(_), Lit::Float) => {}
                _ => return false,
            }
        }
        self.set_solution(v.0, t);
        true
    }

    /// Reports `S-Type` ("annotate", or the cause `explain` recorded) for each `must_solve`
    /// variable created since the last call that is still unsolved (deduplicated by span).
    pub fn check_unsolved(&mut self, errors: &mut Vec<SurfaceError>) {
        let mut reported_spans = HashSet::new();
        for i in self.checked..self.vars.len() {
            let span = self.vars[i].span;
            if self.vars[i].must_solve
                && self.has_unsolved(&ITy::Var(TyVar(i as u32)))
                && reported_spans.insert(span)
            {
                let annotate =
                    || SurfaceError::new(SRule::Type, span, "type cannot be inferred; annotate");
                errors.push(self.vars[i].instead.take().map_or_else(annotate, |e| *e));
            }
        }
        self.checked = self.vars.len();
    }

    /// Records `e` as what `ty`, an unsolved `must_solve` variable, reports if it is still
    /// unsolved when the body ends, at the variable's own span.
    pub fn explain(&mut self, ty: &ITy, mut e: SurfaceError) {
        if let ITy::Var(TyVar(idx)) = *self.shallow_resolve(ty) {
            let v = &mut self.vars[idx as usize];
            if v.must_solve {
                e.span = v.span;
                v.instead = Some(Box::new(e));
            }
        }
    }

    /// Solves `ty`, when it is still an unsolved variable, as `Error`: what an untyped hole's
    /// type is in Core W, so every expression of that type agrees with it.
    pub fn solve_as_error(&mut self, ty: &ITy) {
        if let ITy::Var(TyVar(idx)) = self.shallow_resolve(ty) {
            self.set_solution(*idx, ITy::Error);
        }
    }

    /// Whether `ty` still holds an unsolved type variable once solutions are followed.
    pub fn has_unsolved(&self, ty: &ITy) -> bool {
        self.any_unsolved(ty, &|_| true)
    }
}

/// Checks whether a `let`'s inferred type requires a type annotation in Core W (surface.md §8):
/// "a `let` whose type is (or holds) a homed type whose home is not `_` is annotated with its
/// inferred type, because Core W fills an unwritten home with `_`".
/// Note: inside `Box[r] T`, `Ref[r] T`, `Ptr[r] T`, `Slice[r] T`, `Gen[r] T` and `Rc[r] T`, Core W
/// fills an unwritten home of `T` with `r` (`syntax::fill_homes`), so `T` only needs annotation if
/// its home is not `r`.
/// Also note: Core W rejects `let` annotations of `Fn` types (W-FnValue / closures are unnameable in let).
pub fn needs_homed_let_annotation(ty: &Ty) -> bool {
    if matches!(ty, Ty::Fn(..)) {
        return false;
    }
    has_non_default_home(ty, AMBIENT)
}

/// Mirrors `syntax::fill_homes`: whether a home in `ty` differs from the one Core W would fill in.
fn has_non_default_home(ty: &Ty, default_home: &str) -> bool {
    match ty {
        Ty::Named(_, h, args) => {
            h.as_deref().is_some_and(|r| r != default_home)
                || args.iter().any(|a| has_non_default_home(a, default_home))
        }
        Ty::Boxed(r, inner)
        | Ty::RRef(r, inner)
        | Ty::Ptr(r, inner)
        | Ty::Slice(r, inner)
        | Ty::Gen(r, inner)
        | Ty::Rc(_, r, inner) => has_non_default_home(inner, r),
        Ty::Borrow(_, inner, _)
        | Ty::Atomic(inner)
        | Ty::Mutex(inner)
        | Ty::Array(_, inner)
        | Ty::Cont(inner, _)
        | Ty::Queue(inner, _)
        | Ty::Slots(inner, _) => has_non_default_home(inner, default_home),
        Ty::Owner(_, _, ts) => ts.iter().any(|t| has_non_default_home(t, HOME)),
        Ty::Dyn(_, _, _, f) => {
            (f.caps.iter().flat_map(|c| &c.effect_args))
                .any(|(a, _)| has_non_default_home(a, AMBIENT))
                || f.params.iter().any(|p| has_non_default_home(p, AMBIENT))
                || has_non_default_home(&f.ret, AMBIENT)
        }
        Ty::Fn(f) => {
            (f.caps.iter().flat_map(|c| &c.effect_args))
                .any(|(a, _)| has_non_default_home(a, AMBIENT))
                || f.params.iter().any(|p| has_non_default_home(p, AMBIENT))
                || has_non_default_home(&f.ret, AMBIENT)
        }
        Ty::Unit
        | Ty::Int
        | Ty::Bool
        | Ty::Char
        | Ty::Str
        | Ty::Never
        | Ty::Error
        | Ty::NewQueue
        | Ty::Waker
        | Ty::Fd
        | Ty::Group
        | Ty::Mem(_)
        | Ty::NewSlots
        | Ty::Answer(_)
        | Ty::Param(_)
        | Ty::Fixed(_)
        | Ty::Float(_)
        | Ty::Simd(..)
        | Ty::Mask(..)
        | Ty::Bytes(_) => false,
    }
}

/// Substitutes region map `rmap` in `ty`.
pub fn subst_regions(ty: &ITy, rmap: &HashMap<String, IRegion>) -> ITy {
    if rmap.is_empty() {
        return ty.clone();
    }
    ty.map_regions(&|r| match r {
        IRegion::Named(n) => rmap.get(n).cloned().unwrap_or_else(|| r.clone()),
        IRegion::Var(_) => r.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chain `a → b → c → Int` whose middle link `b → c` a trial set: resolving `a` inside
    /// the trial may not skip `a` past `b`, since the rollback unsolves `b` and `a` resolves to
    /// `b` again.
    #[test]
    fn a_rollback_undoes_a_skip_over_the_trial_link() {
        let mut t = InferTable::new();
        let sp = Span::default();
        let [a, b, c] = [(); 3].map(|()| t.fresh_var(sp, false));
        let idx = |v: &ITy| match v {
            ITy::Var(TyVar(i)) => *i,
            _ => unreachable!("a fresh variable"),
        };
        t.set_solution(idx(&a), b.clone());
        t.set_solution(idx(&c), ITy::Int);
        let s = t.snapshot();
        t.set_solution(idx(&b), c.clone());
        assert_eq!(t.resolve(&a), ITy::Int);
        t.rollback_to(s);
        assert_eq!(t.shallow_resolve(&a), &b);
        assert_eq!(t.resolve(&a), b);
    }

    /// A chain `a → b → c → Int` solved before a snapshot lasts past it: resolving `a` inside
    /// the snapshot compresses the chain, so `a` and `b` then skip to `c`, the last solved
    /// variable, and a later resolution of either costs a step (`shallow_resolve`).
    #[test]
    fn a_chain_solved_before_a_snapshot_compresses_inside_it() {
        let mut t = InferTable::new();
        let sp = Span::default();
        let [a, b, c] = [(); 3].map(|()| t.fresh_var(sp, false));
        let idx = |v: &ITy| match v {
            ITy::Var(TyVar(i)) => *i,
            _ => unreachable!("a fresh variable"),
        };
        t.set_solution(idx(&a), b.clone());
        t.set_solution(idx(&b), c.clone());
        t.set_solution(idx(&c), ITy::Int);
        let s = t.snapshot();
        assert_eq!(t.shallow_resolve(&a), &ITy::Int);
        for v in [&a, &b] {
            assert_eq!(t.vars[idx(v) as usize].skip.get(), idx(&c));
        }
        t.rollback_to(s);
        assert_eq!(t.shallow_resolve(&a), &ITy::Int);
    }
}
