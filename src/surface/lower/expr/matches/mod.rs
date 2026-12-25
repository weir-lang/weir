//! `match` (surface.md §5 "Patterns"): the decision tree `pattern` compiles, emitted as flat
//! Core W `match`es and tests: the scrutinee and the tree's recursion here, a row's tests as one
//! boolean in `pure.rs`, an arm's binders, body and guard in `arms.rs` (which calls `pure.rs`),
//! a slice's length test and element reads in `slice.rs`, the `match` a `map` stands for in
//! `mapped.rs`.

mod arms;
pub(super) mod mapped;
mod pure;
mod slice;

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::compare::read_through;
use super::control::{BUF_GET, buf_get};
use super::{BodyLowerer, PlaceUse};
use crate::surface::SRule;
use crate::surface::drops::WILD_SLOT;
use crate::surface::lower::caps::Moved;
use crate::surface::lower::env::{Env, subst_for};
use crate::surface::lower::infer::InferTable;
use crate::surface::lower::ity::{IRegion, ISubst, ITy, member_ty};
use crate::surface::lower::pattern::{self, Occ, Pat};
use crate::surface::read::ast;
use crate::syntax::{
    ArrayOp, BinOp, Block, Builtin, Destr, EnumDecl, Expr, ExprKind, FieldInit, IntTy, Len,
    MatchArm, MatchMode, Mutability, Span, Stmt, TypeParam, VariantDecl, VariantPat,
};

use pattern::IntCase;

/// The position an integer test reads, through how many borrows (`&p`), what its values are,
/// and the type's bounds if known.
struct IntTest<'a> {
    occ: &'a Occ,
    refs: usize,
    chars: bool,
    bounds: Option<(i128, i128)>,
}

/// How many `&`s stand around the literal or range pattern at `at`, in the arm that writes it.
fn literal_refs(em: &MatchEmit<'_>, at: Span) -> usize {
    (em.arms.iter())
        .map(|a| arms::ref_spans(&a.pattern, at).1)
        .max()
        .unwrap_or(0)
}

/// The literal of value `v`: a `char` when `chars`, a negative one the literal negated, which
/// folds to the constant (decision 4302).
fn int_lit(chars: bool, v: i128, suf: Option<IntTy>, span: Span) -> ast::Expr {
    let int = ast::ExprKind::Int(v.unsigned_abs() as u64, suf);
    let kind = match u32::try_from(v).ok().and_then(char::from_u32) {
        Some(c) if chars => ast::ExprKind::Char(c),
        _ if v < 0 => ast::ExprKind::Unary(ast::UnOp::Neg, Box::new(ast::Expr { kind: int, span })),
        _ => int,
    };
    ast::Expr { kind, span }
}

/// How a compiled `match` reaches the value at one occurrence on the current path.
#[derive(Clone)]
struct OccState {
    /// Its type (in a borrowing `match`, the type behind the borrow).
    ty: ITy,
    /// The local holding it (a borrow of it, in a borrowing `match`).
    local: Option<String>,
    /// The field it is of the struct at the occurrence above it, a place under it: no local
    /// holds it.
    field: Option<String>,
    /// Under a struct pattern: a by-value `match` reads it in place, never moving it out, so
    /// nothing rebuilds it.
    in_place: bool,
    /// The variant it was tested as, whose fields now hold it (by-value `match`).
    rebuilt: Option<Rebuild>,
    /// Reached through a borrow of this mode though the `match` is by value: under a variant
    /// tested through a `&E` (`&mut E`) it holds, its local holds a borrow (decision 9444).
    lent: Option<Mutability>,
}

#[derive(Clone)]
struct Rebuild {
    en: String,
    variant: String,
    home: Option<IRegion>,
    targs: Vec<ITy>,
    fields: Vec<Occ>,
    /// A struct taken apart (`en` is the struct): its field names, rebuilt as a literal.
    names: Option<Vec<String>>,
}

struct MatchEmit<'a> {
    arms: &'a [ast::Arm],
    form: ast::MatchForm,
    borrow: Option<Mutability>,
    scrutinee: &'a ast::Expr,
    /// The lowered scrutinee, until the `match` testing it takes it.
    root: Option<Expr>,
    occs: HashMap<Occ, OccState>,
    arm_exp: ITy,
    saved_moved: Moved,
    union_moved: Moved,
    /// The type of each binder of each arm, which every alternative must agree on.
    binder_tys: HashMap<(usize, String), ITy>,
    /// The arms whose body is lowered already: a leaf reached again reports nothing new.
    lowered: HashSet<usize>,
    /// The arms whose guard is lowered already.
    guards_lowered: HashSet<usize>,
    /// The guarded arms whose guard reads a value whole that a later arm reads in parts on
    /// some path, reported once whichever path first lowers the arm.
    parts_refused: HashSet<usize>,
    /// The Core W locals a guarded arm's `copy` binders are bound to before its guard, which
    /// the arm's leaf reuses.
    hoisted: HashSet<String>,
    /// The occurrences whose local holds the value itself whatever the `match` borrows: a byte
    /// and a rest view a slice pattern reads (`slice.rs`).
    owned: HashSet<Occ>,
    /// The parts of a `&mut` slice each binder borrows afresh, by the first expression, where
    /// it binds them, and a guard sees through the second, a shared borrow (`slice.rs`).
    lazy: HashMap<Occ, (ast::Expr, ast::Expr)>,
    /// The local an arm holds a `lazy` element's `get_mut` in, while it binds its fields.
    lazy_held: HashMap<Occ, String>,
    /// The structs declaring `drop` taken apart on the current path, by occurrence and Core W
    /// name, outermost first: an arm moving a part of one hands each of its fields on by name,
    /// and an arm moving none drops it whole, glue and all (`emit_leaf`).
    glue_apart: Vec<(Occ, String)>,
    /// The (arm, field occurrence) pairs reported for leaving a field of a struct with drop glue,
    /// which the arm takes apart, to `_` (`glue_fields_left`): once each, however many paths
    /// reach the arm.
    glue_left: HashSet<(usize, Occ)>,
    /// Whether a guard has been emitted: past one, the scrutinee's place may hold another value
    /// than the `match` took (`slice.rs`). Only the root slice node reads it, and no guard
    /// precedes that node unless a guard is the tree's root, every node then in its rest, so it
    /// is set once and never cleared.
    after_guard: bool,
}

impl MatchEmit<'_> {
    /// The borrow `occ` is reached through: none for an `owned` one, else its own
    /// (`OccState::lent`), else none under an `owned` one, else the `match`'s.
    fn lent(&self, occ: &[u32]) -> Option<Mutability> {
        if self.owned.contains(occ) {
            return None;
        }
        if let Some(m) = self.occs.get(occ).and_then(|s| s.lent) {
            return Some(m);
        }
        // A part of an element read by value (`Some(1)` in a `&mut [Option<u32>]`) is too;
        // a chain's test still reads its payload through the shared borrow it takes.
        if (1..occ.len()).any(|k| self.owned.contains(&occ[..k])) {
            return None;
        }
        self.borrow
    }

    /// Whether `occ` is a part `lazy` borrows, or a field of one, which its arm borrows.
    fn under_lazy(&self, occ: &[u32]) -> bool {
        (1..=occ.len()).any(|k| self.lazy.contains_key(&occ[..k]))
    }
}

/// A position's type `ty` behind the borrows it is, their number, and the mode a part of it is
/// borrowed in: the weakest of theirs and of `outer`, the borrow the position is reached through.
fn through(
    infer: &InferTable,
    ty: &ITy,
    outer: Option<Mutability>,
) -> (ITy, usize, Option<Mutability>) {
    let (mut ty, mut depth, mut mode) = (infer.shallow_resolve(ty), 0, outer);
    while let ITy::Borrow(m, inner, _) = ty {
        mode = Some(mode.filter(|o| !o.is_mut()).unwrap_or(*m));
        ty = infer.shallow_resolve(inner);
        depth += 1;
    }
    (ty.clone(), depth, mode)
}

/// The instance of the enum a Core W `match` tests.
struct Inst<'a> {
    en: &'a str,
    decl: &'a EnumDecl,
    sub: &'a ISubst,
    home: &'a Option<IRegion>,
    targs: &'a [ITy],
}

impl<'a> Inst<'a> {
    /// The enum's first variant named `variant`.
    fn variant(&self, env: &Env, variant: &str) -> Option<&'a VariantDecl> {
        env.decls
            .variant_index(self.en, variant)
            .map(|i| &self.decl.variants[i])
    }
}

impl BodyLowerer<'_> {
    /// A `match`, compiled by `pattern` into a decision tree, emitted as flat Core W `match`es
    /// and `==` tests (surface.md §5 "Patterns"); `form` is what was written.
    pub(super) fn lower_match(
        &mut self,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
        arms: &[ast::Arm],
        form: ast::MatchForm,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if form == ast::MatchForm::Is && self.binds_after_is(&arms[0].pattern) {
            self.lower_expr(scrutinee, None);
            return (self.error_node(span).0, ITy::Bool);
        }
        for a in arms {
            self.env.uses.shape(&a.pattern);
        }
        // `[v]` alone is a variant binder's pattern only where `v` is one; else an array's.
        let reflects = |p: &ast::Pattern| match p {
            ast::Pattern::Reflect {
                variant, binder, ..
            } => binder.is_some() || self.reflect_binder(&variant.name).is_some(),
            _ => false,
        };
        if arms.iter().any(|a| reflects(&a.pattern)) {
            // A test never moves its place, and a variant loop's match is by borrow alone.
            let borrow = borrow.or_else(|| {
                (form == ast::MatchForm::Is && !self.is_borrow(scrutinee))
                    .then_some(Mutability::Shared)
            });
            return self.lower_variant_match(borrow, scrutinee, arms, span, expected);
        }
        // The `else` of a form that has one is its last arm.
        let els = match form {
            ast::MatchForm::Match | ast::MatchForm::Let => None,
            ast::MatchForm::IfLet | ast::MatchForm::LetElse | ast::MatchForm::Is => {
                Some(arms.len() - 1)
            }
        };
        let mut unreached_else = None;
        let mut perrs = Vec::new();
        // `e is p` answers a `Bool` and leaves `e` as it was: a place is read through a borrow.
        let borrow = match (form, borrow) {
            (ast::MatchForm::Is, None) => {
                self.read_by_test(scrutinee).then_some(Mutability::Shared)
            }
            (_, b) => b,
        };
        // A range borrowed (`match &v[..]`) is the view it makes (`lower_scrutinee`).
        let viewed = match (borrow, &scrutinee.kind) {
            (
                Some(m),
                ast::ExprKind::Index {
                    index: ast::IndexArg::Range { .. },
                    ..
                },
            ) => Some(ast::Expr {
                kind: ast::ExprKind::Borrow(m.is_mut(), Box::new(scrutinee.clone())),
                span: scrutinee.span,
            }),
            _ => None,
        };
        let map = (borrow.is_none())
            .then(|| self.candidate(scrutinee, arms, form, span))
            .flatten();
        // An arm's variant no name in scope is may be one of the scrutinee's enum.
        let scrut_hint = (arms
            .iter()
            .any(|a| pattern::needs_type(self.env, &a.pattern)))
        .then(|| {
            self.peek(viewed.as_ref().unwrap_or(scrutinee), |s, t| {
                s.infer.resolve(t)
            })
        });
        let reported = self.env.report.mark();
        let self_head = self.self_head();
        let pats: Vec<Pat> = arms
            .iter()
            .map(|a| {
                let st = self_head.as_deref();
                pattern::resolve(self.env, &a.pattern, st, scrut_hint.as_ref(), &mut perrs)
            })
            .collect();
        // A variant `env` could not resolve stands as `_`: coverage would be judged wrongly.
        let resolved = self.env.report.clean_since(reported);
        let enums = pattern::enums_of(self.env, &pats);
        let tests = !enums.is_empty() || pats.iter().any(pattern::has_struct);
        // A field through a reference that no arm binds from is tested through a shared
        // borrow: by value it would move out of the reference (decision 9442).
        let borrow = match borrow {
            None if tests && !pats.iter().any(pattern::binds) => self
                .field_through_ref(scrutinee)
                .then_some(Mutability::Shared),
            b => b,
        };
        let (borrow, scrut_expr, scrut_ty, held) = self.lower_scrutinee(borrow, scrutinee, tests);
        let guarded: Vec<bool> = arms.iter().map(|a| a.guard.is_some()).collect();
        let covered = (perrs.is_empty() && resolved)
            .then(|| pattern::coverage(self.env, &enums, &pats, &guarded));
        let by_value = borrow.is_none();
        if by_value {
            for p in &pats {
                self.check_pattern_scope(p, Some(&scrut_ty));
            }
        }
        // Every arm is compiled first, so a pattern of the wrong kind is reported even in an
        // arm no value reaches; with none, the unreached arms are left out (decision 10083).
        let all = vec![true; arms.len()];
        let kept = (pats.clone(), all.as_slice());
        let mut tree = pattern::compile(&enums, kept, guarded.clone(), by_value, span, &mut perrs);
        if let Some(cov) = covered
            .as_ref()
            .filter(|c| !c.too_large && perrs.is_empty())
            && cov.reached.contains(&false)
        {
            let kept = (pats, cov.reached.as_slice());
            tree = pattern::compile(&enums, kept, guarded, by_value, span, &mut Vec::new());
        }
        // No arm names the enum: an empty `match` tests the scrutinee's enum, covering it only
        // if it has no variants.
        let mut empty_missing = None;
        if arms.is_empty()
            && let ITy::Named(en, ..) = self.infer.shallow_resolve(&scrut_ty)
            && let Some(ed) = self.env.decls.enum_decl(en)
        {
            empty_missing =
                Some(ed.variants.first().map(|v| {
                    (self.env).variant_with(&v.name, &vec!["_".to_string(); v.fields.len()])
                }));
            let cases = (ed.variants.iter())
                .map(|v| pattern::Case {
                    alts: vec![pattern::Alt {
                        variant: v.name.clone(),
                        span,
                        fields: vec![pattern::Field::Wild; v.fields.len()],
                    }],
                    then: pattern::Tree::Fail,
                })
                .collect();
            tree = pattern::Tree::Switch {
                occ: Vec::new(),
                en: en.clone(),
                span,
                cases,
            };
        }
        if let Some(cov) = covered.filter(|_| perrs.is_empty()) {
            if cov.too_large {
                let msg = format!(
                    "`match` too large: judging which values its arms cover takes more than {} \
                     steps; split it into nested `match`es",
                    pattern::MAX_COVERAGE
                );
                perrs.push((SRule::Match, span, msg));
            } else if let Some(w) = empty_missing.unwrap_or(cov.missing) {
                let fix = match form {
                    ast::MatchForm::Let => {
                        "; the pattern of a `let`, a `for` or a closure's parameter matches every \
                         value: for one that may not, write `let … else { … }` or `if let`"
                    }
                    ast::MatchForm::Match
                    | ast::MatchForm::IfLet
                    | ast::MatchForm::LetElse
                    | ast::MatchForm::Is => "",
                };
                let msg = format!("patterns not exhaustive: `{w}` is not covered{fix}");
                perrs.push((SRule::Match, span, msg));
            }
            for (i, a) in arms.iter().enumerate() {
                if cov.too_large || cov.reached[i] {
                    continue;
                }
                // A pattern that matches every value leaves its `else` unreached, unreported.
                if els == Some(i) {
                    unreached_else = els;
                    if form == ast::MatchForm::Is {
                        let msg = "this pattern matches every value, so the test is always `true`";
                        self.warn(SRule::Match, arms[0].pattern.span(), msg);
                    }
                    continue;
                }
                // A warning (design decision 91): the arm changes nothing the match does. Its
                // code is still judged, every binder untyped; none of it is emitted. A `match`
                // that misses a value judges every arm's code below.
                let msg = "unreachable pattern: earlier arms match everything it does";
                self.warn(SRule::Match, a.pattern.span(), msg);
                if !perrs.is_empty() {
                    continue;
                }
                self.errors_only(|s| {
                    s.push_scope();
                    let mut names = Vec::new();
                    a.pattern.binders(&mut names);
                    for n in names {
                        s.bind_local(&n.name, Some(n.span), ITy::Error);
                    }
                    if let Some(g) = &a.guard {
                        s.lower_expr(g, Some(&ITy::Bool));
                    }
                    s.lower_expr(&a.body, None);
                    s.pop_scope();
                });
            }
        }
        if !perrs.is_empty() || !resolved {
            for (rule, s, msg) in perrs {
                self.err(rule, s, msg);
            }
            // The bodies still report their own errors, with every binder untyped.
            for a in arms {
                self.push_scope();
                let mut names = Vec::new();
                a.pattern.binders(&mut names);
                for n in names {
                    self.bind_local(&n.name, Some(n.span), ITy::Error);
                }
                if let Some(g) = &a.guard {
                    self.lower_expr(g, Some(&ITy::Bool));
                }
                self.lower_expr(&a.body, None);
                self.pop_scope();
            }
            return self.error_node(span);
        }

        let saved_moved = self.caps.moved();
        let arm_exp = match expected {
            Some(e) => e.clone(),
            None => self.infer.fresh_var(span, false),
        };
        let mut em = MatchEmit {
            arms,
            form,
            borrow,
            scrutinee,
            root: None,
            occs: HashMap::from([(
                Vec::new(),
                OccState {
                    ty: scrut_ty.clone(),
                    local: None,
                    field: None,
                    in_place: false,
                    rebuilt: None,
                    lent: None,
                },
            )]),
            arm_exp,
            union_moved: saved_moved.clone(),
            saved_moved,
            binder_tys: HashMap::new(),
            lowered: HashSet::new(),
            guards_lowered: HashSet::new(),
            parts_refused: HashSet::new(),
            hoisted: HashSet::new(),
            owned: HashSet::new(),
            lazy: HashMap::new(),
            lazy_held: HashMap::new(),
            after_guard: false,
            glue_apart: Vec::new(),
            glue_left: HashSet::new(),
        };
        let root_switch =
            held.is_none() && matches!(&tree, pattern::Tree::Switch { occ, .. } if occ.is_empty());
        let (mut e, mut ty) = if root_switch {
            em.root = Some(scrut_expr);
            self.emit_tree(&tree, &mut em)
        } else {
            // A test of the scrutinee itself, or none: hold it in a local first.
            let name = self.fresh_p();
            let (init, init_ty) = match (held, borrow) {
                (Some(t), _) => (scrut_expr, t),
                (None, Some(m)) => {
                    let of = self.hoist_borrowed_temp(scrut_expr, &scrut_ty, span);
                    let t = ITy::Borrow(m, Box::new(scrut_ty), None);
                    self.typed(ExprKind::Borrow(m, Box::new(of)), span, t)
                }
                (None, None) => (scrut_expr, scrut_ty),
            };
            self.push_scope();
            self.bind_local(&name, None, init_ty);
            em.occs.get_mut(&Vec::new()).expect("root").local = Some(name.clone());
            let (body, ty) = self.emit_tree(&tree, &mut em);
            self.pop_scope();
            let stmt = Stmt::Let {
                name,
                ty: None,
                ty_span: Span::default(),
                init,
                span,
            };
            let block = self.mk_block(vec![stmt], Some(Box::new(body)), span, span);
            self.typed(ExprKind::Block(block), span, ty)
        };
        // The `else` no value reaches stays in the program, never run: `if true { match }
        // else { els }`, so Core W judges it as it does any code.
        if let Some(i) = unreached_else {
            let (els, els_ty) = self.emit_leaf(i, &[], &mut em);
            let mut joined = Some(ty);
            self.join_arm(&mut joined, els_ty);
            ty = joined.unwrap_or(ITy::Never);
            let cond = self.mk(ExprKind::Bool(true), span, ITy::Bool);
            let then_b = self.mk_block(Vec::new(), Some(Box::new(e)), span, span);
            let at = arms[i].span;
            let else_b = self.mk_block(Vec::new(), Some(Box::new(els)), at, at);
            e = self.mk(
                ExprKind::If(Box::new(cond), then_b, else_b),
                span,
                ty.clone(),
            );
        }
        self.caps.restore(em.union_moved);
        self.unify_expected(expected, &ty);
        let resolved = self.infer.resolve(&ty);
        *self.ity_mut(e.id) = resolved.clone();
        if let Some(map) = map {
            self.per.maps.insert(e.id, map);
        }
        (e, resolved)
    }

    /// Reports each name `p`, the pattern of an `e is p`, would bind (`S-Match`): nothing could
    /// read it. Whether there is one. `[v]` of a variant loop's binder `v` binds none.
    fn binds_after_is(&mut self, p: &ast::Pattern) -> bool {
        let mut names = Vec::new();
        p.binders(&mut names);
        names.retain(|n| self.reflect_binder(&n.name).is_none());
        for n in &names {
            let msg = format!(
                "a pattern after `is` binds nothing, and `{0}` is a binder: write `_`, compare a value with `==`, or take it with `if let`",
                n.name
            );
            self.err(SRule::Match, n.span, msg);
            // A later use of the name is this error's.
            self.bind_local(&n.name, Some(n.span), ITy::Error);
            self.use_local(n);
        }
        !names.is_empty()
    }

    fn is_borrow(&mut self, e: &ast::Expr) -> bool {
        self.peek(e, |s, t| {
            matches!(s.infer.shallow_resolve(t), ITy::Borrow(..))
        })
    }

    /// Whether `e is p` borrows `e`, a place whose value is not `copy`, or not known to be: a
    /// `copy` one reads the same through a borrow.
    fn read_by_test(&mut self, e: &ast::Expr) -> bool {
        let lent = |s: &Self, t: &ITy| {
            let t = s.infer.resolve(t);
            !matches!(t, ITy::Error | ITy::Borrow(..))
                && !s.infer.is_literal(&t)
                && !s.infer.is_float_literal(&t)
                && !s.ity_is_copy(&t)
        };
        match &e.kind {
            ast::ExprKind::Index {
                index: ast::IndexArg::Range { .. },
                ..
            } => true,
            // Read as a value, an owner's element is an error with no type.
            ast::ExprKind::Index { base, .. } => {
                let elem = self.peek(base, |s, t| s.view_elem(t).map(|t| lent(s, &t)));
                elem.unwrap_or_else(|| self.peek(e, lent))
            }
            ast::ExprKind::Name(_)
            | ast::ExprKind::Field(..)
            | ast::ExprKind::Unary(ast::UnOp::Deref, _) => self.peek(e, lent),
            _ => false,
        }
    }

    /// Reports the `else` block of a `let … else`, lowered as `body`, when control may pass it
    /// (`S-Type`): the code after the `let` reads what its pattern binds.
    fn else_leaves(&mut self, form: ast::MatchForm, body: &Expr, span: Span) {
        if form != ast::MatchForm::LetElse || self.leaves(body) {
            return;
        }
        self.err(
            SRule::Type,
            span,
            "the `else` block of a `let … else` must diverge, since the code after the `let` \
             reads what its pattern binds: end it with `return`, `break`, `continue`, a `raise` \
             op or a call of type `!`",
        );
    }

    /// Whether control never passes `e`: its type is `!` (or an error's, reported already), a
    /// block holds such a statement or tail, or every branch of an `if` or a `match` is one.
    fn leaves(&self, e: &Expr) -> bool {
        if matches!(
            self.infer.shallow_resolve(self.ity(e.id)),
            ITy::Never | ITy::Error
        ) {
            return true;
        }
        let block = |b: &Block| {
            b.stmts
                .iter()
                .any(|s| matches!(s, Stmt::Expr(x) if self.leaves(x)))
                || b.tail.as_deref().is_some_and(|t| self.leaves(t))
        };
        match &e.kind {
            ExprKind::Block(b) => block(b),
            ExprKind::If(_, t, f) => block(t) && block(f),
            ExprKind::Match { arms, .. } => arms.iter().all(|a| self.leaves(&a.body)),
            _ => false,
        }
    }

    fn fresh_p(&mut self) -> String {
        self.next_p += 1;
        format!("__p{}", self.next_p)
    }

    /// A Core W local holding binder `b`'s value that no surface name reaches, `b__pN`: unique
    /// (no surface identifier contains `__`) and named `b` in messages.
    pub(super) fn binder_core(&mut self, b: &str) -> String {
        self.next_p += 1;
        let core = format!("{b}__p{}", self.next_p);
        self.env.records.local(core.clone(), b.to_string());
        core
    }

    /// The binder of a surface `_` over a by-value payload, which the implicit drops destroy at
    /// its arm's end, or turn back into `_` (`WILD_SLOT`, decision 4306).
    pub(super) fn fresh_w(&mut self) -> String {
        self.next_p += 1;
        format!("{WILD_SLOT}{}", self.next_p)
    }

    /// Whether a by-value arm of variant `alt` binds one of its `_` fields to a `fresh_w` slot:
    /// one whose type is not known to be `copy`.
    fn needs_wild_slots(&self, alt: &pattern::Alt, inst: &Inst<'_>, lend: bool) -> bool {
        let vdecl = inst.variant(self.env, &alt.variant);
        !lend
            && (vdecl.into_iter().flat_map(|v| &v.fields))
                .any(|(ft, _)| !self.ity_is_copy(&member_ty(ft, inst.sub, inst.home.as_ref())))
    }

    /// Whether `e` is a field path one of whose bases is a reference (`t.tok`, `t: &Token`).
    fn field_through_ref(&mut self, e: &ast::Expr) -> bool {
        let mut at = e;
        while let ast::ExprKind::Field(base, _) = &at.kind {
            if self.peek(base, |s, t| {
                matches!(s.infer.shallow_resolve(t), ITy::Borrow(..))
            }) {
                return true;
            }
            at = base;
        }
        false
    }

    /// Whether `e` is an array's element, or a field path that starts at one or at a temporary.
    fn lent_from(&mut self, e: &ast::Expr) -> bool {
        let mut at = e;
        while let ast::ExprKind::Field(base, _) = &at.kind {
            at = base;
        }
        match &at.kind {
            ast::ExprKind::Index {
                base,
                index: ast::IndexArg::Elem(_),
            } => self.view_of(base).is_array(),
            ast::ExprKind::Name(_)
            | ast::ExprKind::Path(_)
            | ast::ExprKind::Index { .. }
            | ast::ExprKind::Unary(ast::UnOp::Deref, _) => false,
            _ => !std::ptr::eq(at, e),
        }
    }

    /// The scrutinee: lowered as a place in a borrowing `match`, else by value. Two scrutinees
    /// arrive borrowed already, the last component being that borrow's type, and are held in
    /// `__pN` and tested as `*__pN`: `&v[i]`/`&mut v[i]` on a view is the element borrow
    /// (`buf_ref`/`buf_mut`, as `let e = &v[i]` is), and a by-value scrutinee of type `&E`/`&mut E`
    /// when an arm tests a variant or names a struct's fields (`tests_variant`) makes the `match`
    /// borrowing, reborrowing a place (`&*e`) and holding any other value (surface.md §5). A
    /// constant under `&` is held as its borrow too.
    fn lower_scrutinee(
        &mut self,
        borrow: Option<Mutability>,
        scrutinee: &ast::Expr,
        tests_variant: bool,
    ) -> (Option<Mutability>, Expr, ITy, Option<ITy>) {
        if let Some(m) = borrow {
            // `match &v[a..b]` matches the view by value, as `let s = &v[a..b]; match s` does.
            if let ast::ExprKind::Index { base, index } = &scrutinee.kind
                && let ast::IndexArg::Range { .. } = index
            {
                let span = scrutinee.span;
                let (e, t) = self.valued(scrutinee, |bl| {
                    bl.lower_index_borrow(m.is_mut(), base, index, span, None)
                });
                return (None, e, t, None);
            }
            if let ast::ExprKind::Index { base, index } = &scrutinee.kind
                && let ast::IndexArg::Elem(_) = index
                && self.view_of(base).is_view()
            {
                let span = scrutinee.span;
                let (e, t) = self.lower_index_borrow(m.is_mut(), base, index, span, None);
                let inner = self.deref_ty(&t);
                return (borrow, e, inner, Some(t));
            }
            // An element of an array, or what a temporary holds, is lent as `&e` lends it.
            if self.lent_from(scrutinee) {
                let (e, t) = self.lower_borrow(m.is_mut(), scrutinee, scrutinee.span, None);
                let inner = self.deref_ty(&t);
                return (borrow, e, inner, Some(t));
            }
            let (e, t) = self.lower_place(scrutinee, PlaceUse::Borrow(m), None);
            let constant = e.is_constant(&|n| self.env.decls.is_variant(n));
            if m.is_mut() || self.is_local_place(&e) || !constant {
                return (borrow, e, t, None);
            }
            // A constant's borrow is the static's, held as any borrow is.
            let span = scrutinee.span;
            let e = self.borrow_operand(m, e, &t, span);
            if self.is_local_place(&e) {
                return (borrow, e, t, None);
            }
            let lent = ITy::Borrow(m, Box::new(t.clone()), None);
            let e = self.mk(ExprKind::Borrow(m, Box::new(e)), span, lent.clone());
            return (borrow, e, t, Some(lent));
        }
        let saved_moved = self.caps.moved();
        let (e, t) = self.lower_expr(scrutinee, None);
        let ITy::Borrow(m, inner, _) = self.infer.shallow_resolve(&t).clone() else {
            return (None, e, t, None);
        };
        // A shared view is a `copy` value: matched by value, it stays the value the facts of a
        // slice pattern's length test name (`slice.rs`).
        let shared_view =
            m == Mutability::Shared && matches!(self.infer.shallow_resolve(&inner), ITy::Slice(_));
        if !tests_variant || shared_view {
            return (None, e, t, None);
        }
        let held = ITy::Borrow(m, inner.clone(), None);
        if !e.is_place() {
            return (Some(m), e, *inner, Some(t));
        }
        self.caps.restore(saved_moved);
        let span = scrutinee.span;
        let deref = self.typed(
            ExprKind::Deref(Box::new(e), Vec::new()),
            span,
            (*inner).clone(),
        );
        let reborrow = self.typed(ExprKind::Borrow(m, Box::new(deref.0)), span, held.clone());
        (Some(m), reborrow.0, *inner, Some(held))
    }

    /// The type the arms join to: `!` arms join to anything.
    fn join_arm(&mut self, acc: &mut Option<ITy>, t: ITy) {
        *acc = Some(match acc.take() {
            None | Some(ITy::Never) => t,
            Some(prev) if t == ITy::Never => prev,
            Some(prev) => {
                self.infer.unify(&prev, &t);
                self.infer.resolve(&prev)
            }
        });
    }

    fn emit_tree(&mut self, t: &pattern::Tree, em: &mut MatchEmit<'_>) -> (Expr, ITy) {
        if let Some((occ, span)) = t.node()
            && self.box_by_value(occ, span, em.lent(occ), em)
        {
            return self.error_node(span);
        }
        match t {
            pattern::Tree::Leaf { arm, binds } => self.emit_leaf(*arm, binds, em),
            pattern::Tree::Guard {
                arm,
                binds,
                tests,
                rest,
            } => self.emit_guard(*arm, binds, tests, rest, em),
            pattern::Tree::Test { tests, then, els } => {
                let span = tests
                    .first()
                    .map_or_default(|(_, p)| p.span().unwrap_or_default());
                let cond = self.emit_tests(tests, span, em);
                // An exhaustive `match` reaches the last test only when it holds: it is not
                // made, though its patterns were typed against their positions making it.
                if matches!(**els, pattern::Tree::Fail) {
                    return self.emit_tree(then, em);
                }
                self.emit_chain(vec![(cond, span, &**then)], els, span, em)
            }
            pattern::Tree::Switch {
                occ,
                en,
                span,
                cases,
            } => self.emit_switch(occ, en, *span, cases, em),
            pattern::Tree::Int {
                occ,
                span,
                chars,
                bounds,
                cases,
                default,
                ..
            } => {
                let at = cases.first().map_or(*span, |c| c.span);
                let refs = self.int_fits(occ, *chars, at, em);
                // One written under another number of `&`s is of another type.
                for c in cases {
                    if literal_refs(em, c.span) != literal_refs(em, at) {
                        self.int_fits(occ, *chars, c.span, em);
                    }
                }
                let mut sorted: Vec<&IntCase> = cases.iter().collect();
                if sorted.len() > pattern::INT_CHAIN {
                    sorted.sort_by_key(|c| c.lo);
                }
                let test = IntTest {
                    occ,
                    refs,
                    chars: *chars,
                    bounds: bounds.map(|(lo, hi, _)| (lo, hi)),
                };
                self.emit_int_search(&test, &sorted, default.as_deref(), *span, em)
            }
            pattern::Tree::Bool { occ, span, t, f } => {
                let cond = self.emit_test((occ, 0), None, *span, em);
                self.emit_chain(vec![(cond, *span, &**t)], f, *span, em)
            }
            pattern::Tree::Str {
                occ,
                span,
                bytes,
                cases,
                default,
            } => {
                let at = cases.first().map_or(*span, |c| c.span);
                let fits = self.str_fits(occ, *bytes, at, em);
                let mut branches = Vec::with_capacity(cases.len());
                for c in cases {
                    let cond = self.emit_str_test(occ, (&c.value, *bytes), fits, c.span, em);
                    branches.push((cond, c.span, &c.then));
                }
                self.emit_chain(branches, default, *span, em)
            }
            pattern::Tree::Struct {
                occ,
                st,
                written,
                span,
                then,
                ..
            } => self.emit_struct(occ, st, written, *span, then, em),
            pattern::Tree::Array {
                occ,
                len,
                span,
                then,
            } => self.emit_array(occ, *len, *span, then, em),
            pattern::Tree::Slice {
                occ,
                span,
                cases,
                var,
                default,
            } => self.emit_slice(occ, *span, (cases, var.as_ref(), default.as_deref()), em),
            pattern::Tree::Fail => self.error_node(Span::default()),
        }
    }

    /// `if <case₁> { … } else if … else { default }` over at most `INT_CHAIN` cases (with no
    /// default, the last case is the `else`); past that (`cases` sorted by value),
    /// `if occ < pivot { … } else { … }` halving them, so the depth is `O(INT_CHAIN + log n)`
    /// and the default ends each chain. The values are `char`s' when `chars`, whose order is
    /// their scalar values'.
    fn emit_int_search(
        &mut self,
        test: &IntTest<'_>,
        cases: &[&IntCase],
        default: Option<&pattern::Tree>,
        span: Span,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        if cases.len() <= pattern::INT_CHAIN {
            let (tested, els) = match default {
                Some(d) => (cases, d),
                None => {
                    let (last, init) = cases.split_last().expect("the cases cover the type");
                    (init, &last.then)
                }
            };
            let mut branches = Vec::new();
            for &c in tested {
                let cond = self.emit_case_test(test, c, em);
                branches.push((cond, c.span, &c.then));
            }
            return self.emit_chain(branches, els, span, em);
        }
        let (lo, hi) = cases.split_at(cases.len() / 2);
        let pivot = int_lit(test.chars, hi[0].lo, hi[0].suf, hi[0].span);
        let at = (test.occ, test.refs);
        let cond = self.emit_test(at, Some((BinOp::Lt, &pivot)), hi[0].span, em);
        let (l, lty) = self.emit_int_search(test, lo, default, span, em);
        let (r, rty) = self.emit_int_search(test, hi, default, span, em);
        let mut joined = None;
        self.join_arm(&mut joined, lty);
        self.join_arm(&mut joined, rty);
        let ty = joined.unwrap_or(ITy::Never);
        let then_b = self.mk_block(Vec::new(), Some(Box::new(l)), span, span);
        let else_b = self.mk_block(Vec::new(), Some(Box::new(r)), span, span);
        let e = self.mk(
            ExprKind::If(Box::new(cond), then_b, else_b),
            span,
            ty.clone(),
        );
        (e, ty)
    }

    /// Whether the value at `occ` is in case `c`: `occ == v` for one value, else
    /// `if lo <= occ { occ <= hi } else { false }`, a side dropped at the type's bound.
    fn emit_case_test(&mut self, test: &IntTest<'_>, c: &IntCase, em: &MatchEmit<'_>) -> Expr {
        let lit = |v: i128| int_lit(test.chars, v, c.suf, c.span);
        let at = (test.occ, test.refs);
        if c.lo == c.hi {
            return self.emit_test(at, Some((BinOp::Eq, &lit(c.lo))), c.span, em);
        }
        let (min, max) = test.bounds.unwrap_or((i128::MIN, i128::MAX));
        let lo =
            (c.lo != min).then(|| self.emit_test(at, Some((BinOp::Ge, &lit(c.lo))), c.span, em));
        let hi =
            (c.hi != max).then(|| self.emit_test(at, Some((BinOp::Le, &lit(c.hi))), c.span, em));
        match (lo, hi) {
            (Some(lo), Some(hi)) => {
                let no = self.mk(ExprKind::Bool(false), c.span, ITy::Bool);
                let then_b = self.mk_block(Vec::new(), Some(Box::new(hi)), c.span, c.span);
                let else_b = self.mk_block(Vec::new(), Some(Box::new(no)), c.span, c.span);
                self.mk(
                    ExprKind::If(Box::new(lo), then_b, else_b),
                    c.span,
                    ITy::Bool,
                )
            }
            (Some(one), None) | (None, Some(one)) => one,
            (None, None) => self.mk(ExprKind::Bool(true), c.span, ITy::Bool),
        }
    }

    /// Reports a literal's pattern, `what`, where a `ty` is matched, with the `*` that reaches the
    /// value when the scrutinee itself is a borrow of one.
    fn misfit(&mut self, what: &str, ty: &ITy, occ: &Occ, span: Span, em: &MatchEmit<'_>) {
        let ty = self.infer.resolve(ty);
        let msg = format!("{what} pattern where `{}` is matched", ty.user_shown());
        let (mut held, mut depth) = (&ty, 0);
        while let ITy::Borrow(_, inner, _) = held {
            (held, depth) = (inner, depth + 1);
        }
        let read = matches!(
            held,
            ITy::Int | ITy::Fixed(_) | ITy::Char | ITy::Bool | ITy::Str
        ) || self.infer.is_literal(held);
        if !occ.is_empty() || em.borrow.is_some() || depth == 0 || !read {
            return self.err(SRule::Type, span, msg);
        }
        let msg = format!(
            "{msg}: write `{}` before it, for what it points to",
            "*".repeat(depth)
        );
        let fix = read_through(em.scrutinee, depth, "match what it points to");
        self.err_fix(SRule::Type, span, msg, fix);
    }

    /// Reports an integer test of a value of another type, or a `char` test of a non-`char`
    /// (`S-Type`), once per test. Answers how many borrows the test reads through: the `&`s
    /// written around the literal at `span`.
    fn int_fits(&mut self, occ: &Occ, chars: bool, span: Span, em: &MatchEmit<'_>) -> usize {
        let whole = self.unboxed(&em.occs[occ].ty);
        let refs = literal_refs(em, span);
        let mut ty = whole.clone();
        for _ in 0..refs {
            ty = match self.infer.shallow_resolve(&ty) {
                ITy::Borrow(_, t, _) => (**t).clone(),
                ITy::Error => ITy::Error,
                t => {
                    let msg = pattern::not_a_borrow(&self.infer.resolve(&t.clone()));
                    self.err(SRule::Type, span, msg);
                    return 0;
                }
            };
        }
        // An unsuffixed literal scrutinee (`match 0`) is an integer before it defaults (4893).
        if chars {
            self.infer.default_literal(&ty);
        }
        let fits = match self.infer.shallow_resolve(&ty) {
            ITy::Error => true,
            _ if self.infer.is_literal(&ty) => true,
            ITy::Char => chars,
            ITy::Int | ITy::Fixed(_) => !chars,
            _ => false,
        };
        if !fits {
            let what = if chars { "a `char`" } else { "an integer" };
            self.misfit(what, &whole, occ, span, em);
            return 0;
        }
        refs
    }

    /// Whether a string test (a byte-string one when `bytes`) fits the value at `occ`: a `Str`
    /// (a `&[u8]`), one still unknown taking that type; reports `S-Type` once per test
    /// otherwise.
    fn str_fits(&mut self, occ: &Occ, bytes: bool, span: Span, em: &MatchEmit<'_>) -> bool {
        let ty = self.unboxed(&em.occs[occ].ty);
        let fits = match self.infer.shallow_resolve(&ty).clone() {
            ITy::Error => true,
            ITy::Str => !bytes,
            ITy::Borrow(Mutability::Shared, inner, _) => {
                bytes
                    && matches!(self.infer.shallow_resolve(&inner), ITy::Slice(e)
                        if self.infer.shallow_resolve(e).is_u8())
            }
            ITy::Var(_) => {
                let want = match bytes {
                    true => ITy::byte_view(Mutability::Shared),
                    false => ITy::Str,
                };
                self.infer.unify(&ty, &want)
            }
            _ => false,
        };
        if !fits {
            let mut owner = self.infer.resolve(&ty);
            while let ITy::Borrow(_, t, _) = owner {
                owner = *t;
            }
            if matches!(&owner, ITy::Named(n, ..) if n == "String__std__string") {
                let msg = format!(
                    "{} pattern where `{}` is matched: match its bytes, `match s.as_bytes() {{ b\"…\" => … }}`",
                    pattern::str_shown(bytes),
                    self.infer.resolve(&ty).user_shown()
                );
                self.err(SRule::Type, span, msg);
            } else {
                self.misfit(pattern::str_shown(bytes), &ty, occ, span, em);
            }
        }
        fits
    }

    /// `occ == lit` for a string literal pattern of value `value` (a byte string when
    /// `bytes`), as the surface's `==` compares (`std::cmp`'s `Eq` for `Str` or `&[u8]`); an
    /// error node where the position is of another type (`str_fits`, which reported it).
    fn emit_str_test(
        &mut self,
        occ: &Occ,
        (value, bytes): (&[u8], bool),
        fits: bool,
        span: Span,
        em: &MatchEmit<'_>,
    ) -> Expr {
        if !fits {
            return self.error_node(span).0;
        }
        let (value_e, ty) = self.tested_value(occ, span, em);
        let kind = match bytes {
            true => ast::ExprKind::ByteStr(value.to_vec()),
            false => ast::ExprKind::Str(String::from_utf8_lossy(value).into_owned()),
        };
        let (lit, _) = self.lower_expr(&ast::Expr { kind, span }, Some(&ty));
        let op_ty = self.infer.resolve(&ty);
        let eq = [value_e, lit];
        self.lower_comparison(ast::BinOp::Eq, BinOp::Eq, false, None, eq, &op_ty, span)
            .0
    }

    /// `ty` through every box.
    fn unboxed(&self, ty: &ITy) -> ITy {
        let mut ty = self.infer.shallow_resolve(ty);
        while let ITy::Boxed(_, inner) = ty {
            ty = self.infer.shallow_resolve(inner);
        }
        ty.clone()
    }

    /// The place `place`, of type `ty`, through every box it is: `*place` for each.
    fn through_boxes(&mut self, mut place: Expr, ty: &ITy, span: Span) -> (Expr, ITy) {
        let mut ty = self.infer.shallow_resolve(ty).clone();
        while let ITy::Boxed(_, inner) = ty {
            ty = self.infer.shallow_resolve(&inner).clone();
            let deref = ExprKind::Deref(Box::new(place), Vec::new());
            place = self.mk(deref, span, ty.clone());
        }
        (place, ty)
    }

    /// The struct that `place`, of type `ty`, is or holds behind boxes and borrows.
    fn struct_at(&mut self, place: Expr, ty: &ITy, span: Span) -> Expr {
        let (mut place, mut ty) = self.through_boxes(place, ty, span);
        while let ITy::Borrow(_, inner, _) = ty {
            let deref = ExprKind::Deref(Box::new(place), Vec::new());
            let held = self.mk(deref, span, (*inner).clone());
            (place, ty) = self.through_boxes(held, &inner, span);
        }
        place
    }

    /// The place a test at `occ` reads or takes apart, and its type: the value there, or what
    /// it holds when it is a box (surface.md §5), reached through a borrow (`box_by_value`).
    fn tested_value(&mut self, occ: &[u32], span: Span, em: &MatchEmit<'_>) -> (Expr, ITy) {
        let place = self.occ_value(occ, span, em);
        let ty = em.occs[occ].ty.clone();
        self.through_boxes(place, &ty, span)
    }

    /// Reports a pattern that tests or takes apart what an owned box at `occ` holds (`lent`,
    /// the borrow a tree reaches `occ` through, is none), `S-Match`: through a borrow it reads
    /// the box's payload in place, while by value it would move out of the box, which only
    /// `Box::into_inner` does.
    fn box_by_value(
        &mut self,
        occ: &[u32],
        span: Span,
        lent: Option<Mutability>,
        em: &MatchEmit<'_>,
    ) -> bool {
        let ty = &em.occs[occ].ty;
        if lent.is_some() || !matches!(self.infer.shallow_resolve(ty), ITy::Boxed(..)) {
            return false;
        }
        let msg = format!(
            "a pattern reaches what a `{}` holds only through a borrow, and here the box is \
             matched by value: match on a borrow (`match &e`), or move the value out of the box \
             first (`Box::into_inner(b)`)",
            self.infer.resolve(ty).user_shown()
        );
        self.err(SRule::Match, span, msg);
        true
    }

    /// The value at `occ`, a place: its local after its test (through it in a borrowing
    /// `match`), or a field of the struct above it.
    fn occ_value(&mut self, occ: &[u32], span: Span, em: &MatchEmit<'_>) -> Expr {
        let st = &em.occs[occ];
        let ty = st.ty.clone();
        if let Some(f) = st.field.clone() {
            let above = &occ[..occ.len() - 1];
            let base = self.occ_value(above, span, em);
            let base = self.struct_at(base, &em.occs[above].ty, span);
            return self.mk(ExprKind::Field(Box::new(base), f), span, ty);
        }
        let local = st
            .local
            .clone()
            .expect("a tested occurrence is held in a local");
        match em.lent(occ) {
            Some(m) => {
                let var = self.mk(
                    ExprKind::Var(local),
                    span,
                    ITy::Borrow(m, Box::new(ty.clone()), None),
                );
                self.mk(ExprKind::Deref(Box::new(var), Vec::new()), span, ty)
            }
            None => self.mk(ExprKind::Var(local), span, ty),
        }
    }

    /// The struct at `occ`, whose fields `then` reads as places under it: its type checked
    /// (inferred, if still unknown) as struct `st`.
    fn emit_struct(
        &mut self,
        occ: &Occ,
        st: &str,
        written: &str,
        span: Span,
        then: &pattern::Tree,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        // A struct behind borrows its position holds is read through them, and its parts are
        // borrowed as a variant's are (`emit_switch`).
        let (held_ty, _, lent) = through(&self.infer, &em.occs[occ].ty, em.lent(occ));
        let occ_ty = self.unboxed(&held_ty);
        let Some(sd) = self.env.decls.struct_decl(st).cloned() else {
            return self.error_node(span);
        };
        let inst = match self.infer.shallow_resolve(&occ_ty) {
            ITy::Named(n, h, a) if n == st => Some((h.clone(), a.clone())),
            ITy::Var(_) => {
                let targs: Vec<ITy> = TypeParam::types(&sd.tparams)
                    .map(|_| self.infer.fresh_var(span, true))
                    .collect();
                let home = (self.env.decls.is_homed(st))
                    .then(|| self.infer.fresh_reg(self.caps.ambient_region()));
                let ty = ITy::Named(st.to_string(), home.clone(), targs.clone());
                self.infer.unify(&occ_ty, &ty);
                Some((home, targs))
            }
            _ => None,
        };
        let Some((home, targs)) = inst else {
            // An error type was reported where it arose.
            if !matches!(self.infer.shallow_resolve(&occ_ty), ITy::Error) {
                let msg = format!(
                    "a `{written}` pattern where `{}` is matched",
                    self.infer.resolve(&occ_ty).user_shown()
                );
                self.err(SRule::Type, span, msg);
            }
            return self.error_node(span);
        };
        let sub = ISubst::new(subst_for(&sd.tparams, &targs));
        let field_tys: Vec<ITy> = (sd.fields.iter())
            .map(|f| member_ty(&f.ty, &sub, home.as_ref()))
            .collect();
        // By value, a struct an arm moves a field out of is taken apart (decision 4487): held in
        // a local, with no drop glue to run unless the pattern is in the struct's own module, and
        // not `copy` (a copy reads in place). A `linear` struct is taken apart whatever the arm
        // binds: read in place, nothing would consume it.
        let st_state = &em.occs[occ];
        let apart = lent.is_none()
            && st_state.field.is_none()
            && st_state.local.is_some()
            && self.may_take_apart(st, span)
            && !self.ity_is_copy(&occ_ty)
            && (sd.destr == Destr::Linear || self.moves_field(occ, &field_tys, then));
        if apart {
            let names: Vec<String> = sd.fields.iter().map(|f| f.name.clone()).collect();
            return self.emit_apart(
                occ,
                st,
                (&home, &targs),
                (&names, &field_tys),
                span,
                then,
                em,
            );
        }
        let mut children = Vec::new();
        for (i, (f, ty)) in sd.fields.iter().zip(field_tys).enumerate() {
            let mut child = occ.clone();
            child.push(i as u32);
            let state = OccState {
                ty,
                local: None,
                field: Some(f.name.clone()),
                in_place: true,
                rebuilt: None,
                lent,
            };
            em.occs.insert(child.clone(), state);
            children.push(child);
        }
        let body = self.emit_tree(then, em);
        for c in &children {
            em.occs.remove(c);
        }
        body
    }

    /// The array of `len` elements at `occ` (surface.md §5 "Patterns"): each element `then`
    /// reads is held in a local of a block around it, `array_get(&a, i)` by value (a `copy`
    /// element only: no Core W form moves one out of an array), `array_ref(&a, i)` in a borrowing
    /// `match` and `array_mut(&mut a, i)` in a mutably borrowing one, which reaches one element
    /// at most, each borrow lending the whole array (R-Loan). The proved forms: `i < len`.
    fn emit_array(
        &mut self,
        occ: &Occ,
        len: usize,
        span: Span,
        then: &pattern::Tree,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let occ_ty = self.unboxed(&em.occs[occ].ty);
        let elem = match self.infer.shallow_resolve(&occ_ty).clone() {
            ITy::Array(n, t) if n.value() == Some(len as u64) => *t,
            ITy::Var(_) => {
                let t = self.infer.fresh_var(span, true);
                let ty = ITy::Array(Len::Lit(len as u64), Box::new(t.clone()));
                self.infer.unify(&occ_ty, &ty);
                t
            }
            ITy::Error => ITy::Error,
            other => {
                let msg = match &other {
                    ITy::Array(Len::Lit(n), _) => format!(
                        "an array pattern of {len} element{} where an array of {n} is matched",
                        if len == 1 { "" } else { "s" }
                    ),
                    ITy::Array(Len::Const(c, _), _) => format!(
                        "an array pattern takes apart an array of literal length, and this one \
                         has the `const` length `{c}`: index it (`a[i]`)"
                    ),
                    _ => format!(
                        "an array pattern where `{}` is matched",
                        self.infer.resolve(&other).user_shown()
                    ),
                };
                self.err(SRule::Type, span, msg);
                ITy::Error
            }
        };
        let child = |i: usize| {
            let mut c = occ.clone();
            c.push(i as u32);
            c
        };
        let read: Vec<usize> = (0..len)
            .filter(|&i| pattern::reads_at(then, &child(i)))
            .collect();
        // Reported, the body is still lowered, for its own errors.
        let refusal = match (em.lent(occ), read.as_slice()) {
            (None, [i, ..]) if elem != ITy::Error && !self.ity_is_copy(&elem) => Some(format!(
                "binding element {i} of an array by value would move it out, and `{}` is not \
                 `copy`: match a borrow (`let [a, b] = &arr;` binds `&` borrows of the elements), \
                 or take one with `replace(&mut arr[i], x)`",
                self.infer.resolve(&elem)
            )),
            (Some(Mutability::Mut), [_, _, ..]) => Some(
                "a pattern on a `&mut` array reaches one element at most, since each element's \
                 `&mut` borrow lends the whole array (R-Loan): bind one, or match `&arr` to \
                 borrow them shared"
                    .to_string(),
            ),
            _ => None,
        };
        if let Some(msg) = refusal {
            self.err(SRule::Match, span, msg);
        }
        let (op, lend) = match em.lent(occ) {
            None => (ArrayOp::Get, Mutability::Shared),
            Some(Mutability::Mut) => (ArrayOp::Mut, Mutability::Mut),
            Some(m) => (ArrayOp::Ref, m),
        };
        let local_ty = match em.lent(occ) {
            Some(m) => ITy::Borrow(m, Box::new(elem.clone()), None),
            None => elem.clone(),
        };
        self.push_scope();
        let mut stmts = Vec::new();
        let mut children = Vec::new();
        for i in read {
            let (place, _) = self.tested_value(occ, span, em);
            let lent = ITy::Borrow(lend, Box::new(occ_ty.clone()), None);
            let arr = self.mk(ExprKind::Borrow(lend, Box::new(place)), span, lent);
            let at = self.mk(ExprKind::Int(i as i64), span, ITy::Fixed(IntTy::Usize));
            let call = ExprKind::Call {
                callee: Builtin::Array(op).name().to_string(),
                targs: Vec::new(),
                caps: Vec::new(),
                args: vec![arr, at],
            };
            let init = self.mk(call, span, local_ty.clone());
            self.per.targs_itys.insert(init.id, Vec::new());
            let name = self.fresh_p();
            let name = self.bind_local(&name, None, local_ty.clone());
            stmts.push(Stmt::Let {
                name: name.clone(),
                ty: None,
                ty_span: Span::default(),
                init,
                span,
            });
            let state = OccState {
                ty: elem.clone(),
                local: Some(name),
                field: None,
                in_place: false,
                rebuilt: None,
                lent: em.lent(occ),
            };
            em.occs.insert(child(i), state);
            children.push(child(i));
        }
        // An element the arm only shapes (`[Tag { .. }, _]`) reads nothing, yet its struct or
        // array node still looks up its type: an occurrence with no local.
        let shaped: Vec<usize> = (0..len)
            .filter(|&i| !em.occs.contains_key(&child(i)))
            .collect();
        for i in shaped {
            let state = OccState {
                ty: elem.clone(),
                local: None,
                field: None,
                in_place: false,
                rebuilt: None,
                lent: em.lent(occ),
            };
            em.occs.insert(child(i), state);
            children.push(child(i));
        }
        let (body, ty) = self.emit_tree(then, em);
        for c in &children {
            em.occs.remove(c);
        }
        self.pop_scope();
        let block = self.mk_block(stmts, Some(Box::new(body)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }

    /// Whether a pattern at `span` may take struct `st` apart: one with no drop glue anywhere,
    /// one declaring `drop` only in the file declaring it, since taking it apart runs no glue for
    /// it (core.md W-Move clause 3; surface.md §5 "Patterns").
    fn may_take_apart(&self, st: &str, span: Span) -> bool {
        !self.env.decls.has_drop_caps(st) || self.env.scope.home_file(st) == Some(span.file)
    }

    /// Whether `then` moves a field of the struct at `occ` out of it, by value: binds a
    /// non-`copy` field (`field_tys`), tests what a non-`copy` enum field holds and binds part of
    /// it, or moves a field out of a non-`copy` struct field the same way.
    fn moves_field(&self, occ: &Occ, field_tys: &[ITy], then: &pattern::Tree) -> bool {
        (field_tys.iter().enumerate()).any(|(i, fty)| {
            let mut child = occ.clone();
            child.push(i as u32);
            !self.ity_is_copy(fty) && self.reads_moving(&child, fty, then)
        })
    }

    /// Whether `t` takes the value at `child` (of type `ty`) by value in part or whole.
    fn reads_moving(&self, child: &Occ, ty: &ITy, t: &pattern::Tree) -> bool {
        match t {
            pattern::Tree::Leaf { binds, .. } => binds.iter().any(|(_, o)| o == child),
            pattern::Tree::Guard { binds, rest, .. } => {
                binds.iter().any(|(_, o)| o == child) || self.reads_moving(child, ty, rest)
            }
            pattern::Tree::Switch { occ, cases, .. } => {
                let binds = |c: &pattern::Case| {
                    (c.alts.iter()).any(|a| a.fields.iter().any(pattern::Field::is_read))
                };
                (occ == child && cases.iter().any(binds))
                    || cases.iter().any(|c| self.reads_moving(child, ty, &c.then))
            }
            pattern::Tree::Int { cases, default, .. } => {
                cases.iter().any(|c| self.reads_moving(child, ty, &c.then))
                    || default.iter().any(|d| self.reads_moving(child, ty, d))
            }
            pattern::Tree::Bool { t, f, .. }
            | pattern::Tree::Test {
                then: t, els: f, ..
            } => self.reads_moving(child, ty, t) || self.reads_moving(child, ty, f),
            pattern::Tree::Str { cases, default, .. } => {
                cases.iter().any(|c| self.reads_moving(child, ty, &c.then))
                    || self.reads_moving(child, ty, default)
            }
            pattern::Tree::Array { then, .. } => self.reads_moving(child, ty, then),
            pattern::Tree::Slice {
                cases,
                var,
                default,
                ..
            } => {
                cases.iter().any(|(_, t)| self.reads_moving(child, ty, t))
                    || var.iter().any(|(_, t)| self.reads_moving(child, ty, t))
                    || default.iter().any(|t| self.reads_moving(child, ty, t))
            }
            pattern::Tree::Struct {
                occ,
                st,
                span,
                then,
                ..
            } => {
                if occ == child
                    && let ITy::Named(n, h, a) = self.infer.resolve(ty)
                    && n == *st
                    && let Some(sd) = self.env.decls.struct_decl(st)
                    && self.may_take_apart(st, *span)
                {
                    let sub = ISubst::new(subst_for(&sd.tparams, &a));
                    let tys: Vec<ITy> = (sd.fields.iter())
                        .map(|f| member_ty(&f.ty, &sub, h.as_ref()))
                        .collect();
                    if self.moves_field(occ, &tys, then) {
                        return true;
                    }
                }
                self.reads_moving(child, ty, then)
            }
            pattern::Tree::Fail => false,
        }
    }

    /// The struct at `occ` taken apart: Core W's by-value struct `match occ { S(__pA, …) =>
    /// then }`, each field moved into a local of the arm, which binders take, tests read and a
    /// binder of the whole struct rebuilds it from; the fields nothing takes are dropped where
    /// the arm ends (surface.md §5 "Patterns").
    #[allow(clippy::too_many_arguments)]
    fn emit_apart(
        &mut self,
        occ: &Occ,
        st: &str,
        (home, targs): (&Option<IRegion>, &[ITy]),
        (names, field_tys): (&[String], &[ITy]),
        span: Span,
        then: &pattern::Tree,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let scrut = self.occ_value(occ, span, em);
        self.push_scope();
        let mut binders = Vec::new();
        let mut children = Vec::new();
        for (i, fty) in field_tys.iter().enumerate() {
            let name = self.fresh_p();
            let name = self.bind_local(&name, None, fty.clone());
            let mut child = occ.clone();
            child.push(i as u32);
            let state = OccState {
                ty: fty.clone(),
                local: Some(name.clone()),
                field: None,
                in_place: false,
                rebuilt: None,
                lent: None,
            };
            em.occs.insert(child.clone(), state);
            children.push(child);
            binders.push((name, span));
        }
        let rebuilt = Rebuild {
            en: st.to_string(),
            variant: st.to_string(),
            home: home.clone(),
            targs: targs.to_vec(),
            fields: children.clone(),
            names: Some(names.to_vec()),
        };
        let before = (em.occs.get_mut(occ).expect("tested occurrence").rebuilt).replace(rebuilt);
        let glue = self.env.decls.has_drop_caps(st);
        if glue {
            em.glue_apart.push((occ.clone(), st.to_string()));
        }
        let (body, ty) = self.emit_tree(then, em);
        if glue {
            em.glue_apart.pop();
        }
        em.occs.get_mut(occ).expect("tested occurrence").rebuilt = before;
        for c in &children {
            em.occs.remove(c);
        }
        self.pop_scope();
        let arm = MatchArm {
            pats: vec![VariantPat {
                variant: st.to_string(),
                variant_span: span,
                has_parens: true,
                binders,
            }],
            body,
            span,
        };
        let e = self.mk(
            ExprKind::Match {
                mode: MatchMode::Value,
                scrutinee: Box::new(scrut),
                arms: vec![arm],
            },
            span,
            ty.clone(),
        );
        (e, ty)
    }

    /// `occ op lit` for an integer or `char` pattern (`int_fits` checked the kinds), or `occ`
    /// itself for `true`.
    fn emit_test(
        &mut self,
        (occ, refs): (&Occ, usize),
        test: Option<(BinOp, &ast::Expr)>,
        span: Span,
        em: &MatchEmit<'_>,
    ) -> Expr {
        let (mut value, mut ty) = self.tested_value(occ, span, em);
        for _ in 0..refs {
            ty = self.deref_ty(&ty);
            value = self.mk(
                ExprKind::Deref(Box::new(value), Vec::new()),
                span,
                ty.clone(),
            );
        }
        let Some((op, lit)) = test else {
            if !self.infer.unify(&ty, &ITy::Bool) {
                self.misfit("a `Bool`", &ty, occ, span, em);
            }
            return value;
        };
        let (lit_e, _) = self.lower_expr(lit, Some(&ty));
        self.mk(
            ExprKind::Binary(op, Box::new(value), Box::new(lit_e)),
            span,
            ITy::Bool,
        )
    }

    /// `if c₁ { t₁ } else if … else { default }`, lowered in source order.
    fn emit_chain(
        &mut self,
        branches: Vec<(Expr, Span, &pattern::Tree)>,
        default: &pattern::Tree,
        span: Span,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let mut joined = None;
        let mut thens = Vec::new();
        for (cond, s, t) in branches {
            let (e, ty) = self.emit_tree(t, em);
            self.join_arm(&mut joined, ty);
            thens.push((cond, s, e));
        }
        let (mut acc, dty) = self.emit_tree(default, em);
        self.join_arm(&mut joined, dty);
        let ty = joined.unwrap_or(ITy::Never);
        for (cond, s, e) in thens.into_iter().rev() {
            let then_b = self.mk_block(Vec::new(), Some(Box::new(e)), s, s);
            let else_b = self.mk_block(Vec::new(), Some(Box::new(acc)), span, span);
            acc = self.mk(ExprKind::If(Box::new(cond), then_b, else_b), s, ty.clone());
        }
        (acc, ty)
    }

    fn emit_switch(
        &mut self,
        occ: &Occ,
        en: &str,
        span: Span,
        cases: &[pattern::Case],
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        // A variant at a `&E` (`&mut E`), a component of a tuple of references, is tested
        // through it: a borrowing `match` on `*e`, whose binders are borrows (decision 9444).
        let (held_ty, depth, lend) = through(&self.infer, &em.occs[occ].ty, em.lent(occ));
        let occ_ty = self.unboxed(&held_ty);
        let Some((home, targs)) = self.enum_instance(&occ_ty, en, span) else {
            // An error type was reported where it arose.
            if !matches!(self.infer.shallow_resolve(&occ_ty), ITy::Error) {
                let got = match &em.root {
                    Some(root) if occ.is_empty() && en == "Option" && buf_get(root) => {
                        format!(": {BUF_GET}")
                    }
                    _ => String::new(),
                };
                let msg = format!(
                    "a variant of `{en}` where `{}` is matched{got}",
                    self.infer.resolve(&occ_ty).user_shown()
                );
                self.err(SRule::Type, span, msg);
            }
            return self.error_node(span);
        };
        let mut scrut = match em.root.take() {
            Some(root) if occ.is_empty() => root,
            root => {
                em.root = root;
                self.occ_value(occ, span, em)
            }
        };
        scrut = self.held_at(scrut, &em.occs[occ].ty, depth, span);
        // By value, a struct's field is tested in place: a non-`copy` one through a shared
        // borrow, which binds nothing it holds (surface.md §5 "Patterns").
        let mut mode = lend.map_or(MatchMode::Value, MatchMode::Borrow);
        if let Some(f) = &em.occs[occ].field
            && lend.is_none()
            && !self.ity_is_copy(&occ_ty)
        {
            let reads = (cases.iter())
                .flat_map(|c| &c.alts)
                .any(|a| a.fields.iter().any(pattern::Field::is_read));
            if reads {
                let msg = format!(
                    "binding what field `{f}` holds would move it out of its struct, whose drop \
                     glue keeps it whole: match on a borrow (`match &e`) to bind it"
                );
                self.err(SRule::Match, span, msg);
                return self.error_node(span);
            }
            mode = MatchMode::Borrow(Mutability::Shared);
        }
        let ed = (self.env.decls.enum_decl(en).expect("declared")).clone();
        let sub = ISubst::new(subst_for(&ed.tparams, &targs));
        let mut core_arms = Vec::new();
        let mut joined = None;
        for case in cases {
            if matches!(case.then, pattern::Tree::Fail) {
                continue;
            }
            let inst = Inst {
                en,
                decl: &ed,
                sub: &sub,
                home: &home,
                targs: &targs,
            };
            // Variants that share their subtree have `_` fields and nothing that follows
            // rebuilds `occ`, so one arm serves them all; one whose field a `_` must hold in a
            // slot (`needs_wild_slots`) takes an arm of its own, the subtree emitted in each.
            let (own, shared): (Vec<&pattern::Alt>, Vec<&pattern::Alt>) = match &case.alts[..] {
                [alt] => (vec![alt], Vec::new()),
                alts => {
                    (alts.iter()).partition(|alt| self.needs_wild_slots(alt, &inst, lend.is_some()))
                }
            };
            let mut arms = Vec::new();
            for alt in own {
                arms.push(self.emit_case(occ, alt, &case.then, (&inst, lend), em));
            }
            if !shared.is_empty() {
                let pats = (shared.iter())
                    .map(|alt| VariantPat {
                        variant: alt.variant.clone(),
                        variant_span: alt.span,
                        binders: vec![("_".to_string(), alt.span); alt.fields.len()],
                        has_parens: !alt.fields.is_empty(),
                    })
                    .collect();
                arms.push((pats, self.emit_tree(&case.then, em)));
            }
            for (pats, (body, bty)) in arms {
                self.join_arm(&mut joined, bty);
                core_arms.push(MatchArm {
                    span: pats[0].variant_span,
                    pats,
                    body,
                });
            }
        }
        let ty = joined.unwrap_or(ITy::Never);
        let e = self.mk(
            ExprKind::Match {
                mode,
                scrutinee: Box::new(scrut),
                arms: core_arms,
            },
            span,
            ty.clone(),
        );
        (e, ty)
    }

    /// What `place`, of type `ty`, holds behind the `depth` borrows it is and the boxes in them.
    fn held_at(&mut self, mut place: Expr, ty: &ITy, depth: usize, span: Span) -> Expr {
        let mut ty = ty.clone();
        for _ in 0..depth {
            ty = self.deref_ty(&ty);
            let deref = ExprKind::Deref(Box::new(place), Vec::new());
            place = self.mk(deref, span, ty.clone());
        }
        self.through_boxes(place, &ty, span).0
    }

    /// The arm of one variant: its fields bound as `alt` says, borrowed when `lend` is a mode,
    /// and `occ` held by them (by value, a binder of `occ` rebuilds it) while `then` is emitted.
    fn emit_case(
        &mut self,
        occ: &Occ,
        alt: &pattern::Alt,
        then: &pattern::Tree,
        (inst, lend): (&Inst<'_>, Option<Mutability>),
        em: &mut MatchEmit<'_>,
    ) -> (Vec<VariantPat>, (Expr, ITy)) {
        let vdecl = inst.variant(self.env, &alt.variant);
        let in_place = em.occs[occ].in_place;
        // Tested through a reference it holds, `occ` is that reference, never rebuilt.
        let through = lend.is_some() && em.lent(occ).is_none();
        self.push_scope();
        let mut binders = Vec::new();
        let mut children = Vec::new();
        for (i, f) in alt.fields.iter().enumerate() {
            let fty = (vdecl.and_then(|v| v.fields.get(i))).map_or(ITy::Error, |(ft, _)| {
                member_ty(ft, inst.sub, inst.home.as_ref())
            });
            // Read in place, the tested value is never rebuilt, so a rebuild slot is `_`.
            let f = match f {
                pattern::Field::Rebuild if in_place => &pattern::Field::Wild,
                f => f,
            };
            let (name, bspan, user) = match f {
                pattern::Field::Wild if lend.is_none() && !self.ity_is_copy(&fty) => {
                    (self.fresh_w(), alt.span, false)
                }
                pattern::Field::Wild => ("_".to_string(), alt.span, false),
                pattern::Field::Fresh(None) | pattern::Field::Rebuild => {
                    (self.fresh_p(), alt.span, false)
                }
                pattern::Field::Fresh(Some(b)) => (self.binder_core(b), alt.span, false),
                pattern::Field::User(b) => (b.name.clone(), b.span, true),
            };
            let name = match name.as_str() {
                "_" => name,
                _ => {
                    let lty = match lend {
                        Some(m) => ITy::Borrow(m, Box::new(fty.clone()), None),
                        None => fty.clone(),
                    };
                    self.bind_local(&name, user.then_some(bspan), lty)
                }
            };
            let mut child = occ.clone();
            child.push(i as u32);
            em.occs.insert(
                child.clone(),
                OccState {
                    ty: fty,
                    local: (name != "_").then(|| name.clone()),
                    field: None,
                    in_place,
                    rebuilt: None,
                    lent: lend,
                },
            );
            children.push(child);
            binders.push((name, bspan));
        }
        let rebuilt = Rebuild {
            en: inst.en.to_string(),
            variant: alt.variant.clone(),
            home: inst.home.clone(),
            targs: inst.targs.to_vec(),
            fields: children.clone(),
            names: None,
        };
        let before = match through {
            true => None,
            false => (em.occs.get_mut(occ).expect("tested occurrence").rebuilt).replace(rebuilt),
        };
        let body = self.emit_tree(then, em);
        if !through {
            em.occs.get_mut(occ).expect("tested occurrence").rebuilt = before;
        }
        for c in &children {
            em.occs.remove(c);
        }
        self.pop_scope();
        let pat = VariantPat {
            variant: alt.variant.clone(),
            variant_span: alt.span,
            has_parens: !binders.is_empty(),
            binders,
        };
        (vec![pat], body)
    }

    /// The home and type arguments of `ty` as enum `en`, unifying a still unknown `ty` with it.
    fn enum_instance(
        &mut self,
        ty: &ITy,
        en: &str,
        span: Span,
    ) -> Option<(Option<IRegion>, Vec<ITy>)> {
        match self.infer.shallow_resolve(ty) {
            ITy::Named(n, h, a) if n == en => Some((h.clone(), a.clone())),
            ITy::Var(_) => {
                let ed = (self.env.decls.enum_decl(en).expect("declared")).clone();
                let targs: Vec<ITy> = TypeParam::types(&ed.tparams)
                    .map(|_| self.infer.fresh_var(span, true))
                    .collect();
                let home = (self.env.decls.is_homed(en))
                    .then(|| self.infer.fresh_reg(self.caps.ambient_region()));
                self.infer
                    .unify(ty, &ITy::Named(en.to_string(), home.clone(), targs.clone()));
                Some((home, targs))
            }
            _ => None,
        }
    }
}
