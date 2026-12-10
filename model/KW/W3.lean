/-
Kernel W₃: W₂ plus suspension (core.md §9 "Next", `wf_step_suspend`). Its checker is `check₂`
(KW/W2.lean), which takes W₃'s rules; this file holds the sub-fragment `inW3`, which its soundness
proof is to be about (design: docs/research/w3-kernel.md).

W₃ is W₂ plus handlers (still without fields, not `shared`) whose clauses may be `linear` or
`once`, with a `cont k` binder, and effects whose ops may have those kinds. In a `linear`/`once`
clause, `resume k(v)` and `cancel k` (the latter `once` only) appear only in *tail position* of
the body (`tailInW3`) and name the clause's own binder, which nothing else names. No queues, no
handler state, no `&`. A non-tail `resume` needs an `Alloc` in Δ_inst (R-FrameAlloc clauses
6-7); Kernel W has that frame `Alloc` (decision 785), W₃ leaves such clauses out. A non-tail
`cancel` is accepted by weir when the body's cleanup cannot suspend (clause 8); W₃ leaves it out
too, so `check₂` is stricter than weir there on W₃ (`model-diff` names the class).

Why tail position: after `resume`/`cancel` the clause has nothing left to run but the ends of
its own scopes, and `check₂`'s rules make those owe nothing (every local that must be destroyed
is consumed at the `resume`/`cancel`). The resumed frames then run above a clause activation
that holds no value anyone reads, so the configuration typing can pass straight through it.
-/
module

public import KW.W2

@[expose] public section

namespace KW.W3

open KW.W2

/-! ## The sub-fragment, syntactically -/

mutual
/-- A body in tail position of a `linear`/`once` clause: `resume k(v)` and `cancel k` may end
it, through `let`, `;`, `if` and `match` arms; everything else is W₂. -/
def tailInW3 (k : String) : Expr → Bool
  | .resume _ k' v => k' == k && exprInW2 v
  | .cancel _ k' => k' == k
  | .let_ _ x ann a b => x != k && ann.all tyW2 && exprInW2 a && tailInW3 k b
  | .seq _ a b => exprInW2 a && tailInW3 k b
  | .if_ _ c t e => exprInW2 c && tailInW3 k t && tailInW3 k e
  | .match_ _ none x pats bodies =>
    pats.length == bodies.length && exprInW2 x &&
      pats.all (fun pat => !pat.binders.any (·.1 == k)) && tailsInW3 k bodies
  | e => exprInW2 e
def tailsInW3 (k : String) : List Expr → Bool
  | [] => true
  | e :: es => tailInW3 k e && tailsInW3 k es
end

/-- A W₃ handler: no fields, not `shared`; a `linear`/`once` clause has a `cont k` binder not
named `self` and a tail body, any other clause none and a W₂ body. -/
def handlerInW3 (h : HandlerDecl) : Bool :=
  !h.shared && h.fields.isEmpty &&
    h.clauses.all (fun cl => cl.params.all (tyW2 ·.ty) &&
      match cl.cont with
      | some k => kindS cl.kind && k != "self" && !cl.params.any (·.name == k) && tailInW3 k cl.body
      | none => !kindS cl.kind && exprInW2 cl.body) &&
    h.finBody.all exprInW2

/-- Kernel W₃: `inW2` with `handlerInW3` handlers and ops of every kind. -/
def inW3 (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW2 fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW2) &&
    p.handlers.all handlerInW3 &&
    p.effects.all (·.ops.all fun od => od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)

/-! ## The code a W₃ unit holds, for the refinement -/

mutual
/-- W₂ code, or a tail of some `cont` binder (`tailInW3` without naming it): what weir's checker
meets in a W₃ unit body. -/
def exprT : Expr → Bool
  | .resume _ _ v => exprInW2 v
  | .cancel .. => true
  | .let_ _ _ ann a b => ann.all tyW2 && exprInW2 a && exprT b
  | .seq _ a b => exprInW2 a && exprT b
  | .if_ _ c t e => exprInW2 c && exprT t && exprT e
  | .match_ _ none x pats bodies => (pats.length == bodies.length) && exprInW2 x && exprsT bodies
  | e => exprInW2 e
def exprsT : List Expr → Bool
  | [] => true
  | e :: es => exprT e && exprsT es
end

mutual
theorem exprT_of_w2 : ∀ e : Expr, exprInW2 e = true → exprT e = true
  | .let_ _ _ _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprT, h, exprT_of_w2 b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprT, h, exprT_of_w2 b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprT, h, exprT_of_w2 t h.1.2, exprT_of_w2 e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [exprT, h, exprsT_of_w2 bodies h.2, Bool.and_self]
  | .resume .., h | .cancel .., h | .match_ _ (some _) .., h => by simp [exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by simpa [exprT] using h
theorem exprsT_of_w2 : ∀ es : List Expr, exprsInW2 es = true → exprsT es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [exprsT, exprT_of_w2 e h.1, exprsT_of_w2 es h.2, Bool.and_self]
end

mutual
theorem exprT_of_tail (k : String) : ∀ e : Expr, tailInW3 k e = true → exprT e = true
  | .resume _ _ v, h => by
    simp only [tailInW3, Bool.and_eq_true] at h; simp only [exprT, h.2]
  | .cancel .., _ => rfl
  | .let_ _ _ _ a b, h => by
    simp only [tailInW3, Bool.and_eq_true] at h
    simp only [exprT, h.1.1.2, h.1.2, exprT_of_tail k b h.2, Bool.and_self]
  | .seq _ a b, h => by
    simp only [tailInW3, Bool.and_eq_true] at h
    simp only [exprT, h.1, exprT_of_tail k b h.2, Bool.and_self]
  | .if_ _ c t e, h => by
    simp only [tailInW3, Bool.and_eq_true] at h
    simp only [exprT, h.1.1, exprT_of_tail k t h.1.2, exprT_of_tail k e h.2, Bool.and_self]
  | .match_ _ none x pats bodies, h => by
    simp only [tailInW3, Bool.and_eq_true] at h
    simp only [exprT, h.1.1.1, h.1.1.2, exprsT_of_tail k bodies h.2, Bool.and_self]
  | .match_ _ (some _) .., h => by simp [tailInW3, exprInW2] at h
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h | .variant .., h
  | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h => by simpa [tailInW3, exprT] using h
theorem exprsT_of_tail (k : String) : ∀ es : List Expr, tailsInW3 k es = true → exprsT es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [tailsInW3, Bool.and_eq_true] at h
    simp only [exprsT, exprT_of_tail k e h.1, exprsT_of_tail k es h.2, Bool.and_self]
end

mutual
/-- `k` occurs free in a tail only as what `resume`/`cancel` take: the clause's `Cont` is never
read, moved or consumed otherwise. -/
def contUse (k : String) : Expr → Bool
  | .resume _ _ v => !(fv v).contains k
  | .cancel .. => true
  | .let_ _ _ _ a b => !(fv a).contains k && contUse k b
  | .seq _ a b => !(fv a).contains k && contUse k b
  | .if_ _ c t e => !(fv c).contains k && contUse k t && contUse k e
  | .match_ _ none x _ bodies => !(fv x).contains k && contUses k bodies
  | e => !(fv e).contains k
def contUses (k : String) : List Expr → Bool
  | [] => true
  | e :: es => contUse k e && contUses k es
end

/-- A side condition of the refinement on W₃ (core.md §9 *Refinement*): the binder of every
`linear`/`once` clause is used only by `resume`/`cancel`. `check₂` never reads a `Cont`; weir
reads one as any linear value (`let j = k;` before a `terminal` op, A-cont-moved-then-halts). -/
def ContSyn (p : Program) : Prop :=
  ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, ∀ k, cl.cont = some k → kindS cl.kind = true →
    contUse k cl.body = true

/-- On W₂ no clause suspends, so `ContSyn` holds vacuously. -/
theorem contSyn_of_inW2 {p : Program} (hw : inW2 p = true) : ContSyn p := by
  intro h hh cl hcl k _ hk
  rw [kindS_of_kindW2 (clause_kindW2 hw hh hcl)] at hk; cases hk

/-! ## Side conditions of the refinement on W₃ (core.md §9 *Refinement*) -/

mutual
/-- No code of type `!` can arise in `e` (no call, `with`, perform, `abort(v)` or empty `match`):
what lets a `cancel` in it be live. -/
def noDiv : Expr → Bool
  | .call .. | .with_ .. | .perform .. | .abort .. => false
  | .match_ _ _ x _ bodies => !bodies.isEmpty && noDiv x && noDivs bodies
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => noDiv a && noDiv b
  | .if_ _ c t e => noDiv c && noDiv t && noDiv e
  | .event _ e | .resume _ _ e | .assign _ _ e => noDiv e
  | .variant _ _ _ args => noDivs args
  | _ => true
def noDivs : List Expr → Bool
  | [] => true
  | e :: es => noDiv e && noDivs es
end

/-- A clause that may `cancel` can reach it: `check₂` asks such a clause's `with` for a `()`
answer (`cancels`, syntactic), weir only where the `cancel` is live (A-once-cancel-after-diverge). -/
def CancelLive (p : Program) : Prop :=
  ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, kindS cl.kind = true → cancels cl.body = true →
    noDiv cl.body = true

/-- The side conditions of the refinement on W₃; each is vacuous on W₂. -/
def W3Side (p : Program) : Prop := ContSyn p ∧ CancelLive p

theorem w3Side_of_inW2 {p : Program} (hw : inW2 p = true) : W3Side p := by
  have hk : ∀ h ∈ p.handlers, ∀ cl ∈ h.clauses, kindS cl.kind = false := fun h hh cl hcl =>
    kindS_of_kindW2 (clause_kindW2 hw hh hcl)
  refine ⟨contSyn_of_inW2 hw, fun h hh cl hcl hs _ => ?_⟩
  rw [hk h hh cl hcl] at hs; cases hs

end KW.W3
