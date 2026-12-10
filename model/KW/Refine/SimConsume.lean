/-
The consumption cases of the expression simulation: `destroy` (without capabilities), `discard`
and `forget`. A quiet `destroy` only consumes the local: its glue's summary lookups record
reached instances, and its point check has no A edge (`Inert`, `NoOp`).
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-! ## Glue lookups and the edge-free point check change no context -/

theorem inert_glueInstance (sd g l) : Inert (Check.glueInstance sd g l) := by
  unfold Check.glueInstance; in_tac
in_register inert_glueInstance
theorem inert_capForEffect (e) : Inert (Check.capForEffect e) := by
  unfold Check.capForEffect; in_tac
in_register inert_capForEffect
theorem inert_summaryLoans (a g l) : Inert (Check.summaryLoans a g l) := by
  unfold Check.summaryLoans; in_tac
in_register inert_summaryLoans

theorem noop_edgeCheck_nil {blk : Expr → Check.M Check.Info} {here : Check.Eff} {site : String}
    {l : Nat} (h : here.aborts = []) : NoOp (Check.edgeCheck blk here site l) := by
  unfold Check.edgeCheck
  rw [h]
  simp only [List.forIn_nil]
  no_tac

/-- An edge-free point check where `finally`'s own capability writes no `self` changes nothing. -/
theorem qs_pointCheck_nil {blk : Expr → Check.M Check.Info} {here : Check.Eff} {site : String}
    {l : Nat} {s : St} {P : Unit → St → Prop} (h : here.aborts = [])
    (how : s.ctx.ownWrites = false) (hP : P () s) : QS (Check.pointCheck blk here site l) s P :=
  qs_pointCheck_of how (noop_edgeCheck_nil h s).1 (qs_noop (noop_edgeCheck_nil h) hP)

/-- The side goal `ownWrites = false` of `qs_pointCheck_nil`: the start's, through the record
updates and the `Same` steps before it. -/
syntax "ow_tac" : tactic
macro_rules | `(tactic| ow_tac) => `(tactic| first | assumption | (rw [(‹Same _ _›).ctx]; assumption))
macro_rules | `(tactic| qs_atom) => `(tactic| (refine qs_pointCheck_nil rfl ?_ ?_; ow_tac))

/-- An inert helper under `QS`: whatever it returns, the state is the same. -/
theorem qs_inert_any {α} {m : Check.M α} {s : St} {P : α → St → Prop} (hi : Inert m)
    (h : ∀ a s', Same s s' → P a s') : QS m s P := fun _ => h _ _ (hi s)
macro_rules | `(tactic| qs_atom) => `(tactic| (refine qs_inert_any (inert_glueInstance _ _ _) ?_; intro _ _ _))

/-- A loop of inert steps under `QS` (the glue of what a destroyed value holds, decision 822):
whatever it returns, the state is the same. -/
theorem qs_forIn_inert {γ β : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    {s : St} {P : β → St → Prop} (h : ∀ a b, Inert (f a b)) (hP : ∀ r s', Same s s' → P r s') :
    QS (forIn xs init f) s P :=
  qs_inert_any (inert_forIn h) hP

theorem same_ownWrites {a b : St} (h : Same a b) (ha : a.ctx.ownWrites = false) :
    b.ctx.ownWrites = false := by
  rw [h.ctx]; exact ha
theorem joined_ownWrites {a b : St} (h : Joined a b) (ha : a.ctx.ownWrites = false) :
    b.ctx.ownWrites = false := by
  rw [h.ctx]; exact ha
/-- `ow_tac` through a chain of `Same` and `Joined` steps (a glue lookup, the loop over held
glue, an entry). -/
macro_rules | `(tactic| ow_tac) => `(tactic| first | assumption | (rw [(‹Same _ _›).ctx]; assumption) | (refine same_ownWrites (by assumption) ?_; ow_tac) | (refine joined_ownWrites (by assumption) ?_; ow_tac))

/-! ## Specs -/

theorem cons_qs_lookupLocal {x : String} {s : St} {P : Option Nat → St → Prop}
    (hl : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) → P (some id) s)
    (hn : (∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) ≠ some (.loc id)) → P none s) :
    QS (Check.lookupLocal x) s P := by
  unfold Check.lookupLocal
  qs_bindc
  apply qs_lookup
  intro _ _
  split
  · apply qs_pure; exact hl _ ‹_›
  · apply qs_pure; apply hn; intro id h; exact ‹∀ id, _ = some (Binding.loc id) → False› id h

theorem cons_qs_ownedValue {x : String} {l : Nat} {s : St} {P : Option (Nat × CTy) → St → Prop}
    (hm : s.mute = 0)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      s.flow.get id = true → P (some (id, (s.ctx.locals.getD id default).ty)) s) :
    QS (Check.ownedValue x l) s P := by
  unfold Check.ownedValue
  qs_bindc
  refine cons_qs_lookupLocal ?_ ?_
  · intro id hb _ _
    qs_bindc
    apply qs_owned
    intro _ _
    split
    · qs_bindc
      apply qs_local
      intro _ _
      exact qs_bind (fr_movedUse _ _ _) (fun _ => fr_pure _) (qs_movedUse hm)
    · refine qs_bind' ?_ ?_ (qs_noop (noop_checkDeps _ _) ?_)
      · exact (noop_checkDeps _ _ s).1
      · intro _; fr_tac
      intro _ _
      refine qs_bind' ?_ ?_ (qs_local ?_)
      · exact (noop_local _ s).1
      · intro _; fr_tac
      intro _ _
      exact qs_pure (h _ hb (by simpa using ‹¬(!s.flow.get id) = true›))
  · intro _ _ _
    qs_tac

/-- `ownedValue` without its dependency check (`ownedLocal`, decision 7203). -/
theorem cons_qs_ownedLocal {x : String} {l : Nat} {s : St} {P : Option (Nat × CTy) → St → Prop}
    (hm : s.mute = 0)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      s.flow.get id = true → P (some (id, (s.ctx.locals.getD id default).ty)) s) :
    QS (Check.ownedLocal x l) s P := by
  unfold Check.ownedLocal
  qs_bindc
  refine cons_qs_lookupLocal ?_ ?_
  · intro id hb _ _
    qs_bindc
    apply qs_owned
    intro _ _
    split
    · qs_bindc
      apply qs_local
      intro _ _
      exact qs_bind (fr_movedUse _ _ _) (fun _ => fr_pure _) (qs_movedUse hm)
    · refine qs_bind' ?_ ?_ (qs_local ?_)
      · exact (noop_local _ s).1
      · intro _; fr_tac
      intro _ _
      exact qs_pure (h _ hb (by simpa using ‹¬(!s.flow.get id) = true›))
  · intro _ _ _
    qs_tac

theorem qs_prog_bind {α} {f : Program → Check.M α} {s : St} {P : α → St → Prop}
    (h : QS (f s.prog) s P) : QS (Check.prog >>= f) s P := h

/-- A loop of inert steps under `QS`, its body's `Inert` discharged, naming the state after it. -/
macro "qs_inert_loop" : tactic => `(tactic| focus
  with_reducible refine qs_forIn_inert ?_ ?_
  · intro _ _
    try dsimp only
    in_tac
  intro _ _ _)

/-- `qs_tac` taking a loop of inert steps whole before splitting what it ranges over (the glue
a destroyed value holds, by its type). -/
macro "qsd_tac" : tactic => `(tactic| repeat' (first | qs_bindc | with_reducible (first | atom qs | qs_atom) | qs_inert_loop | (with_reducible apply qs_pure) | (with_reducible apply qs_get) | (with_reducible apply qs_modify) | qs_noopc | (with_reducible intro _) | split | (dsimp only) | (simp only [])))

set_option maxHeartbeats 2000000 in
/-- A destruction without capabilities in a program with no box (`usesMut`): its box steps are
free, so it reports nothing only for a non-linear value, and then leaves the state as it was but
for grown origins, with a unit value. -/
theorem cons_qs_destroyValue {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e))
    {l : Nat} {x : String} {t : CTy} {i : Nat} {s : St} {P : Check.Info → St → Prop}
    (hm : s.mute = 0) (how : s.ctx.ownWrites = false) (hum : Check.usesMut s.prog = false)
    (h : ¬Check.isLinear s.prog t = true → ∀ r s', SameJ s s' → r.ty = .unit → P r s') :
    QS (Check.destroyValue blk l none x t (Check.origins i)) s P := by
  unfold Check.destroyValue
  refine qs_prog_bind ?_
  simp only [Check.boxContent_free hum, Check.boxFrees_free hum, Check.destroyParam_free hum,
    Check.destroyEnds_free hum, Check.entryEnds_free hum,
    pure_bind, List.append_nil, Check.withFrees, Check.freesEnter]
  qsd_tac
  all_goals (try (refine qs_noop (by unfold Check.handedConflict; no_tac) ?_; qsd_tac))
  all_goals (apply h ‹_› <;> first | rfl | samej_tac)

theorem cons_qs_chkDestroy {blk : Expr → Check.M Check.Info} (fr_blk : ∀ e, Fr (blk e)) {l : Nat}
    {x : String} {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0) (how : s.ctx.ownWrites = false)
    (hum : Check.usesMut s.prog = false)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) → s.flow.get id = true →
      ¬Check.isLinear s.prog (s.ctx.locals.getD id default).ty = true →
      (!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      ∀ i s', SameJ { s with flow := s.flow.set id false } s' → i.ty = .unit → P i s')
    (hcopy : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      s.flow.get id = true → ¬Check.isLinear s.prog (s.ctx.locals.getD id default).ty = true →
      ¬(!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      ∀ i s', SameJ s s' → i.ty = .unit → P i s') :
    QS (Check.chkDestroy blk l none x) s P := by
  unfold Check.chkDestroy
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine cons_qs_ownedLocal hm ?_
  intro id hb ho _ _
  dsimp only
  -- What the release uses (`releaseCheck`, decision 7203) only reports.
  refine qs_bind' ?_ ?_ (qs_noop (noop_releaseCheck _ _ _ _) ?_)
  · exact (noop_releaseCheck _ _ _ _ s).1
  · intro _; fr_tac
  intro _ _
  rw [Check.ownerDestroy_free hum, pure_bind]
  refine qs_ite (fun hc => ?_) (fun hc => ?_)
  · qs_bindc
    apply qs_setOwned
    intro _ _
    exact cons_qs_destroyValue fr_blk hm how hum (h _ hb ho · hc)
  · exact cons_qs_destroyValue fr_blk hm how hum (hcopy _ hb ho · hc)

end KW.Refine
