/-
Weakest-precondition style specs of `KW.Check`'s helpers under quietness (`QS`): each says what
a helper returns and leaves when it reports nothing. `qs_tac` walks a `do` block with them,
leaving the obligations at its leaves.
-/
module

public import KW.Refine.Rel
public import KW.Refine.Join

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {α β : Type} {s : St}

/-- `qs_bind` with the mute depth spelled out for the continuation. -/
theorem qs_bind' {x : Check.M α} {f : α → Check.M β} {P : β → St → Prop} (hx : Fr x)
    (hf : ∀ a, Fr (f a)) (h : QS x s fun a s1 => s1.mute = s.mute → Keeps s s1 → QS (f a) s1 P) :
    QS (x >>= f) s P :=
  qs_bind hx hf (qs_mono h fun _ _ hp hk => hp hk.mute hk)

theorem qs_prog {P : Program → St → Prop} (h : P s.prog s) : QS Check.prog s P := fun _ => h
theorem qs_getCtx {P : Check.Ctx → St → Prop} (h : P s.ctx s) : QS Check.getCtx s P := fun _ => h
theorem qs_getFlow {P : Flow → St → Prop} (h : P s.flow s) : QS Check.getFlow s P := fun _ => h
theorem qs_owned {i : Nat} {P : Bool → St → Prop} (h : P (s.flow.get i) s) :
    QS (Check.owned i) s P := fun _ => h
theorem qs_origins {i : Nat} {P : List Nat → St → Prop} (h : P (s.flow.orig i) s) :
    QS (Check.origins i) s P := fun _ => h
theorem qs_reach {os : List Nat} {P : List Nat → St → Prop} (h : P (s.flow.reach os) s) :
    QS (Check.reach os) s P := fun _ => h
theorem qs_local {i : Nat} {P : Local → St → Prop} (h : P (s.ctx.locals.getD i default) s) :
    QS (Check.local_ i) s P := fun _ => h
theorem qs_setOwned {i : Nat} {b : Bool} {P : Unit → St → Prop}
    (h : P () { s with flow := s.flow.set i b }) : QS (Check.setOwned i b) s P := fun _ => h
theorem qs_modifyCtx {f : Check.Ctx → Check.Ctx} {P : Unit → St → Prop}
    (h : P () { s with ctx := f s.ctx }) : QS (Check.modifyCtx f) s P := fun _ => h
theorem qs_modifyFlow {f : Flow → Flow} {P : Unit → St → Prop}
    (h : P () { s with flow := f s.flow }) : QS (Check.modifyFlow f) s P := fun _ => h
theorem qs_pushScope {sc : List (String × Binding)} {P : Unit → St → Prop}
    (h : P () { s with ctx := { s.ctx with scopes := sc :: s.ctx.scopes } }) :
    QS (Check.pushScope sc) s P := fun _ => h
theorem qs_lookup {x : String} {P : Option Binding → St → Prop}
    (h : P (((binds s.ctx).find? (·.1 == x)).map (·.2)) s) : QS (Check.lookup x) s P := by
  intro _; rw [run_lookup]; exact h

theorem qs_noop {α} {m : Check.M α} {P : α → St → Prop} (hm : NoOp m)
    (h : P (m.run s).1 s) : QS m s P := fun hq => by rw [(hm s).2 hq]; exact h

/-- `qs_noop` for an action that changes nothing but grown origins (an entry, decision 2490):
the rest runs from the joined state. -/
theorem qs_noopJ {α} {m : Check.M α} {P : α → St → Prop} (hm : NoOpJ m)
    (h : ∀ s', Joined s s' → P (m.run s).1 s') : QS m s P :=
  fun hq => h _ ((hm s).2 hq)

theorem qs_movedUse {x : String} {t : CTy} {l : Nat} {P : Unit → St → Prop} (hm : s.mute = 0) :
    QS (Check.movedUse x t l) s P := qs_errBlamed hm

/-- R-Escape or R-Loan at a lost dependency (`lossErr`): it always reports. -/
theorem qs_lossErr {r : List Nat} {l : Nat} {P : Unit → St → Prop} (hm : s.mute = 0) :
    QS (Check.lossErr r l) s P := by
  unfold Check.lossErr
  refine qs_bind' (fr_getCtx) (fun _ => by fr_tac) (qs_getCtx fun _ _ => ?_)
  split
  · exact qs_errLoan hm
  · exact qs_err hm

end

/-- A quiet spec with a side goal; the plain ones are in the `qs` atom table (`qs_register`). -/
syntax "qs_atom" : tactic
/-- The side goal `s.mute = 0` of an error: from the start's mute and the equations `qs_bind'`
introduces. -/
syntax "mute_tac" : tactic
macro_rules | `(tactic| mute_tac) => `(tactic| first | assumption | (simp only [*] at *; done) | simp_all)
/-- One `bind` under `QS`, its `Fr` side conditions discharged. -/
macro "qs_bind0" : tactic => `(tactic| (with_reducible refine qs_bind' ?_ ?_ ?_))
macro "fr_done" : tactic => `(tactic| focus (fr_tac; done))
macro "qs_bindc" : tactic => `(tactic| (qs_bind0; fr_done; fr_done))
macro "qs_noop0" : tactic => `(tactic| (with_reducible refine qs_noop ?_ ?_))
macro "no_done" : tactic => `(tactic| focus (no_tac; done))
/-- `qs_noop` closing its `NoOp` side goal, or `qs_noopJ` with its `NoOpJ` (`entryCheck`,
`lendCheck`), naming the joined state. -/
macro "qs_noopc" : tactic => `(tactic| first | (qs_noop0; no_done) | (with_reducible refine qs_noopJ ?_ ?_; (first | exact noopJ_entryCheck _ _ _ | exact noopJ_lendCheck _ _); intro _ _))
/-- Walks a `do` block under `QS`. -/
syntax "qs_tac" : tactic
macro_rules
  | `(tactic| qs_atom) => `(tactic| (apply qs_err; mute_tac))
macro_rules
  | `(tactic| qs_atom) => `(tactic| (apply qs_errBlamed; mute_tac))
macro_rules
  | `(tactic| qs_atom) => `(tactic| (apply qs_movedUse; mute_tac))
macro_rules
  | `(tactic| qs_atom) => `(tactic| (apply qs_errLoan; mute_tac))
macro_rules
  | `(tactic| qs_atom) => `(tactic| (apply qs_lossErr; mute_tac))
macro_rules
  | `(tactic| qs_tac) => `(tactic| repeat' (first | qs_bindc | with_reducible (first | atom qs | qs_atom) | (with_reducible apply qs_pure) | (with_reducible apply qs_get) | (with_reducible apply qs_modify) | qs_noopc | (with_reducible intro _) | split | (dsimp only) | (simp only [])))

/-- Registers a spec lemma as an atom. -/
macro "qs_register " n:ident : command => `(atom_register qs $n)

qs_register qs_prog
qs_register qs_getCtx
qs_register qs_getFlow
qs_register qs_owned
qs_register qs_origins
qs_register qs_reach
qs_register qs_local
qs_register qs_setOwned
qs_register qs_modifyCtx
qs_register qs_modifyFlow
qs_register qs_pushScope
qs_register qs_lookup


/-- Closes a leaf of `qs_tac` by one of the spec's cases, its premises by assumption. -/
macro "leaf" : tactic => `(tactic| first | (apply_assumption <;> assumption) | (apply_assumption <;> (first | assumption | simp_all)))

set_option maxHeartbeats 2000000 in
theorem qs_checkVar {x : String} {l : Nat} {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0)
    (hmove : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬(x == "self") = true → (!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      ¬(!s.flow.get id) = true →
      P ⟨(s.ctx.locals.getD id default).ty, {}, s.flow.orig id, (s.flow.owner id).ofRead⟩
        { s with flow := s.flow.set id false })
    (hcopy : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬(x == "self") = true → ¬(!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      P ⟨(s.ctx.locals.getD id default).ty, {}, s.flow.orig id, (s.flow.owner id).ofRead⟩ s) :
    QS (Check.checkVar x l) s P := by
  unfold Check.checkVar
  qs_tac
  · exact hmove _ ‹_› ‹_› ‹_› ‹_›
  · exact hcopy _ ‹_› ‹_› ‹_›

/-- What a value literal is asked (`literalApart`) changes nothing on a quiet run. -/
theorem qs_literalApart {m : Check.M Check.Info} {p : Program} {l : Nat} {s : St}
    {P : Check.Info → St → Prop} (hm : s.mute = 0) (hf : Fr m) (h : QS m s P) :
    QS (m >>= fun i => Check.literalApart p i l) s P := by
  refine qs_bind' hf (fun _ => Check.fr_literalApart _ _ _) (qs_mono h fun i s1 hp hq _ => ?_)
  unfold Check.literalApart
  split
  · exact qs_pure hp
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  dsimp only
  split
  · exact qs_pure hp
  · exact qs_err_bind (hq.trans hm) fun _ => by fr_tac

end KW.Refine
