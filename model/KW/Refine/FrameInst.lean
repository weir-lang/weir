/-
`Fr` of the instance checks (`chkFnInst`, `chkDropInst`, `chkHandlerBody`), and lawful `==` on
what `stable` and `finish` compare. `infer` and `chkInst` are not `Fr`: inference clears the
report between its checks (`Bridge.lean` reads them).
-/
module

public import KW.Refine.FrameChk
public import KW.Refine.EffWhy

@[expose] public section

namespace KW.Refine
open KW.Check

deriving instance ReflBEq, LawfulBEq for Destr
deriving instance ReflBEq, LawfulBEq for CapSig
deriving instance ReflBEq, LawfulBEq for TParam
deriving instance ReflBEq, LawfulBEq for Inst
deriving instance ReflBEq, LawfulBEq for Bound
deriving instance ReflBEq, LawfulBEq for AnswerKind
deriving instance ReflBEq, LawfulBEq for CTy
deriving instance ReflBEq, LawfulBEq for Answer
deriving instance ReflBEq, LawfulBEq for ResumeEnv
deriving instance ReflBEq, LawfulBEq for Eff
deriving instance ReflBEq, LawfulBEq for OpRes
deriving instance ReflBEq, LawfulBEq for WithFacts
deriving instance ReflBEq, LawfulBEq for HandlerIface
deriving instance ReflBEq, LawfulBEq for Footprint
deriving instance ReflBEq, LawfulBEq for Summary

theorem fr_chkBlock (n e) : Fr (chkBlock n e) := (fr_chk n).2.2.1 e
fr_register fr_chkBlock
theorem fr_chkClauses (n h ed i w r effs) : Fr (chkClauses n h ed i w r effs) :=
  (fr_chk n).2.2.2.2.2.2.1 h ed i w r effs
fr_register fr_chkClauses
theorem fr_chkClause (n h cl op i w r o) : Fr (chkClause n h cl op i w r o) :=
  (fr_chk n).2.2.2.2.2.2.2.1 h cl op i w r o
fr_register fr_chkClause
theorem fr_chkFinally (n h fb info i w r) : Fr (chkFinally n h fb info i w r) :=
  (fr_chk n).2.2.2.2.2.2.2.2.1 h fb info i w r
fr_register fr_chkFinally
theorem fr_precheck (n h i sg) : Fr (precheck n h i sg) := (fr_chk n).2.2.2.2.2.2.2.2.2 h i sg
fr_register fr_precheck

theorem fr_bindCaps (cps sigs) : Fr (bindCaps cps sigs) := by unfold bindCaps; fr_tac
fr_register fr_bindCaps
theorem fr_chkFnInst (n f sigs) : Fr (chkFnInst n f sigs) := by unfold chkFnInst; fr_tac
fr_register fr_chkFnInst
theorem fr_ownGlueFields (s) : Fr (ownGlueFields s) := by unfold ownGlueFields; fr_tac
fr_register fr_ownGlueFields
theorem fr_glueUnconsumed (s) : Fr (glueUnconsumed s) := by unfold glueUnconsumed; fr_tac
fr_register fr_glueUnconsumed
theorem fr_chkDropInst (n sd b sigs) : Fr (chkDropInst n sd b sigs) := by
  unfold chkDropInst; fr_tac
fr_register fr_chkDropInst

/-- `m` keeps what `Fr` keeps except that it ends one mute level lower (from a muted state). -/
def Down {α} (m : M α) : Prop :=
  ∀ s, 1 ≤ s.mute → Keeps s { (m.run s).2 with mute := (m.run s).2.mute + 1 }

theorem down_bind {α β} {x : M α} {f : α → M β} (hx : Fr x) (hf : ∀ a, Down (f a)) :
    Down (x >>= f) := fun s hs =>
  (hx s).trans (hf (x.run s).1 (x.run s).2 (by rw [(hx s).mute]; exact hs))

theorem down_unmute {α} (a : α) (h : Option (Option CTy)) :
    Down (modify (fun s : St => { s with mute := s.mute - 1, answerHint := h }) >>= fun _ =>
      (pure a : M α)) := fun _ hs =>
  keeps_triv rfl (Nat.sub_add_cancel hs) rfl rfl rfl rfl rfl

theorem fr_mute_down {α} {r : Unit → M α} (a : Option (Option CTy)) (h : ∀ u, Down (r u)) :
    Fr (modify (fun s : St => { s with mute := s.mute + 1, answerHint := a }) >>= r) := by
  intro s
  have k := h () { s with mute := s.mute + 1, answerHint := a } (Nat.le_add_left 1 _)
  exact ⟨k.diags, k.uid, Nat.succ.inj k.mute, k.prog, k.known, k.diverging, k.reached⟩

theorem fr_clauseWithTy (n h i info) : Fr (clauseWithTy n h i info) := by
  cases n with
  | zero => exact fr_pure _
  | succ n =>
    unfold clauseWithTy
    refine fr_bind fr_prog fun p => fr_bind fr_get fun d => fr_mute_down _ fun u => ?_
    repeat
      first
      | exact down_unmute _ _
      | (apply down_bind; fr_tac)
      | split
      | dsimp only
      | with_reducible intro
fr_register fr_clauseWithTy

theorem fr_chkHandlerBody (n h hb) : Fr (chkHandlerBody n h hb) := by
  unfold chkHandlerBody; fr_tac
fr_register fr_chkHandlerBody

end KW.Refine
