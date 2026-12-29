/-
The frame statement (`CtlAt`) for `resume k(v)` and `cancel k`, which end the tails of
`linear`/`once` clauses: they consume the continuation and the clause's frame node, a local no
code binds or holds pending (`WInv.frame`).
-/
module

public import KW.Refine.SimWithCtl
public import KW.Refine.SimConsumeFrame
public import KW.Refine.SimGuardCtl

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem noop_ownCheck (o l) : NoOp (Check.ownCheck o l) := by unfold Check.ownCheck; no_tac
no_register noop_ownCheck

theorem qs_addHanded {f : Check.Handed → Check.Handed} {s : St} {P : Unit → St → Prop}
    (h : P () { s with handed := match s.handed with | h :: r => f h :: r | [] => [] }) :
    QS (Check.addHanded f) s P := fun _ => h
qs_register qs_addHanded

/-- What a `resume` records of the value it hands out (`resumeSite`) moves no frame fact. -/
theorem res_qs_site {b : Bool} {m : Check.M Unit} {s : St} (h : QS m s fun _ s' => Same s s') :
    QS (if b = true then m else pure ()) s fun _ s' => Same s s' := by
  split
  · exact h
  · exact qs_pure (Same.refl s)

/-- A quiet `consumeCont`: the continuation is an owned local of the code, now unowned. -/
theorem res_qs_consumeCont {k : String} {l : Nat} {s : St} {P : Option (CTy × Kind) → St → Prop}
    (hm : s.mute = 0)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == k)).map (·.2) = some (.loc id) → s.flow.get id = true →
      ∀ r, P r { s with flow := s.flow.set id false }) :
    QS (Check.consumeCont k l) s P := by
  unfold Check.consumeCont
  qs_bindc
  refine cons_qs_ownedValue hm ?_
  intro id hb ho _ _
  dsimp only
  qs_tac
  all_goals exact h id hb ho _

/-- Unowning a local no code holds pending restores the context shape. -/
theorem Ctl.setFree {p : Program} {s : St} {id : Nat} (hp : id ∉ s.ctx.pending) :
    Ctl p s { s with flow := s.flow.set id false } :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩,
    fun id' hid' => by
      have hne : id' ≠ id := fun e => hp (e ▸ hid')
      change (s.flow.set id false).get id' = s.flow.get id'
      rw [Flow.get_set, ite_eq_right hne],
    AbExt.of_eq rfl, rfl, rfl, fun _ _ _ _ _ h => OrigOn.of_eq h rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Unowning a node keeps the dead frame node dead and in older locals' origins. -/
theorem StaleK.setFree (s : St) (id : Nat) : StaleK s { s with flow := s.flow.set id false } :=
  fun _ _ _ _ hs => ⟨⟨by rw [Flow.get_set]; split <;> first | rfl | exact hs.1.1, hs.1.2⟩, hs.2⟩

/-- Unowning a local no code binds changes the ownership of no named local. -/
theorem Keep.setFree {s : St} {id : Nat} {b : Bool} (hb : id ∉ locIds (binds s.ctx)) :
    Keep [] s { s with flow := s.flow.set id b } := by
  refine ⟨fun id' hid' _ hown => ?_, fun u F hF hn => ?_, fun u F F' hF hF' _ _ _ _ _ _ hFi => ?_⟩
  · have hne : id' ≠ id := fun e => hb (e ▸ hid')
    change (s.flow.set id b).get id' = true
    rw [Flow.get_set, ite_eq_right hne]; exact hown
  · rw [hF] at hn; cases hn
  · rw [hF] at hF'; cases hF'; exact hFi

/-- The clause's frame node ends (`resume`, `cancel`): the frame facts across it. -/
theorem res_frame {p : Program} {s : St} {c : Check.Ctx} (hc : c.frame = s.ctx.frame) (hw : WInv p s) :
    QS (match c.frame with
        | some f => Check.setOwned f false
        | none => pure ()) s fun _ s' =>
      Ctl p s s' ∧ WInv p s' ∧ Keep [] s s' := by
  split
  · rename_i f hf
    obtain ⟨h1, h2, h3, -⟩ := hw.frame f (hc ▸ hf)
    exact qs_setOwned ⟨Ctl.setFree h3, with_winv_setFree hw h3 h1, Keep.setFree h2⟩
  · exact qs_pure ⟨Ctl.refl p s, hw, Keep.refl [] s⟩

theorem ctlK_cancel {p : Program} {n : Nat} (hB : CtlB p n) :
    ∀ l k, CtlAt p (Check.chkKind (n + 1)) (.cancel l k) := by
  intro l k s _ hw hgs
  have hm := hw.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (res_qs_consumeCont hm fun id hb ho r hm1 _ => ?_)
  obtain ⟨hc1, hw1, hk1⟩ := cons_ctl (s' := { s with flow := s.flow.set id false }) hw hb (SameJ.refl _)
  have hst1 := StaleK.setFree s id
  generalize hs1 : ({ s with flow := s.flow.set id false } : St) = s1 at hc1 hw1 hk1 hm1 hst1 ⊢
  have hm1' : s1.mute = 0 := hm1.trans hm
  have e1 : s1.ctx = s.ctx := by rw [← hs1]
  -- the frame node ends
  obtain ⟨s2, hs2, hc2, hw2, hk2, hm2, hst2⟩ : ∃ s2 : St, ((s.ctx.frame = none ∧ s2 = s1) ∨ ∃ f, s.ctx.frame = some f ∧
      s2 = { s1 with flow := s1.flow.set f false }) ∧ Ctl p s s2 ∧ WInv p s2 ∧ Keep [k] s s2 ∧
      s2.mute = 0 ∧ StaleK s s2 := by
    cases hf : s.ctx.frame with
    | none => exact ⟨s1, .inl ⟨rfl, rfl⟩, hc1, hw1, hk1, hm1', hst1⟩
    | some f =>
      obtain ⟨h1, h2, h3, -⟩ := hw1.frame f (by rw [e1]; exact hf)
      exact ⟨_, .inr ⟨f, rfl, rfl⟩, hc1.trans (Ctl.setFree h3), with_winv_setFree hw1 h3 h1,
        hk1.trans ((Keep.setFree h2).mono (by simp)) hc1 hw, hm1', hst1.trans hc1 (StaleK.setFree s1 f)⟩
  rcases hs2 with ⟨hf, rfl⟩ | ⟨f, hf, rfl⟩
  all_goals rw [hf]; dsimp only
  rotate_left
  qs_bindc; apply qs_setOwned; intro _ _
  all_goals
    split
    · exact qs_err_bind hm2 (fun _ => by fr_tac)
    · qs_bindc; refine qs_noopJ (by first | exact noopJ_lendCheck _ _ | exact noopJ_entryCheck _ _ _) fun sj hj => ?_; intro _ _
      have hcj := hc2.trans (Ctl.of_sameJ hj.sameJ)
      refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
        (qs_mono (qs_and (qs_pointCheck_ctl hB (hw2.of_sameJ hj.sameJ))
            (qs_pointCheck_stkQ hB (hw2.of_sameJ hj.sameJ)))
          fun _ s5 ⟨⟨hc5, hw5, hk5, _⟩, hst5⟩ _ _ => ?_)
      apply qs_pure
      exact ⟨hcj.trans hc5, hw5,
        (hk2.trans (Keep.of_sameJ hj.sameJ) hc2 hw).trans (hk5.mono (by simp)) hcj hw,
        fun _ hq => (hst2.trans hc2 (StaleK.of_sameJ hj.sameJ)).trans hcj (hst5 (hq.ctl hcj))⟩

theorem res_addHanded_same {f : Check.Handed → Check.Handed} {s : St} {P : Unit → St → Prop}
    (h : ∀ s', Same s s' → P () s') : QS (Check.addHanded f) s P :=
  fun _ => h _ (same_triv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem res_same_gen {β} {m : Check.M β} {s : St} {P : β → St → Prop}
    (h : ∀ s', Same s s' → QS m s' P) : QS m s P := h s (Same.refl s)

set_option maxHeartbeats 4000000 in
theorem ctlK_resume {p : Program} {n : Nat} (hE : CtlE p n) (hB : CtlB p n) :
    ∀ l k v, CtlAt p (Check.chkKind (n + 1)) (.resume l k v) := by
  intro l k v s hv hw hgs
  have hm := hw.mute
  simp only [codeT] at hv
  have hfv : W2.fv (.resume l k v) = W2.fv v ++ [k] := rfl
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (qs_mono (call_later_ctl (fr_chkExpr' n v) (hE v) (codeS1_of_w2 _ hv) hw (hgs.sub rfl (by gpart) (by gpart)))
      fun i s1 ⟨hc1, hw1, hk1, hst1⟩ hm1 _ => ?_)
  have hm1' : s1.mute = 0 := hm1.trans hm
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; qs_noopc; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (res_addHanded_same fun s1' hS _ _ => ?_)
  rotate_left
  refine res_same_gen fun s1' hS => ?_
  all_goals
    have hm1'' : s1'.mute = 0 := hS.keeps.mute.trans hm1'
    have hw1' : WInv p s1' := WInv.of_same hw1 hS
    have hc01 : Ctl p s s1' := hc1.trans (Ctl.of_same hS)
    have hst01 : GuardsQ s → StaleK s s1' := fun hq =>
      (hst1 (asgs_w2 _ hv) hq).trans hc1 (StaleK.of_sameJ hS.sameJ)
    have k1 : Keep (W2.fv v ++ [k]) s s1' :=
      (hk1.mono fun x hx => List.mem_append_left _ hx).trans (Keep.of_same hS) hc1 hw
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (res_qs_consumeCont hm1'' fun id hb ho r hm2 _ => ?_)
    obtain ⟨hc2, hw2, hk2⟩ :=
      cons_ctl (s' := { s1' with flow := s1'.flow.set id false }) hw1' hb (SameJ.refl _)
    have hst2 : GuardsQ s → StaleK s _ := fun hq => (hst01 hq).trans hc01 (StaleK.setFree s1' id)
    generalize hs2 : ({ s1' with flow := s1'.flow.set id false } : St) = s2 at hc2 hw2 hk2 hm2 hst2 ⊢
    have hm2' : s2.mute = 0 := hm2.trans hm1''
    have e2 : s2.ctx = s1.ctx := by rw [← hs2]; exact hS.ctx
    have hc02 := hc01.trans hc2
    have hk02 : Keep (W2.fv v ++ [k]) s s2 :=
      k1.trans (hk2.mono fun x hx => by simp at hx; simp [hx]) hc01 hw
    obtain ⟨s3, hs3, hc3, hw3, hk3, hm3, hst3⟩ : ∃ s3 : St, ((s1.ctx.frame = none ∧ s3 = s2) ∨
        ∃ f, s1.ctx.frame = some f ∧ s3 = { s2 with flow := s2.flow.set f false }) ∧
        Ctl p s s3 ∧ WInv p s3 ∧ Keep (W2.fv v ++ [k]) s s3 ∧ s3.mute = 0 ∧ (GuardsQ s → StaleK s s3) := by
      cases hf : s1.ctx.frame with
      | none => exact ⟨s2, .inl ⟨rfl, rfl⟩, hc02, hw2, hk02, hm2', hst2⟩
      | some f =>
        obtain ⟨h1, h2, h3, -⟩ := hw2.frame f (by rw [e2]; exact hf)
        exact ⟨_, .inr ⟨f, rfl, rfl⟩, hc02.trans (Ctl.setFree h3), with_winv_setFree hw2 h3 h1,
          hk02.trans ((Keep.setFree h2).mono (by simp)) hc02 hw, hm2', fun hq => (hst2 hq).trans hc02 (StaleK.setFree s2 f)⟩
    rcases hs3 with ⟨hf, rfl⟩ | ⟨f, hf, rfl⟩
    all_goals rw [hf]; dsimp only
    rotate_left
    qs_bindc; apply qs_setOwned; intro _ _
    all_goals
      split
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_expectTy_eq hm3) fun _ s4 hs4 _ _ => ?_)
      subst hs4
      all_goals
        qs_bindc; refine qs_noopJ (by first | exact noopJ_lendCheck _ _ | exact noopJ_entryCheck _ _ _) fun sj hj => ?_; intro _ _
        have hcj := hc3.trans (Ctl.of_sameJ hj.sameJ)
        refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
          (qs_mono (qs_and (qs_pointCheck_ctl hB (hw3.of_sameJ hj.sameJ))
              (qs_pointCheck_stkQ hB (hw3.of_sameJ hj.sameJ)))
            fun _ s5 ⟨⟨hc5, hw5, hk5, _⟩, hst5⟩ _ _ => ?_)
        apply qs_pure
        exact ⟨hcj.trans hc5, hw5, by
          rw [hfv]; exact (hk3.trans (Keep.of_sameJ hj.sameJ) hc3 hw).trans (hk5.mono (by simp)) hcj hw,
          fun _ hq => ((hst3 hq).trans hc3 (StaleK.of_sameJ hj.sameJ)).trans hcj (hst5 (hq.ctl hcj))⟩
end KW.Refine
