/-
The cases `call` and `perform`: frame, `Good`, and simulation.
-/
module

public import KW.Refine.SimCallSpecs
public import KW.Refine.GuardCut

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

set_option maxHeartbeats 4000000 in
theorem ctlK_call {p : Program} {n : Nat} (hA : CtlA p n) (hB : CtlB p n) :
    ∀ l f ts caps args, CtlAt p (Check.chkKind (n + 1)) (.call l f ts caps args) := by
  intro l f ts caps args s hin hw hgs
  have hm := hw.mute
  simp only [codeT, codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin
  obtain ⟨⟨rfl, hin'⟩, hasg⟩ := hin
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  split
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  split
  case h_2 => exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rw [Check.resolveCapsG_free (hw.prog ▸ hw.mutFree.prog)]
  rename_i fd _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_resolveCaps hm)
    fun r s1 ⟨hs1, got, hr, _, _⟩ _ _ => ?_)
  subst hs1 hr
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_matchCapParams hm)
    fun ok s1 ⟨hs1, hok, _, _⟩ _ _ => ?_)
  subst hs1 hok
  have hprog : Check.usesMut s1.prog = false := hw.prog ▸ hw.mutFree.prog
  simp only [Check.callFooting_free hprog, Check.keptOperands_free hprog, Check.callOperands_free hprog, Check.callStores_free hprog, Check.callInst_free hprog,
    Check.callResultOrigins_free hprog, Check.callOwners_free hprog, Check.callAfterArgs_free hprog,
    Check.callTypes_free hprog, Check.entryEnds_free hprog, List.append_nil, CTy.subst_nil, Bool.or_false, bind_assoc, pure_bind]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (hA _ args _ l s1 hin' hw
    (hgs.subL rfl (by gpart) (by gpart)))
    fun x s2 ⟨hc2, hw2, hk2, hst2⟩ hm2 _ => ?_)
  rw [hw.mute] at hm2
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_noop (by no_tac) ?_
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_forIn_id (fun _ => True)
    (fun a b => by fr_tac) _ s2 hm2 fun a _ s3 hm3 => ?_) fun _ s3 ⟨hs3, _⟩ _ _ => ?_)
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq hm3)
      fun _ s4 h4 _ _ => qs_pure ⟨h4, rfl, trivial⟩)
  subst hs3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono call_qs_calleeSummary
    fun sm s3 ⟨hs3, _⟩ _ _ => ?_)
  qs_bindc
  qs_noopc
  intro _ _
  have hw3 := hw2.of_same hs3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_frameAllocCall hw3.mute)
    fun _ s4 hs4 _ _ => ?_)
  subst s4
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_supplyCheck hw3.mute)
    fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
  subst hs4
  qs_bindc
  refine qs_noopJ (noopJ_entryCheck _ _ _) fun s4' hj => ?_
  intro _ _
  have hw4 := hw3.of_sameJ hj.sameJ
  qs_bindc
  qs_noopc
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_noop (by no_tac) ?_
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_ctl hB hw4)
    (qs_pointCheck_stkQ hB hw4))
    fun _ s5 ⟨⟨hc5, hw5, hk5, _⟩, hst5⟩ _ _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_noop (noop_handedConflict _ _ _ _) fun _ _ => qs_loanResult_any fun _ s6 h6 =>
      qs_pure ⟨?_, (LoanRes.of_any h6).1.winv hw5, ?_, ?_⟩))
  · exact (((hc2.trans (Ctl.of_same hs3)).trans (Ctl.of_sameJ hj.sameJ)).trans hc5).trans
      ((LoanRes.of_any h6).1.ctl hw5)
  rotate_left
  · intro _ hq
    have hc3 := hc2.trans (Ctl.of_same hs3)
    exact (((((hst2 hasg hq).trans hc2 (StaleK.of_sameJ hs3.sameJ)).trans hc3
      (StaleK.of_sameJ hj.sameJ)).trans (hc3.trans (Ctl.of_sameJ hj.sameJ))
      (hst5 (hq.ctl (hc3.trans (Ctl.of_sameJ hj.sameJ))))).trans
      ((hc3.trans (Ctl.of_sameJ hj.sameJ)).trans hc5) ((LoanRes.of_any h6).1.stk hw5))
  · have hfv : W2.fv (.call l f [] caps args) = W2.fvs args := by simp [W2.fv]
    rw [hfv]
    exact ((((hk2.trans (Keep.of_same hs3) hc2 hw).trans (Keep.of_sameJ hj.sameJ)
      (hc2.trans (Ctl.of_same hs3)) hw).trans (hk5.mono (by simp))
      ((hc2.trans (Ctl.of_same hs3)).trans (Ctl.of_sameJ hj.sameJ)) hw).trans
      ((LoanRes.of_any h6).1.keep hw5 _)
      (((hc2.trans (Ctl.of_same hs3)).trans (Ctl.of_sameJ hj.sameJ)).trans hc5) hw)

end KW.Refine
