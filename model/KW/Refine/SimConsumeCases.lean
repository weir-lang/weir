/-
The simulation cases `destroy x` (no capabilities written), `discard x` and `forget x`.
Consuming a copy value takes a copy: weir keeps the local owned, as W₂ does (decision 276).
-/
module

public import KW.Refine.SimConsume
public import KW.Refine.ConsumeLemmas

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

set_option maxHeartbeats 4000000 in
theorem simK_destroy {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.destroy l x) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.destroy l x) (n + 1 + 1 - 3 * wd (.destroy l x)) := by
  intro l x _ s Γ cm mk _ _ _ hv _ _ hi hgh
  have hwf := hi.kinds
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine cons_qs_chkDestroy (fr_chkBlock n) hi.mute hi.winv.ownW
    (hi.winv.prog ▸ hi.winv.mutFree.prog) ?_ ?_
  · intro id hb ho hlin hnc i s' hs hty
    have hxs := cons_name_ne_self hi.noself hb
    obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv x (by simp [W2.fv])
    rcases corr_find_vis hi.corr hxs hb hmask hnh hncv with
      ⟨t, hl, hw, o, hf, hown, -, -⟩ | ⟨r, hf, hl, -, -⟩
    · have hot : o = true := hown.1 ho
      subst hot
      obtain ⟨hlt, _⟩ := LocOK.getD hl
      have hdl : W2.destrTy p t ≠ .linear := by
        intro e; apply hlin
        rw [hlt, hi.prog]; unfold Check.isLinear; rw [cons_destr_of p t hw, e]; rfl
      have hc' : W2.copyTy p t = false := by
        rw [copy_of p t (.inl hw)]; rw [hlt, hi.prog] at hnc; simpa using hnc
      have hdo : W2.destroyOk Γ t = true := by cases t <;> simp [W2.tyW2, W2.destroyOk] at hw ⊢
      refine ⟨⟨.unit, W2.Ctx.disown Γ x, [], []⟩, by simp [W2.chk, hf, hdl, hc', hdo], ?_, fun _ r hr => nomatch hr⟩
      exact cons_post hi hl hb hs (corr_disown hi.corr hi.nodup hxs hb hmask hf hc') hty
    · -- a borrow is a copy value: weir never takes this branch
      exact absurd (cons_ref_copy (hl.ok (hmuv (by simp [Check.nonDerefNames]) r hf)))
        (by simpa using hnc)
  · intro id hb ho hlin hcp i s' hs hty
    have hxs := cons_name_ne_self hi.noself hb
    obtain ⟨hmask, hnh, hncv, -⟩ := hv x (by simp [W2.fv])
    rcases corr_find_vis hi.corr hxs hb hmask hnh hncv with
      ⟨t, hl, hw, o, hf, hown, -, -⟩ | ⟨r, hf, hl, -, -⟩
    · have hot : o = true := hown.1 ho
      subst hot
      obtain ⟨hlt, _⟩ := LocOK.getD hl
      have hdl : W2.destrTy p t ≠ .linear := by
        intro e; apply hlin
        rw [hlt, hi.prog]; unfold Check.isLinear; rw [cons_destr_of p t hw, e]; rfl
      have hc : W2.copyTy p t = true := by
        rw [copy_of p t (.inl hw)]; rw [hlt, hi.prog] at hcp; simpa using hcp
      have hdo : W2.destroyOk Γ t = true := by cases t <;> simp [W2.tyW2, W2.destroyOk] at hw ⊢
      exact ⟨⟨.unit, Γ, [], []⟩, by simp [W2.chk, hf, hdl, hc, hdo], cons_post_same hi hs hty, fun _ r hr => nomatch hr⟩
    · -- `destroy` of a borrow: a no-op on both sides (decision 1720)
      exact ⟨⟨.unit, Γ, [], []⟩, by simp [W2.chk, hf], cons_post_same hi hs hty, fun _ r hr => nomatch hr⟩


set_option maxHeartbeats 4000000 in
theorem simK_discard {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.discard l x) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.discard l x) (n + 1 + 1 - 3 * wd (.discard l x)) := by
  intro l x _ s Γ cm mk _ _ _ hv _ _ hi hgh
  have hwf := hi.kinds
  have hm0 := hi.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  refine cons_qs_ownedValue hi.mute ?_
  intro id hb ho _ _
  dsimp only
  qs_tac
  all_goals
    have hxs := cons_name_ne_self hi.noself hb
    obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv x (by simp [W2.fv])
    have hnl : ¬(!Check.isLinear s.prog (s.ctx.locals.getD id default).ty &&
        !(s.ctx.locals.getD id default).ty.hasErr) = true := by assumption
    -- weir reports `discard` of a borrow (R-Forget: not linear)
    have hnr : ∀ r, W2.Ctx.find Γ x ≠ some (.ref r) := by
      intro r hf
      rcases corr_find_loc hi.corr hxs hb with ⟨t', -, hc'⟩ | ⟨r', hf', hl', -⟩
      · rcases hc' with ⟨-, h⟩ | ⟨-, ⟨_, h, -⟩ | ⟨h, -⟩⟩ <;> rw [hf] at h <;> cases h
      · have hl' := hl'.ok (hmuv (by simp [Check.nonDerefNames]) r' hf')
        obtain ⟨hlt', -⟩ := RefLocOK.getD hl'
        obtain ⟨-, -, -, -, hrt, -⟩ := hl'
        rw [hlt', CTy.of_hasErr, hi.prog] at hnl
        cases hr : r'.ty <;> simp_all [W2.isRefTy, CTy.of, Check.isLinear, Check.destr]
    obtain ⟨t, hl, hw, hcase⟩ := corr_find_w2 hi.corr hxs hb hnh hncv hnr
    obtain ⟨hlt, _⟩ := LocOK.getD hl
    rw [hlt, CTy.of_hasErr t, hi.prog] at hnl
    have hlin : Check.isLinear p (CTy.of t) = true := by simpa using hnl
    obtain ⟨n', rfl, hln⟩ := cons_linear_struct hi.frag hw hlin
    have hmd : W2.md p (.struct n') = true := by simp [W2.md, hln]
    have hc' : W2.copyTy p (.struct n') = false := by
      cases hc : W2.copyTy p (.struct n') with
      | false => rfl
      | true => rw [hwf _ hc] at hmd; cases hmd
    -- A linear value is not copy: the branch keeping a copy local owned is unreachable.
    first
      | (have hcp : ¬(!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true := by assumption
         exfalso
         rw [hlt, hi.prog] at hcp
         have hc : W2.copyTy p (.struct n') = true := by rw [copy_of p _ (.inl hw)]; simpa using hcp
         rw [hc'] at hc; cases hc)
      | (rcases hcase with ⟨hm, _⟩ | ⟨_, ⟨o, hf, hown, _, _⟩ | ⟨hf, _⟩⟩
         · simp [hm] at hmask
         · have hot : o = true := hown.1 ho
           subst hot
           refine ⟨⟨.unit, W2.Ctx.disown Γ x, [], []⟩, by simp [W2.chk, hf, hln], ?_, fun _ r hr => nomatch hr⟩
           exact cons_post hi hl hb (SameJ.refl _) (corr_disown hi.corr hi.nodup hxs hb hmask hf hc') rfl
         · exact absurd hf (hnh _))


set_option maxHeartbeats 4000000 in
theorem simK_forget {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.forget l x) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.forget l x) (n + 1 + 1 - 3 * wd (.forget l x)) := by
  intro l x _ s Γ cm mk _ _ _ hv _ _ hi hgh
  have hwf := hi.kinds
  have hm0 := hi.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_lookup
  intro _ _
  split
  · qs_tac
    all_goals
      obtain ⟨c, hb⟩ : ∃ c, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap c) :=
        ⟨_, by assumption⟩
      have hxs := cons_name_ne_self hi.noself hb
      obtain ⟨sg, hsg, -⟩ := call_corr_find_cap hi.corr hxs hb
      have hW : W2.chk p C Γ (.forget l x) = some ⟨.unit, Γ, [], []⟩ := by
        rcases capSig_cases hsg with hf | ⟨i, hf, -⟩ <;> simp [W2.chk, hf]
      refine ⟨⟨.unit, Γ, [], []⟩, hW, ?_, fun _ r hr => nomatch hr⟩
      exact ⟨Ctl.refl p s, hi.winv, fun _ => ⟨CorrN.X_mono (fun _ hd => Or.inr hd) hi.corr, hi.live,
          rfl, ⟨rfl, by simp⟩, PhiVal.nil⟩,
        (fun r hr => nomatch hr),
        (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
        (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
        (fun r hr => nomatch hr), (fun r hr => nomatch hr)⟩
  · qs_bindc
    refine cons_qs_ownedValue hi.mute ?_
    intro id hb ho _ _
    dsimp only
    qs_tac
    all_goals
      have hxs := cons_name_ne_self hi.noself hb
      obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv x (by simp [W2.fv])
      rcases corr_find_vis hi.corr hxs hb hmask hnh hncv with
        ⟨t, hl, hw, o, hf, hown, -, -⟩ | ⟨r, hf, hl, -, -⟩
      · obtain ⟨hlt, _⟩ := LocOK.getD hl
        have hd : ¬(Check.destr s.prog (s.ctx.locals.getD id default).ty != Destr.forget) = true := by
          assumption
        rw [hlt, hi.prog, cons_destr_of p t hw] at hd
        have hdf : W2.destrTy p t = .forget := by revert hd; cases W2.destrTy p t <;> decide
        have hot : o = true := hown.1 ho
        subst hot
        first
          | (have hnc : (!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true := by assumption
             have hc' : W2.copyTy p t = false := by
               rw [copy_of p t (.inl hw)]; rw [hlt, hi.prog] at hnc; simpa using hnc
             refine ⟨⟨.unit, W2.Ctx.disown Γ x, [], []⟩, by simp [W2.chk, hf, hdf, hc'], ?_, fun _ r hr => nomatch hr⟩
             exact cons_post hi hl hb (SameJ.refl _) (corr_disown hi.corr hi.nodup hxs hb hmask hf hc') rfl)
          | (have hcp : ¬(!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true := by assumption
             have hc : W2.copyTy p t = true := by
               rw [copy_of p t (.inl hw)]; rw [hlt, hi.prog] at hcp; simpa using hcp
             exact ⟨⟨.unit, Γ, [], []⟩, by simp [W2.chk, hf, hdf, hc], cons_post_same hi (SameJ.refl _) rfl,
               fun _ r hr => nomatch hr⟩)
      · -- `forget` of a borrow: a copy value for weir, a no-op for `check₂` (decision 1720)
        first
          | (have hnc : (!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true := by assumption
             exact absurd (cons_ref_copy (hl.ok (hmuv (by simp [Check.nonDerefNames]) r hf)))
               (by simpa using hnc))
          | exact ⟨⟨.unit, Γ, [], []⟩, by simp [W2.chk, hf], cons_post_same hi (SameJ.refl _) rfl,
              fun _ r hr => nomatch hr⟩

end KW.Refine
