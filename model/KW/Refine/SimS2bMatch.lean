/-
S2b (decision 3522): `match &mut x` of a local whose arms use its binders only as `*b` and `*b = v`
(`Check.muWhole` false, so `Check.usesMut` stays false). Weir's `chkMatch` takes `&mut x`'s place
(`matchScrut`'s plain path: `sharedWrite`, the exclusive loan, `x`'s variant node), declares each
arm's binders as `.refMut` borrows of the payloads with a binder loan refining the scrutinee's
(`matchBinders`), and joins the arms. Its frame, no-stale-name and frame-ownership cases (the
site lemma is `SimS2bGood.lean`, the simulation `SimS2bSimMatch.lean`); `All p C n` at the fuel
below.
-/
module

public import KW.Refine.SimAllDefs
public import KW.Refine.MatchMutSpec

@[expose] public section

namespace KW.Refine

section
variable {p : Program} {C : W2.Cert} {n : Nat}

set_option maxHeartbeats 8000000 in
/-- The frame of `match &mut x` (as `ctlK_matchRef`): the scrutinee's exclusive loan, the renewal
of `x`'s other loans and its variant node, then each arm a frame. -/
theorem ctlK_matchMut (hn : All p C n) : ∀ (l : Nat) (x : Expr) (pats : List Pat)
    (bodies : List Expr), CtlAt p (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies) := by
  intro l x pats bodies s hw hwi hgs
  have hCB := hn.ctlB
  have hc : codeS1 (.match_ l (some true) x pats bodies) = true := by simpa [codeT] using hw
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hc
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutM (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial) fun r s1 ⟨hnu, _, hc1, hw1, hk1, hst1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  have hasg : asgs (.match_ l (some true) (.read lx (.var y)) pats bodies) = [] →
      asgsL bodies = [] := fun h => by
    simp only [asgs, List.append_eq_nil_iff] at h; exact h.2
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, hk2⟩ := match_frame_pre
    (N := W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies)) hw1 hs2
  have hk12 := (hk1 _).trans hk2 hc1 hwi
  have hc12 := hc1.trans hc2
  have hst12 : StaleK s s2 := hst1.trans hc1 (match_stk_pre hs2)
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure ⟨hc12.trans (seq_ctl_dead p _), seq_winv_dead hw2,
      hk12.trans (seq_keep_dead _ _) hc12 hwi, fun _ _ => hst12.trans hc12 (seq_stk_dead _)⟩
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies)) False
          s2 seff r st ∧ (asgsL bodies = [] → GuardsQ s2 → LoopK s2 r st))
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
          ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun _ _ _ h => nomatch h⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hI, hK⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := w2T (exprsInW2_mem hwbs body hbm)
      have hgb := match_gsyn_body hgs hc12 hbm
      refine qs_mono (qs_and (step_frameM (C := {}) hCB hw2 hwb hgb
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hI)
        (Q := fun r st' => asgsL bodies = [] → GuardsQ s2 → ∃ b', r = .yield b' ∧ LoopK s2 b' st')
        (fun hq hn hg => step_stkM hCB hw2 hwb (match_asgs_mem hn body hbm) hgb hg
          hI.pre (hK hn hg) hq))
        fun r st' ⟨⟨b', hr, hI'⟩, h2⟩ => ⟨b', hr, hI', fun hn hg => by
          obtain ⟨b'', hr', hK'⟩ := h2 hn hg
          subst hr; cases hr'; exact hK'⟩
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨hI, hK⟩ := hI
      rcases hI with ⟨-, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, hc3, hw3, hk3, -⟩⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure ⟨hc12, hw2, hk12, fun _ _ => hst12⟩
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure ⟨hc12.trans hc3, hw3, hk12.trans hk3 hc12 hwi,
          fun h hq => hst12.trans hc12 (hK (hasg h) (hq.ctl hc12) jf rfl)⟩

set_option maxHeartbeats 8000000 in
/-- No stale name in `match &mut x` (as `nstK_matchRef`). -/
theorem nstK_matchMut (hn : All p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some true) x pats bodies) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies) := by
  intro l x pats bodies hd s hp hw ha hwi hq hgs
  have hCB := hn.ctlB
  have hNB := hn.nstB
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  have hd' := wd_matchMut ▸ hd
  simp only [asgs, List.append_eq_nil_iff] at ha
  obtain ⟨-, habs⟩ := ha
  have hfv : W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies) =
      W2.fv (.read lx (.var y)) ++ (pats.zip bodies).flatMap narmFv := by
    rw [← armsFv_zip]; simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (qs_scrutM (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial)
      (qs_matchScrut_mut (chk := Check.chkExpr n) (lx := lx) (P := fun _ _ => NoStale s [y])
        hwi hy fun _ hb _ hdd _ _ => noStale_scrut hb hdd))
      fun r s1 ⟨⟨hnu, _, hc1, hw1, _, hst1, _⟩, hnx⟩ => ?_)
  have hnx' : NoStale s (W2.fv (.read lx (.var y))) := by simpa [W2.fv] using hnx
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  have hst12 : StaleK s s2 := hst1.trans hc1 (match_stk_pre hs2)
  split
  · rename_i hemp
    have hp' : pats = [] := List.isEmpty_iff.mp hemp
    subst hp'
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using hnx')
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies))
          False s2 seff r st ∧ LoopK s2 r st ∧
          NoStale s (W2.fv (.read lx (.var y)) ++ done.flatMap narmFv))
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, (fun _ h => by cases h),
          by simpa using hnx'⟩)
        fun r st hI _ _ => nst_const (by simpa using hI.2.2))
    intro done a rest r st hL ⟨hF, hK, hC⟩
    obtain ⟨pat, body⟩ := a
    obtain ⟨eff, joined, jflow, jos⟩ := r
    have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
    have hbm := (List.of_mem_zip hmem).2
    have hwb := call_mem_inW2 hwbs body hbm
    have hab := nst_asgs_mem habs hbm
    have hgb := match_gsyn_body hgs hc12 hbm
    refine qs_mono (qs_and
      (step_frameM (C := ({} : W2.Cert)) hCB hw2 (w2T hwb) hgb
        (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hF)
      (qs_and (step_stkM hCB hw2 (w2T hwb) hab hgb (hq.ctl hc12) hF.pre hK)
        (nstep_armM hNB hp hw2 hgb (hq.ctl hc12) hc12 hst12 hwb hab (wd_match_body hbm hd') hF hK hC)))
      fun r st' ⟨⟨b', hr, hF'⟩, ⟨b2, hr2, hK'⟩, ⟨b3, hr3, hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
    subst hr
    cases hr2
    cases hr3
    exact ⟨hK', by simpa [List.flatMap_append, List.append_assoc] using hC'⟩

set_option maxHeartbeats 8000000 in
/-- Frame ownership across `match &mut x` (as `frK_matchRef`). -/
theorem frK_matchMut (hn : All p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      FrAt p (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies) := by
  intro l x pats bodies s hw hwi hgs
  have hCB := hn.ctlB
  have hFB := hn.frB
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutM (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial) fun r s1 ⟨hnu, _, hc1, hw1, _, _, hf1⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  have hf2 : FrLive s → FrLive s2 := fun h => by
    rw [hs2]; split
    · exact FrLive.dead (hf1 h)
    · exact hf1 h
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure fun h => FrLive.dead (hf2 h)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies))
          False s2 seff r st ∧ LoopFr s2 r st)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun _ h => nomatch h⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hI, hF⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := call_mem_inW2 hwbs body hbm
      refine qs_mono (qs_and
        (step_frameM (C := ({} : W2.Cert)) hCB hw2 (w2T hwb) (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hI)
        (step_frM hCB hFB hw2 hwb (match_gsyn_body hgs hc12 hbm) hI.pre hF))
        fun r st' ⟨⟨b', hr, hI'⟩, ⟨b'', hr', hF'⟩⟩ => ⟨b', hr, hI', ?_⟩
      subst hr
      cases hr'
      exact hF'
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨-, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -, -, -, -⟩⟩, hF⟩ := hI
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hf2
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure fun h => hF jf rfl (hf2 h)

end

end KW.Refine
