/-
S2b (decision 3522): the site lemma (`GoodAt`) of `match &mut x` of a local whose arms use its
binders only as `*b` and `*b = v` (`Check.muWhole` false). Its frame, no-stale-name and
frame-ownership cases are `SimS2bMatch.lean`, its simulation `SimS2bSimMatch.lean`; `All p C n` at
the fuel below.
-/
module

public import KW.Refine.SimAllDefs
public import KW.Refine.MatchMutSpec

@[expose] public section

namespace KW.Refine

section
variable {p : Program} {C : W2.Cert} {n : Nat}

set_option maxHeartbeats 8000000 in
/-- The site lemma of `match &mut x` (S2b), as `goodK_matchRef` with the exclusive scrutinee
(`qs_scrutM`) and the arm step of `match &mut` (`step_frameM`). -/
theorem goodK_matchMut (hn : All p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some true) x pats bodies) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies) := by
  intro l x pats bodies hk s sc hw hsyn hwi hgs hg hcs hbt
  have hCB := hn.ctlB
  have hGB := hn.goodB
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn
  obtain ⟨⟨-, hsynbs⟩, hself⟩ := hsyn
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutM (chk := Check.chkExpr n) (lx := lx) (Q := fun t => t.hasErr = false) hwi hy
      fun id hb _ => hbt id (find_loc_mem hb)) fun r s1 ⟨hnu, hnx, hc1, hw1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu hnx ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, hnev, henum, hnon⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  obtain ⟨hg2, hcs2, hbt2⟩ := seq_good_pre hwi hg hcs hbt hc12
  have hso := cover_some hnx hnev henum hnon
  have hk' := wd_matchMut ▸ hk
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure rfl
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies)) True
          s2 seff r st)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2 ⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL hI
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      exact step_frameM (C := C) hCB hw2 (w2T (exprsInW2_mem hwbs body hbm))
        (match_gsyn_body hgs hc12 hbm)
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun _ => ⟨⟨exprsInW2_mem hwbs body hbm, hGB, wd_match_body hbm hk',
          synOKL_mem hsynbs body hbm, fun b hb => hself pat (List.of_mem_zip hmem).1 b hb⟩,
          hg2, ⟨sc, hcs2⟩, hbt2, hso⟩) hI
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      rcases hI with ⟨-, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -, -, -, hgj⟩⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure (by split <;> rfl)
      · obtain ⟨t, ow, rfl, ht⟩ := hgj trivial
        dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure (by split; rfl; exact ht)

end

end KW.Refine
