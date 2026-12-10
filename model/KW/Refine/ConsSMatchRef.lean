/-
The S covering lemma for `match &x` of a local (S2, decision 3510): the scrutinee is a place, so
the arms' effects are the expression's.
-/
module

public import KW.Refine.ConsSCall
public import KW.Refine.SimMatchRef
public import KW.Refine.AsgDerefSpec
public import KW.Refine.MatchMutSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy)

section
variable {p : Program} {K : List (Check.Inst × Check.Summary)} {n : Nat}

set_option maxHeartbeats 8000000 in
/-- The S covering lemma for `match &*o` (S3, decision 3521), as for `match &x`. -/
theorem scovK_matchDeref (hCB : CtlB p n) (hB : SCovB p K n) (l lx : Nat) (o : String)
    (pats : List Pat) (bodies : List Expr) :
    3 * wd (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) := by
  intro hd s hw hwi hgs hkn hlt
  rcases codeT_matchSome hw with hc | ⟨-, lx', o', hx, ho, -, hwbs⟩
  · obtain ⟨-, _, _, hxy, _⟩ := codeS1_matchSome hc
    cases hxy
  cases hx
  have hd' : 3 * wd (.match_ l none (.read lx (.deref (.var o))) pats bodies) < n + 2 := by
    simpa [wd] using hd
  have hu : suses (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) =
      (pats.zip bodies).flatMap sarmU := by
    rw [← susesArms_zip]; simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_matchScrut_derefF (chk := Check.chkExpr n) (lx := lx) hwi ho)
      fun r s1 ⟨hnu, hc1, hw1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  split
  · rename_i hemp
    have hp : pats = [] := List.isEmpty_iff.mp hemp
    subst hp
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using SCov.nil (p := p) K (binds s.ctx) seff)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies))
          False s2 seff r st ∧ SCov p K (binds s.ctx) (done.flatMap sarmU) r.1)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, SCov.nil _ _ _⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hF, hC⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := exprsT_mem hwbs body hbm
      refine qs_mono (qs_and
        (step_frameB (C := ({} : W2.Cert)) hCB armB_ref hw2 hwb (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hF)
        (sstep_covB hB armB_ref hw2 (match_gsyn_body hgs hc12 hbm) hc12 hkn hlt hwb
          (wd_match_body hbm hd') hF hC))
        fun r st' ⟨⟨b', hr, hF'⟩, ⟨b'', hr', hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
      subst hr
      cases hr'
      simpa [List.flatMap_append, List.append_assoc] using hC'
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨-, hF⟩, hC⟩ := hI
      dsimp only at hC
      rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC

set_option maxHeartbeats 8000000 in
theorem scovK_matchRef (hCB : CtlB p n) (hB : SCovB p K n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some false) x pats bodies) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.match_ l (some false) x pats bodies) := by
  intro l x pats bodies hd s hw hwi hgs hkn hlt
  rcases codeT_matchSome hw with hc | ⟨-, lx, o, rfl, -⟩
  rotate_left
  · exact scovK_matchDeref hCB hB l lx o pats bodies hd s hw hwi hgs hkn hlt
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hc
  have hd' := wd_matchRef ▸ hd
  have hu : suses (.match_ l (some false) (.read lx (.var y)) pats bodies) =
      (pats.zip bodies).flatMap sarmU := by
    rw [← susesArms_zip]; simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutR (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial) fun r s1 ⟨hnu, _, hc1, hw1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  split
  · rename_i hemp
    have hp : pats = [] := List.isEmpty_iff.mp hemp
    subst hp
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using SCov.nil (p := p) K (binds s.ctx) seff)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies))
          False s2 seff r st ∧ SCov p K (binds s.ctx) (done.flatMap sarmU) r.1)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, SCov.nil _ _ _⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hF, hC⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := w2T (exprsInW2_mem hwbs body hbm)
      refine qs_mono (qs_and
        (step_frameB (C := ({} : W2.Cert)) hCB armB_ref hw2 hwb (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hF)
        (sstep_covB hB armB_ref hw2 (match_gsyn_body hgs hc12 hbm) hc12 hkn hlt hwb
          (wd_match_body hbm hd') hF hC))
        fun r st' ⟨⟨b', hr, hF'⟩, ⟨b'', hr', hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
      subst hr
      cases hr'
      simpa [List.flatMap_append, List.append_assoc] using hC'
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨-, hF⟩, hC⟩ := hI
      dsimp only at hC
      rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop of `match &mut`: the arm's S-uses are covered by its body's effect
(`sstep_covB` over `MbSpecL`). -/
theorem sstep_covM (hB : SCovB p K n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List SUse}
    (hw2 : WInv p s2) (hgb : GSyn s2 body) (hc2 : Ctl p s s2) (hkn : s.known = K)
    (hlt : CapsLt (binds s.ctx) s.ctx.level) (hwb : codeT body = true)
    (hkb : 3 * wd body + 1 < n) (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hcov : SCov p K (binds s.ctx) L eff) :
    QS (do
      let vd? ← Check.matchArmPat sty en? (some true) false pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧
        SCov p K (binds s.ctx) (L ++ sarmU (pat, body)) b'.1 := by
  obtain ⟨-, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, -, hc, hw, -, -⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw⟩
  obtain ⟨hmst, hca, hwa⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  change QS _ (seqReset st s2.flow) _
  have hga : GSyn (seqReset st s2.flow) body := hgb.ctl hca
  generalize seqReset st s2.flow = a at hca hwa hga ⊢
  obtain ⟨hka, hla, hba⟩ := cov_pre (hc2.trans hca) hkn hlt
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => by fr_tac)
    (qs_mono (qs_matchBindersM (vd? := vd?) (sOs := sOs) (o := sOwner) (binders := pat.binders) hm)
      fun ids s1 ⟨ds, hs1, _, hnm, _⟩ _ hK1 => ?_)
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := by
    rw [hs1, binds_withScopes_cons]; rfl
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1, hbD]) (declsStL_winv sOwner ds a hwa)
      (GStack.armL hwa.stack sOwner ds)
  have hlv : s1.ctx.level = a.ctx.level := by
    rw [hs1]; exact (declsStL_same sOwner ds a).2.2
  have hl1 : CapsLt (binds s1.ctx) s1.ctx.level := by
    rw [hb1, hlv]
    exact hla.append_loc _ fun e he => (declsPsL_mem _ ds e (List.mem_reverse.mp he)).2
  have hgb1 : GSyn s1 body := hga.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB body hkb s1 hwb hw1 hgb1 (hK1.known.trans hka) hl1) fun bi _ hcb _ _ => ?_)
  have hcv : SCov p K (binds s.ctx) (L ++ sarmU (pat, body)) (eff.join bi.eff) := by
    refine hcov.join ?_
    rw [hb1, hba] at hcb
    refine hcb.prefix_filter fun u _ hfu q hq e => ?_
    obtain ⟨⟨d, hd, hqd⟩, -⟩ := declsPsL_mem _ ds q (List.mem_reverse.mp hq)
    have hdm : d.1.1 ∈ ds.map (·.1.1) := List.mem_map_of_mem hd
    rw [hnm] at hdm
    obtain ⟨hb, hb_⟩ := List.mem_filter.mp hdm
    obtain ⟨b, hbm, hbe⟩ := List.mem_map.mp hb
    have hany : pat.binders.any (fun b => b.1 != "_" && b.1 == u.1) = true :=
      List.any_eq_true.mpr ⟨b, hbm, by
        have h1 : b.1 ≠ "_" := by rw [hbe]; simpa using hb_
        have h2 : b.1 = u.1 := by rw [hbe, ← hqd, e]
        have h1' : u.1 ≠ "_" := h2 ▸ h1
        simp [h2, h1']⟩
    simp [hany] at hfu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  exact qs_pure ⟨_, rfl, hcv⟩

set_option maxHeartbeats 8000000 in
/-- S2b (decision 3522): the S covering lemma for `match &mut x` (as `scovK_matchRef`). -/
theorem scovK_matchMut (_hCE : CtlE p n) (hCB : CtlB p n) (_hE : SCovE p K n) (hB : SCovB p K n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some true) x pats bodies) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies) := by
  intro l x pats bodies hd s hw hwi hgs hkn hlt
  have hc : codeS1 (.match_ l (some true) x pats bodies) = true := by simpa [codeT] using hw
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hc
  have hd' := wd_matchMut ▸ hd
  have hu : suses (.match_ l (some true) (.read lx (.var y)) pats bodies) =
      (pats.zip bodies).flatMap sarmU := by
    rw [← susesArms_zip]; simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutM (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial) fun r s1 ⟨hnu, _, hc1, hw1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  split
  · rename_i hemp
    have hp : pats = [] := List.isEmpty_iff.mp hemp
    subst hp
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using SCov.nil (p := p) K (binds s.ctx) seff)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies))
          False s2 seff r st ∧ SCov p K (binds s.ctx) (done.flatMap sarmU) r.1)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, SCov.nil _ _ _⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hF, hC⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := w2T (exprsInW2_mem hwbs body hbm)
      refine qs_mono (qs_and
        (step_frameM (C := ({} : W2.Cert)) hCB hw2 hwb (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hF)
        (sstep_covM hB hw2 (match_gsyn_body hgs hc12 hbm) hc12 hkn hlt hwb
          (wd_match_body hbm hd') hF hC))
        fun r st' ⟨⟨b', hr, hF'⟩, ⟨b'', hr', hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
      subst hr
      cases hr'
      simpa [List.flatMap_append, List.append_assoc] using hC'
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨-, hF⟩, hC⟩ := hI
      dsimp only at hC
      rcases hF with ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure hC

/-- S2b stub (decision 3522): the S covering lemma for `*b = e` (as `scovK_assign`). -/
theorem scovK_asgDeref (hCE : CtlE p n) (_hCB : CtlB p n) (hE : SCovE p K n) (_hB : SCovB p K n) :
    ∀ (l : Nat) (b : String) (rhs : Expr), 3 * wd (.assign l (.deref (.var b)) rhs) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs) := by
  intro l b rhs hk s hw hwi hgs hkn hlt
  have hkx : 3 * wd rhs < n := by simp only [wd] at hk; omega
  obtain ⟨_, -, -, hc1⟩ := codeS1_asgDeref (by simpa [codeT] using hw)
  have hr : codeT rhs = true := w2T hc1
  rw [chkKind_assign_deref]
  refine qs_bind' fr_prog (fun q => fr_bind (fr_withLater _ (fr_chkExpr' _ _)) (fr_asgDTail q _ _ _))
    (qs_prog fun _ _ => ?_)
  rw [hwi.prog]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fr_asgDTail _ _ _ _)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  obtain ⟨hk1, hl1⟩ := cov_seqEq h1 hkn hlt
  have hg1 : GSyn s1 rhs := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE rhs s1 hr (h1.winv hwi) hg1)
    (hE rhs hkx s1 hr (h1.winv hwi) hg1 hk1 hl1)) fun i s2 ⟨⟨_, hw2, _⟩, hci⟩ s3 h3 _ _ => ?_
  rw [h1.binds] at hci
  exact qs_mono (qs_asgDTail (h3.winv hw2)) fun _ _ ⟨he, _⟩ => by subst he; simpa [suses] using hci

end

end KW.Refine
