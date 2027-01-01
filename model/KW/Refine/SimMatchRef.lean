/-
`match &x` of a local (S2, decision 3510): weir's `chkMatch` takes the scrutinee as a place
(`qs_matchScrut_var`: `&x`'s loan and `x`'s variant node), then each arm from the flow after it,
its binders declared as borrows of the payloads in one scope (`qs_matchBindersR`) and ended with its
body (`matchArmEnd`, R-Escape), and joins the arms; `check₂` finds the enum at `x`'s level
(`matchPlace`) and checks each arm in the context before it with borrow binders over `[.loc n,
.variant n none]` (`W2.armRefs`), joining them (`W2.joinArms`). Its frame, site,
no-stale-name and frame-ownership cases (the simulation is `SimMatchRefSim.lean`).
-/
module

public import KW.Refine.MatchDerefSpec
public import KW.Refine.NStCall

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

/-! ## The by-borrow arm -/

theorem mbDeclsR_names (vd? : Option VariantDecl) (sOs : List Nat) :
    ∀ (bs : List (String × Nat)) (j : Nat),
    (mbDeclsR vd? sOs j bs).map (·.1) = (bs.map (·.1)).filter (· != "_")
  | [], _ => rfl
  | (b, bl) :: bs, j => by
    simp only [mbDeclsR, List.map_append, mbDeclsR_names vd? sOs bs (j + 1), List.map_cons,
      List.filter_cons]
    split <;> simp_all

theorem mbDeclsR_ty (vd : VariantDecl) (sOs : List Nat) :
    ∀ (bs : List (String × Nat)) (j : Nat), j + bs.length = vd.payload.length →
    ∀ d ∈ mbDeclsR (some vd) sOs j bs, d.2.1.hasErr = false
  | [], _, _, _, h => nomatch h
  | (b, bl) :: bs, j, hl, d, hd => by
    simp only [List.length_cons] at hl
    simp only [mbDeclsR, List.mem_append] at hd
    rcases hd with hd | hd
    · split at hd
      · simp only [List.mem_singleton] at hd
        subst hd
        have hj : j < vd.payload.length := by omega
        simp [mbTy, List.getElem?_eq_getElem hj, CTy.hasErr, CTy.of_hasErr]
      · cases hd
    · exact mbDeclsR_ty vd sOs bs (j + 1) (by omega) d hd

/-- A shared by-borrow arm through a unique path (`qs_matchArmPat_ref`, `qs_matchBindersR`). -/
theorem armB_ref {sty : CTy} {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner}
    {pat : Pat} :
    ArmB sty en? (some false) false sOs sOwner pat fun vd? _ => mbDeclsR vd? sOs 0 pat.binders where
  armPat _ hm := qs_matchArmPat_ref hm
  binders _ _ hm _ := qs_matchBindersR hm
  names _ _ := mbDeclsR_names _ sOs pat.binders 0
  ty vd _ hl := mbDeclsR_ty vd sOs pat.binders 0 (by rw [Nat.zero_add]; exact hl)

/-! ## The scrutinee -/

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- What the scrutinee's run keeps of the frame, from `s` to `s1`. -/
def ScrutR (p : Program) (s s1 : St) : Prop :=
  Ctl p s s1 ∧ WInv p s1 ∧ (∀ N, Keep N s s1) ∧ StaleK s s1 ∧ (FrLive s → FrLive s1)

/-- `&x`'s loan, T1's renewal after it (decision 7220), then `x`'s variant node keep the frame. -/
theorem scrutR {s s' : St} {id lx : Nat} (hw : WInv p s) (h : RenewSt (loanSt s id lx) s') :
    ScrutR p s (shapeSt s.prog s' id).2 := by
  rw [hw.prog]
  have h0 : WInv p (loanSt s id lx) := pushLoan_winv _ _ hw
  have hc0 : Ctl p s (loanSt s id lx) := pushLoan_ctl _ _ hw
  have hw1 := h.winv h0
  have hc1 := hc0.trans (h.ctl h0)
  exact ⟨hc1.trans (shapeSt_ctl hw1), shapeSt_winv hw1,
    fun N => ((loanSt_keep hw N).trans (h.keep h0) hc0 hw).trans (shapeSt_keep hw1 N) hc1 hw,
    ((pushLoan_stk _ _ hw).trans hc0 (h.stk h0)).trans hc1 (shapeSt_stk hw1),
    fun hf => shapeSt_frLive hw1 (h.frLive h0 (pushLoan_frLive _ _ hw hf))⟩

/-- The scrutinee of `match &x` as a frame: a quiet run reaches its place through a unique path
(`nu = false`), and its type has `Q` where `Q` holds of a bound local's. -/
theorem qs_scrutR {chk : Expr → Check.M Check.Info} {lx : Nat} {y : String} {s : St}
    {Q : CTy → Prop} (hw : WInv p s) (hy : y ≠ "self")
    (hq : ∀ id, ((binds s.ctx).find? (·.1 == y)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      Q (s.ctx.locals.getD id default).ty) :
    QS (Check.matchScrut chk (some false) (.read lx (.var y))) s fun r s1 =>
      r.2.2.2.2 = false ∧ Q r.1 ∧ ScrutR p s s1 :=
  qs_matchScrut_var hw (hw.prog ▸ hw.mutFree.prog) hw.mute hy hw.mutFree.shared
    fun id hb _ hd _ hs' => ⟨rfl, hq id hb hd, scrutR hw hs'⟩

/-- A name the scrutinee's run finds bound names no local of a dead frame node: the local's
origins reach none dead but itself. -/
theorem noStale_scrut {s : St} {y : String} {id : Nat}
    (hb : ((binds s.ctx).find? (·.1 == y)).map (·.2) = some (.loc id))
    (hd : ∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) :
    NoStale s [y] := by
  intro z hz id' f hD
  rw [List.mem_singleton] at hz
  subst hz
  obtain ⟨-, hb', -, hne, -, hk, -, hs⟩ := hD
  rw [hb] at hb'
  cases hb'
  have h := hd f (Flow.reach_start hs.1.2) hne
  unfold DeadF at h
  rw [hs.1.1, hk] at h
  simp [Check.LKind.isNode] at h

theorem wd_matchRef {l lx : Nat} {y : String} {pats : List Pat} {bodies : List Expr} :
    wd (.match_ l (some false) (.read lx (.var y)) pats bodies) =
      wd (.match_ l none (.read lx (.var y)) pats bodies) := by
  simp [wd]

/-! ## The scrutinee of `match &*o` (S3) as a frame -/

theorem ScrutR.refl {s : St} (hw : WInv p s) : ScrutR p s s :=
  ⟨Ctl.refl p s, hw, fun N => Keep.refl N s, StaleK.refl s, id⟩

theorem ScrutR.trans {a b c : St} (hw : WInv p a) (h1 : ScrutR p a b) (h2 : ScrutR p b c) :
    ScrutR p a c :=
  ⟨h1.1.trans h2.1, h2.2.1, fun N => (h1.2.2.1 N).trans (h2.2.2.1 N) h1.1 hw,
    h1.2.2.2.1.trans h1.1 h2.2.2.2.1, fun h => h2.2.2.2.2 (h1.2.2.2.2 h)⟩

/-- A shared loan pushed keeps the frame (`loanSt_keep`, for any loan). -/
theorem scrutR_pushLoan {s : St} (L : Check.Loan) (l : Nat) (hw : WInv p s) :
    ScrutR p s (pushLoan s L l) :=
  ⟨pushLoan_ctl _ _ hw, pushLoan_winv _ _ hw, fun _ =>
    ⟨fun j hj _ ho => by
      rw [pushLoan_get, ite_eq_right (by have := hw.bindSz j hj; omega)]; exact ho,
    fun _ _ hF hn => by simp_all [pushLoan],
    fun _ _ _ hF hF' _ _ _ _ _ _ hFi => by
      change s.aborted.lookup _ = _ at hF'; rw [hF] at hF'; cases hF'; exact hFi⟩,
    pushLoan_stk _ _ hw, pushLoan_frLive _ _ hw⟩

theorem scrutR_shapeStep {s : St} (out : List Nat) (i : Nat) (hw : WInv p s) :
    ScrutR p s (shapeStep s out i).2 := by
  have h : (shapeStep s out i).2 = (shapeSt s.prog s i).2 := by
    unfold shapeStep shapeSt
    cases vstor s.prog s.ctx i
    · simp
    · simp only [↓reduceIte]; cases s.ctx.variants.lookup i <;> rfl
  rw [h, hw.prog]
  exact ⟨shapeSt_ctl hw, shapeSt_winv hw, fun N => shapeSt_keep hw N, shapeSt_stk hw,
    shapeSt_frLive hw⟩

theorem scrutR_shapeStL : ∀ (ss out : List Nat) (s : St), WInv p s →
    ScrutR p s (shapeStL out ss s).2
  | [], _, _, hw => ScrutR.refl hw
  | i :: is, out, s, hw => by
    have h1 := scrutR_shapeStep out i hw
    exact ScrutR.trans hw h1 (scrutR_shapeStL is _ _ h1.2.1)

theorem noop_placeOrigins (q) : NoOp (Check.placeOrigins q) := by
  unfold Check.placeOrigins; no_tac

theorem noop_placeStorage (q) : NoOp (Check.placeStorage q) := by
  unfold Check.placeStorage; no_tac

/-- A shared `takeLoan` takes no loan, or pushes one and then T1's renewal (decision 7220). -/
theorem qs_takeLoan_shared {q : Place} {l : Nat} {s : St} {P : Option Nat → St → Prop}
    (hw : WInv p s) (h : P none s)
    (h' : ∀ L s', RenewSt (pushLoan s L l) s' → P (some s.ctx.locals.size) s') :
    QS (Check.takeLoan q false l) s P := by
  unfold Check.takeLoan
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  split
  · rename_i lp _
    dsimp only
    have hk := (pushLoan_winv ⟨false, lp.base, lp.path, lp.through, lp.behind, lp.below, []⟩ l hw).loanK
    qs_bindc; exact asg_qs_newLocal fun _ _ => by
      simp only [Check.noteRoute_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
      qs_bindc; apply qs_modifyCtx; intro _ _
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact qs_bind' (fr_sharedEndsExclusive _ _ _) (fun _ => fr_pure _)
        (qs_mono (qs_sharedEndsExclusive_renew hk) fun _ s2 h2 _ _ => qs_pure (h' _ s2 h2))
  · exact qs_pure h

/-- The scrutinee of `match &*o` through a local other than `self` as a frame (S3), whatever the
local's type: a unique path (`nu = false`), a loan pushed or none, then `shapeStL`. -/
theorem qs_matchScrut_derefF {chk : Expr → Check.M Check.Info} {lx : Nat} {o : String} {s : St}
    (hw : WInv p s) (ho : o ≠ "self") :
    QS (Check.matchScrut chk (some false) (.read lx (.deref (.var o)))) s fun r s1 =>
      r.2.2.2.2 = false ∧ ScrutR p s s1 := by
  unfold Check.matchScrut
  dsimp only
  have hum : Check.usesMut s.prog = false := hw.prog ▸ hw.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_mono (qs_placeTy_deref hw.mute
    (P := fun r s1 => s1 = s ∧ r.2 = false)
    (qs_placeTy_var hw.mute ho fun _ _ _ _ _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩⟩)) fun r s1 ⟨hs1, hr⟩ _ _ => ?_)
  subst s1
  obtain ⟨t, fs⟩ := r
  dsimp only at hr
  subst hr
  simp only
  refine qs_bind' (fr_placeOrigins _) (fun _ => by fr_tac)
    (qs_mono (qs_noop_eq (noop_placeOrigins _)) fun os s1 hs1 _ _ => ?_)
  subst s1
  refine qs_bind' (fr_takeLoan _ _ _ _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_takeLoan_shared (l := lx) (P := fun r s1 => (r = none ∧ s1 = s) ∨
      ∃ L, r = some s.ctx.locals.size ∧ RenewSt (pushLoan s L lx) s1) hw
      (.inl ⟨rfl, rfl⟩) fun L _ hr => .inr ⟨L, rfl, hr⟩) fun r s1 hr _ _ => ?_)
  have key : WInv p s1 ∧ ScrutR p s s1 ∧ s1.ctx.shared = none := by
    rcases hr with ⟨-, rfl⟩ | ⟨L, -, hr'⟩
    · exact ⟨hw, ScrutR.refl hw, hw.mutFree.shared⟩
    · have hw0 := pushLoan_winv L lx hw
      exact ⟨hr'.winv hw0, ScrutR.trans hw (scrutR_pushLoan L lx hw)
          ⟨hr'.ctl hw0, hr'.winv hw0, fun _ => hr'.keep hw0, hr'.stk hw0, hr'.frLive hw0⟩,
        by rw [hr'.ctx_eq]; exact hw.mutFree.shared⟩
  cases r <;> dsimp only
  all_goals
    refine qs_bind' (fr_nonUnique _ _) (fun _ => by fr_tac) (qs_nonUnique_var key.2.2 ?_)
    intro _ _
    refine qs_bind' (fr_placeStorage _) (fun _ => by fr_tac)
      (qs_mono (qs_noop_eq (noop_placeStorage _)) fun st s2 hs2 _ _ => ?_)
    subst s2
    refine qs_bind' (fr_shapeOf _ _) (fun _ => by fr_tac) (qs_shapeOf_false ?_)
    intro _ _
    exact qs_pure ⟨rfl, ScrutR.trans hw key.2.1 (scrutR_shapeStL _ _ _ key.1)⟩

/-! ## The cases -/

set_option maxHeartbeats 8000000 in
/-- The frame of `match &*o` (S3, decision 3521): the scrutinee's loan and the variant nodes of
what `o` borrows are fresh locals (`qs_matchScrut_derefF`), each arm a frame. -/
theorem ctlK_matchDeref (hCB : CtlB p n) (l lx : Nat) (o : String) (pats : List Pat)
    (bodies : List Expr) :
    CtlAt p (Check.chkKind (n + 1)) (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) := by
  intro s hw hwi hgs
  rcases codeT_matchSome hw with hc | ⟨-, lx', o', hx, ho, -, hwbs⟩
  · obtain ⟨-, _, _, hxy, _⟩ := codeS1_matchSome hc
    cases hxy
  cases hx
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_matchScrut_derefF (chk := Check.chkExpr n) (lx := lx) hwi ho)
      fun r s1 ⟨hnu, hc1, hw1, hk1, hst1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  have hasg : asgs (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) = [] →
      asgsL bodies = [] := fun h => by
    simp only [asgs, List.append_eq_nil_iff] at h; exact h.2
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, hk2⟩ := match_frame_pre
    (N := W2.fv (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies)) hw1 hs2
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
        (fun _ r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies))
          False s2 seff r st ∧ (asgsL bodies = [] → GuardsQ s2 → LoopK s2 r st))
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
          ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun _ _ _ h => nomatch h⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hI, hK⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := exprsT_mem hwbs body hbm
      have hgb := match_gsyn_body hgs hc12 hbm
      refine qs_mono (qs_and (step_frameB (C := {}) hCB armB_ref hw2 hwb hgb
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hI)
        (Q := fun r st' => asgsL bodies = [] → GuardsQ s2 → ∃ b', r = .yield b' ∧ LoopK s2 b' st')
        (fun hq hn hg => step_stkB hCB armB_ref hw2 hwb (match_asgs_mem hn body hbm) hgb hg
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
/-- The frame of `match &x` (S2): the scrutinee's loan and variant node are fresh locals, each arm
a frame; of `match &*o`, `ctlK_matchDeref`. -/
theorem ctlK_matchRef (hCB : CtlB p n) : ∀ (l : Nat) (x : Expr) (pats : List Pat)
    (bodies : List Expr), CtlAt p (Check.chkKind (n + 1)) (.match_ l (some false) x pats bodies) := by
  intro l x pats bodies s hw hwi hgs
  rcases codeT_matchSome hw with hc | ⟨-, lx, o, rfl, -⟩
  rotate_left
  · exact ctlK_matchDeref hCB l lx o pats bodies s hw hwi hgs
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hc
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutR (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial) fun r s1 ⟨hnu, _, hc1, hw1, hk1, hst1, _⟩ => ?_)
  intro _ _
  obtain ⟨sty, seff, sOs, sOwner, nu⟩ := r
  dsimp only at hnu ⊢
  subst hnu
  have hasg : asgs (.match_ l (some false) (.read lx (.var y)) pats bodies) = [] →
      asgsL bodies = [] := fun h => by
    simp only [asgs, List.append_eq_nil_iff] at h; exact h.2
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, hk2⟩ := match_frame_pre
    (N := W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies)) hw1 hs2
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
        (fun _ r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies)) False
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
      refine qs_mono (qs_and (step_frameB (C := {}) hCB armB_ref hw2 hwb hgb
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hI)
        (Q := fun r st' => asgsL bodies = [] → GuardsQ s2 → ∃ b', r = .yield b' ∧ LoopK s2 b' st')
        (fun hq hn hg => step_stkB hCB armB_ref hw2 hwb (match_asgs_mem hn body hbm) hgb hg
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
/-- The site lemma of `match &x` (S2). -/
theorem goodK_matchRef (hCB : CtlB p n) (hGB : GoodB p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some false) x pats bodies) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.match_ l (some false) x pats bodies) := by
  intro l x pats bodies hk s sc hw hsyn hwi hgs hg hcs hbt
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn
  obtain ⟨⟨-, hsynbs⟩, hself⟩ := hsyn
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutR (chk := Check.chkExpr n) (lx := lx) (Q := fun t => t.hasErr = false) hwi hy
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
  have hk' := wd_matchRef ▸ hk
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure rfl
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies)) True
          s2 seff r st)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2 ⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL hI
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      exact step_frameB (C := C) hCB armB_ref hw2 (w2T (exprsInW2_mem hwbs body hbm))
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

set_option maxHeartbeats 8000000 in
/-- No stale name in `match &x` (S2). -/
theorem nstK_matchRef (hCB : CtlB p n) (hNB : NStB p n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some false) x pats bodies) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.match_ l (some false) x pats bodies) := by
  intro l x pats bodies hd s hp hw ha hwi hq hgs
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  have hd' := wd_matchRef ▸ hd
  simp only [asgs, List.append_eq_nil_iff] at ha
  obtain ⟨-, habs⟩ := ha
  have hfv : W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies) =
      W2.fv (.read lx (.var y)) ++ (pats.zip bodies).flatMap narmFv := by
    rw [← armsFv_zip]; simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (qs_scrutR (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
      fun _ _ _ => trivial)
      (qs_matchScrut_var (chk := Check.chkExpr n) (lx := lx) (P := fun _ _ => NoStale s [y]) hwi
        (hwi.prog ▸ hwi.mutFree.prog) hwi.mute hy hwi.mutFree.shared fun _ hb _ hdd _ _ => noStale_scrut hb hdd))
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
        (fun done r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies))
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
      (step_frameB (C := ({} : W2.Cert)) hCB armB_ref hw2 (w2T hwb) hgb
        (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hF)
      (qs_and (step_stkB hCB armB_ref hw2 (w2T hwb) hab hgb (hq.ctl hc12) hF.pre hK)
        (nstep_armB hNB armB_ref hp hw2 hgb (hq.ctl hc12) hc12 hst12 hwb hab (wd_match_body hbm hd') hF hK hC)))
      fun r st' ⟨⟨b', hr, hF'⟩, ⟨b2, hr2, hK'⟩, ⟨b3, hr3, hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
    subst hr
    cases hr2
    cases hr3
    exact ⟨hK', by simpa [List.flatMap_append, List.append_assoc] using hC'⟩

set_option maxHeartbeats 8000000 in
/-- Frame ownership across `match &x` (S2). -/
theorem frK_matchRef (hCB : CtlB p n) (hFB : FrB p n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      FrAt p (Check.chkKind (n + 1)) (.match_ l (some false) x pats bodies) := by
  intro l x pats bodies s hw hwi hgs
  obtain ⟨-, lx, y, rfl, hy, -, hwbs, -⟩ := codeS1_matchSome hw
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_mono (qs_scrutR (chk := Check.chkExpr n) (lx := lx) (Q := fun _ => True) hwi hy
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
        (fun _ r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.var y)) pats bodies))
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
        (step_frameB (C := ({} : W2.Cert)) hCB armB_ref hw2 (w2T hwb) (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hI)
        (step_frB hCB hFB armB_ref hw2 hwb (match_gsyn_body hgs hc12 hbm) hI.pre hF))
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
