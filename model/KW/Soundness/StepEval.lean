/-
Preservation and progress for a state in eval mode: each W₂ expression `check₂` typed steps to a
state the configuration typing still admits (code: literals, `let`, `;`, `if`, operators, events,
`match`).
-/
module

public import KW.Soundness.EvalFacts

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-- The `let` frame's context facts: the bound local's origins are the init's. -/
private theorem bnd_let (hf : Frag p) {init : Expr} {Γ : Ctx} {o : Out} (h : Ctx.Bnd Γ)
    (hc : chk p C Γ init = some o) (hA : W4.argsIn (W4.sigOf p) init = true) :
    Ctx.Bnd o.ctx ∧ OsBnd o.ctx.length (tyOs o.ty o.os) := by
  obtain ⟨hb1, hb2⟩ := chk_bnd hf init hc hA h
  refine ⟨hb1, ?_⟩
  rw [Ctx.GLe.length (chk_gle init hc)]
  exact OsBnd.sub (fun _ hm => by unfold tyOs at hm; split at hm; exact hm; cases hm) hb2


section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus

omit habok hcap hsus in
theorem eval_lit {e : Expr} {v : Value} (hev : eval e env = pure (.ret v)) (hvo : valObjs v = [])
    (_hchk : chk p C Γ e = some o) (hty : o = ⟨o.ty, Γ, [], o.os⟩) (hv : VTy p (s.store g) v o.ty)
    (hnr : isRefTy o.ty = false) :
    WP (eval e env) { s with line := l } (Post p C) := by
  rw [hev, wp_pure]
  have hn : o.ty ≠ .never := fun h => vty_never (h ▸ hv)
  have hctx : o.ctx = Γ := by rw [hty]
  have hab : o.ab = false := by rw [hty]; rfl
  exact post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hctx ▸ hle hn) hreal) henv hw hnI
    (FinOK.le (hctx ▸ hle hn) hfb) (ValW.of_vty hv hnr) hvo (hab ▸ hkty)

omit hcap hsus in
theorem eval_coin {ln : Nat} (hchk : chk p C Γ (.coin ln) = some o) :
    WP (eval (.coin ln) env) { s with line := l } (Post p C) := by
  simp only [chk, Option.some.injEq] at hchk
  subst hchk
  simp only [eval]
  rw [wp_bind]
  refine wp_choose fun b => ?_
  rw [wp_pure]
  exact post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle (by simp)) hreal) henv hw hnI (FinOK.le (hle (by simp)) hfb)
    (ValW.of_vty (by simp [VTy]) rfl) rfl hkty

theorem eval_let {ln : Nat} {x : String} {ann : Option Ty} {init body : Expr}
    (hchk : chk p C Γ (.let_ ln x ann init body) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.let_ ln x ann init body))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.let_ ln x ann init body) env) { s with line := l } (Post p C) := by
  obtain ⟨hw2, hlet⟩ := codeOK_let hcode
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oi hi
  have hsub : ∀ r ∈ oi.arr, r ∈ o.arr := fun r hr => by
    split at hchk
    · cases hchk; exact hr
    split at hchk
    · contradiction
    split at hchk
    · split at hchk
      · cases hchk; exact List.mem_append_left _ hr
      · contradiction
    · contradiction
  refine ⟨Γ, oi.ctx, oi, w, n, hreal, henv, hw, hnI, hfb.cons _, hi, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (abOKw_sub hsub habok), .inl hw2,
    susOK_push (X := [.let_ _ _ _]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  refine ⟨rfl, oi.os, fun _ h => h, fun _ => ⟨hlet _ _ (chk_gle init hi) (fun hn own he => by
      unfold bindE at he; split at he <;> cases he),
    susOK_gle (chk_gle init hi) hsus, bnd_let hwf.frag hcc hi hw2.2.2⟩, Γk, o.ty, o.os, o.ab,
    kty_ab hkty fun h => ?_, fun hn => ?_⟩
  · simp only [Bool.or_eq_true] at h
    exact h.elim (Out.ab_of_sub hsub) id
  · split at hchk
    · contradiction
    split at hchk
    · contradiction
    split at hchk
    · rename_i t y e rest arr bos hb
      split at hchk
      · rename_i hcond
        obtain ⟨rfl, hends, -⟩ := hcond
        have hge := (chk_gle' body hb).1.2.1
        cases hchk
        refine ⟨_, hb, rfl, fun h => ?_,
          abOKw_gle (chk_gle init hi) (abOKw_sub (fun r hr => List.mem_append_right _ hr) habok),
          fun hT => ⟨⟨rfl, ?_, Ctx.Le.trans (Ctx.Le.prune rest) (by simpa using hle hT)⟩, fun _ h => h⟩⟩
        · revert h; cases arr <;> simp [Out.ab]
        cases e with
        | loc v own =>
          simp only [letEnds, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            Bool.not_eq_true'] at hends
          obtain ⟨⟨rfl, hown⟩, -⟩ := hends
          have hR : isRefTy oi.ty = false := by
            cases h : isRefTy oi.ty
            · rfl
            · simp [bindE, h, Entry.GLe] at hge
          rw [bindE_of_not_ref hR]
          refine ⟨rfl, fun h => by simp at h, fun hmd => ?_⟩
          rcases hown with h | h
          · exact absurd h hT
          · simpa [hmd] using h
        | ref r =>
          simp only [letEnds, Bool.and_eq_true, decide_eq_true_eq] at hends
          obtain ⟨-, hR⟩ := hends
          simp only [bindE, hR, ite_true, Entry.GLe, Entry.RefGLe] at hge
          simp only [bindE, hR, ite_true, Entry.disown, RefE.kill, Entry.Le, Entry.RefLe, OsLe]
          obtain ⟨h1, h2, h3⟩ := hge
          exact ⟨h1, h2, h3, .inr (by simp)⟩
        | _ => simp [letEnds] at hends
      · contradiction
    · contradiction

theorem eval_seq {ln : Nat} {a b : Expr} (hchk : chk p C Γ (.seq ln a b) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.seq ln a b)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.seq ln a b) env) { s with line := l } (Post p C) := by
  obtain ⟨hw2, hseq⟩ := codeOK_seq hcode
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oa ha
  have hsub : ∀ r ∈ oa.arr, r ∈ o.arr := fun r hr => by
    split at hchk
    · cases hchk; exact hr
    split at hchk
    · contradiction
    split at hchk
    · contradiction
    · cases hchk; exact List.mem_append_left _ hr
  refine ⟨Γ, oa.ctx, oa, w, n, hreal, henv, hw, hnI, hfb.cons _, ha, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (abOKw_sub hsub habok), .inl hw2,
    susOK_push (X := [.seq _ _]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  refine ⟨rfl, fun _ => ⟨hseq _ (chk_gle a ha), susOK_gle (chk_gle a ha) hsus,
    (chk_bnd hwf.frag a ha hw2.2.2 hcc).1⟩, Γk, o.ty, o.os, o.ab,
    kty_ab hkty fun h => ?_, fun hn => ?_⟩
  · simp only [Bool.or_eq_true] at h
    exact h.elim (Out.ab_of_sub hsub) id
  · split at hchk
    · contradiction
    split at hchk
    · contradiction
    rename_i hmd
    split at hchk
    · contradiction
    rename_i ob hb
    cases hchk
    exact ⟨by simpa using hmd, ob, hb, rfl,
      Out.ab_of_sub (o' := ⟨_, _, oa.arr ++ ob.arr, _⟩) (fun r hr => List.mem_append_right _ hr),
      abOKw_gle (chk_gle a ha) (abOKw_sub (fun r hr => List.mem_append_right _ hr) habok),
      fun h => ⟨hle h, fun _ h => h⟩⟩

theorem eval_if {ln : Nat} {c t f : Expr} (hchk : chk p C Γ (.if_ ln c t f) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.if_ ln c t f)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.if_ ln c t f) env) { s with line := l } (Post p C) := by
  obtain ⟨hw2, hif⟩ := codeOK_if hcode
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oc hc
  -- the branches' and the condition's abort points are the expression's
  have hsub : ∀ r ∈ oc.arr, r ∈ o.arr := fun r hr => by
    split at hchk
    · cases hchk; exact hr
    split at hchk
    · contradiction
    split at hchk
    · split at hchk
      · cases hchk; simp [hr]
      split at hchk
      · cases hchk; simp [hr]
      split at hchk
      · contradiction
      split at hchk
      · cases hchk; simp [hr]
      · contradiction
    · contradiction
  refine ⟨Γ, oc.ctx, oc, w, n, hreal, henv, hw, hnI, hfb.cons _, hc, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (abOKw_sub hsub habok), .inl hw2,
    susOK_push (X := [.if_ _ _ _]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  refine ⟨rfl, fun _ => ⟨(hif _ (chk_gle c hc)).1, (hif _ (chk_gle c hc)).2,
    susOK_gle (chk_gle c hc) hsus, (chk_bnd hwf.frag c hc hw2.2.2 hcc).1⟩,
    Γk, o.ty, o.os, o.ab, kty_ab hkty fun h => ?_, fun hn => ?_⟩
  · simp only [Bool.or_eq_true] at h
    exact h.elim (Out.ab_of_sub hsub) id
  · split at hchk
    · contradiction
    split at hchk
    · contradiction
    rename_i hbool
    split at hchk
    · rename_i ot oe hct hce
      refine ⟨by simpa using hbool, ot, oe, hct, hce, ?_⟩
      have hs2 : ∀ r ∈ ot.arr ++ oe.arr, r ∈ oc.arr ++ ot.arr ++ oe.arr := fun r hr => by
        simp only [List.mem_append] at hr ⊢; rcases hr with h | h <;> simp [h]
      have hab2 : AbOKw p C (s.store g) (fun t Γa => UTy p C (s.store g) t Γa env w n s.k)
          (ot.arr ++ oe.arr) oc.ctx env → ∀ (T : Ty) (J : Ctx) (os : List Node),
          o = ⟨T, J, oc.arr ++ ot.arr ++ oe.arr, os⟩ →
          (ot.ab = true → o.ab = true) ∧ (oe.ab = true → o.ab = true) ∧
            AbOKw p C (s.store g) (fun t Γa => UTy p C (s.store g) t Γa env w n s.k)
              (ot.arr ++ oe.arr) oc.ctx env :=
        fun h T J os ho => by
          subst ho
          exact ⟨Out.ab_of_sub (o' := ⟨_, _, _, _⟩) fun r hr => hs2 r (List.mem_append_left _ hr),
            Out.ab_of_sub (o' := ⟨_, _, _, _⟩) fun r hr => hs2 r (List.mem_append_right _ hr), h⟩
      split at hchk
      · rename_i htn
        cases hchk
        obtain ⟨h1, h2, h3⟩ := hab2 (abOKw_gle (chk_gle c hc) (abOKw_sub hs2 habok)) _ _ _ rfl
        exact ⟨h1, h2, h3, fun h => absurd htn h, fun h => ⟨rfl, hle h, fun _ h => h⟩⟩
      split at hchk
      · rename_i htn hen
        cases hchk
        obtain ⟨h1, h2, h3⟩ := hab2 (abOKw_gle (chk_gle c hc) (abOKw_sub hs2 habok)) _ _ _ rfl
        exact ⟨h1, h2, h3, fun h => ⟨rfl, hle h, fun _ h => h⟩, fun h => absurd hen h⟩
      rename_i htn hen
      split at hchk
      · contradiction
      rename_i heq
      split at hchk
      · rename_i j hj
        cases hchk
        have hj' := Ctx.join_le hj
        have heq' : ot.ty = oe.ty := by simpa using heq
        obtain ⟨h1, h2, h3⟩ := hab2 (abOKw_gle (chk_gle c hc) (abOKw_sub hs2 habok)) _ _ _ rfl
        exact ⟨h1, h2, h3, fun h => ⟨rfl, Ctx.Le.trans hj'.1 (hle h), fun _ h => List.mem_append_left _ h⟩,
          fun h => ⟨heq'.symm, Ctx.Le.trans hj'.2 (hle (heq' ▸ h)), fun _ h => List.mem_append_right _ h⟩⟩
      · contradiction
    · contradiction

theorem eval_bin {ln : Nat} {op : BinOp} {a b : Expr} (hchk : chk p C Γ (.bin ln op a b) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.bin ln op a b)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.bin ln op a b) env) { s with line := l } (Post p C) := by
  obtain ⟨hb, hs, hA⟩ := codeOK_w4 hcode
    (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
  simp only [W4.exprInW4m, Bool.and_eq_true] at hb
  simp only [W4.argsIn, Bool.and_eq_true] at hA
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oa ha
  have hsub : ∀ r ∈ oa.arr, r ∈ o.arr := fun r hr => by
    split at hchk
    · cases hchk; exact hr
    split at hchk
    · contradiction
    split at hchk
    · contradiction
    split at hchk
    · cases hchk; exact List.mem_append_left _ hr
    split at hchk
    · contradiction
    · cases hchk; exact List.mem_append_left _ hr
  refine ⟨Γ, oa.ctx, oa, w, n, hreal, henv, hw, hnI, hfb.cons _, ha, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (abOKw_sub hsub habok),
    .inl ⟨hb.1, hs.mono fun _ h' => by simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1,
      hA.1⟩,
    susOK_push (X := [.binR _ _ _]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  refine ⟨rfl, fun _ => ⟨⟨hb.2, (hs.gle (chk_gle a ha)).mono fun _ h' => by
      simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.2, hA.2⟩, susOK_gle (chk_gle a ha) hsus,
    (chk_bnd hwf.frag a ha hA.1 hcc).1⟩, Γk, o.ty, o.ab,
    kty_ab (kty_os_sub (List.nil_subset _) hkty) fun h => ?_, fun hn => ?_⟩
  · simp only [Bool.or_eq_true] at h
    exact h.elim (Out.ab_of_sub hsub) id
  · split at hchk
    · contradiction
    split at hchk
    · contradiction
    rename_i hint
    split at hchk
    · contradiction
    rename_i ob hb
    refine ⟨by simpa using hint, ob, hb, ?_⟩
    split at hchk
    · cases hchk
      exact ⟨Out.ab_of_sub (o' := ⟨_, _, oa.arr ++ ob.arr, _⟩) (fun r hr => List.mem_append_right _ hr),
        abOKw_gle (chk_gle a ha) (abOKw_sub (fun r hr => List.mem_append_right _ hr) habok),
        fun h => absurd ‹ob.ty = .never› h⟩
    split at hchk
    · contradiction
    rename_i hn' hi'
    cases hchk
    exact ⟨Out.ab_of_sub (o' := ⟨_, _, oa.arr ++ ob.arr, _⟩) (fun r hr => List.mem_append_right _ hr),
      abOKw_gle (chk_gle a ha) (abOKw_sub (fun r hr => List.mem_append_right _ hr) habok),
      fun _ => ⟨by simpa using hi', rfl, hle (by cases op <;> simp [binTy])⟩⟩

theorem eval_event {ln : Nat} {a : Expr} (hchk : chk p C Γ (.event ln a) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.event ln a)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.event ln a) env) { s with line := l } (Post p C) := by
  have hw2 : CodeIn p Γ a := by
    have := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
    exact ⟨by simpa only [W4.exprInW4m] using this.1,
      this.2.1.mono (fun _ h' => by simpa [W4.finInM] using h'), by simpa [W4.argsIn] using this.2.2⟩
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · contradiction
  rename_i oa ha
  split at hchk
  · rename_i hnv
    cases hchk
    refine ⟨Γ, Γk, oa, w, n, hreal, henv, hw, hnI, hfb.cons _, ha, fun h => absurd hnv h, ?_,
      abOK_push (fun _ _ h => by rw [UTy]; exact h) habok, .inl hw2,
      susOK_push (X := [.event]) (freshWB_of (by simp)) hsus,
      hcc⟩
    rw [KTy]
    exact ⟨_, hkty, fun h => absurd hnv h⟩
  split at hchk
  · contradiction
  rename_i hnv hs
  cases hchk
  refine ⟨Γ, Γk, oa, w, n, hreal, henv, hw, hnI, hfb.cons _, ha, fun _ => hle (by simp), ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) habok, .inl hw2,
    susOK_push (X := [.event]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  exact ⟨.unit, hkty, fun _ => ⟨by simpa using hs, rfl⟩⟩

theorem eval_match {ln : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (hchk : chk p C Γ (.match_ ln none x pats bodies) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.match_ ln none x pats bodies))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.match_ ln none x pats bodies) env) { s with line := l } (Post p C) := by
  obtain ⟨hw2, hcarms⟩ := codeOK_match hcode
  obtain ⟨ox, hx, hsub, harms⟩ := chk_match_arms hchk
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  -- the scrutinee's outcome is the frame's; the arms and the match's continuation follow
  refine ⟨Γ, ox.ctx, ox, w, n, hreal, henv, hw, hnI, hfb.cons _, hx, fun _ => Ctx.Le.refl _, ?_,
    abOK_push (fun _ _ h => by rw [UTy]; exact h) (abOKw_sub hsub habok), .inl hw2,
    susOK_push (X := [.match_ _ _ _]) (freshWB_of (by simp)) hsus,
    hcc⟩
  rw [KTy]
  refine ⟨rfl, fun _ => ⟨hcarms _ (chk_gle x hx), susOK_gle (chk_gle x hx) hsus,
    (chk_bnd hwf.frag x hx hw2.2.2 hcc).1⟩, Γk, o.ty, o.os, o.ab,
    kty_ab hkty fun h => ?_, fun hn => ?_⟩
  · simp only [Bool.or_eq_true] at h
    exact h.elim (Out.ab_of_sub hsub) id
  · obtain ⟨en, n', os, hT, hen, hcov, hos, hob, hA⟩ := harms hn
    refine ⟨en, n', os, hT, hen, hcov, hos, fun ob hm => ?_,
      abOKw_gle (chk_gle x hx) (abOKw_sub hA habok)⟩
    obtain ⟨h1, h2⟩ := hob ob hm
    refine ⟨h1, fun hne => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h2 hne
    exact ⟨h3, Ctx.Le.trans h4 (hle fun h => hne (h3.trans h)), h5⟩

end

end KW.Soundness
