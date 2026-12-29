/-
The tail statement (`TailAt`) for the cases of a `linear`/`once` clause's body other than `if` and
`match`: W₂ code in tail position, `resume`, `cancel`, `let` and `;`, and the `chkExpr`,
`chkBlock`, `chkChain` wrappers.
-/
module

public import KW.Refine.SimAll
public import KW.Refine.SimTailDefs
public import KW.Refine.SimTailNoDiv

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert}

/-! ## The continuation binder -/

/-- A local `Γ` holds is a local weir binds. -/
theorem tail_corr_bind {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) {x : String} {t : Ty} {o : Bool}
    (hf : W2.Ctx.find Γ x = some (.loc t o)) :
    ∃ id, (bs.find? (·.1 == x)).map (·.2) = some (.loc id) := by
  replace h : CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk := h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp [W2.Ctx.find] at hf
  | @loc _ y id _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y id _ _ _ _ _ _ _ ih
  | @ref _ y id _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · exact ⟨id, by simp [hy]⟩
    · simp only [Bool.not_eq_true] at hy
      simp only [W2.Ctx.find, hy, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨id', h'⟩ := ih hf
      exact ⟨id', by simp only [List.find?_cons, hy]; exact h'⟩
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @cap _ _ y _ _ _ _ _ _ _ _ _ ih
  | @inst _ _ y _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [Bool.not_eq_true] at hy
      simp only [W2.Ctx.find, hy, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨id', h'⟩ := ih hf
      exact ⟨id', by simp only [List.find?_cons, hy]; exact h'⟩
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    by_cases hy : ("self" == x) = true
    · simp [W2.Ctx.find, hy] at hf
    · simp only [Bool.not_eq_true] at hy
      simp only [W2.Ctx.find, hy, Bool.false_eq_true, ↓reduceIte] at hf
      exact ih hf

/-- `CorrX` under no exemption (`Ex []`) is `Corr`: only the dead holders stay exempt. -/
theorem tail_corrX_nil {s s' : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s' f') cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) h

/-- The clause's continuation is an owned local weir binds, one that must be destroyed. -/
theorem tail_k_own {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {k : String} {T : Ty}
    {kd : Kind} (hi : Inv p C s Γ cm mk) (hk : W2.Ctx.find Γ k = some (.loc (.cont T kd) true)) :
    ∃ id, ((binds s.ctx).find? (·.1 == k)).map (·.2) = some (.loc id) ∧ s.flow.get id = true ∧
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = true ∧
      (s.ctx.locals.getD id default).ty = CTy.of (.cont T kd) := by
  obtain ⟨id, hb⟩ := tail_corr_bind hi.corr hk
  have hks : k ≠ "self" := fun e => hi.noself _ (guard_find_mem hb) e
  obtain ⟨t, hl, hc⟩ := (corr_find_loc hi.corr hks hb).resolve_right
    fun ⟨r, hf, _⟩ => by rw [hk] at hf; simp at hf
  have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hl; exact h
  rcases hc with ⟨-, hf⟩ | ⟨-, ⟨o, hf, ho, -, -⟩ | ⟨hf, -⟩⟩
  · rw [hk] at hf; simp at hf
  · rw [hk] at hf
    simp only [Option.some.injEq, W2.Entry.loc.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨id, hb, ho.2 rfl rfl, ?_, (LocOK.getD hl).1⟩
    rw [(LocOK.getD hl).1, ← md_of p _ htl]; rfl
  · rw [hk] at hf; simp at hf

/-- The continuation's type is a `Cont` of a W₄ result type at a suspending kind. -/
theorem tail_k_ty {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {k : String} {T : Ty}
    {kd : Kind} (hi : Inv p C s Γ cm mk) (hk : W2.Ctx.find Γ k = some (.loc (.cont T kd) true)) :
    W4.retW4 T = true ∧ W2.kindS kd = true := by
  obtain ⟨id, hb⟩ := tail_corr_bind hi.corr hk
  have hks : k ≠ "self" := fun e => hi.noself _ (guard_find_mem hb) e
  obtain ⟨t, hl, hc⟩ := (corr_find_loc hi.corr hks hb).resolve_right
    fun ⟨r, hf, _⟩ => by rw [hk] at hf; simp at hf
  have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hl; exact h
  have ht : t = .cont T kd := by
    rcases hc with ⟨-, hf⟩ | ⟨-, ⟨o, hf, -⟩ | ⟨hf, -⟩⟩ <;> rw [hk] at hf <;> simp at hf
    exact hf.1.symm
  subst ht
  rcases htl with h | ⟨T', kd', he, h1, h2⟩
  · simp [W2.tyW2] at h
  · simp only [Ty.cont.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨h1, h2⟩

/-- `EndFree` with a live end, where the end owns what `f` owns of the bound locals: those are
not must-destroy. -/
theorem tail_md_of_end {s s5 sC : St} {f : Flow} (hE : EndFree p s s5)
    (hlive : s5.flow.dead = false)
    (hf : ∀ id ∈ locIds (binds s.ctx), f.get id = true → s5.flow.get id = true)
    (hloc : ∀ id ∈ locIds (binds s.ctx), sC.ctx.locals.getD id default = s.ctx.locals.getD id default) :
    ∀ id ∈ locIds (binds s.ctx), f.get id = true →
      Check.mustDestroy p (sC.ctx.locals.getD id default).ty = false := by
  intro id hid ho
  rw [hloc id hid]
  rcases hE with hd | hE
  · rw [hlive] at hd; cases hd
  · cases h : Check.mustDestroy p (s.ctx.locals.getD id default).ty
    · rfl
    · have := hE id hid h
      rw [hf id hid ho] at this; cases this

/-- A `CTy.of` comparison weir accepts between a W₄ result type and a W₄ type. -/
theorem tail_same_of {t u : Ty} (ht : W4.retW4 t = true) (hu : W4.tyW4 u = true)
    (h : (CTy.of t).same (CTy.of u) = true) : t = u := by
  by_cases hn : t = .never
  · subst hn; cases u <;> simp_all [W2.tyW2, W4.tyW4, CTy.of, CTy.same]
  · exact unit_same4 hu (tyW4_of_retW4 ht hn) h

/-- A quiet `consumeCont`, with what it returns: the continuation is an owned local of the code,
now unowned, of a `Cont` type (or the error type). -/
theorem tail_qs_consumeCont {k : String} {l : Nat} {s : St} {P : Option (CTy × Kind) → St → Prop}
    (hm : s.mute = 0)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == k)).map (·.2) = some (.loc id) → s.flow.get id = true →
      ∀ u kk, (s.ctx.locals.getD id default).ty = .cont u kk →
        P (some (u, kk)) { s with flow := s.flow.set id false })
    (herr : ∀ id, ((binds s.ctx).find? (·.1 == k)).map (·.2) = some (.loc id) →
      (s.ctx.locals.getD id default).ty = .err → False) :
    QS (Check.consumeCont k l) s P := by
  unfold Check.consumeCont
  qs_bindc
  refine cons_qs_ownedValue hm ?_
  intro id hb ho _ _
  dsimp only
  qs_bindc; apply qs_setOwned; intro _ _
  split
  · rename_i u kk heq
    qs_tac
    all_goals exact h id hb ho u kk heq
  · rename_i heq; exact (herr id hb heq).elim
  · exact qs_err_bind hm (fun _ => by fr_tac)

/-- What W₂ code the tail does not name `k` in sees of the context. -/
theorem tail_vis {Γ : W2.Ctx} {mk : List Bool} {e e' : Expr} {k : String}
    (hmk : ∀ x, maskOf Γ mk x = false) (hh : ∀ x t, W2.Ctx.find Γ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false)
    (hc : ∀ x ∈ W2.fv e, x ≠ k → ∀ T' kd' o, W2.Ctx.find Γ x ≠ some (.loc (.cont T' kd') o))
    (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e) (hk : (W2.fv e').contains k = false) : Vis Γ mk e' :=
  fun x hx => ⟨hmk x, hh x, hc x (hs x hx) (fun e => by subst e; simp [hx] at hk),
    fun _ => hmu x⟩

/-- The continuation stays owned across code that does not name it. -/
theorem tail_k_keep {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {k : String} {id : Nat}
    {N : List String} (hi : Inv p C s Γ cm mk)
    (hb : ((binds s.ctx).find? (·.1 == k)).map (·.2) = some (.loc id)) (ho : s.flow.get id = true)
    (hN : N.contains k = false) (hk : Keep N s s') : s'.flow.get id = true :=
  hk.flow id (find_loc_mem hb) (guard_unnamed_of hi.nodup (guard_find_mem hb) hN) ho

/-- The context hypotheses of `TailAt`, for a context below `Γ` (a W₂ head's outcome) and a tail
naming only what the whole names. -/
theorem tail_ctx_gle {Δ Γ : W2.Ctx} {mk : List Bool} {e e' : Expr} {k : String}
    (hg : Soundness.Ctx.GLe p Δ Γ)
    (hmk : ∀ x, maskOf Γ mk x = false) (hh : ∀ x t, W2.Ctx.find Γ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false)
    (hc : ∀ x ∈ W2.fv e, x ≠ k → ∀ T' kd' o, W2.Ctx.find Γ x ≠ some (.loc (.cont T' kd') o))
    (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e) :
    (∀ x, maskOf Δ mk x = false) ∧ (∀ x t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
    (∀ x r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false) ∧
    (∀ x ∈ W2.fv e', x ≠ k → ∀ T' kd' o, W2.Ctx.find Δ x ≠ some (.loc (.cont T' kd') o)) :=
  ⟨fun x => by rw [seq_maskOf_gle mk x hg]; exact hmk x,
   fun x t h => hh x t (seq_held_find_gle hg h),
   fun x r h => let ⟨r', h', hm⟩ := ref_find_gle_mu hg h; hm ▸ hmu x r' h',
   fun x hx hxk T' kd' o h => let ⟨o', h'⟩ := seq_loc_find_gle hg h; hc x (hs x hx) hxk T' kd' o' h'⟩

/-- `EndFree` from before a run that restores the context shape. -/
theorem EndFree.of_ctl {s s3 s' : St} (hc : Ctl p s s3) (hw : WInv p s) (h : EndFree p s s') :
    EndFree p s3 s' := by
  rcases h with h | h
  · exact .inl h
  · right; intro id hid hmd
    rw [seq_ctl_binds hc] at hid
    exact h id hid (by rw [← LocExt.getD hc.locals (hw.bindSz id hid)]; exact hmd)

/-! ## W₂ code in tail position -/

/-- W₂ code or a deref read that does not name the continuation: `chk` types it `!` when weir's
scope ends free (it leaves the continuation owned otherwise), its abort points through
capabilities (no `fallible` clause), and it never cancels. -/
theorem tail_w2 {run : Expr → Check.M Check.Info} {e : Expr} {gf : Nat} {E : St → List Nat}
    (hS : SimAtE p C run e gf E)
    (hCt : CtlAt p run e) (hG : GoodAt p C run e)
    (hw : ∀ k, tailS k e = true → tailNT e = true)
    (hcu : ∀ k, contUseS k e = true → (W2.fv e).contains k = false) : TailAt p C run e := by
  intro s Γ cm mk k T kd ht hsyn hai hcuk hws hgd _ hcl hmk _ hheld hmu hcont hkf himm hnsf hi
  have hw2 := hw k ht
  have hw' := tailNT_codeS1 hw2
  have hkn := hcu k hcuk
  obtain ⟨kid, hkb, hko, hkmd, -⟩ := tail_k_own hi hkf
  refine qs_mono (qs_and (qs_and (hS s Γ cm mk hw' hsyn hai
    (tail_vis hmk hheld hmu hcont (fun _ h => h) hkn) (AsgOK.of_nil (tailNT_asgs hw2))
    (tail_gimm (tailNT_bfree hw2) takesPayload_of_bfree himm hnsf) hi (GH.nil hgd))
    (hCt s (w2T hw') hi.winv ⟨hsyn, .inl hgd⟩))
    (hG s _ hw' hsyn hi.winv ⟨hsyn, .inl hgd⟩ hi.glob hi.capScope hi.bindTy)) ?_
  rintro i s' ⟨⟨⟨o, ho, hp, -⟩, -, -, hkp, -⟩, hne⟩
  refine ⟨hp.ctl, hp.winv, fun hE => ⟨o, ho, ?_, post_tailArr hp (fun cl h => (hcl cl h).1)⟩,
    fun _ => ⟨hne, fun hc => by rw [tailNT_cancels hw2] at hc; cases hc⟩⟩
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨-, hlive, hty, -⟩ := hp.ok hn
  rcases hE with (hd | hE) | hE
  · rw [hlive] at hd; cases hd
  · have h1 := hE kid (find_loc_mem hkb) hkmd
    rw [tail_k_keep hi hkb hko hkn hkp] at h1; cases h1
  · exact hn (seq_of_never (hty.symm.trans hE))

/-! ## `cancel k` -/

set_option maxHeartbeats 4000000 in
theorem tailK_cancel {n : Nat} (hcB : CtlB p n) (l : Nat) (k' : String) :
    TailAt p C (Check.chkKind (n + 1)) (.cancel l k') := by
  intro s Γ cm mk k T kd ht _ _ _ _ _ _ _ hmk _ _ _ _ hkf _ _ hi
  have hkk : k' = k := by simpa [tailS] using ht
  subst hkk
  have hm := hi.mute
  have hw := hi.winv
  obtain ⟨kid, hkb, -, -, hkty⟩ := tail_k_own hi hkf
  obtain ⟨-, hkS⟩ := tail_k_ty hi hkf
  have hks : k' ≠ "self" := fun e => hi.noself _ (guard_find_mem hkb) e
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (tail_qs_consumeCont hm (fun id hb ho u kk hty hm1 _ => ?_) (fun id hb he => ?_))
  rotate_left
  · have e : id = kid := by have := hb.symm.trans hkb; simpa using this
    rw [e, hkty] at he; simp [CTy.of] at he
  have e : id = kid := by have := hb.symm.trans hkb; simpa using this
  rw [e] at hty ho
  rw [hkty] at hty
  simp only [CTy.of, CTy.cont.injEq] at hty
  obtain ⟨rfl, rfl⟩ := hty
  rw [e] at hm1 ⊢
  obtain ⟨hc1, hw1, -⟩ := cons_ctl (s' := { s with flow := s.flow.set kid false }) hw hkb (SameJ.refl _)
  generalize hs1 : ({ s with flow := s.flow.set kid false } : St) = s1 at hc1 hw1 hm1 ⊢
  have hm1' : s1.mute = 0 := hm1.trans hm
  have e1 : s1.ctx = s.ctx := by rw [← hs1]
  have hfl1 : s1.flow = s.flow.set kid false := by rw [← hs1]
  obtain ⟨s2, hs2, hc2, hw2, hm2, hg2, hd2⟩ : ∃ s2 : St, ((s.ctx.frame = none ∧ s2 = s1) ∨
      ∃ f, s.ctx.frame = some f ∧ s2 = { s1 with flow := s1.flow.set f false }) ∧ Ctl p s s2 ∧
      WInv p s2 ∧ s2.mute = 0 ∧
      (∀ j ∈ locIds (binds s.ctx), s2.flow.get j = (s.flow.set kid false).get j) ∧
      s2.flow.dead = s.flow.dead := by
    cases hf : s.ctx.frame with
    | none => exact ⟨s1, .inl ⟨rfl, rfl⟩, hc1, hw1, hm1', fun _ _ => by rw [hfl1], by rw [hfl1]; rfl⟩
    | some f =>
      obtain ⟨h1, h2, h3, -⟩ := hw1.frame f (by rw [e1]; exact hf)
      refine ⟨_, .inr ⟨f, rfl, rfl⟩, hc1.trans (Ctl.setFree h3), with_winv_setFree hw1 h3 h1, hm1',
        fun j hj => ?_, by show (s1.flow.set f false).dead = _; rw [hfl1]; rfl⟩
      show (s1.flow.set f false).get j = _
      rw [Flow.get_set, ite_eq_right (fun e => h2 (by rw [e1]; exact e ▸ hj)), hfl1]
  rcases hs2 with ⟨hf, rfl⟩ | ⟨f, hf, rfl⟩
  all_goals rw [hf]; dsimp only
  rotate_left
  qs_bindc; apply qs_setOwned; intro _ _
  all_goals
    split
    · exact qs_err_bind hm2 (fun _ => by fr_tac)
    · rename_i hnl
      qs_bindc; refine qs_noopJ (by first | exact noopJ_lendCheck _ _ | exact noopJ_entryCheck _ _ _) fun sj hj => ?_; intro _ _
      have hJ := hj.sameJ
      refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
        (qs_mono (qs_pointCheck_ctl hcB (hw2.of_sameJ hJ))
          fun _ s5 ⟨hc5, hw5, _, hfl5⟩ _ _ => ?_)
      apply qs_pure
      have hdead : s5.flow.dead = false := by rw [hfl5, hJ.flow.dead, hd2]; exact hi.live
      refine ⟨(hc2.trans (Ctl.of_sameJ hJ)).trans hc5, hw5, fun hE => ?_, fun _ => ⟨rfl, fun _ => ⟨rfl, hdead⟩⟩⟩
      have hE' : EndFree p s s5 := hE.resolve_right (by simp)
      have hkd : kd = .once := by
        cases kd <;> simp [W2.kindS] at hkS
        · exact absurd rfl (hnl _)
        · rfl
      subst hkd
      have hcorr := corr_disown hi.corr hi.nodup hks hkb (hmk k') hkf
        (by rfl : W2.copyTy p (.cont T .once) = false)
      have hfree := unit_corr_mdFree hcorr hi.decl.fieldsMd (tail_md_of_end hE' hdead
        (fun j hj ho => by rw [hfl5, hJ.flow.get, hg2 j hj]; exact ho) (fun _ _ => rfl))
      exact ⟨⟨.never, Γ.disown k', [], []⟩, by simp [W2.chk, hkf, hfree], rfl, TailArr.nil⟩

/-! ## `resume k(v)` -/

set_option maxHeartbeats 8000000 in
theorem tailK_resume {n : Nat} (hE : SimE p C n) (hCE : CtlE p n) (hGE : GoodE p C n) (hcB : CtlB p n) (l : Nat)
    (k' : String) (v : Expr) :
    3 * wd (.resume l k' v) < n + 2 → TailAt p C (Check.chkKind (n + 1)) (.resume l k' v) := by
  intro hk s Γ cm mk k T kd ht hsyn hai hcu hws hgd0 hrt hcl hmk _ hheld hmu hcont hkf himm hnsf hi
  have hkv : 3 * wd v < n := by simp only [wd] at hk; omega
  simp only [tailS, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨rfl, hwv0⟩ := ht
  have hwv := codeS1_of_w2 _ hwv0
  simp only [synOK] at hsyn
  have hkn : (W2.fv v).contains k' = false := by simpa [contUseS] using hcu
  have hkN : k' ∉ W2.fv v := fun h => by simp [h] at hkn
  have hfv : ∀ x ∈ W2.fv v, x ∈ W2.fv (.resume l k' v) := fun x hx => by simp [W2.fv, hx]
  have hm := hi.mute
  have hw := hi.winv
  obtain ⟨kid, hkb, hko, -, hkty⟩ := tail_k_own hi hkf
  obtain ⟨hTr, -⟩ := tail_k_ty hi hkf
  have hks : k' ≠ "self" := fun e => hi.noself _ (guard_find_mem hkb) e
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (qs_mono (qs_and (qs_and (call_later_sim (fr_chkExpr' n v) (hE v hkv) hwv hsyn
      (by simpa [W4.argsIn] using hai)
      (tail_vis hmk hheld hmu hcont hfv hkn) (AsgOK.of_nil (asgs_w2 _ hwv0))
      (tail_gimm (bfree_w2 _ hwv0) takesPayload_of_bfree himm hnsf) hi (GH.nil hgd0))
      (call_later_ctl (fr_chkExpr' n v) (hCE v) hwv hw ⟨hsyn, .inl hgd0⟩))
      (call_later_good (fr_chkExpr' n v) (hGE v hkv) hwv hsyn hw ⟨hsyn, .inl hgd0⟩ hi.glob
        hi.capScope hi.bindTy))
      fun i s1 ⟨⟨⟨ov, hov, hpv, _⟩, hc1, hw1, hk1, _⟩, hne⟩ hm1 _ => ?_)
  have hm1' : s1.mute = 0 := hm1.trans hm
  have harr : TailArr s Γ i.eff ov.arr := post_tailArr hpv (fun cl h => (hcl cl h).1)
  have hko1 : s1.flow.get kid = true := tail_k_keep hi hkb hko hkn hk1
  have hb1 : binds s1.ctx = binds s.ctx := seq_ctl_binds hc1
  have hloc1 : ∀ j ∈ locIds (binds s.ctx), s1.ctx.locals.getD j default = s.ctx.locals.getD j default :=
    fun j hj => LocExt.getD hc1.locals (hw.bindSz j hj)
  have hrt1 : s1.ctx.resumeTy = none := hc1.resumeTy.trans hrt
  have hcl1 : ∀ cl, s1.ctx.clause = some cl → cl.withTy.hasErr = false ∧ cl.withTy ≠ .never :=
    fun cl h => (hcl cl (hc1.clause ▸ h)).2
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
    have hkb1 : ((binds s1'.ctx).find? (·.1 == k')).map (·.2) = some (.loc kid) := by
      rw [hS.ctx, hb1]; exact hkb
    have hty1 : (s1'.ctx.locals.getD kid default).ty = CTy.of (.cont T kd) := by
      rw [hS.ctx, hloc1 kid (find_loc_mem hkb)]; exact hkty
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (tail_qs_consumeCont hm1'' (fun id hb ho u kk hty hm2 _ => ?_) (fun id hb he => ?_))
    rotate_left
    · have e : id = kid := by have := hb.symm.trans hkb1; simpa using this
      rw [e, hty1] at he; simp [CTy.of] at he
    have e : id = kid := by have := hb.symm.trans hkb1; simpa using this
    rw [e] at hty
    rw [hty1] at hty
    simp only [CTy.of, CTy.cont.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    rw [e] at hm2 ⊢
    obtain ⟨hc2, hw2, -⟩ :=
      cons_ctl (s' := { s1' with flow := s1'.flow.set kid false }) hw1' hkb1 (SameJ.refl _)
    generalize hs2 : ({ s1' with flow := s1'.flow.set kid false } : St) = s2 at hc2 hw2 hm2 ⊢
    have hm2' : s2.mute = 0 := hm2.trans hm1''
    have e2 : s2.ctx = s1.ctx := by rw [← hs2]; exact hS.ctx
    have hfl2 : s2.flow = s1.flow.set kid false := by rw [← hs2, hS.flow]
    have hc02 := hc01.trans hc2
    obtain ⟨s3, hs3, hc3, hw3, hm3, hg3, hd3⟩ : ∃ s3 : St, ((s1.ctx.frame = none ∧ s3 = s2) ∨
        ∃ f, s1.ctx.frame = some f ∧ s3 = { s2 with flow := s2.flow.set f false }) ∧
        Ctl p s s3 ∧ WInv p s3 ∧ s3.mute = 0 ∧
        (∀ j ∈ locIds (binds s.ctx), s3.flow.get j = (s1.flow.set kid false).get j) ∧
        s3.flow.dead = s1.flow.dead := by
      cases hf : s1.ctx.frame with
      | none => exact ⟨s2, .inl ⟨rfl, rfl⟩, hc02, hw2, hm2', fun _ _ => by rw [hfl2],
          by rw [hfl2]; rfl⟩
      | some f =>
        obtain ⟨h1, h2, h3, -⟩ := hw2.frame f (by rw [e2]; exact hf)
        refine ⟨_, .inr ⟨f, rfl, rfl⟩, hc02.trans (Ctl.setFree h3), with_winv_setFree hw2 h3 h1, hm2',
          fun j hj => ?_, by show (s2.flow.set f false).dead = _; rw [hfl2]; rfl⟩
        show (s2.flow.set f false).get j = _
        rw [Flow.get_set, ite_eq_right (fun e => h2 (by rw [e2, hb1]; exact e ▸ hj)), hfl2]
    rcases hs3 with ⟨hf, rfl⟩ | ⟨f, hf, rfl⟩
    all_goals rw [hf]; dsimp only
    rotate_left
    qs_bindc; apply qs_setOwned; intro _ _
    all_goals
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_expectTy hm3) fun _ s4 ⟨hs4, hexp⟩ _ _ => ?_)
      subst hs4
      qs_bindc; refine qs_noopJ (by first | exact noopJ_lendCheck _ _ | exact noopJ_entryCheck _ _ _) fun sj hj => ?_; intro _ _
      have hJ := hj.sameJ
      refine qs_bind' (fr_pointCheck _ (fr_chkBlock n) _ _ _) (fun _ => by fr_tac)
        (qs_mono (qs_pointCheck_ctl hcB (hw3.of_sameJ hJ))
          fun _ s5 ⟨hc5, hw5, _, hfl5⟩ _ _ => ?_)
      apply qs_pure
      suffices key : ∀ (τ : CTy) (ie : Check.Eff), EffLe i.eff ie → τ.hasErr = false → τ ≠ .never →
          Ctl p s s5 ∧ WInv p s5 ∧
          (EndFree p s s5 ∨ τ = .never →
            ∃ o, W2.chk p C Γ (.resume l k' v) = some o ∧ o.ty = .never ∧ TailArr s Γ ie o.arr) ∧
          (W3.noDiv (.resume l k' v) = true → τ.hasErr = false ∧
            (W2.cancels (.resume l k' v) = true → τ = .unit ∧ s5.flow.dead = false)) by
        dsimp only
        rw [hrt1]
        cases hc : s1.ctx.clause with
        | none => exact key _ _ ((effLe_join_left _ _).trans (effLe_join_left _ _)) rfl (by simp)
        | some cl =>
          exact key _ _ ((effLe_join_left _ _).trans (effLe_join_left _ _))
            (hcl1 cl hc).1 (hcl1 cl hc).2
      intro τ ie hle hτe hτn
      have harr := harr.mono hle
      refine ⟨(hc3.trans (Ctl.of_sameJ hJ)).trans hc5, hw5, fun hE => ?_, fun _ => ⟨hτe, fun hc => by simp [W2.cancels] at hc⟩⟩
      have hE' : EndFree p s s5 := hE.resolve_right hτn
      by_cases hon : ov.ty = .never
      · exact ⟨⟨.never, ov.ctx, ov.arr, []⟩, by simp [W2.chk, hkf, hov, hon], rfl, harr⟩
      obtain ⟨hcorr1, hlive1, hity, htw, -⟩ := hpv.ok hon
      have hT : T = ov.ty := by
        rw [hity] at hexp
        rcases hexp with h | h | h | h | h
        · exact absurd (seq_of_never h) hon
        · cases hot : ov.ty <;> simp [hot, CTy.of] at h
        · rw [CTy.of_hasErr] at h; cases h
        · rw [CTy.of_hasErr] at h; cases h
        · exact tail_same_of hTr htw.1 h
      subst hT
      have hgle : Soundness.Ctx.GLe p ov.ctx Γ := Soundness.chk_gle (p := p) (C := C) v hov
      replace hcorr1 := tail_corrX_nil hcorr1
      have hkf1 := cont_kept hi hkf (hmk k') hkN hk1 hcorr1 hgle
      have hcorrD := corr_disown hcorr1 hi.nodup hks hkb
        (by rw [seq_maskOf_gle mk k' hgle]; exact hmk k') hkf1
        (by rfl : W2.copyTy p (.cont ov.ty kd) = false)
      have hdead : s5.flow.dead = false := by rw [hfl5, hJ.flow.dead, hd3]; exact hlive1
      have hfree := unit_corr_mdFree hcorrD hi.decl.fieldsMd (tail_md_of_end hE' hdead
        (fun j hj ho => by rw [hfl5, hJ.flow.get, hg3 j hj]; exact ho) hloc1)
      -- the value borrows only the perform site's frame, which outlives the clause (`handedOk`)
      have hho : (ov.ctx.reach (W2.tyOs ov.ty ov.os)).all ov.ctx.handedOk = true := by
        have hsv := (hi.chkImm hwv (bfree_w2 _ hwv0) himm hi.corr.instIn hov).2.1
        have hfr : ∀ n ∈ W2.tyOs ov.ty ov.os, n = .frame := fun n hn => by
          rcases hsv n (tyOs_sub hn) with rfl | rfl
          · rfl
          · exact absurd (htw.2 _ (tyOs_sub hn)) fun h => h
        rw [List.all_eq_true]
        intro n hn
        rw [hfr n (reachF_imm _ _ (fun n hn => by rw [hfr n hn]; trivial) n hn)]
        rfl
      exact ⟨⟨.never, ov.ctx.disown k', ov.arr, []⟩, by
        simp [W2.chk, hkf, hov, hon, hfree, hho], rfl, harr⟩

/-! ## `a; b` -/

set_option maxHeartbeats 8000000 in
theorem tailK_seq {n : Nat} (hE : SimE p C n) (hCE : CtlE p n) (hCC : CtlC p n) (hT : TailC p C n)
    (hFE : FrE p n) (l : Nat) (a b : Expr) :
    3 * wd (.seq l a b) < n + 2 → TailAt p C (Check.chkKind (n + 1)) (.seq l a b) := by
  intro hk s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl hmk hmk0 hheld hmu hcont hkf hsd hnsf hi
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [tailS, Bool.and_eq_true] at ht
  have haS := tailNT_codeS1 ht.1
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [contUseS, Bool.and_eq_true, Bool.not_eq_true'] at hcu
  have hkN : k ∉ W2.fv a := fun h => by simp [h] at hcu
  have hfa : ∀ x ∈ W2.fv a, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hx
  have hfb : ∀ x ∈ W2.fv b, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hx
  have hm := hi.mute
  have hw := hi.winv
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hw.prog ▸ hw.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (qs_and
      (hE a hka s1 Γ cm mk haS hsyn.1 hai.1
        (tail_vis hmk hheld hmu hcont hfa hcu.1) (AsgOK.of_nil (tailNT_asgs ht.1))
        (tail_gimm (tailNT_bfree ht.1) takesPayload_of_bfree hsd hnsf)
        (h1.inv hi) (GH.nil (by rw [h1.guards]; exact hgs)))
      (hCE a s1 (w2T haS) (h1.winv hw) ⟨hsyn.1, .inl (by rw [h1.guards]; exact hgs)⟩))
      (hFE a s1 haS (h1.winv hw) ⟨hsyn.1, .inl (by rw [h1.guards]; exact hgs)⟩))
      fun ia s2 ⟨⟨⟨oa, hoa, hpa, _⟩, hc2, hw2, hk2, _⟩, hfa2⟩ s3 h3 hm3 _ => ?_)
  have hpa' : Post p C s Γ cm mk oa ia s3 := (PostE.pre h1 hpa).post h3
  have hfa' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfa2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hk3 : Keep (W2.fv a) s s3 :=
    (h1.keep.trans hk2 (h1.ctl (p := p)) hw).trans h3.keep (h1.ctl.trans hc2) hw
  have harr : TailArr s Γ ia.eff oa.arr := post_tailArr hpa' (fun cl h => (hcl cl h).1)
  have hlv : W3.noDiv a = true → oa.ty ≠ .never := fun hn =>
    chk_live_nt hi.frag (ctxLive_of_corr hi.corr) ht.1 hn hoa
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  by_cases hna : oa.ty = .never
  · obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := []) hs3' hpa'.winv
    have hcc := hpa'.ctl.trans hc3'
    refine qs_mono (hCC b _ s3' (codeT_of_tailS k b ht.2) hw3'
      ⟨hsyn.2, .inl (by rw [hcc.guards]; exact hgs)⟩)
      fun ib s4 ⟨hc4, hw4, _⟩ s5 i ht' => ?_
    obtain ⟨hc5, hw5, -⟩ := seq_tail_ctl (N := []) ht' hw4
    refine ⟨((hpa'.ctl.trans hc3').trans hc4).trans hc5, hw5,
      fun _ => ⟨⟨.never, oa.ctx, oa.arr, []⟩, by simp [W2.chk, hoa, hna], rfl,
        by rw [ht'.1]; exact harr.mono (effLe_join_left _ _)⟩, fun hn => ?_⟩
    simp only [W3.noDiv, Bool.and_eq_true] at hn
    exact absurd hna (hlv hn.1)
  · obtain ⟨hcorr3, -, htya, htwa, -⟩ := hpa'.ok hna
    have hia : ia.ty ≠ .never := fun h => hna (seq_of_never (htya.symm.trans h))
    obtain ⟨-, hs3e, hmd⟩ := hs3'.resolve_left fun h => hia h.1
    subst hs3e
    have hmd' : W2.md p oa.ty = false := by
      rw [md_of4 p htwa.1, ← hpa'.winv.prog, ← htya]; exact hmd
    have hgle : Soundness.Ctx.GLe p oa.ctx Γ := Soundness.chk_gle (p := p) (C := C) a hoa
    have hi3 := seq_inv_post hi hpa' hna hgle hfa'
    obtain ⟨hmk3, hheld3, hmu3, hcont3⟩ := tail_ctx_gle hgle hmk hheld hmu hcont hfb
    have hkf3 := cont_kept hi hkf (hmk k) hkN hk3 (tail_corrX_nil hcorr3) hgle
    refine qs_mono (hT b _ hkb s3' oa.ctx cm mk k T kd ht.2 hsyn.2 hai.2 hcu.2
      (by rw [hpa'.ctl.withs]; exact hws) (by rw [hpa'.ctl.guards]; exact hgs)
      (by rw [hpa'.ctl.resumeTy]; exact hrt) (by rw [hpa'.ctl.clause]; exact hcl)
      hmk3 hmk0 hheld3 hmu3 hcont3 hkf3 (hi.chkImm haS (tailNT_bfree ht.1) hsd hi.corr.instIn hoa).1 (hnsf.gle hgle) hi3)
      fun ib s4 ⟨hc4, hw4, hchk4, hnd4⟩ s5 i ht' => ?_
    obtain ⟨hc5, hw5, -⟩ := seq_tail_ctl (N := []) ht' hw4
    refine ⟨(hpa'.ctl.trans hc4).trans hc5, hw5, fun hE => ?_, fun hn => ?_⟩
    · obtain ⟨ob, hob, hobn, hoba⟩ := hchk4 (by
        rcases ht'.2 with ⟨hnb, -, -⟩ | ⟨hnb, rfl, hty, -⟩
        · exact .inr hnb
        · refine .inl ?_
          rcases hE with hE | hE
          · exact EndFree.of_ctl hpa'.ctl hw hE
          · left; rw [hty] at hE
            split at hE
            · assumption
            · exact absurd hE hnb)
      have hta : TailArr s Γ i.eff (oa.arr ++ ob.arr) := by
        rw [ht'.1]
        exact TailArr.append (harr.mono (effLe_join_left _ _))
          (((hoba.gle hgle).of_binds (seq_ctl_binds hpa'.ctl)).mono (effLe_join_right _ _))
      exact ⟨⟨ob.ty, ob.ctx, oa.arr ++ ob.arr, ob.os⟩, by simp [W2.chk, hoa, hna, hmd', hob], hobn,
        hta⟩
    · simp only [W3.noDiv, Bool.and_eq_true] at hn
      obtain ⟨he4, hc4'⟩ := hnd4 hn.2
      rcases ht'.2 with ⟨hnb, rfl, hty⟩ | ⟨hnb, rfl, hty, -⟩
      · refine ⟨by rw [hty]; rfl, fun hc => ?_⟩
        have := (hc4' (by simpa [W2.cancels] using hc)).1
        rw [this] at hnb; cases hnb
      · refine ⟨by rw [hty]; split <;> first | rfl | exact he4, fun hc => ?_⟩
        obtain ⟨hu, hd⟩ := hc4' (by simpa [W2.cancels] using hc)
        exact ⟨by rw [hty, hd]; exact hu, hd⟩

/-! ## `let x = a; b` -/

/-- `TailAt`'s postcondition. -/
abbrev TailPost (p : Program) (C : W2.Cert) (s : St) (Γ : W2.Ctx) (e : Expr) (i : Check.Info)
    (s' : St) : Prop :=
  Ctl p s s' ∧ WInv p s' ∧
    (EndFree p s s' ∨ i.ty = .never →
      ∃ o, W2.chk p C Γ e = some o ∧ o.ty = .never ∧ TailArr s Γ i.eff o.arr) ∧
    (W3.noDiv e = true → i.ty.hasErr = false ∧
      (W2.cancels e = true → i.ty = .unit ∧ s'.flow.dead = false))

set_option maxHeartbeats 8000000 in
/-- Everything of a `let` tail after the declared type `t` of `x` is known. -/
theorem tail_let_rest {n : Nat} (hCC : CtlC p n) (hT : TailC p C n) {l : Nat} {x : String}
    {ann : Option Ty} {a b : Expr} {s s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {k : String} {T : Ty} {kd : Kind} {oa : W2.Out} {ia : Check.Info} {t : CTy}
    (hkb : 3 * wd b + 1 < n) (htb : tailS k b = true) (hsb : synOK b = true)
    (hab : W4.argsIn (W4.sigOf p) b = true)
    (hcub : contUseS k b = true) (hx : x ≠ "self") (hxk : x ≠ k)
    (hws : s.ctx.withs = []) (hgs : s.ctx.guards = []) (hrt : s.ctx.resumeTy = none)
    (hcl : ∀ cl, s.ctx.clause = some cl → W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧
      cl.withTy ≠ .never)
    (hmk : ∀ x, maskOf Γ mk x = false) (hmk0 : true ∉ mk) (hheld : ∀ x t, W2.Ctx.find Γ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false)
    (hcont : ∀ y ∈ W2.fv (.let_ l x ann a b), y ≠ k → ∀ T' kd' o,
      W2.Ctx.find Γ y ≠ some (.loc (.cont T' kd') o))
    (hkf : W2.Ctx.find Γ k = some (.loc (.cont T kd) true))
    (hsd : ImmCtxP (SideNode .frame) ((x, W2.bindE oa.ty oa.os) :: oa.ctx))
    (hnsf : NoSelfFin ((x, W2.bindE oa.ty oa.os) :: oa.ctx)) (hi : Inv p C s Γ cm mk)
    (hpa : Post p C s Γ cm mk oa ia s3) (hfa : FrLive s → FrLive s3) (hoa : W2.chk p C Γ a = some oa)
    (harr : TailArr s Γ ia.eff oa.arr)
    (hlv : W3.noDiv a = true → oa.ty ≠ .never) (hk3 : Keep (W2.fv a) s s3) (hkN : k ∉ W2.fv a)
    (htt : oa.ty ≠ .never → t = CTy.of oa.ty)
    (hann : oa.ty ≠ .never → ann.any (fun w => decide (w ≠ oa.ty)) = false) :
    ∀ s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b)
        (seqDecl s3' x t l ia.origins ia.owner)
        fun bi s7 => s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          ∀ s8, (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7) →
            (s8.flow.dead = false → s8.flow.get s3'.ctx.locals.size = true →
              Check.mustDestroy s8.prog (s8.ctx.locals.getD s3'.ctx.locals.size default).ty = false) →
            TailPost p C s Γ (.let_ l x ann a b)
              ⟨if s8.flow.dead = true then .never else bi.ty, ia.eff.join bi.eff, bi.origins, bi.owner⟩
              (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) := by
  intro s3' hs3'
  have hw := hi.winv
  by_cases hna : oa.ty = .never
  · refine qs_mono (seq_let_rest_ctl hCC (codeT_of_tailS k b htb) hpa.winv
      ⟨hsb, .inl (by rw [hpa.ctl.guards]; exact hgs)⟩
      s3' hs3')
      fun bi s7 ⟨hsc, hk⟩ => ⟨hsc, fun s8 hs8 hmd => ?_⟩
    obtain ⟨hc, hw', -⟩ := hk s8 hs8 hmd
    exact ⟨hpa.ctl.trans hc, hw', fun _ => ⟨⟨.never, oa.ctx, oa.arr, []⟩, by simp [W2.chk, hoa, hna],
      rfl, harr.mono (effLe_join_left _ _)⟩,
      fun hn => absurd hna (hlv (by simp only [W3.noDiv, Bool.and_eq_true] at hn; exact hn.1))⟩
  obtain ⟨hcorr3, -, -, ⟨htwa, hoal⟩, hφa⟩ := hpa.ok hna
  have hte := htt hna
  have hnt : t ≠ .never := by rw [hte]; intro h; exact hna (seq_of_never h)
  have hs3e : s3' = s3 := (hs3'.resolve_left fun h => hnt h.1).2
  subst hs3e hte
  have hgle : Soundness.Ctx.GLe p oa.ctx Γ := Soundness.chk_gle (p := p) (C := C) a hoa
  have hi3 := seq_inv_post hi hpa hna hgle hfa
  have hiD := seqDecl_invE (l := l) (os := ia.origins) (o := ia.owner) hi3 hx htwa hoal
    (by rw [seq_ctl_binds hpa.ctl]; exact hφa)
  obtain ⟨hmk3, hheld3, hmu3, hcont3⟩ := tail_ctx_gle (e' := .let_ l x ann a b) hgle hmk hheld
    hmu hcont (fun _ h => h)
  have hkf3 := cont_kept hi hkf (hmk k) hkN hk3 (tail_corrX_nil hcorr3) hgle
  have hxk' : (x == k) = false := by simpa using hxk
  have hc3 := hpa.ctl
  refine qs_mono (hT b _ hkb _ ((x, W2.bindE oa.ty oa.os) :: oa.ctx) cm (false :: mk) k T kd htb hsb hab
    hcub
    (by show s3'.ctx.withs = []; rw [hc3.withs]; exact hws)
    (by show s3'.ctx.guards = []; rw [hc3.guards]; exact hgs)
    (by show s3'.ctx.resumeTy = none; rw [hc3.resumeTy]; exact hrt)
    (by show ∀ cl, s3'.ctx.clause = some cl → _; rw [hc3.clause]; exact hcl)
    (fun y => by simp only [maskOf]; split <;> first | rfl | exact hmk3 y)
    (fun h => hmk0 (List.mem_of_ne_of_mem (by decide) h))
    (fun y u h => by
      simp only [W2.Ctx.find] at h
      split at h
      · unfold W2.bindE at h; split at h <;> cases h
      · exact hheld3 y u h)
    (fun y r h => by
      simp only [W2.Ctx.find] at h
      split at h
      · unfold W2.bindE at h; split at h
        · simp only [Option.some.injEq, W2.Entry.ref.injEq] at h; rw [← h]
          show W2.isMutRef oa.ty = false
          cases h' : oa.ty <;> simp_all [W2.isMutRef, W4.tyW4, W2.tyW2]
        · cases h
      · exact hmu3 y r h)
    (fun y hy hyk T' kd' o h => by
      simp only [W2.Ctx.find] at h
      split at h
      · unfold W2.bindE at h; split at h
        · cases h
        · simp only [Option.some.injEq, W2.Entry.loc.injEq] at h
          rw [h.1] at htwa; simp [W4.tyW4, W2.tyW2] at htwa
      · rename_i hxy
        have hxy' : y ≠ x := fun e => hxy (by simp [e])
        exact hcont3 y (by simp only [W2.fv, List.mem_append, List.mem_filter]
                           exact Or.inr ⟨hy, bne_iff_ne.mpr hxy'⟩) hyk T' kd' o h)
    (by simp only [W2.Ctx.find, hxk']; exact hkf3) hsd hnsf hiD)
    fun bi s7 ⟨hc7, hw7, hchk7, hnd7⟩ => ⟨hc7.scopes, fun s8 hs8 hmd => ?_⟩
  have hs8' : s8 = s7 ∨ s8 = seqDead s7 := by
    rcases hs8 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hsz : s3'.ctx.locals.size < (seqDecl s3' x (CTy.of oa.ty) l ia.origins ia.owner).ctx.locals.size := by
    simp [seqDecl]
  refine ⟨hc3.trans (seq_let_ctl hpa.winv hc7 hs8'), seq_let_winv hpa.winv hc7 hw7 hs8',
    fun hE => ?_, fun hn => ?_⟩
  · have hpre : EndFree p (seqDecl s3' x (CTy.of oa.ty) l ia.origins ia.owner) s7 ∨ bi.ty = .never := by
      rcases hs8 with ⟨hnb, -⟩ | ⟨hnb, rfl⟩
      · exact .inr hnb
      · left
        cases hd : s8.flow.dead
        · have hE2 : EndFree p s (seqEnd s8 s3'.ctx.scopes s3'.ctx.locals.size) := by
            rcases hE with hE | hE
            · exact hE
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hE; exact absurd hE hnb
          rcases hE2 with hE2 | hE2
          · change s8.flow.dead = true at hE2; rw [hd] at hE2; cases hE2
          · right
            intro id hid hmdD
            rw [seqDecl_binds] at hid
            simp only [locIds, List.mem_cons] at hid
            rcases hid with rfl | hid
            · rw [seqDecl_getD_new] at hmdD
              cases ho8 : s8.flow.get s3'.ctx.locals.size
              · rfl
              · have := hmd hd ho8
                rw [LocExt.getD hc7.locals hsz, seqDecl_getD_new, hw7.prog] at this
                rw [this] at hmdD; cases hmdD
            · have hne : id ≠ s3'.ctx.locals.size := fun e => by
                have := hpa.winv.bindSz id hid; omega
              rw [seq_ctl_binds hc3] at hid
              have h1 := hE2 id hid (by
                rw [← LocExt.getD hc3.locals (hw.bindSz id hid), ← seqDecl_getD_old (x := x)
                  (t := CTy.of oa.ty) (l := l) (os := ia.origins) (o := ia.owner)
                  (hpa.winv.bindSz id (by rw [seq_ctl_binds hc3]; exact hid))]
                exact hmdD)
              simp only [seqEnd] at h1
              rw [Flow.get_set, ite_eq_right hne] at h1
              exact h1
        · exact .inl hd
    obtain ⟨ob, hob, hobn, hoba⟩ := hchk7 hpre
    obtain ⟨hgo, -⟩ := Soundness.chk_gle' (p := p) (C := C) b hob
    obtain ⟨e', rest, hctx, hge⟩ : ∃ e' rest, ob.ctx = (x, e') :: rest ∧
        Soundness.Entry.GLe p e' (W2.bindE oa.ty oa.os) := by
      revert hgo
      cases ob.ctx with
      | nil => intro h; exact absurd h id
      | cons e rest =>
        obtain ⟨y, e⟩ := e
        intro h; obtain ⟨rfl, h2, -⟩ := h; exact ⟨e, rest, rfl, h2⟩
    -- the local's scope ends below `!`: a W₂ local or a borrow
    have hle : W2.letEnds p oa.ty .never e' = true := by
      unfold W2.bindE at hge
      split at hge
      · rename_i hr
        cases e' with
        | ref r' =>
          simp only [Soundness.Entry.GLe, Soundness.Entry.RefGLe] at hge
          simp [W2.letEnds, hge.1, hr]
        | _ => simp [Soundness.Entry.GLe] at hge
      · cases e' with
        | loc u own =>
          obtain ⟨rfl, -⟩ := hge
          have hn : ∀ v, W2.ownerNamed v .never = false := fun v => by
            unfold W2.ownerNamed; split <;> simp [W2.tyNames]
          simp [W2.letEnds, hn]
        | _ => simp [Soundness.Entry.GLe] at hge
    obtain ⟨tyb, ctxb, arrb, bosb⟩ := ob
    simp only at hctx hobn
    subst hctx hobn
    exact ⟨⟨.never, W2.Ctx.prune rest, oa.arr ++ arrb.map W2.Arr.tail, []⟩,
      (by simp [W2.chk, hoa, hna, hob,
            W2.tyOs_of_not_ref (show W2.isRefTy .never = false from rfl), W2.Ctx.osFrom_nil]
          exact ⟨by simpa using hann hna, hle⟩), rfl,
      (harr.mono (effLe_join_left _ _)).append ((((hoba.pop seqDecl_binds).gle hgle).of_binds
        (seq_ctl_binds hc3)).mono (effLe_join_right _ _))⟩
  · simp only [W3.noDiv, Bool.and_eq_true] at hn
    obtain ⟨he7, hc7'⟩ := hnd7 hn.2
    refine ⟨by dsimp only; split <;> first | rfl | exact he7, fun hc => ?_⟩
    obtain ⟨hu, hd⟩ := hc7' (by simpa [W2.cancels] using hc)
    have hnb : bi.ty ≠ .never := by rw [hu]; simp
    obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hnb h.1
    exact ⟨by dsimp only; rw [hd]; exact hu, hd⟩

set_option maxHeartbeats 8000000 in
theorem tailK_let {n : Nat} (hE : SimE p C n) (hCE : CtlE p n) (hCC : CtlC p n) (hT : TailC p C n)
    (hFE : FrE p n) (l : Nat) (x : String) (ann : Option Ty) (a b : Expr) :
    3 * wd (.let_ l x ann a b) < n + 2 → TailAt p C (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro hk s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl hmk hmk0 hheld hmu hcont hkf hsd hnsf hi
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  show QS _ s (TailPost p C s Γ (.let_ l x ann a b))
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [tailS, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hxk, hann⟩, hwa⟩, htb⟩ := ht
  have haS := tailNT_codeS1 hwa
  have hxk' : x ≠ k := by simpa using hxk
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true] at hsyn'
  obtain ⟨⟨hxs, hsa⟩, hsb⟩ := hsyn'
  have hx : x ≠ "self" := by simpa using hxs
  simp only [contUseS, Bool.and_eq_true, Bool.not_eq_true'] at hcu
  have hkN : k ∉ W2.fv a := fun h => by simp [h] at hcu
  have hfa : ∀ y ∈ W2.fv a, y ∈ W2.fv (.let_ l x ann a b) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  have hm := hi.mute
  have hw := hi.winv
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp -zeta only [Check.letAnn_free (hw.prog ▸ hw.mutFree.prog),
    Check.brandOwner_free (hw.prog ▸ hw.mutFree.prog),
    Check.letRegionEnd_free (hw.prog ▸ hw.mutFree.prog), pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (qs_and
      (hE a hka s1 Γ cm mk haS hsa hai.1
        (tail_vis hmk hheld hmu hcont hfa hcu.1) (AsgOK.of_nil (tailNT_asgs hwa))
        (tail_gimm (tailNT_bfree hwa) takesPayload_of_bfree hsd hnsf)
        (h1.inv hi) (GH.nil (by rw [h1.guards]; exact hgs)))
      (hCE a s1 (w2T haS) (h1.winv hw) ⟨hsa, .inl (by rw [h1.guards]; exact hgs)⟩))
      (hFE a s1 haS (h1.winv hw) ⟨hsa, .inl (by rw [h1.guards]; exact hgs)⟩))
      fun ia s2 ⟨⟨⟨oa, hoa, hpa, _⟩, hc2, hw2, hk2, _⟩, hfa2⟩ s3 h3 hm3 _ => ?_)
  have hpa' : Post p C s Γ cm mk oa ia s3 := (PostE.pre h1 hpa).post h3
  have hfa' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfa2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hk3 : Keep (W2.fv a) s s3 :=
    (h1.keep.trans hk2 (h1.ctl (p := p)) hw).trans h3.keep (h1.ctl.trans hc2) hw
  have harr : TailArr s Γ ia.eff oa.arr := post_tailArr hpa' (fun cl h => (hcl cl h).1)
  have hlv : W3.noDiv a = true → oa.ty ≠ .never := fun hn =>
    chk_live_nt hi.frag (ctxLive_of_corr hi.corr) hwa hn hoa
  have hm3' : s3.mute = 0 := hm3.trans hm
  have himm := hi.chkImm haS (tailNT_bfree hwa) hsd hi.corr.instIn hoa
  have hsdx : ImmCtxP (SideNode .frame) ((x, W2.bindE oa.ty oa.os) :: oa.ctx) :=
    .cons (bindE_imm himm.2.1) himm.1
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' (by first | exact hw3.mutFree.1 | exact hpa'.winv.mutFree.muts) (tail_let_rest hCC hT hkb htb hsb hai.2 hcu.2 hx hxk' hws hgs hrt hcl hmk
      hmk0 hheld hmu hcont hkf hsdx (NoSelfFin.bindE (hnsf.gle (Soundness.chk_gle (p := p) (C := C) a hoa))) hi hpa' hfa' hoa harr hlv hk3 hkN (fun hn => (hpa'.ok hn).2.2.1)
      (fun _ => rfl))
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, hc⟩ _ _ => ?_)
    subst hs4
    have hwe : oa.ty ≠ .never → want = oa.ty := fun hn => by
      obtain ⟨-, -, htya, htwa, -⟩ := hpa'.ok hn
      rw [htya] at hc
      exact seq_expect_of htwa.1 (by simpa using hann) hc
    exact seq_qs_letRest hm3' (by first | exact hw3.mutFree.1 | exact hpa'.winv.mutFree.muts) (tail_let_rest hCC hT hkb htb hsb hai.2 hcu.2 hx hxk' hws hgs hrt hcl hmk
      hmk0 hheld hmu hcont hkf hsdx (NoSelfFin.bindE (hnsf.gle (Soundness.chk_gle (p := p) (C := C) a hoa))) hi hpa' hfa' hoa harr hlv hk3 hkN (fun hn => by rw [hwe hn])
      (fun hn => by simp [hwe hn]))

/-! ## The wrappers `chkExpr`, `chkChain`, `chkBlock` -/

theorem EndFree.of_flow {s s' s'' : St} (hf : s''.flow = s'.flow) (h : EndFree p s s') :
    EndFree p s s'' := by
  unfold EndFree at h ⊢; rw [hf]; exact h

theorem tailE_succ {n : Nat} (hK : TailK p C n) : TailE p C (n + 1) := by
  intro e hk s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl hmk hmk0 hheld hmu hcont hkf hsd hnsf hi
  refine seq_qs_chkExpr hi.winv.kb fun s1 h1 _ => qs_mono (hK e hk s1 Γ cm mk k T kd ht hsyn hai hcu
    (by rw [h1.withs]; exact hws) (by rw [h1.guards]; exact hgs) (by rw [h1.resumeTy]; exact hrt)
    (by rw [h1.clause]; exact hcl) hmk hmk0 hheld hmu hcont hkf hsd hnsf (h1.inv hi)) ?_
  rintro i s2 ⟨hc, hw2, hchk, hnd⟩ s3 h3 i' hty - hle
  have hc3 := (h1.ctl.trans hc).trans h3.ctl
  refine ⟨⟨hc3, h3.winv hw2, fun hE => ?_, fun hn => ?_⟩,
    fun hn => ⟨hc3.trans (seq_ctl_dead p s3), seq_winv_dead (h3.winv hw2),
      fun _ => ?_, fun hd => ⟨hty ▸ (hnd hd).1, fun hcn => ?_⟩⟩⟩
  · obtain ⟨o, ho, hon, hoa⟩ := hchk (by
      rcases hE with hE | hE
      · exact .inl (EndFree.of_flow h3.flow.symm (EndFree.of_ctl h1.ctl hi.winv hE))
      · exact .inr (hty ▸ hE))
    exact ⟨o, ho, hon, (hoa.of_binds (seq_ctl_binds (p := p) h1.ctl)).mono hle⟩
  · obtain ⟨he, hc'⟩ := hnd hn
    refine ⟨hty ▸ he, fun hcn => ?_⟩
    obtain ⟨hu, hd⟩ := hc' hcn
    exact ⟨hty ▸ hu, by rw [h3.flow]; exact hd⟩
  · obtain ⟨o, ho, hon, hoa⟩ := hchk (.inr hn)
    exact ⟨o, ho, hon, (hoa.of_binds (seq_ctl_binds (p := p) h1.ctl)).mono hle⟩
  · have := ((hnd hd).2 hcn).1
    rw [hn] at this; cases this

/-- Through `chkKind`, as `simC_succ`: `chkChain`'s block lives only up to `chkExpr`'s prelude. -/
theorem tailC_succ {n : Nat} (hK : TailK p C n) : TailC p C (n + 2) := by
  intro e blk hk s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl hmk hmk0 hheld hmu hcont hkf hsd hnsf hi
  refine seq_qs_chkChain hi.winv.kb fun s1 h1 _ => qs_mono (hK e (by omega) s1 Γ cm mk k T kd ht
    hsyn hai hcu (by rw [h1.withs]; exact hws) (by rw [h1.guards]; exact hgs)
    (by rw [h1.resumeTy]; exact hrt) (by rw [h1.clause]; exact hcl) hmk hmk0 hheld hmu hcont hkf hsd hnsf
    (h1.inv hi)) ?_
  rintro i s2 ⟨hc, hw2, hchk, hnd⟩ s3 h3 i' hty - hle
  have hc3 := (h1.ctl.trans hc).trans h3.ctl
  refine ⟨⟨hc3, h3.winv hw2, fun hE => ?_, fun hn => ?_⟩,
    fun hn => ⟨hc3.trans (seq_ctl_dead p s3), seq_winv_dead (h3.winv hw2),
      fun _ => ?_, fun hd => ⟨hty ▸ (hnd hd).1, fun hcn => ?_⟩⟩⟩
  · obtain ⟨o, ho, hon, hoa⟩ := hchk (by
      rcases hE with hE | hE
      · exact .inl (EndFree.of_flow h3.flow.symm (EndFree.of_ctl h1.ctl hi.winv hE))
      · exact .inr (hty ▸ hE))
    exact ⟨o, ho, hon, (hoa.of_binds (seq_ctl_binds (p := p) h1.ctl)).mono hle⟩
  · obtain ⟨he, hc'⟩ := hnd hn
    refine ⟨hty ▸ he, fun hcn => ?_⟩
    obtain ⟨hu, hd⟩ := hc' hcn
    exact ⟨hty ▸ hu, by rw [h3.flow]; exact hd⟩
  · obtain ⟨o, ho, hon, hoa⟩ := hchk (.inr hn)
    exact ⟨o, ho, hon, (hoa.of_binds (seq_ctl_binds (p := p) h1.ctl)).mono hle⟩
  · have := ((hnd hd).2 hcn).1
    rw [hn] at this; cases this

theorem tailB_succ {n : Nat} (hE : TailE p C n) : TailB p C (n + 1) := by
  intro e hk s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl hmk hmk0 hheld hmu hcont hkf hsd hnsf hi
  refine seq_qs_chkBlock (qs_mono (hE e (by omega) s Γ cm mk k T kd ht hsyn hai hcu hws hgs hrt hcl
    hmk hmk0 hheld hmu hcont hkf hsd hnsf hi) ?_)
  rintro i s2 ⟨hc, hw2, hchk, hnd⟩
  refine ⟨⟨hc, hw2, hchk, hnd⟩, fun hn => ⟨hc.trans (seq_ctl_dead p s2), seq_winv_dead hw2,
    fun _ => hchk (.inr hn), fun hd => ⟨(hnd hd).1, fun hcn => ?_⟩⟩⟩
  have := ((hnd hd).2 hcn).1
  rw [hn] at this; cases this

/-- No tail statement asks anything at fuel 0. -/
theorem tails_zero : Tails p C 0 :=
  ⟨fun e h => absurd h (by omega), fun e h => absurd h (by have := wd_pos e; omega),
   fun e h => absurd h (by omega), fun e _ h => absurd h (by omega)⟩

end

end KW.Refine
