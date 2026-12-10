/-
The cases `event(e)`, `a ⊕ b` and `a; b` of the expression simulation, their frame lemmas and
their `Good` lemmas.
-/
module

public import KW.Refine.SimSeqComp

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-! ## `event(x)` -/

theorem simK_event (hE : SimE p C n) : ∀ (l : Nat) (x : Expr), 3 * wd (.event l x) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.event l x) (n + 1 + 1 - 3 * wd (.event l x)) := by
  intro l x hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  have hm := hi.mute
  have hkx : 3 * wd x < n := by simp only [wd] at hk; omega
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE x hkx s Γ cm mk (by simpa [codeS1] using hw) (by simpa [synOK] using hsyn)
      (by simpa [W4.argsIn] using hai)
      (fun y hy => hv y (by simpa [W2.fv] using hy)) (hasg.sub fun y hy => by simpa [asgs] using hy)
      (hgi.sub (fun h => by simpa [hasGuard] using h)
        (fun h => by simpa [bfree] using h)
        (fun h => by simpa [Check.takesPayload, Check.takesPayload.go] using h))
      hi (hgh.mono (by gfuel)))
      fun i s1 ⟨o, ho, hp, ha⟩ hm1 _ => ?_)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
    (qs_mono (qs_expectTy (hm1.trans hm)) fun _ s2 ⟨hs2, hc⟩ _ _ => ?_)
  subst hs2
  apply qs_pure
  by_cases hn : o.ty = .never
  · refine ⟨⟨.never, o.ctx, o.arr, []⟩, by simp [W2.chk, ho, hn], ?_,
      fun h => ha (by simpa [noGuard] using h)⟩
    exact hp.retype rfl rfl (fun h => absurd rfl h) (EffLe.refl _)
  · obtain ⟨-, -, hty, htw, -⟩ := hp.ok hn
    rw [hty] at hc
    have hs : Ty.str = o.ty := seq_expect_of htw.1 rfl hc
    refine ⟨⟨.unit, o.ctx, o.arr, []⟩, by simp [W2.chk, ho, ← hs], ?_,
      fun h => ha (by simpa [noGuard] using h)⟩
    exact hp.retype rfl rfl (fun _ => ⟨hn, rfl, ⟨rfl, by simp⟩, PhiVal.nil⟩) (EffLe.refl _)

theorem ctlK_event (hE : CtlE p n) : ∀ (l : Nat) (x : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.event l x) := by
  intro l x s hw hwi hgs
  have hm := hwi.mute
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE x s (w2T (by simpa [codeT, codeS1] using hw)) hwi
      (hgs.sub rfl (by gpart) (by gpart))) fun i s1 ⟨hc, hw1, hk, hst⟩ hm1 _ => ?_)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
    (qs_mono (qs_expectTy (hm1.trans hm)) fun _ s2 ⟨hs2, _⟩ _ _ => ?_)
  subst hs2
  exact qs_pure ⟨hc, hw1, hk.mono fun y hy => by simpa [W2.fv] using hy,
    fun ha hq => hst (by simpa [asgs] using ha) hq⟩

theorem goodK_event (hG : GoodE p C n) : ∀ (l : Nat) (x : Expr), 3 * wd (.event l x) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.event l x) := by
  intro l x hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hkx : 3 * wd x < n := by simp only [wd] at hk; omega
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hG x hkx s sc (by simpa [codeS1] using hw) (by simpa [synOK] using hsyn) hwi
      (hgs.sub rfl (by gpart) (by gpart)) hg
      hcs hbt)
      fun i s1 _ hm1 _ => ?_)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
    (qs_mono (qs_expectTy (hm1.trans hm)) fun _ s2 _ _ _ => ?_)
  exact qs_pure (by first | rfl | simp [CTy.hasErr])

/-! ## The frame facts along a run -/

theorem seq_glob_ctl {s s' : St} (hg : Glob p C s) (hc : Ctl p s s') : Glob p C s' :=
  { hg with known := by rw [hc.keeps.known]; exact hg.known
            answers := by rw [hc.keeps.known]; exact hg.answers, cert := by rw [hc.keeps.known]; exact hg.cert }

/-- The premises of `GoodAt` other than the syntax, moved along a run that restores the shape. -/
theorem seq_good_pre {s s' : St} {sc : W2.Scope} (hw : WInv p s) (hg : Glob p C s)
    (hcs : CapScope p s sc) (hbt : BindTy s) (hc : Ctl p s s') :
    Glob p C s' ∧ CapScope p s' sc ∧ BindTy s' :=
  ⟨seq_glob_ctl hg hc, hcs.ctl hc, hbt.ctl hw hc⟩

theorem seq_binTy (op : BinOp) :
    CTy.of (W2.binTy op) = (if (op == .add || op == .sub) = true then CTy.int else CTy.bool) ∧
      W2.tyW2 (W2.binTy op) = true := by
  cases op <;> exact ⟨rfl, rfl⟩

/-! ## `a ⊕ b` -/

theorem simK_bin (hE : SimE p C n) (hCE : CtlE p n) (hGE : GoodE p C n) (hFE : FrE p n) :
    ∀ (l : Nat) (op : BinOp) (a b : Expr), 3 * wd (.bin l op a b) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.bin l op a b) (n + 1 + 1 - 3 * wd (.bin l op a b)) := by
  intro l op a b hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  have hm := hi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hfa : ∀ x ∈ W2.fv a, x ∈ W2.fv (.bin l op a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hx
  have hfb : ∀ x ∈ W2.fv b, x ∈ W2.fv (.bin l op a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hx
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hE a hka s1 Γ cm mk hw.1.1 hsyn.1
      hai.1 (hv.sub hfa) (hasg.sub fun y hy => by simp only [asgs]; exact List.mem_append_left _ hy)
      ((hgi.sub (fun h => by simp [hasGuard, h])
        (fun h => by simp_all [bfree])
        (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go])).st h1.guards h1.clause)
      (h1.inv hi)
      (hgh.ctlS h1.ctl (by gfuel)))
      (hFE a s1 hw.1.1 (h1.inv hi).winv (GSyn.mk' h1.guards hsyn.1 hgh.nt)))
      fun ia s2 ⟨⟨oa, hoa, hpa, haa⟩, hfa2⟩ s3 h3 hm3 _ => ?_)
  have hpa' : Post p C s Γ cm mk oa ia s3 := (PostE.pre h1 hpa).post h3
  have hfa' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfa2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hng2 : noGuard (.bin l op a b) = true → noGuard a = true ∧ noGuard b = true := fun h => by
    simpa [noGuard] using h
  have haa' : noGuard (.bin l op a b) = true → SeqArrOk p s oa.arr := fun h =>
    seq_arrOk_pre (h1.ctl (p := p)) (haa (hng2 h).1)
  by_cases hna : oa.ty = .never
  · have hw3 := hpa'.winv
    have hc3 := hpa'.ctl
    obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hc3
    refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (hCE b s3 (w2T hw.1.2) hw3 (GSyn.mk' hc3.guards hsyn.2 hgh.nt))
        (hGE b hkb s3 _ hw.1.2 hsyn.2 hw3 (GSyn.mk' hc3.guards hsyn.2 hgh.nt) hg3 hcs3 hbt3))
        fun ib s4 ⟨⟨hc4, hw4, _, _⟩, _⟩ hm4 _ => ?_)
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy ((hm4.trans hm3'))) fun _ s5 ⟨hs5, _⟩ hm5 _ => ?_)
    subst hs5
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy ((hm4.trans hm3'))) fun _ s6 ⟨hs6, _⟩ _ _ => ?_)
    subst hs6
    refine qs_pure ⟨⟨.never, oa.ctx, oa.arr, []⟩, by simp [W2.chk, hoa, hna], ?_,
      haa'⟩
    exact PostE.first hpa' hc4 hw4 rfl rfl (effLe_join_left _ _)
  · obtain ⟨-, -, htya, htwa, -⟩ := hpa'.ok hna
    have hgle : Soundness.Ctx.GLe p oa.ctx Γ := Soundness.chk_gle (p := p) (C := C) a hoa
    have hi3 := seq_inv_post hi hpa' hna hgle hfa'
    refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
      (qs_mono (hE b hkb s3 oa.ctx cm mk hw.1.2 hsyn.2 hai.2
        (seq_vis_gle hgle hv hfb)
        (AsgOK.later hi.frag.frag hoa hw.1.1 hai.1 hi.corr.bnd hw.2 (hasg.sub fun y hy => by
          simp only [asgs]; exact List.mem_append_right _ hy))
        (GImm.next hi hgi hpa'.ctl.guards hpa'.ctl.clause hw.1.1 (hv.sub hfa) hoa
          (fun h => by simp [hasGuard, h])
          (fun h => by simp_all [bfree])
          (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go]))
        hi3 (hgh.ctl hpa'.ctl hgle (by gfuel)))
        fun ib s4 ⟨ob, hob, hpb, hab⟩ hm4 _ => ?_)
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy ((hm4.trans hm3'))) fun _ s5 ⟨hs5, hc5⟩ hm5 _ => ?_)
    subst hs5
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy ((hm4.trans hm3'))) fun _ s6 ⟨hs6, hc6⟩ _ _ => ?_)
    subst hs6
    rw [htya] at hc5
    have hia : Ty.int = oa.ty := seq_expect_of htwa.1 rfl hc5
    apply qs_pure
    by_cases hnb : ob.ty = .never
    · refine ⟨⟨.never, ob.ctx, oa.arr ++ ob.arr, []⟩, by simp [W2.chk, hoa, ← hia, hob, hnb], ?_,
        fun h => seq_arrOk_cat (haa' h) hpa'.ctl (hab (hng2 h).2)⟩
      exact PostE.cat hi hpa' (SeqEq.refl s3) hpb hgle rfl rfl (fun h => absurd rfl h)
        (effLe_join_left _ _) (effLe_join_right _ _)
    · obtain ⟨-, -, htyb, htwb, -⟩ := hpb.ok hnb
      rw [htyb] at hc6
      have hib : Ty.int = ob.ty := seq_expect_of htwb.1 rfl hc6
      refine ⟨⟨W2.binTy op, ob.ctx, oa.arr ++ ob.arr, []⟩,
        by simp [W2.chk, hoa, ← hia, hob, ← hib], ?_,
        fun h => seq_arrOk_cat (haa' h) hpa'.ctl (hab (hng2 h).2)⟩
      exact PostE.cat hi hpa' (SeqEq.refl s3) hpb hgle rfl rfl
        (fun _ => ⟨hnb, (seq_binTy op).1.symm, ⟨W4.tyW4_of_tyW2 (seq_binTy op).2, by simp⟩, PhiVal.nil⟩)
        (effLe_join_left _ _) (effLe_join_right _ _)

theorem ctlK_bin (hCE : CtlE p n) : ∀ (l : Nat) (op : BinOp) (a b : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.bin l op a b) := by
  intro l op a b s hw hwi hgs
  have hm := hwi.mute
  simp only [codeT, codeS1, Bool.and_eq_true] at hw
  have hfa : ∀ x ∈ W2.fv a, x ∈ W2.fv (.bin l op a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hx
  have hfb : ∀ x ∈ W2.fv b, x ∈ W2.fv (.bin l op a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hx
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hCE a s1 (w2T hw.1.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun ia s2 ⟨hc2, hw2, hk2, hst2⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.bin l op a b)) s s3 :=
    ((h1.keep.trans (hk2.mono hfa) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hCE b s3 (w2T hw.1.2) (h3.winv hw2) (hgs.sub hc3.guards (by gpart) (by gpart)))
      fun ib s4 ⟨hc4, hw4, hk4, hst4⟩ hm4 _ => ?_)
  have hm4' : s4.mute = 0 := hm4.trans (hm3.trans hm)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s5 ⟨hs5, _⟩ _ _ => ?_)
  subst hs5
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  refine qs_pure ⟨hc3.trans hc4, hw4, hk3.trans (hk4.mono hfb) hc3 hwi, fun ha hq => ?_⟩
  have hab : asgs a = [] ∧ asgs b = [] := by simpa [asgs] using ha
  exact ((h1.stk.trans (h1.ctl (p := p)) (hst2 hab.1 (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc2)
    h3.stk).trans hc3 (hst4 hab.2 (hq.ctl hc3))

theorem goodK_bin (hCE : CtlE p n) (hGE : GoodE p C n) :
    ∀ (l : Nat) (op : BinOp) (a b : Expr), 3 * wd (.bin l op a b) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.bin l op a b) := by
  intro l op a b hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hCE a s1 (w2T hw.1.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      (hGE a hka s1 sc hw.1.1 hsyn.1 (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))
        (h1.glob hg) (h1.capScope hcs) (h1.bindTy hbt)))
      fun ia s2 ⟨⟨hc2, hw2, _, _⟩, _⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hwi hg hcs hbt hc3
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hGE b hkb s3 sc hw.1.2 hsyn.2 (h3.winv hw2) (hgs.sub hc3.guards (by gpart) (by gpart))
      hg3 hcs3 hbt3) fun ib s4 _ hm4 _ => ?_)
  have hm4' : s4.mute = 0 := hm4.trans (hm3.trans hm)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s5 ⟨hs5, _⟩ _ _ => ?_)
  subst hs5
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm4') fun _ s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  refine qs_pure (by split <;> first | rfl | simp [CTy.hasErr])

/-! ## `a; b` -/

/-- After `a` of `a; b`: its flow dead if it is `!`, else the drop check. -/
theorem seq_qs_mid {ia : Check.Info} {l : Nat} {T : Check.M Check.Info} {s : St}
    {P : Check.Info → St → Prop} (hm : s.mute = 0) (hT : Fr T)
    (h : ∀ s', (ia.ty = .never ∧ s' = seqDead s) ∨
      (ia.ty ≠ .never ∧ s' = s ∧ Check.mustDestroy s.prog ia.ty = false) → QS T s' P) :
    QS (if (ia.ty == CTy.never) = true then
        Check.modifyFlow (fun f => { f with dead := true }) >>= fun _ => T
      else Check.droppedValue ia.ty l >>= fun _ => T) s P := by
  split
  · rename_i hn
    refine qs_bind' (fr_modifyFlow _) (fun _ => hT) (qs_modifyFlow fun _ _ => ?_)
    exact h _ (Or.inl ⟨by simpa using hn, rfl⟩)
  · rename_i hn
    refine qs_bind' (fr_droppedValue _ _) (fun _ => hT)
      (qs_mono (seq_qs_droppedValue hm) fun _ s' ⟨hs, hmd⟩ _ _ => ?_)
    subst hs
    exact h _ (Or.inr ⟨by simpa using hn, rfl, hmd⟩)

/-- How the value and state of `a; b` (and of a `let`) end after the rest `b`; a live value
carries `b`'s origins (decision 2482). -/
def SeqTail (ia ib : Check.Info) (s4 s5 : St) (i : Check.Info) : Prop :=
  i.eff = ia.eff.join ib.eff ∧
    ((ib.ty = .never ∧ s5 = seqDead s4 ∧ i.ty = .never) ∨
     (ib.ty ≠ .never ∧ s5 = s4 ∧ i.ty = (if s4.flow.dead = true then .never else ib.ty) ∧
       i.origins = ib.origins))

theorem seq_qs_tail {a b : Expr} {ia : Check.Info} {s : St} {P : Check.Info → St → Prop}
    (h : QS (Check.chkChain n (Check.tailBlock a s.ctx.block) b) s
      fun ib s4 => ∀ s5 i, SeqTail ia ib s4 s5 i → P i s5) :
    QS (do
      let c ← Check.getCtx
      let ib ← Check.chkChain n (Check.tailBlock a c.block) b
      if (ib.ty == CTy.never) = true then do
        Check.modifyFlow fun f => { f with dead := true }
        let d ← Check.getFlow
        pure (Check.Info.mk (if d.dead = true then CTy.never else ib.ty) (ia.eff.join ib.eff)
          ib.origins ib.owner)
      else do
        let d ← Check.getFlow
        pure (Check.Info.mk (if d.dead = true then CTy.never else ib.ty) (ia.eff.join ib.eff)
          ib.origins ib.owner)) s P := by
  qs_bindc; apply qs_getCtx; intro _ _
  refine qs_bind' (fr_chkChain' _ _ _) (fun _ => by fr_tac) (qs_mono h fun ib s4 hp _ _ => ?_)
  split
  · rename_i hn
    qs_bindc; apply qs_modifyFlow; intro _ _
    qs_bindc; apply qs_getFlow; intro _ _
    exact qs_pure (hp _ _ ⟨rfl, Or.inl ⟨by simpa using hn, rfl, rfl⟩⟩)
  · rename_i hn
    qs_bindc; apply qs_getFlow; intro _ _
    exact qs_pure (hp _ _ ⟨rfl, Or.inr ⟨by simpa using hn, rfl, rfl, rfl⟩⟩)

theorem seq_tail_ctl {ia ib i : Check.Info} {s4 s5 : St} {N : List String}
    (ht : SeqTail ia ib s4 s5 i) (hw : WInv p s4) :
    Ctl p s4 s5 ∧ WInv p s5 ∧ Keep N s4 s5 := by
  rcases ht.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact ⟨seq_ctl_dead p _, seq_winv_dead hw, seq_keep_dead N _⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl N _⟩

theorem seq_mid_ctl {ia : Check.Info} {s3 s3' : St} {N : List String}
    (h : (ia.ty = .never ∧ s3' = seqDead s3) ∨
      (ia.ty ≠ .never ∧ s3' = s3 ∧ Check.mustDestroy s3.prog ia.ty = false)) (hw : WInv p s3) :
    Ctl p s3 s3' ∧ WInv p s3' ∧ Keep N s3 s3' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
  · exact ⟨seq_ctl_dead p _, seq_winv_dead hw, seq_keep_dead N _⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl N _⟩

theorem seq_tail_stk {ia ib i : Check.Info} {s4 s5 : St} (ht : SeqTail ia ib s4 s5 i) :
    StaleK s4 s5 := by
  rcases ht.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact seq_stk_dead _
  · exact StaleK.refl _

theorem seq_mid_stk {ia : Check.Info} {s3 s3' : St} {P : Prop}
    (h : (ia.ty = .never ∧ s3' = seqDead s3) ∨ (ia.ty ≠ .never ∧ s3' = s3 ∧ P)) :
    StaleK s3 s3' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
  · exact seq_stk_dead _
  · exact StaleK.refl _

theorem simK_seq (hE : SimE p C n) (hC : SimC p C n) (hCC : CtlC p n) (hGC : GoodC p C n)
    (hFE : FrE p n) :
    ∀ (l : Nat) (a b : Expr), 3 * wd (.seq l a b) < n + 2 →
      SimAtE p C (Check.chkKind (n + 1)) (.seq l a b) (n + 1 + 1 - 3 * wd (.seq l a b))
        fun s => s.ctx.block := by
  intro l a b hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  have hm := hi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hfa : ∀ x ∈ W2.fv a, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hx
  have hfb : ∀ x ∈ W2.fv b, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hx
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hi.winv.prog ▸ hi.winv.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLaterB (fr_chkExpr' _ _) fun s1 h1 hb1 => qs_mono (qs_and (qs_and (hE a hka s1 Γ cm mk
      hw.1.1 hsyn.1
      hai.1 (hv.sub hfa) (hasg.sub fun y hy => by simp only [asgs]; exact List.mem_append_left _ hy)
      ((hgi.sub (fun h => by simp [hasGuard, h])
        (fun h => by simp_all [bfree])
        (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go])).st h1.guards h1.clause)
      (h1.inv hi)
      (hgh.ctlS h1.ctl (by gfuel)))
      (hFE a s1 hw.1.1 (h1.inv hi).winv (GSyn.mk' h1.guards hsyn.1 hgh.nt)))
      (qs_chkExpr_block (by omega)))
      fun ia s2 ⟨⟨⟨oa, hoa, hpa, haa⟩, hfa2⟩, hb2⟩ s3 h3 hb3 hm3 _ => ?_)
  have hblk : s3.ctx.block = s.ctx.block := hb3.trans (hb2.trans hb1)
  have htb : ∀ g ∈ Check.tailBlock a s3.ctx.block, g ∈ s.ctx.block := by
    intro g hg; unfold Check.tailBlock at hg; split at hg <;> simp_all
  have hpa' : Post p C s Γ cm mk oa ia s3 := (PostE.pre h1 hpa).post h3
  have hfa' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfa2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hng2 : noGuard (.seq l a b) = true → noGuard a = true ∧ noGuard b = true := fun h => by
    simpa [noGuard] using h
  have haa' : noGuard (.seq l a b) = true → SeqArrOk p s oa.arr := fun h =>
    seq_arrOk_pre (h1.ctl (p := p)) (haa (hng2 h).1)
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  by_cases hna : oa.ty = .never
  · obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := W2.fv b) hs3' hpa'.winv
    have hc3 : Ctl p s s3' := hpa'.ctl.trans hc3'
    obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hc3
    refine qs_mono (qs_and (hCC b _ s3' (w2T hw.1.2) hw3' (GSyn.mk' hc3.guards hsyn.2 hgh.nt))
      (hGC b _ hkb s3' _ hw.1.2 hsyn.2 hw3' (GSyn.mk' hc3.guards hsyn.2 hgh.nt) hg3
      hcs3 hbt3)) fun ib s4 ⟨⟨hc4, hw4, _, _⟩, _⟩ s5 i ht => ?_
    obtain ⟨hc5, hw5, -⟩ := seq_tail_ctl (N := W2.fv b) ht hw4
    refine ⟨⟨.never, oa.ctx, oa.arr, []⟩, by simp [W2.chk, hoa, hna], ?_,
      haa'⟩
    refine PostE.toE ?_
    exact PostE.first hpa' ((hc3'.trans hc4).trans hc5) hw5 rfl rfl
      (by rw [ht.1]; exact effLe_join_left _ _)
  · obtain ⟨-, -, htya, htwa, -⟩ := hpa'.ok hna
    have hia : ia.ty ≠ .never := fun h => hna (seq_of_never (htya.symm.trans h))
    obtain ⟨-, hs3e, hmd⟩ := hs3'.resolve_left fun h => hia h.1
    rw [hs3e]
    have hmd' : W2.md p oa.ty = false := by
      rw [md_of4 p htwa.1, ← hpa'.winv.prog, ← htya]; exact hmd
    have hgle : Soundness.Ctx.GLe p oa.ctx Γ := Soundness.chk_gle (p := p) (C := C) a hoa
    have hi3 := seq_inv_post hi hpa' hna hgle hfa'
    refine qs_mono (hC b _ hkb s3 oa.ctx cm mk hw.1.2 hsyn.2 hai.2
      (seq_vis_gle hgle hv hfb)
      (AsgOK.later hi.frag.frag hoa hw.1.1 hai.1 hi.corr.bnd hw.2 (hasg.sub fun y hy => by
        simp only [asgs]; exact List.mem_append_right _ hy))
      (GImm.next hi hgi hpa'.ctl.guards hpa'.ctl.clause hw.1.1 (hv.sub hfa) hoa
        (fun h => by simp [hasGuard, h])
        (fun h => by simp_all [bfree])
        (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go]))
      hi3 (hgh.ctl hpa'.ctl hgle (by gfuel)))
      fun ib s4 ⟨ob, hob, hpb, hab⟩ s5 i ht => ?_
    refine ⟨⟨ob.ty, ob.ctx, oa.arr ++ ob.arr, ob.os⟩, by simp [W2.chk, hoa, hna, hmd', hob], ?_,
      fun h => seq_arrOk_cat (haa' h) hpa'.ctl (hab (hng2 h).2)⟩
    have he : EffLe ia.eff i.eff := by rw [ht.1]; exact effLe_join_left _ _
    have he' : EffLe ib.eff i.eff := by rw [ht.1]; exact effLe_join_right _ _
    rcases ht.2 with ⟨hnb, rfl, hty⟩ | ⟨hnb, rfl, hty, hor⟩
    · refine PostE.mono htb ?_
      exact PostE.cat hi hpa' (SeqEq.refl s3) (hpb.dead hnb) hgle rfl rfl
        (fun hn => absurd (seq_of_never ((hpb.ok hn).2.2.1.symm.trans hnb)) hn) he he'
    · refine PostE.mono htb ?_
      refine PostE.cat hi hpa' (SeqEq.refl s3) hpb hgle rfl rfl (fun hn => ?_) he he'
      obtain ⟨-, hlive, htyb, htwb, hφb⟩ := hpb.ok hn
      exact ⟨hn, by rw [hty, hlive]; exact htyb, htwb, by rw [hor, ← seq_ctl_binds hpa'.ctl]; exact hφb⟩

theorem ctlK_seq (hCE : CtlE p n) (hCC : CtlC p n) : ∀ (l : Nat) (a b : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.seq l a b) := by
  intro l a b s hw hwi hgs
  have hm := hwi.mute
  simp only [codeT, Bool.and_eq_true] at hw
  have hfa : ∀ x ∈ W2.fv a, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hx
  have hfb : ∀ x ∈ W2.fv b, x ∈ W2.fv (.seq l a b) := fun x hx => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hx
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hwi.prog ▸ hwi.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hCE a s1 (w2T hw.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun ia s2 ⟨hc2, hw2, hk2, hst2⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.seq l a b)) s s3 :=
    ((h1.keep.trans (hk2.mono hfa) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  obtain ⟨hc3', hw3', hk3'⟩ := seq_mid_ctl (N := W2.fv (.seq l a b)) hs3' (h3.winv hw2)
  have hc33 := hc3.trans hc3'
  refine qs_mono (hCC b _ s3' hw.2 hw3' (hgs.sub hc33.guards (by gpart) (by gpart)))
    fun ib s4 ⟨hc4, hw4, hk4, hst4⟩ s5 i ht => ?_
  obtain ⟨hc5, hw5, hk5⟩ := seq_tail_ctl (N := W2.fv (.seq l a b)) ht hw4
  refine ⟨(hc33.trans hc4).trans hc5, hw5,
    ((hk3.trans hk3' hc3 hwi).trans (hk4.mono hfb) hc33 hwi).trans hk5 (hc33.trans hc4) hwi,
    fun ha hq => ?_⟩
  have hab : asgs a = [] ∧ asgs b = [] := by simpa [asgs] using ha
  exact (((((h1.stk.trans (h1.ctl (p := p)) (hst2 hab.1 (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc2)
    h3.stk).trans hc3 (seq_mid_stk hs3')).trans hc33 (hst4 hab.2 (hq.ctl hc33))).trans (hc33.trans hc4)
    (seq_tail_stk ht))

theorem goodK_seq (hCE : CtlE p n) (hGE : GoodE p C n) (hGC : GoodC p C n) :
    ∀ (l : Nat) (a b : Expr), 3 * wd (.seq l a b) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.seq l a b) := by
  intro l a b hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hwi.prog ▸ hwi.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hCE a s1 (w2T hw.1.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      (hGE a hka s1 sc hw.1.1 hsyn.1 (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))
        (h1.glob hg) (h1.capScope hcs) (h1.bindTy hbt)))
      fun ia s2 ⟨⟨hc2, hw2, _, _⟩, _⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := []) hs3' (h3.winv hw2)
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hwi hg hcs hbt (hc3.trans hc3')
  have hc33 := hc3.trans hc3'
  refine qs_mono (hGC b _ hkb s3' sc hw.1.2 hsyn.2 hw3' (hgs.sub hc33.guards (by gpart) (by gpart))
    hg3 hcs3 hbt3) fun ib s4 hne s5 i ht => ?_
  rcases ht.2 with ⟨_, _, hty⟩ | ⟨_, _, hty, -⟩
  · rw [hty]; rfl
  · rw [hty]; split
    · rfl
    · exact hne

end

end KW.Refine
