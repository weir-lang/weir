/-
A variant literal `V(args)` (W-Variant, W-Arity): weir's `chkVariant` checks the operands as a
call's are (each under `withLater`, then `hold`; `release` after them), each against its payload
type (`expectTy`); `check₂` checks them with `W2.chkArgs` against the payload. Its simulation,
frame and site cases, over the operand loop's step as a spec (`VStep`).
-/
module

public import KW.Refine.SimCallSim
public import KW.Refine.SimSeqComp

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- The accumulator of `chkVariant`'s operand loop: effect, origins, operands left, payload
index. -/
abbrev VAcc := Check.Eff × List Nat × List Expr × Nat

/-- One step of `chkVariant`'s operand loop, as a quiet spec: the operand under `withLater`, its
`hold`, and its type against the payload type at the index (`expectTy`). -/
def VStep (n : Nat) (vd : VariantDecl) (B : Expr → VAcc → Check.M (ForInStep VAcc)) : Prop :=
  ∀ (a : Expr) (acc : VAcc) (s : St) (P : ForInStep VAcc → St → Prop), s.mute = 0 →
    QS (Check.withLater (Check.exprNamesList (List.drop 1 acc.2.2.1)) (Check.chkExpr n a)) s
      (fun ai s2 => QS (Check.hold ai.ty ai.origins a.line) s2 fun _ s3 =>
        (∀ t, vd.payload[acc.2.2.2]? = some t → ai.ty = .never ∨ ai.ty = .fresh ∨
          ai.ty.hasErr = true ∨ (CTy.of t).same ai.ty = true) →
        P (.yield (acc.1.join ai.eff, acc.2.1 ++ ai.origins, List.drop 1 acc.2.2.1, acc.2.2.2 + 1))
          s3) →
    QS (B a acc) s P

set_option maxHeartbeats 2000000 in
/-- The operand loop as a frame. -/
theorem vloop_ctl {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {s0 : St} {N : List String} {Q : Prop}
    (hw0 : WInv p s0) :
    ∀ (xs : List Expr) (acc : VAcc) (s : St), acc.2.2.1 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ Keep (W2.fv a) s1 s2 ∧ (Q → StaleK s1 s2)) →
      (∀ a ∈ xs, ∀ x ∈ W2.fv a, x ∈ N) →
      call_LR p s0 s → WInv p s → Keep N s0 s → (Q → StaleK s0 s) →
      QS (forIn xs acc B) s fun r s' => call_LR p s0 s' ∧ WInv p s' ∧ Keep N s0 s' ∧
        EffLe acc.1 r.1 ∧ (Q → StaleK s0 s') := by
  intro xs
  induction xs with
  | nil =>
    intro acc s _ _ _ hl hw hk hst
    exact qs_pure ⟨hl, hw, hk, EffLe.refl _, hst⟩
  | cons a xs ih =>
    intro acc s hacc hstep hN hl hw hk hst
    rw [List.forIn_cons]
    refine qs_bind' (hBfr a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn hBfr
    refine hB a acc s _ hw.mute (qs_mono (hstep a List.mem_cons_self _ s hl hw)
      fun i s2 ⟨hc2, hw2, hk2, hst2⟩ => qs_mono (qs_and (call_qs_hold hw2) (call_qs_hold_stk hw2))
        fun _ s3 ⟨⟨hl3, hw3, hf3, _, ha3, _⟩, hst3⟩ _ => ?_)
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    have hk3 : Keep N s0 s3 := by
      refine call_keep_flow (s1 := s2) (call_keep_trans hk hk2 hl hw0
        fun x hx => hN a List.mem_cons_self x hx) (fun id hid => hf3 id ?_) ha3
      have := hw0.bindSz id hid
      exact Nat.lt_of_lt_of_le this (Nat.le_trans hl.locals.size hc2.locals.size)
    have hl2 : call_LR p s0 s2 := hl.trans (call_LR.of_ctl hc2)
    refine qs_mono (ih _ s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
      (fun b hb => hN b (List.mem_cons_of_mem _ hb)) hl23 hw3 hk3
      (fun hq => ((hst hq).transLR hl (hst2 hq)).transLR hl2 hst3))
      fun r s' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, (effLe_join_left _ _).trans h4, h5⟩

/-- The operands after one `chk` stops at: frame only. -/
theorem vrest {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {cm : Int} {mk : List Bool} {s0 s3 : St}
    {Γ0 : W2.Ctx} (hCE : CtlE p n) (_hi0 : Inv p C s0 Γ0 cm mk) {xs : List Expr} {acc : VAcc}
    (hacc : acc.2.2.1 = xs) (hA : ∀ a ∈ xs, call_ArgOK p C n s0 Γ0 mk a)
    (_hag : ∀ a ∈ xs, asgs a = []) (hl : call_LR p s0 s3)
    (hw : WInv p s3) :
    QS (forIn xs acc B) s3 fun r s' => call_LR p s3 s' ∧ WInv p s' ∧ Keep (W2.fvs xs) s3 s' ∧
      EffLe acc.1 r.1 :=
  qs_mono (vloop_ctl (Q := False) hB hBfr hw xs acc s3 hacc
    (fun a ha _ _ hl1 hw1 => qs_mono (call_later_ctl (fr_chkExpr' n a) (hCE a) (hA a ha).2.1 hw1
      (GSyn.mk' (hl1.guards.trans hl.guards) (hA a ha).2.2.1 (hA a ha).2.2.2.2))
      fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, False.elim⟩)
    (fun _ ha => call_mem_fv ha) (call_LR.refl p s3) hw (Keep.refl _ s3) False.elim)
    fun _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩

theorem v_of_fresh {u : Ty} (hu : W4.tyW4 u = true) : CTy.of u ≠ .fresh := by
  cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]

theorem v_drop_cons {α} {l : List α} {j : Nat} {t : α} {ts : List α} (h : l.drop j = t :: ts) :
    l[j]? = some t ∧ l.drop (j + 1) = ts := by
  constructor
  · have : (l.drop j)[0]? = l[j + 0]? := List.getElem?_drop
    rw [h] at this; simpa using this.symm
  · rw [← List.drop_drop, h]; rfl

set_option maxHeartbeats 8000000 in
/-- The operand loop against `W2.chkArgs` from the operands checked so far: each operand's type
matches its payload type (`expectTy`). -/
theorem vloop_sim {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {cm : Int} {mk : List Bool} {s0 : St}
    {Γ0 : W2.Ctx} {ng : Prop} (hSE : SimE p C n) (hGE : GoodE p C n) (hCE : CtlE p n)
    (hFE : FrE p n)
    (hi0 : Inv p C s0 Γ0 cm mk) {g0 : Nat} {ng0 : Bool} (hg0 : GH p C s0 Γ0 mk ng0 g0)
    (hng0 : ng0 = true → ng) {gi : Prop}
    (hgi0 : s0.ctx.guards ≠ [] → s0.ctx.clause ≠ none → gi) {gn : Prop}
    (hgn0 : s0.ctx.guards ≠ [] → gn) (hgnN : gn → NoSelfFin Γ0) :
    ∀ (xs : List Expr) (acc : VAcc) (s : St) (Γk : W2.Ctx) (done tsr : List Ty)
      (arrPre : List W2.Arr),
      acc.2.2.1 = xs → tsr = vd.payload.drop acc.2.2.2 → tsr.length = xs.length →
      tsr.all W2.tyW2 = true →
      (∀ a ∈ xs, call_ArgOK p C n s0 Γ0 mk a) → (∀ a ∈ xs, W4.argsIn (W4.sigOf p) a = true) →
      (∀ a ∈ xs, g0 ≤ n - 3 * wd a) →
      (ng → ∀ a ∈ xs, noGuard a = true) → (∀ a ∈ xs, asgs a = []) →
      (∀ a ∈ xs, hasGuard a = true → s0.ctx.clause ≠ none → gi) → (∀ a ∈ xs, hasGuard a = true → gn) →
      (gi → ∀ a ∈ xs, bfree a = true) → (gi → ImmCtx Γk) →
      (s0.ctx.guards ≠ [] → ∀ a ∈ xs, Check.takesPayload a = false) → MaskCl Γk mk →
      call_SInv p C cm mk s0 Γ0 ng s Γk done acc.1 arrPre →
      QS (forIn xs acc B) s fun r s' =>
        call_LR p s0 s' ∧ WInv p s' ∧
        ∃ Γ' arr dead aos, W2.chkArgs p C Γk done tsr xs = some (Γ', arr, dead, aos) ∧
          (dead = false → Corr p s' s'.flow (Guarded s') cm (binds s0.ctx) Γ' mk ∧
            s'.flow.dead = false) ∧
          call_ArrF p C cm mk s0 Γ0 ng s' r.1 (arrPre ++ arr) := by
  have hw0 := hi0.winv
  intro xs
  induction xs with
  | nil =>
    intro acc s Γk done tsr arrPre _ _ hlen _ _ _ _ _ _ _ _ _ _ _ _ hS
    cases tsr with
    | cons _ _ => simp at hlen
    | nil =>
    refine qs_pure ⟨hS.lr, hS.inv.winv, Γk, [], false, [], by simp [W2.chkArgs],
      fun _ => ⟨?_, hS.inv.live⟩, by simpa using hS.arr⟩
    rw [← call_binds_eq hS.lr.scopes]; exact hS.inv.corr
  | cons a xs ih =>
    intro acc s Γk done tsr arrPre hacc hts hlen htw hA hai hgf hng hag hhg hgn hbf hΓi htp hmc hS
    obtain ⟨t, tsr', rfl⟩ : ∃ t tsr', tsr = t :: tsr' := by
      cases tsr with
      | nil => simp at hlen
      | cons t tsr' => exact ⟨t, tsr', rfl⟩
    obtain ⟨hpay, hts'⟩ := v_drop_cons hts.symm
    simp only [List.all_cons, Bool.and_eq_true] at htw
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hAa := hA a List.mem_cons_self
    have hA' : ∀ b ∈ xs, call_ArgOK p C n s0 Γ0 mk b := fun b hb => hA b (List.mem_cons_of_mem _ hb)
    rw [List.forIn_cons]
    refine qs_bind' (hBfr a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn hBfr
    have hvisa : Vis Γk mk a := call_gle_vis hS.gle hAa.2.2.2.1
    have hgi : GImm s Γk mk (hasGuard a) (bfree a) (Check.takesPayload a) := by
      refine ⟨hmc, fun ⟨hh, hc⟩ => ?_, fun hg => htp (by rw [← hS.lr.guards]; exact hg) a List.mem_cons_self,
        fun h => (hgnN (h.elim (hgn a List.mem_cons_self)
          fun hg => hgn0 (by rw [← hS.lr.guards]; exact hg))).gle hS.gle⟩
      have hc0 : s0.ctx.clause ≠ none := by rw [← hS.lr.clause]; exact hc
      have hg : gi := by
        rcases hh with h | h
        · exact hhg a List.mem_cons_self h hc0
        · exact hgi0 (by rw [← hS.lr.guards]; exact h) hc0
      exact ⟨hbf hg a List.mem_cons_self, hΓi hg⟩
    have hsim := call_later_sim (names := Check.exprNamesList (List.drop 1 acc.2.2.1))
      (fr_chkExpr' n a) (hSE a hAa.1) hAa.2.1 hAa.2.2.1 (hai a List.mem_cons_self)
      hvisa (AsgOK.of_nil (hag a List.mem_cons_self)) hgi
      hS.inv
      (hg0.lr hS.lr hS.gle (hgf a List.mem_cons_self) fun h => hng (hng0 h) a List.mem_cons_self)
    refine hB a acc s _ hS.inv.mute (qs_mono (qs_and (qs_and hsim
      (call_step_cg hGE hCE hi0 hAa _ s hS.lr hS.inv.winv))
      (fr_later (fr_chkExpr' n a) (hFE a) hAa.2.1 hS.inv.winv
        (GSyn.mk' hS.lr.guards hAa.2.2.1 hAa.2.2.2.2)))
      fun i s2 ⟨⟨⟨o, ho, hp, hao'⟩, _, _, _, _⟩, hf2⟩ => qs_mono (call_qs_hold hp.winv)
        fun _ s3 h3 hexp => ?_)
    intro _ _
    dsimp only
    obtain ⟨hl3, hw3, hf3, hd3, ha3, hpl, hpl'⟩ := h3
    have hl03 : call_LR p s0 s3 := (hS.lr.trans (call_LR.of_ctl hp.ctl)).trans hl3
    have hacc' : List.drop 1 acc.2.2.1 = xs := by simp [hacc]
    have hnab : (o.ab && W2.anyMd p done) = false := by
      cases hab : o.ab
      · rfl
      · simp [call_noMd hS hp hab]
    have hao : ng → ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true :=
      fun hg => hao' (hng hg a List.mem_cons_self)
    have harr3 := call_arr_step (e := acc.1) hw0 hS hp hl3 hao
    by_cases hnev : o.ty = .never
    · refine qs_mono (vrest hB hBfr hCE hi0 (acc := (_, _, _, _)) hacc' hA'
        (fun b hb => hag b (List.mem_cons_of_mem _ hb)) hl03 hw3)
        fun r s' ⟨hl', hw', _, heff⟩ => ⟨hl03.trans hl', hw', o.ctx, o.arr, true, [], ?_,
          (fun h => by cases h), (harr3.lr hl').eff_mono heff⟩
      rw [call_chkArgs_cons ho hnab (W2.isRefTy_of_tyW2 htw.1), ite_eq_left hnev]
    obtain ⟨hc2, hd2, hty, hw2t, -⟩ := hp.ok hnev
    have hot : o.ty = t := by
      rcases hexp t hpay with h | h | h | h
      · rw [hty] at h; exact absurd h (call_of_ne_never hw2t.1)
      · rw [hty] at h; exact absurd h (v_of_fresh hw2t.1)
      · rw [hty, CTy.of_hasErr] at h; cases h
      · rw [hty] at h; exact (unit_same4 hw2t.1 (W4.tyW4_of_tyW2 htw.1) h).symm
    refine qs_mono (ih _ s3 o.ctx (done ++ [t]) tsr' (arrPre ++ o.arr) hacc' hts'.symm hlen htw.2 hA'
      (fun b hb => hai b (List.mem_cons_of_mem _ hb))
      (fun b hb => hgf b (List.mem_cons_of_mem _ hb))
      (fun hg b hb => hng hg b (List.mem_cons_of_mem _ hb)) (fun b hb => hag b (List.mem_cons_of_mem _ hb))
      (fun b hb => hhg b (List.mem_cons_of_mem _ hb))
      (fun b hb => hgn b (List.mem_cons_of_mem _ hb))
      (fun hg b hb => hbf hg b (List.mem_cons_of_mem _ hb))
      (fun hg => (chk_imm (P := ImmNode) hi0.decl.inert hi0.cert.borrows a hAa.2.1
        (hbf hg a List.mem_cons_self) (hΓi hg) hS.inv.corr.instIn ho).1)
      (fun hg b hb => htp hg b (List.mem_cons_of_mem _ hb))
      (chk_maskCl hi0.frag.frag a hAa.2.1 (CorrN.len hS.inv.corr) hvisa hmc ho).1
      (call_step hw0 hS hp hao (call_chk_gle ho)
        (W4.tyW4_of_tyW2 htw.1) hot
        ⟨hl3, hw3, hf3, hd3, ha3, hpl, hpl'⟩ hf2))
      fun r s' ⟨hl', hw', Γ', arr, dead, aos, hch, hd, harr⟩ =>
        ⟨hl', hw', Γ', o.arr ++ arr, dead, aos, ?_, hd, by rwa [List.append_assoc] at harr⟩
    rw [call_chkArgs_cons ho hnab (W2.isRefTy_of_tyW2 htw.1), ite_eq_right hnev, ite_eq_right (by simpa using hot),
      hch]; rfl

set_option maxHeartbeats 8000000 in
theorem ctlK_variant (hCE : CtlE p n) : ∀ (l : Nat) (v : String) (bare : Bool) (args : List Expr),
    CtlAt p (Check.chkKind (n + 1)) (.variant l v bare args) := by
  intro l v bare args s hw hwi hgs
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  have hm := hwi.mute
  simp only [codeT, codeS1, Bool.and_eq_true, List.isEmpty_iff] at hw
  obtain ⟨hw, hasg⟩ := hw
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_bind (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _)
    fun _ => fr_literalApart _ _ _) (qs_prog fun _ _ => ?_)
  refine qs_literalApart hm (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _) ?_
  unfold Check.chkVariant
  qs_bindc; apply qs_prog; intro _ _
  split
  · rename_i en vd _
    split
    · exact qs_err_bind hm fun _ => by fr_tac
    · dsimp only
      split
      · exact qs_err_bind hm fun _ => by fr_tac
      qs_bindc; apply qs_getCtx; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (vloop_ctl (vd := vd) (N := W2.fvs args) (Q := GuardsQ s) ?_ (fun _ _ => by fr_tac)
          hwi args _ s rfl
          (fun a ha _ _ hl1 hw1 => qs_mono (call_later_ctl (fr_chkExpr' n a) (hCE a) (call_mem_inW2 hw a ha)
            hw1 (hgsL.mem ha hl1.guards))
            fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun hgq => h4 (asgsL_nil_mem hasg a ha)
              (fun g hg => hgq g (hl1.guards ▸ hg))⟩)
          (fun _ ha => call_mem_fv ha) (call_LR.refl p s) hwi (Keep.refl _ s) (fun _ => StaleK.refl s))
          fun r s1 ⟨hl, hw1, hk, _, hst⟩ _ _ => ?_)
      · intro a acc s1 P hm1 h
        dsimp only
        refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
          (qs_mono h fun ai s2 h2 hm2 _ => ?_)
        refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono h2 fun _ s3 h3 hm3 _ => ?_)
        split
        · rename_i t ht
          refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
            (qs_mono (qs_expectTy (hm3.trans (hm2.trans hm1))) fun _ s4 ⟨hs4, hx⟩ _ _ => ?_)
          subst hs4
          refine qs_pure (h3 fun t' ht' => ?_)
          rw [ht] at ht'; cases ht'
          rcases hx with hx | hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · rw [CTy.of_hasErr] at hx; cases hx
          · exact .inr (.inr (.inl hx))
          · exact .inr (.inr (.inr hx))
        · rename_i hn
          exact qs_pure (h3 fun t' ht' => absurd ht' (hn t'))
      qs_bindc; apply qs_getCtx; intro _ _
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
      intro hq
      rw [call_run_release]
      intro _ _
      obtain ⟨hc, hw2, hf, -⟩ := call_release hl hwi hw1
      refine qs_pure ⟨hc, hw2, ?_, fun _ hgq => call_unown_stk _ hl.released (hst hgq) rfl rfl⟩
      simp only [W2.fv]
      exact call_keep_flow hk (fun id hid => hf id (hwi.bindSz id hid)) rfl
  · exact qs_err_bind hm fun _ => by fr_tac

set_option maxHeartbeats 8000000 in
theorem goodK_variant (hCE : CtlE p n) : ∀ (l : Nat) (v : String) (bare : Bool) (args : List Expr),
    3 * wd (.variant l v bare args) < n + 2 →
    GoodAt p C (Check.chkKind (n + 1)) (.variant l v bare args) := by
  intro l v bare args _ s sc hw _ hwi hgs _ _ _
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  have hm := hwi.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hw
  obtain ⟨hw, hasg⟩ := hw
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_bind (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _)
    fun _ => fr_literalApart _ _ _) (qs_prog fun _ _ => ?_)
  refine qs_literalApart hm (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _) ?_
  unfold Check.chkVariant
  qs_bindc; apply qs_prog; intro _ _
  split
  · rename_i en vd _
    split
    · exact qs_err_bind hm fun _ => by fr_tac
    · dsimp only
      split
      · exact qs_err_bind hm fun _ => by fr_tac
      qs_bindc; apply qs_getCtx; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (vloop_ctl (vd := vd) (N := W2.fvs args) (Q := False) ?_ (fun _ _ => by fr_tac)
          hwi args _ s rfl
          (fun a ha _ _ hl1 hw1 => qs_mono (call_later_ctl (fr_chkExpr' n a) (hCE a) (call_mem_inW2 hw a ha)
            hw1 (hgsL.mem ha hl1.guards))
            fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3, False.elim⟩)
          (fun _ ha => call_mem_fv ha) (call_LR.refl p s) hwi (Keep.refl _ s) False.elim)
          fun r s1 ⟨hl, hw1, hk, _⟩ _ _ => ?_)
      · intro a acc s1 P hm1 h
        dsimp only
        refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
          (qs_mono h fun ai s2 h2 hm2 _ => ?_)
        refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono h2 fun _ s3 h3 hm3 _ => ?_)
        split
        · rename_i t ht
          refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
            (qs_mono (qs_expectTy (hm3.trans (hm2.trans hm1))) fun _ s4 ⟨hs4, hx⟩ _ _ => ?_)
          subst hs4
          refine qs_pure (h3 fun t' ht' => ?_)
          rw [ht] at ht'; cases ht'
          rcases hx with hx | hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · rw [CTy.of_hasErr] at hx; cases hx
          · exact .inr (.inr (.inl hx))
          · exact .inr (.inr (.inr hx))
        · rename_i hn
          exact qs_pure (h3 fun t' ht' => absurd ht' (hn t'))
      qs_bindc; apply qs_getCtx; intro _ _
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
      intro hq
      rw [call_run_release]
      intro _ _
      exact qs_pure rfl
  · exact qs_err_bind hm fun _ => by fr_tac


/-- The variant `en` declares `vd` in a W₂ program: its payload types are W₂ types. -/
theorem variant_payload {en : EnumDecl} {vd : VariantDecl} {v : String} (hw : FragW4R p)
    (h : Check.variantDecl p v = some (en, vd)) : ∀ t ∈ vd.payload, W2.tyW2 t = true := by
  obtain ⟨e, he, hfs⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨vd', hvd', hev⟩ := Option.map_eq_some_iff.mp hfs
  simp only [Prod.mk.injEq] at hev
  obtain ⟨rfl, rfl⟩ := hev
  intro t ht
  have := (fragR_enum hw _ he).2 _ (List.mem_of_find?_eq_some hvd') t ht
  cases t <;> simp_all [W2.payloadW2, W2.tyW2]

set_option maxHeartbeats 16000000 in
theorem simK_variant (hSE : SimE p C n) (hGE : GoodE p C n) (hCE : CtlE p n) (hFE : FrE p n) :
    ∀ (l : Nat) (v : String) (bare : Bool) (args : List Expr),
      3 * wd (.variant l v bare args) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.variant l v bare args) (n + 1 + 1 - 3 * wd (.variant l v bare args)) := by
  intro l v bare args hk s Γ cm mk hw hsyn hai hvis _ hgi hi hgh
  have hm := hi.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hw
  obtain ⟨hw, hasg⟩ := hw
  simp only [synOK] at hsyn
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_bind (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _)
    fun _ => fr_literalApart _ _ _) (qs_prog fun _ _ => ?_)
  refine qs_literalApart hm (fr_chkVariant _ (fr_chkExpr' n) _ _ _ _) ?_
  unfold Check.chkVariant
  qs_bindc; apply qs_prog; intro _ _
  split
  · rename_i en vd hvd
    have hp : s.prog = p := hi.prog
    rw [hp] at hvd
    split
    · exact qs_err_bind hm fun _ => by fr_tac
    rename_i hbare
    dsimp only
    split
    · exact qs_err_bind hm fun _ => by fr_tac
    rename_i harity
    have hlen : args.length = vd.payload.length := by
      refine Classical.byContradiction fun hne => harity ?_
      cases hp : vd.payload <;> cases ha : args <;> simp_all

    have htw : ∀ t ∈ vd.payload, W2.tyW2 t = true := variant_payload hi.frag hvd
    have hA : ∀ a ∈ args, call_ArgOK p C n s Γ mk a := fun a ha =>
      ⟨by have := wd_le_wdL _ ha; simp only [wd] at hk; omega, call_mem_inW2 hw a ha,
        call_mem_synOK hsyn a ha,
        hvis.sub (fun x hx => by simpa [W2.fv] using call_mem_fv ha x hx) (nd_mem ha),
        (hgh.nt (b := noGuardL args)).elim .inl fun h => .inr (call_mem_noGuard h a ha)⟩
    have hS0 : call_SInv p C cm mk s Γ (noGuardL args = true) s Γ [] {} [] :=
      ⟨call_LR.refl p s, hi, call_gle_refl Γ, by simp [W2.anyMd], call_ArrF.nil⟩
    qs_bindc; apply qs_getCtx; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (vloop_sim (vd := vd) (ng := noGuardL args = true)
        (gi := (hasGuardL args = true ∨ s.ctx.guards ≠ []) ∧
          s.ctx.clause ≠ none) ?_
        (fun _ _ => by fr_tac) hSE hGE
        hCE hFE hi hgh (by gng) (fun hg hc => ⟨.inr hg, hc⟩)
        (gn := hasGuardL args = true ∨ s.ctx.guards ≠ []) .inr
        (fun h => hgi.2.2.2 (by simpa [hasGuard] using h)) args _ s Γ [] vd.payload [] rfl rfl
        hlen.symm (List.all_eq_true.mpr htw) hA
        (argsIns_mem (by simpa [W4.argsIn] using hai))
        (fun a ha => by have := wd_le_wdL _ ha; simp only [wd]; omega)
        (fun h a ha => call_mem_noGuard h a ha) (asgsL_nil_mem hasg)
        (fun a ha hg hc => ⟨.inl (by
          cases h : hasGuardL args
          · rw [call_hasGuardL_mem h a ha] at hg; cases hg
          · rfl), hc⟩)
        (fun a ha hg => .inl (by
          cases h : hasGuardL args
          · rw [call_hasGuardL_mem h a ha] at hg; cases hg
          · rfl))
        (fun hg a ha => call_bfreeL_mem (hgi.2.1 hg).1 a ha) (fun hg => (hgi.2.1 hg).2)
        (fun hg a ha => by
          have h := hgi.2.2.1 hg
          simp only [Check.takesPayload, Check.takesPayload.go, takesPayload_goList, List.any_eq_false,
            Bool.not_eq_true] at h
          simpa [Check.takesPayload] using h a ha)
        hgi.1 hS0)
        fun r s1 ⟨hl, hw1, Γ', arr, dead, aos, hch, hd, harr⟩ _ _ => ?_)
    · intro a acc s1 P hm1 h
      dsimp only
      refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
        (qs_mono h fun ai s2 h2 hm2 _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono h2 fun _ s3 h3 hm3 _ => ?_)
      split
      · rename_i t ht
        refine qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
          (qs_mono (qs_expectTy (hm3.trans (hm2.trans hm1))) fun _ s4 ⟨hs4, hx⟩ _ _ => ?_)
        subst hs4
        refine qs_pure (h3 fun t' ht' => ?_)
        rw [ht] at ht'; cases ht'
        rcases hx with hx | hx | hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · rw [CTy.of_hasErr] at hx; cases hx
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr hx))
      · rename_i hn
        exact qs_pure (h3 fun t' ht' => absurd ht' (hn t'))

    qs_bindc; apply qs_getCtx; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
    intro hq
    rw [call_run_release]
    intro _ _
    obtain ⟨hc, hw2, hf, hor⟩ := call_release hl hi.winv hw1
    have hbare' : (bare && !vd.payload.isEmpty) = false := by simpa using hbare
    have hoS : W2.chk p C Γ (.variant l v bare args) =
        some ⟨if dead then .never else .enum en.name, Γ', arr, []⟩ := by
      simp [W2.chk, hvd, hbare', hlen, hch]
    refine qs_pure ⟨_, hoS, ⟨hc, hw2, fun hn => ?_, harr.eff, fun r' hr t hn hw hG => ?_, harr.pend,
      harr.crossOk, harr.selfOk, harr.cause, harr.escEff, harr.afT,
      fun r' hr t hn hw => CrossAb.ext (a := s1) (AbExt.of_eq rfl) ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl
        (harr.abX r' hr t hn hw)⟩,
      fun h => by simpa [noGuard] using harr.arrOk (by simpa [noGuard] using h)⟩
    · have hd0 : dead = false := by cases dead <;> simp_all
      obtain ⟨c1, c2⟩ := hd hd0
      simp only [hd0, Bool.false_eq_true, ite_false]
      refine ⟨?_, by rw [call_unown_dead]; exact c2, rfl, ⟨rfl, by simp⟩, PhiVal.of_notRef rfl⟩
      exact corr_G (G := Guarded s1) (fun _ h => h)
        (corr_flow_bound (CorrN.X_mono_loc (fun k hk hd => Or.inr (DeadH.keepAt
            (DeadH.seqLocals (s := s1) rfl hd)
            (fun j hj => by rw [← hor k (hi.winv.bindSz k hk)] at hj; exact hj)
            fun j _ hj => by rw [call_unown_get, hj]; simp))
            (corr_ctx (s := s1) rfl rfl rfl c1)) (fun id hid => hf id (hi.winv.bindSz id hid))
          (fun id hid j h => by rw [← hor id (hi.winv.bindSz id hid)] at h; exact h)
          fun _ _ h => h.lose fun j hj => by
            rw [call_unown_get] at hj; split at hj
            · cases hj
            · exact hj)
    · obtain ⟨F, hF, hd, hcF⟩ := harr.ab r' hr t hn hw hG
      exact ⟨F, hF, hd, RecRel.of_ctx (s := s1) rfl rfl rfl hcF⟩
  · exact qs_err_bind hm fun _ => by fr_tac

end

end KW.Refine
