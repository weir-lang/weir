/-
The frame-ownership statement's operands, performs, calls, variant literals and by-value matches
(`FrAt`, decision 2482): an operand's run and its `hold` (a fresh pending node) keep the frame
node owned, `release` unowns only the operands pushed, a call's or perform's abort point records
what `qs_pointCheck_fr` says; a match arm declares and ends fresh locals around its body, the arms'
flows are joined (`SeqMerge` ANDs them).
-/
module

public import KW.Refine.FrCases
public import KW.Refine.SimCallCase2
public import KW.Refine.SimVariant
public import KW.Refine.SimMatch

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy Flow)

section
variable {p : Program} {n : Nat}

/-- A pending operand's `hold` adds a fresh node (decision 2482). -/
theorem FrLive.hold {s s' : St} (hw : WInv p s) (hl : call_LR p s s')
    (hf : ∀ id, id < s.ctx.locals.size → s'.flow.get id = s.flow.get id)
    (ha : s'.aborted = s.aborted) : FrLive s → FrLive s' :=
  FrLive.of_eq hl.frame (fun fr hfr => hf fr (frame_lt hw hfr)) ha

/-! ## Operands -/

set_option maxHeartbeats 2000000 in
/-- The operand loop keeps the frame node owned (decision 2482). -/
theorem fr_loop {extra : List String} {s0 : St} :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
      (s : St), acc.2.2.2.2 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ (FrLive s1 → FrLive s2)) →
      call_LR p s0 s → WInv p s → (FrLive s0 → FrLive s) →
      QS (forIn xs acc (call_body n extra)) s fun _ s' => call_LR p s0 s' ∧ WInv p s' ∧
        (FrLive s0 → FrLive s') := by
  intro xs
  induction xs with
  | nil =>
    intro acc s _ _ hl hw hc
    exact qs_pure ⟨hl, hw, hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hw hc
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (hstep a List.mem_cons_self _ s hl hw) fun i s2 ⟨hc2, hw2, hf2⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_hold hw2)
      fun _ s3 ⟨hl3, hw3, hf3, _, ha3, _⟩ _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    exact qs_mono (ih (acc.1.join i.eff, acc.2.1 ++ [i.ty],
        acc.2.2.1 ++ [i.owner].map (fun _ => i.origins), acc.2.2.2.1 ++ [i.owner],
        List.drop 1 acc.2.2.2.2)
      s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hl23 hw3
      fun h => FrLive.hold hw2 hl3 hf3 ha3 (hf2 (hc h)))
      fun _ _ h => h

/-- An operand under `withLater` from a state the pending operands extend (decision 2482). -/
theorem fr_step (hc : CtlE p n) (hE : FrE p n) {args : List Expr}
    (hargs : codesS1 args = true) {s0 : St} (hgs : GSynL s0 args) :
    ∀ a ∈ args, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
      QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
        Ctl p s1 s2 ∧ WInv p s2 ∧ (FrLive s1 → FrLive s2) :=
  fun a ha _ _ hl1 hw1 => qs_mono (qs_and
    (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha) hw1 (hgs.mem ha hl1.guards))
    (fr_later (fr_chkExpr' n a) (hE a) (call_mem_inW2 hargs a ha) hw1 (hgs.mem ha hl1.guards)))
    fun _ _ ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, h4⟩

/-- Operands at fuel `n + 1` (decision 2482). -/
theorem frA_succ (hc : CtlE p n) (hE : FrE p n) : FrA p (n + 1) := by
  intro ts args extra line s hargs hw hgs
  refine qs_chkArgs hw.mutFree.footing ?_
  split
  · exact qs_err_bind hw.mute fun _ => fr_call_tail n args extra line
  refine call_qs_tail hw (qs_mono (fr_loop args _ s rfl (fr_step hc hE hargs hgs)
    (call_LR.refl p s) hw id)
    fun r s1 ⟨hl, hw1, hf1⟩ => ⟨hl, hw1, fun s' _ _ hf ha hctx _ _ _ _ h =>
      FrLive.of_eq (by rw [hctx])
        (fun fr hfr => hf fr (frame_lt hw (hl.frame.symm.trans hfr))) ha (hf1 h)⟩)

/-! ## Performs and calls -/

set_option maxHeartbeats 4000000 in
/-- `perform c.op(args)`: the operands, then the abort point (decision 2482). -/
theorem frK_perform (hCA : CtlA p n) (hA : FrA p n) (hCB : CtlB p n) (hB : FrB p n) (l : Nat)
    (c op : String) (args : List Expr) : FrAt p (Check.chkKind (n + 1)) (.perform l c op args) := by
  intro s hin hw hgs
  have hm := hw.mute
  have hin' : codesS1 args = true := by simp only [codeS1, Bool.and_eq_true] at hin; exact hin.1
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  qs_bindc
  apply qs_lookup
  intro _ _
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  have hprog : Check.usesMut s.prog = false := hw.prog ▸ hw.mutFree.prog
  simp only [Check.opsFooting_free hprog, Check.keptOperands_free hprog, Check.performOperands_free hprog, Check.performDeps_free hprog, Check.performTy_free hprog, Check.entryEnds_free hprog, pure_bind]
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (hCA _ args _ l s hin' hw hgsL)
    (hA _ args _ l s hin' hw hgsL)) fun x s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ hm2 _ => ?_)
  rw [hw.mute] at hm2
  qs_bindc
  qs_noopc
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_forIn_id (fun _ => True)
    (fun a b => by fr_tac) _ s2 hm2 fun a _ s3 hm3 => ?_) fun _ s3 ⟨hs3, _⟩ _ _ => ?_)
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy_eq hm3)
      fun _ s4 h4 _ _ => qs_pure ⟨h4, rfl, trivial⟩)
  subst hs3
  qs_bindc
  qs_noopc
  intro _ _
  qs_bindc
  refine qs_noopJ (noopJ_entryCheck _ _ _) fun s4' hj => ?_
  intro _ _
  have hw4 := hw2.of_sameJ hj.sameJ
  qs_bindc
  qs_noopc
  intro _ _
  exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_ctl hCB hw4)
    (qs_pointCheck_fr hCB hB hw4)) fun _ s5 ⟨⟨_, hw5, _⟩, hf5⟩ _ _ => qs_bind' (by fr_tac)
      (fun _ => by fr_tac) (qs_noop (noop_handedConflict _ _ _ _) fun _ _ => qs_loanResult_any
      fun _ _ h6 => qs_pure fun h => (LoanRes.of_any h6).1.frLive hw5
        (hf5 (FrLive.sameJ hj.sameJ (hf2 h)))))

set_option maxHeartbeats 4000000 in
/-- `f(args)`: the operands, then the abort point (decision 2482). -/
theorem frK_call (hCA : CtlA p n) (hA : FrA p n) (hCB : CtlB p n) (hB : FrB p n) (l : Nat)
    (f : String) (ts : List (Ty × Nat)) (caps : List String) (args : List Expr) :
    FrAt p (Check.chkKind (n + 1)) (.call l f ts caps args) := by
  intro s hin hw hgs
  have hm := hw.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin
  obtain ⟨⟨rfl, hin'⟩, -⟩ := hin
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
  rename_i fd _
  rw [Check.resolveCapsG_free (hw.prog ▸ hw.mutFree.prog)]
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
  have hgsL : GSynL s1 args := hgs.subL rfl (by gpart) (by gpart)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (hCA _ args _ l s1 hin' hw hgsL)
    (hA _ args _ l s1 hin' hw hgsL)) fun x s2 ⟨⟨hc2, hw2, _⟩, hf2⟩ hm2 _ => ?_)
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
  exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_ctl hCB hw4)
    (qs_pointCheck_fr hCB hB hw4)) fun _ s5 ⟨⟨_, hw5, _⟩, hf5⟩ _ _ => qs_bind' (by fr_tac)
      (fun _ => by fr_tac) (qs_noop (noop_handedConflict _ _ _ _) fun _ _ => qs_loanResult_any
      fun _ _ h6 => qs_pure fun h => (LoanRes.of_any h6).1.frLive hw5
        (hf5 (FrLive.sameJ hj.sameJ (FrLive.same hs3 (hf2 h))))))

/-! ## Variant literals -/

set_option maxHeartbeats 2000000 in
/-- `chkVariant`'s operand loop keeps the frame node owned (decision 2482). -/
theorem fr_vloop {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {s0 : St} :
    ∀ (xs : List Expr) (acc : VAcc) (s : St), acc.2.2.1 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ (FrLive s1 → FrLive s2)) →
      call_LR p s0 s → WInv p s → (FrLive s0 → FrLive s) →
      QS (forIn xs acc B) s fun _ s' => call_LR p s0 s' ∧ WInv p s' ∧ (FrLive s0 → FrLive s') := by
  intro xs
  induction xs with
  | nil =>
    intro acc s _ _ hl hw hc
    exact qs_pure ⟨hl, hw, hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hw hc
    rw [List.forIn_cons]
    refine qs_bind' (hBfr a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn hBfr
    refine hB a acc s _ hw.mute (qs_mono (hstep a List.mem_cons_self _ s hl hw)
      fun i s2 ⟨hc2, hw2, hf2⟩ => qs_mono (call_qs_hold hw2)
        fun _ s3 ⟨hl3, hw3, hf3, _, ha3, _⟩ _ => ?_)
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    exact qs_mono (ih _ s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
      hl23 hw3 fun h => FrLive.hold hw2 hl3 hf3 ha3 (hf2 (hc h))) fun _ _ h => h

set_option maxHeartbeats 8000000 in
/-- `V(args)`: the operands, then `release` (decision 2482). -/
theorem frK_variant (hc : CtlE p n) (hE : FrE p n) (l : Nat) (v : String) (bare : Bool)
    (args : List Expr) : FrAt p (Check.chkKind (n + 1)) (.variant l v bare args) := by
  intro s hin hwi hgs
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  have hm := hwi.mute
  have hin' : codesS1 args = true := by simp only [codeS1, Bool.and_eq_true] at hin; exact hin.1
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
        (qs_mono (fr_vloop (vd := vd) ?_ (fun _ _ => by fr_tac) args _ s rfl
          (fr_step hc hE hin' hgsL) (call_LR.refl p s) hwi id)
          fun r s1 ⟨hl, hw1, hf1⟩ _ _ => ?_)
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
      obtain ⟨-, -, hf, -⟩ := call_release hl hwi hw1
      exact qs_pure fun h => FrLive.of_eq (s := s1) rfl
        (fun fr hfr => hf fr (frame_lt hwi (hl.frame.symm.trans hfr))) rfl (hf1 h)
  · exact qs_err_bind hm fun _ => by fr_tac

/-! ## `match x { pats => bodies }` by value -/

set_option maxHeartbeats 8000000 in
/-- `match x { pats => bodies }` by value: the scrutinee, then the arms joined (decision 2482). -/
theorem frK_match (hCE : CtlE p n) (hE : FrE p n) (hCB : CtlB p n) (hB : FrB p n) (l : Nat)
    (x : Expr) (pats : List Pat) (bodies : List Expr) :
    FrAt p (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro s hw hwi hgs
  simp only [codeS1, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hlen, hwx⟩, hwbs⟩, -⟩ := hw
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  have hgx : GSyn s x := hgs.sub rfl (by gpart) (by gpart)
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hwi.prog ▸ hwi.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (hCE x s (w2T hwx) hwi hgx)
      (hE x s hwx hwi hgx)) fun ix s1 ⟨⟨hc1, hw1, _⟩, hf1⟩ => ?_))
  intro _ _
  dsimp only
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
        (fun _ r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st ∧
          LoopFr s2 r st)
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
        (step_frame (C := ({} : W2.Cert)) hCB hw2 (w2T hwb) (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hI)
        (step_fr hCB hB hw2 hwb (match_gsyn_body hgs hc12 hbm) hI.pre hF))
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
