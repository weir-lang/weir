/-
The no-stale-name lemma's operands, performs, calls, variant literals and by-value matches
(decision 1722): an operand checked under `withLater` and the pending operands after it keep a
local of a dead frame node (`call_LR` with `StaleK`); a match arm's binders do not shadow a name its
body names free (`DeadSt.declsSt`).
-/
module

public import KW.Refine.NStCases
public import KW.Refine.ConsSCall

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy)

/-! ## Moving a local of a dead frame node -/

theorem DeadSt.callLR {p : Program} {s s' : St} {x : String} {id f : Nat} (hl : call_LR p s s')
    (hst : StaleK s s') (h : DeadSt s x id f) : DeadSt s' x id f :=
  DeadSt.of (s := s) (by unfold binds; rw [hl.scopes]) hl.frame hl.locals
    (hst f id h.2.2.1 h.2.2.2.2.2.2.1) h

theorem NoStale.callLR {p : Program} {s s' : St} {N : List String} (hl : call_LR p s s')
    (hst : StaleK s s') (h : NoStale s' N) : NoStale s N :=
  fun x hx id f hd => h x hx id f (hd.callLR hl hst)

/-- `hold` keeps what older locals' origins hold of the dead frame node. -/
theorem nst_hold_stk {p : Program} {t : CTy} {os : List Nat} {line : Nat} {s s' : St}
    (hw : WInv p s) (h1 : t.plain = false → s' = call_holdSt s t os line)
    (h2 : t.plain = true → s' = s) : StaleK s s' := by
  cases ht : t.plain
  · rw [h1 ht]; exact call_hold_stk t os line hw
  · rw [h2 ht]; exact StaleK.refl s

/-- An operand of operands that assign nothing assigns nothing. -/
theorem nst_asgs_mem {a : Expr} : ∀ {es : List Expr}, asgsL es = [] → a ∈ es → asgs a = []
  | [], _, hm => nomatch hm
  | _ :: _, h, hm => by
    simp only [asgsL, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact nst_asgs_mem h.2 hm

/-- `withLater` changes only the context's liveness names. -/
theorem DeadSt.rl {s : St} {xs : List String} {x : String} {id f : Nat} (h : DeadSt s x id f) :
    DeadSt (call_rl s xs) x id f :=
  DeadSt.of (s := s) rfl rfl ⟨Nat.le_refl _, fun _ _ h => h⟩ (fun h => h) h

/-- A match arm's binders of other names keep a local of a dead frame node. -/
theorem DeadSt.declsSt {o : Check.Owner} : ∀ {ds : List MDecl} {a : St} {y : String} {id f : Nat},
    (∀ d ∈ ds, y ≠ d.1) → DeadSt a y id f → DeadSt (declsSt o ds a) y id f
  | [], _, _, _, _, _, h => h
  | d :: ds, a, _, _, _, hy, h =>
    DeadSt.declsSt (ds := ds) (a := KW.Refine.seqDecl a d.1 d.2.1 d.2.2.1 d.2.2.2 o)
      (fun d' hd' => hy d' (List.mem_cons_of_mem _ hd')) (h.seqDecl (hy d List.mem_cons_self))

section
variable {p : Program} {n : Nat}

/-- An operand checked under `withLater`. -/
theorem nst_later {run : Expr → Check.M Check.Info} {e : Expr} (hfr : Fr (run e))
    (h : NStAt p run e) {names : List String} {s : St} (hp : HEffs p) (h1 : codeS1 e = true)
    (ha : asgs e = []) (h2 : WInv p s) (hq : GuardsQ s) (hg : GSyn s e) :
    QS (Check.withLater names (run e)) s fun _ _ => NoStale s (W2.fv e) :=
  call_qs_withLater hfr (qs_mono (h _ hp h1 ha (call_winv_rl h2) (hq.ctl (call_ctl_to (p := p))) (hg.mv rfl))
    fun _ _ hn y hy id f hd => hn y hy id f hd.rl)

/-! ## Operands -/

set_option maxHeartbeats 2000000 in
/-- The operand loop: no operand checked so far names a local of a dead frame node. -/
theorem nst_loop {extra : List String} {s0 : St} {L : List String} :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
      (s : St), acc.2.2.2.2 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → StaleK s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ StaleK s1 s2 ∧ WInv p s2 ∧ NoStale s0 (W2.fv a)) →
      call_LR p s0 s → StaleK s0 s → WInv p s → NoStale s0 L →
      QS (forIn xs acc (call_body n extra)) s fun _ s' => call_LR p s0 s' ∧ StaleK s0 s' ∧
        WInv p s' ∧ NoStale s0 (L ++ W2.fvs xs) := by
  intro xs
  induction xs generalizing L with
  | nil =>
    intro acc s _ _ hl hst hw hc
    exact qs_pure ⟨hl, hst, hw, by simpa [W2.fvs] using hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hst hw hc
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (hstep a List.mem_cons_self _ s hl hst hw)
        fun i s2 ⟨hc2, hst2, hw2, hca⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_hold hw2)
      fun _ s3 ⟨hl3, hw3, _, _, _, hh1, hh2⟩ _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    have hl2 : call_LR p s0 s2 := hl.trans (call_LR.of_ctl hc2)
    have hl23 : call_LR p s0 s3 := hl2.trans hl3
    have hst3 : StaleK s0 s3 := (hst.transLR hl hst2).transLR hl2 (nst_hold_stk hw2 hh1 hh2)
    refine qs_mono (ih (L := L ++ W2.fv a) (acc.1.join i.eff, acc.2.1 ++ [i.ty],
        acc.2.2.1 ++ [i.origins], acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2)
      s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hl23 hst3 hw3
      (hc.append hca))
      fun r s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by simpa [W2.fvs, List.append_assoc] using h4⟩

/-- An operand under `withLater` from a state the pending operands extend. -/
theorem nst_step (hc : CtlE p n) (hE : NStE p n) {args : List Expr} (hp : HEffs p)
    (hfuel : 3 * wdL args + 1 < n + 1) (hargs : codesS1 args = true) (hA : asgsL args = [])
    {s0 : St} (hq : GuardsQ s0) (hgs : GSynL s0 args) :
    ∀ a ∈ args, ∀ nm s1, call_LR p s0 s1 → StaleK s0 s1 → WInv p s1 →
      QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
        Ctl p s1 s2 ∧ StaleK s1 s2 ∧ WInv p s2 ∧ NoStale s0 (W2.fv a) :=
  fun a ha _ s1 hl1 hst1 hw1 =>
  have hq1 : GuardsQ s1 := fun g hg => hq g (hl1.guards ▸ hg)
  qs_mono (qs_and
    (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha) hw1 (hgs.mem ha hl1.guards))
    (nst_later (fr_chkExpr' n a) (hE a (by have := wd_le_wdL _ ha; omega)) hp
      (call_mem_inW2 hargs a ha) (nst_asgs_mem hA ha) hw1 hq1 (hgs.mem ha hl1.guards)))
    fun _ _ ⟨⟨h1, h2, _, h3⟩, h4⟩ => ⟨h1, h3 (nst_asgs_mem hA ha) hq1, h2, h4.callLR hl1 hst1⟩

theorem nstA_succ (hc : CtlE p n) (hE : NStE p n) : NStA p (n + 1) := by
  intro ts args extra line s hp hfuel hargs hA hw hq hgs
  refine qs_chkArgs hw.mutFree.footing ?_
  split
  · exact qs_err_bind hw.mute fun _ => fr_call_tail n args extra line
  refine call_qs_tail hw (qs_mono (nst_loop (L := []) args _ s rfl
    (nst_step hc hE hp hfuel hargs hA hq hgs) (call_LR.refl p s) (StaleK.refl s) hw (NoStale.nil _))
    fun r s1 ⟨hl, _, hw1, hcv⟩ => ⟨hl, hw1, fun s' _ _ _ _ _ _ _ _ _ => by simpa using hcv⟩)

/-! ## Performs and calls -/

set_option maxHeartbeats 4000000 in
theorem nstK_perform (hA : NStA p n) :
    ∀ l c op args, 3 * wd (.perform l c op args) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.perform l c op args) := by
  intro l c op args hd s hp hin ha hw hq hgs
  have hm := hw.mute
  simp only [codeS1, Bool.and_eq_true] at hin
  have hin' : codesS1 args = true := hin.1
  have hA' : asgsL args = [] := by simpa [asgs] using ha
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd_perform] at hd; omega
  have hfv : W2.fv (.perform l c op args) = W2.fvs args := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_lookup; intro _ _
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
  simp only [Check.opsFooting_free hprog, Check.keptOperands_free hprog, pure_bind]
  exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hA _ args _ l s hp hd' hin' hA' hw hq (hgs.subL rfl (by gpart) (by gpart)))
      fun _ _ hnx _ _ => nst_const hnx)

set_option maxHeartbeats 4000000 in
theorem nstK_call (hA : NStA p n) :
    ∀ l f ts caps args, 3 * wd (.call l f ts caps args) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.call l f ts caps args) := by
  intro l f ts caps args hd s hp hin ha hw hq hgs
  have hm := hw.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin
  obtain ⟨⟨rfl, hin'⟩, hA'⟩ := hin
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd] at hd; omega
  have hfv : W2.fv (.call l f [] caps args) = W2.fvs args := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; qs_noopc; intro _ _
  split
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  split
  case h_2 => exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rw [Check.resolveCapsG_free (hw.prog ▸ hw.mutFree.prog)]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_resolveCaps hm)
    fun r s1 ⟨hs1, got, hr, _, _⟩ _ _ => ?_)
  subst hs1 hr
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_matchCapParams hm)
    fun ok s1 ⟨hs1, hok, _, _⟩ _ _ => ?_)
  subst hs1 hok
  have hprog : Check.usesMut s1.prog = false := hw.prog ▸ hw.mutFree.prog
  simp only [Check.callFooting_free hprog, Check.keptOperands_free hprog, Check.callStores_free hprog,
    Check.callInst_free hprog, CTy.subst_nil, pure_bind]
  exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hA _ args _ l _ hp hd' hin' hA' hw hq (hgs.subL rfl (by gpart) (by gpart)))
      fun _ _ hnx _ _ => nst_const hnx)

/-! ## Variant literals -/

set_option maxHeartbeats 2000000 in
/-- `chkVariant`'s operand loop: no operand checked so far names a local of a dead frame node. -/
theorem nsvloop {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {s0 : St} {L : List String} :
    ∀ (xs : List Expr) (acc : VAcc) (s : St), acc.2.2.1 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → StaleK s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun _ s2 =>
          Ctl p s1 s2 ∧ StaleK s1 s2 ∧ WInv p s2 ∧ NoStale s0 (W2.fv a)) →
      call_LR p s0 s → StaleK s0 s → WInv p s → NoStale s0 L →
      QS (forIn xs acc B) s fun _ s' => call_LR p s0 s' ∧ StaleK s0 s' ∧ WInv p s' ∧
        NoStale s0 (L ++ W2.fvs xs) := by
  intro xs
  induction xs generalizing L with
  | nil =>
    intro acc s _ _ hl hst hw hc
    exact qs_pure ⟨hl, hst, hw, by simpa [W2.fvs] using hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hst hw hc
    rw [List.forIn_cons]
    refine qs_bind' (hBfr a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn hBfr
    refine hB a acc s _ hw.mute (qs_mono (hstep a List.mem_cons_self _ s hl hst hw)
      fun i s2 ⟨hc2, hst2, hw2, hca⟩ => qs_mono (call_qs_hold hw2)
        fun _ s3 ⟨hl3, hw3, _, _, _, hh1, hh2⟩ _ => ?_)
    intro _ _
    dsimp only
    have hl2 : call_LR p s0 s2 := hl.trans (call_LR.of_ctl hc2)
    have hl23 : call_LR p s0 s3 := hl2.trans hl3
    have hst3 : StaleK s0 s3 := (hst.transLR hl hst2).transLR hl2 (nst_hold_stk hw2 hh1 hh2)
    refine qs_mono (ih (L := L ++ W2.fv a) _ s3 (by simp [hacc])
      (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hl23 hst3 hw3 (hc.append hca))
      fun r s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by simpa [W2.fvs, List.append_assoc] using h4⟩

set_option maxHeartbeats 8000000 in
theorem nstK_variant (hc : CtlE p n) (hE : NStE p n) (l : Nat) (v : String) (bare : Bool)
    (args : List Expr) (hd : 3 * wd (.variant l v bare args) < n + 2) :
    NStAt p (Check.chkKind (n + 1)) (.variant l v bare args) := by
  intro s hp hin ha hw hq hgs
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  have hm := hw.mute
  simp only [codeS1, Bool.and_eq_true] at hin
  have hin' : codesS1 args = true := hin.1
  have hA' : asgsL args = [] := by simpa [asgs] using ha
  have hd' : 3 * wdL args + 1 < n + 1 := by simp only [wd] at hd; omega
  have hfv : W2.fv (.variant l v bare args) = W2.fvs args := by simp [W2.fv]
  rw [hfv]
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
        (qs_mono (nsvloop (vd := vd) (L := []) ?_ (fun _ _ => by fr_tac)
          args _ s rfl (nst_step hc hE hp hd' hin' hA' hq hgsL) (call_LR.refl p s) (StaleK.refl s) hw
          (NoStale.nil _))
          fun r s1 ⟨_, _, _, hcv⟩ _ _ => nst_const (by simpa using hcv))
      intro a acc s1 P hm1 h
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
  · exact qs_err_bind hm fun _ => by fr_tac

/-! ## `match x { pats => bodies }` by value -/

/-- The names one arm names free: its body's, those its binders (`_` binds nothing) shadow
filtered out. -/
def narmFv (pb : Pat × Expr) : List String :=
  (W2.fv pb.2).filter (fun y => y == "_" || !pb.1.binders.any (·.1 == y))

theorem armsFv_zip : ∀ (pats : List Pat) (bodies : List Expr),
    W2.armsFv pats bodies = (pats.zip bodies).flatMap narmFv
  | [], bs => by cases bs <;> simp [W2.armsFv]
  | _ :: _, [] => by simp [W2.armsFv]
  | pat :: pats, body :: bodies => by
    simp only [W2.armsFv, List.zip_cons_cons, List.flatMap_cons, armsFv_zip pats bodies, narmFv]

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop: the arm's body names no local of a dead frame node its binders do
not shadow, whatever its binder mode (`ArmB`). -/
theorem nstep_armB (hB : NStB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {bw : Option Bool} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List String}
    {D : Option VariantDecl → St → List MDecl} (hA : ArmB sty en? bw nu sOs sOwner pat D)
    (hp : HEffs p) (hw2 : WInv p s2) (hgb : GSyn s2 body) (hq : GuardsQ s2) (hc2 : Ctl p s s2)
    (hst2 : StaleK s s2) (hwb : codeS1 body = true) (ha : asgs body = []) (hkb : 3 * wd body + 1 < n)
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) (hcov : NoStale s L) :
    QS (do
      let vd? ← Check.matchArmPat sty en? bw nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧ NoStale s (L ++ narmFv (pat, body)) := by
  obtain ⟨-, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      StaleK s2 (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, hjf, hc, hw, -, -⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, fun _ _ _ _ h => h⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw,
        fun fr id hf hid h => ⟨h.1, (hK jf hjf fr id hf hid h).2⟩⟩
  obtain ⟨hmst, hca, hwa, hsa⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hA.armPat _ hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  change QS _ (seqReset st s2.flow) _
  have hga : GSyn (seqReset st s2.flow) body := hgb.ctl hca
  have hqa : GuardsQ (seqReset st s2.flow) := hq.ctl hca
  generalize seqReset st s2.flow = a at hca hwa hga hsa hqa ⊢
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => by fr_tac)
    (qs_mono (hA.binders _ a hm (hwa.prog ▸ hwa.mutFree.prog)) fun ids s1 ⟨hs1, _, _⟩ _ _ => ?_)
  have hnm := hA.names vd? a
  generalize D vd? a = ds at *
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx := by
    rw [hs1, binds_withScopes_cons]; rfl
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1, hbD]) (declsSt_winv sOwner ds a hwa)
      (GStack.arm hwa.stack sOwner ds)
  have hgb1 : GSyn s1 body := hga.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1)
  have hq1 : GuardsQ s1 := fun g hg => hqa g (by
    rw [hs1] at hg; rw [← (declsSt_misc sOwner ds a).2.2.2.2]; exact hg)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB body hkb s1 hp hwb ha hw1 hq1 hgb1) fun bi _ hnb _ _ => ?_)
  have hcv : NoStale s (L ++ narmFv (pat, body)) := by
    refine hcov.append fun y hy id f hd => ?_
    obtain ⟨hy, hfu⟩ := List.mem_filter.mp hy
    have hyd : ∀ d ∈ ds, y ≠ d.1 := by
      intro d hd e
      have hdm : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
      rw [hnm] at hdm
      obtain ⟨hb, hb_⟩ := List.mem_filter.mp hdm
      obtain ⟨b, hbm, hbe⟩ := List.mem_map.mp hb
      have hy_ : y ≠ "_" := by rw [e]; simpa using hb_
      have hany : pat.binders.any (·.1 == y) = true :=
        List.any_eq_true.mpr ⟨b, hbm, by simp [hbe, e]⟩
      simp [hany, hy_] at hfu
    have hda : DeadSt (declsSt sOwner ds a) y id f :=
      ((hd.stk (hc2.trans hca) (hst2.trans hc2 hsa)).declsSt hyd)
    exact hnb y hy id f (DeadSt.of (s := declsSt sOwner ds a) (by rw [hb1, hbD])
      (by rw [hs1]; rfl) (by rw [hs1]; exact ⟨Nat.le_refl _, fun _ _ h => h⟩)
      (fun h => by rw [hs1]; exact h) hda)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  exact qs_pure ⟨_, rfl, hcv⟩

/-- One step of the arm loop: the arm's body names no local of a dead frame node its binders do
not shadow. -/
theorem nstep_arm (hB : NStB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List String} (hp : HEffs p) (hw2 : WInv p s2) (hgb : GSyn s2 body) (hq : GuardsQ s2)
    (hc2 : Ctl p s s2)
    (hst2 : StaleK s s2) (hwb : codeS1 body = true) (ha : asgs body = []) (hkb : 3 * wd body + 1 < n)
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) (hcov : NoStale s L) :
    QS (do
      let vd? ← Check.matchArmPat sty en? none nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧ NoStale s (L ++ narmFv (pat, body)) :=
  nstep_armB hB armB_none hp hw2 hgb hq hc2 hst2 hwb ha hkb hI hK hcov

set_option maxHeartbeats 8000000 in
theorem nstK_match_arms (hCE : CtlE p n) (hE : NStE p n) (hCB : CtlB p n) (hB : NStB p n)
    (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr)
    (hd : 3 * wd (.match_ l none x pats bodies) < n + 2) :
    NStAt p (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro s hp hw ha hwi hq hgs
  have hkx : 3 * wd x < n := by
    simp only [wd] at hd; have := Nat.le_max_left (wd x) (wdL bodies); omega
  simp only [codeS1, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hlen, hwx⟩, hwbs⟩, -⟩ := hw
  simp only [asgs, List.append_eq_nil_iff] at ha
  obtain ⟨hax, habs⟩ := ha
  have hfv : W2.fv (.match_ l none x pats bodies) = W2.fv x ++ (pats.zip bodies).flatMap narmFv := by
    rw [← armsFv_zip]; simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  have hgx : GSyn s x := hgs.sub rfl (by gpart) (by gpart)
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hwi.prog ▸ hwi.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (hCE x s (w2T hwx) hwi hgx)
      (hE x hkx s hp hwx hax hwi hq hgx)) fun ix s1 ⟨⟨hc1, hw1, _, hst1⟩, hnx⟩ => ?_))
  intro _ _
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  have hst12 : StaleK s s2 := (hst1 hax hq).trans hc1 (by
    rw [hs2]; split
    · exact seq_stk_dead _
    · exact StaleK.refl _)
  split
  · rename_i hemp
    have hp' : pats = [] := List.isEmpty_iff.mp hemp
    subst hp'
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using hnx)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st ∧
          LoopK s2 r st ∧ NoStale s (W2.fv x ++ done.flatMap narmFv))
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, (fun _ h => by cases h),
          by simpa using hnx⟩)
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
      (step_frame (C := ({} : W2.Cert)) hCB hw2 (w2T hwb) hgb
        (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hF)
      (qs_and (step_stk hCB hw2 (w2T hwb) hab hgb (hq.ctl hc12) hF.pre hK)
        (nstep_arm hB hp hw2 hgb (hq.ctl hc12) hc12 hst12 hwb hab (wd_match_body hbm hd) hF hK hC)))
      fun r st' ⟨⟨b', hr, hF'⟩, ⟨b2, hr2, hK'⟩, ⟨b3, hr3, hC'⟩⟩ => ⟨b', hr, hF', ?_⟩
    subst hr
    cases hr2
    cases hr3
    exact ⟨hK', by simpa [List.flatMap_append, List.append_assoc] using hC'⟩

end

end KW.Refine
