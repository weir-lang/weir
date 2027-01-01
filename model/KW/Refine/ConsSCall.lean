/-
The S covering lemma's operands, performs, calls, variant literals and by-value matches: a
perform at a suspending kind of its capability's signature takes an S edge to its level; a call
takes one to the level of each capability it is given by an op the capability serves at a
suspending kind and the callee's `pauses` name (`callEff`); operands and arms join their effects.
-/
module

public import KW.Refine.ConsSCases
public import KW.Refine.SimWithFacts

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy)

section
variable {p : Program} {K : List (Check.Inst × Summary)} {n : Nat}

/-! ## Effects with an S edge -/

theorem kindEdges_s {k : Kind} (h : W2.kindS k = true) : (Check.kindEdges k).s = true := by
  cases k <;> simp_all [W2.kindS, Check.kindEdges]

/-- `kindConforms` keeps a suspending clause kind's bound suspending. -/
theorem kindS_of_conforms {bk k : Kind} (hc : Check.kindConforms bk k = true) (hk : W2.kindS k = true) :
    W2.kindS bk = true := by
  revert hc hk; cases bk <;> cases k <;> simp [Check.kindConforms, W2.kindS]

/-- A perform of `op`, at a suspending kind of `ci`'s signature, suspends through `ci` (`fixed`). -/
theorem scov_perform_here {ci : CapInfo} {op : String} {d : Kind} {here : Eff}
    (hs : here.susp = if (Check.kindEdges ((ci.sig.kinds.lookup op).getD d)).s then [(ci.level, none)] else [])
    (hw : here.whyS = if (Check.kindEdges ((ci.sig.kinds.lookup op).getD d)).s
      then [(ci.level, [.fixed])] else []) :
    (ci.sig.kinds.lookup op).any W2.kindS = true → Cause.fixed ∈ here.suspWhy (· == ci.level) := by
  intro h
  cases hl : ci.sig.kinds.lookup op with
  | none => rw [hl] at h; cases h
  | some k =>
    rw [hl] at h hs hw
    simp only [Option.any_some] at h
    simp only [Option.getD_some, kindEdges_s h, ite_true] at hs hw
    exact suspWhy_single hs hw (List.mem_singleton_self _)

/-- A perform of `op`, at a suspending kind of `ci`'s signature, pauses through it, past the
escapes its own clause adds (A edges only). -/
theorem scov_perform_esc {ci : CapInfo} {op : String} {d : Kind} {c : Bool} {O : Option (List String)}
    {here : Eff}
    (hs : here.susp = if (Check.kindEdges ((ci.sig.kinds.lookup op).getD d)).s then [(ci.level, none)] else [])
    (hw : here.whyS = if (Check.kindEdges ((ci.sig.kinds.lookup op).getD d)).s
      then [(ci.level, [.fixed])] else [])
    (hp : here.pauses = if (Check.kindEdges ((ci.sig.kinds.lookup op).getD d)).s
      then [(ci.uid, op)] else []) :
    (ci.sig.kinds.lookup op).any W2.kindS = true →
      PauseBy (if c = true then ci.escapeInto O here else here) ci op := by
  intro h
  have h2 : (ci.uid, op) ∈ here.pauses := by
    rw [hp]
    cases hl : ci.sig.kinds.lookup op with
    | none => rw [hl] at h; cases h
    | some k =>
      rw [hl, Option.any_some] at h
      simp only [Option.getD_some, kindEdges_s h, ite_true, List.mem_singleton]
  split
  · exact ⟨by rw [escapeInto_suspWhy]; exact scov_perform_here hs hw h,
      by rw [escapeInto_pauses]; exact h2⟩
  · exact ⟨scov_perform_here hs hw h, h2⟩

/-- `callEff`'s pauses are those of the plain join of its arguments' edges. -/
theorem callEff_pauses (got : List CapInfo) (sm : Option Summary) (dv : Bool) :
    (Check.callEff got sm dv).pauses =
      (got.zipIdx.foldl (fun e x => e.join (callEffOne sm x)) (callInit dv)).pauses := by
  have key : ∀ (l : List (CapInfo × Nat)) (e1 e2 : Eff), e1.pauses = e2.pauses →
      (l.foldl (callStep sm) e1).pauses = (l.foldl (fun e x => e.join (callEffOne sm x)) e2).pauses := by
    intro l
    induction l with
    | nil => intro e1 e2 h; exact h
    | cons x l ih =>
      intro e1 e2 h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      have h1 : (callStep sm e1 x).pauses = (e1.join (callEffOne sm x)).pauses := by
        unfold callStep
        split
        · exact escapeInto_pauses _ _ _
        · rfl
      rw [h1]
      simp only [Eff.join, h]
  rw [callEff_eq]
  exact key got.zipIdx (callInit dv) (callInit dv) rfl

/-- A call pauses through each op its callee does that the capability given it serves at a
suspending kind. -/
theorem callEff_susp {got : List CapInfo} {sm : Summary} {dv : Bool} {j : Nat} {ci : CapInfo}
    {o : String} {k : Kind} (hj : got[j]? = some ci) (hl : ci.sig.kinds.lookup o = some k)
    (hk : W2.kindS k = true) (hp : (j, o) ∈ sm.pauses) :
    PauseBy (Check.callEff got (some sm) dv) ci o := by
  have hm : o ∈ Check.callPauses ci (some sm) j := by
    unfold Check.callPauses
    refine List.mem_map.mpr ⟨(o, k), List.mem_filter.mpr ⟨W2.lookup_mem hl, ?_⟩, rfl⟩
    have : (Check.kindEdges k).s = true := by
      revert hk; cases k <;> simp [W2.kindS, Check.kindEdges]
    simp [this, hp]
  have hs : (Check.callPauses ci (some sm) j).isEmpty = false := by
    cases h : Check.callPauses ci (some sm) j with
    | nil => rw [h] at hm; cases hm
    | cons => rfl
  have hmem : (ci, j) ∈ got.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]; simpa using hj
  have hle : SLe (callEffOne (some sm) (ci, j))
      (got.zipIdx.foldl (fun e x => e.join (callEffOne (some sm) x)) (callInit dv)) :=
    (sle_foldl_join _ (callEffOne (some sm)) (fun e x => by obtain ⟨c, i⟩ := x; rfl) _ _).2 _ hmem
  refine ⟨?_, ?_⟩
  · rw [callEff_suspWhy]
    exact hle.1 _ _ (suspWhy_single (by simp [callEffOne, hs]) (by simp [callEffOne, hs])
      (List.mem_singleton_self _))
  · rw [callEff_pauses]
    exact hle.2 _ (List.mem_map.mpr ⟨o, hm, rfl⟩)

/-! ## Operands -/

set_option maxHeartbeats 2000000 in
/-- The operand loop: the S-uses of the operands checked so far are covered by the joined effect. -/
theorem scov_loop {extra : List String} {s0 : St} {L : List SUse} :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
      (s : St), acc.2.2.2.2 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun i s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ SCov p K (binds s0.ctx) (suses a) i.eff) →
      call_LR p s0 s → WInv p s → SCov p K (binds s0.ctx) L acc.1 →
      QS (forIn xs acc (call_body n extra)) s fun r s' => call_LR p s0 s' ∧ WInv p s' ∧
        SCov p K (binds s0.ctx) (L ++ susesL xs) r.1 := by
  intro xs
  induction xs generalizing L with
  | nil =>
    intro acc s _ _ hl hw hc
    exact qs_pure ⟨hl, hw, by simpa [susesL] using hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hw hc
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (hstep a List.mem_cons_self _ s hl hw) fun i s2 ⟨hc2, hw2, hca⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_hold hw2)
      fun _ s3 ⟨hl3, hw3, _⟩ _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    refine qs_mono (ih (L := L ++ suses a) (acc.1.join i.eff, acc.2.1 ++ [i.ty],
        acc.2.2.1 ++ [i.origins], acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2)
      s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hl23 hw3 (hc.join hca))
      fun r s' ⟨h1, h2, h3⟩ => ⟨h1, h2, by simpa [susesL, List.append_assoc] using h3⟩

theorem scovA_succ (hc : CtlE p n) (hE : SCovE p K n) : SCovA p K (n + 1) := by
  intro ts args extra line s hfuel hargs hw hgs hkn hlt
  refine qs_chkArgs hw.mutFree.footing ?_
  split
  · exact qs_err_bind hw.mute fun _ => fr_call_tail n args extra line
  refine call_qs_tail hw (qs_mono (scov_loop (K := K) (L := []) args _ s rfl
    (fun a ha nm s1 hl1 hw1 => qs_mono (qs_and
      (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hargs a ha) hw1 (hgs.mem ha hl1.guards))
      (scov_later (fr_chkExpr' n a) (hE a (by have := wd_le_wdL _ ha; omega))
        (w2T (call_mem_inW2 hargs a ha)) hw1 (hgs.mem ha hl1.guards) (hl1.keeps.known.trans hkn)
        (by rw [call_binds_eq hl1.scopes, hl1.level]; exact hlt)))
      fun _ _ ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, by rw [call_binds_eq hl1.scopes] at h4; exact h4⟩)
    (call_LR.refl p s) hw (SCov.nil _ _ _))
    fun r s1 ⟨hl, hw1, hcv⟩ => ⟨hl, hw1, fun s' _ _ _ _ _ _ _ _ _ => by simpa using hcv⟩)

/-! ## Performs -/

set_option maxHeartbeats 4000000 in
theorem scovK_perform (hCA : CtlA p n) (hA : SCovA p K n) :
    ∀ l c op args, 3 * wd (.perform l c op args) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.perform l c op args) := by
  intro l c op args hd s hin hw hgs hkn hlt
  have hm := hw.mute
  have hin' : codesS1 args = true := by
    simp only [codeT, codeS1, Bool.and_eq_true] at hin; exact hin.1
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd_perform] at hd; omega
  have hu : suses (.perform l c op args) = [(c, .op op)] ++ susesL args := by simp [suses]
  rw [hu]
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
  rename_i b hb
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i ci
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i od hod
  have hprog : Check.usesMut s.prog = false := hw.prog ▸ hw.mutFree.prog
  simp only [Check.opsFooting_free hprog, Check.keptOperands_free hprog, Check.performOperands_free hprog, Check.performDeps_free hprog, Check.performTy_free hprog, Check.entryEnds_free hprog, pure_bind]
  have hgsA : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (hCA _ args _ l s hin' hw hgsA)
    (hA _ args _ l s hd' hin' hw hgsA hkn hlt))
    fun x s2 ⟨⟨hc2, hw2, hk2⟩, hcx⟩ hm2 _ => ?_)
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
  qs_noopc
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ =>
    qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ =>
    qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => qs_pure ?_)))
  refine SCov.append ?_ (hcx.mono ((sle_join_left _ _).trans (sle_join_left _ _)))
  intro u hu ci' hci'
  simp only [List.mem_singleton] at hu
  subst hu
  rw [hb] at hci'
  cases hci'
  refine ⟨fun o ho h => ?_, fun _ h => nomatch h⟩
  obtain rfl : o = op := ho
  exact PauseBy.mono ((sle_join_right _ _).trans (sle_join_left _ _))
    (scov_perform_esc (d := od.kind) rfl rfl rfl h)

/-! ## Calls -/

set_option maxHeartbeats 4000000 in
theorem scovK_call (hP : CovP p K) (hCA : CtlA p n) (hA : SCovA p K n) :
    ∀ l f ts caps args, 3 * wd (.call l f ts caps args) < n + 2 →
      SCovAt p K (Check.chkKind (n + 1)) (.call l f ts caps args) := by
  intro l f ts caps args hd s hin hw hgs hkn hlt
  have hm := hw.mute
  simp only [codeT, codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin
  obtain ⟨⟨rfl, hin'⟩, -⟩ := hin
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd] at hd; omega
  have hu : suses (.call l f [] caps args) =
      susesL args ++ caps.zipIdx.map fun x => (x.1, SK.call f x.2) := by simp [suses]
  rw [hu]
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
  rename_i fd hfd
  rw [Check.resolveCapsG_free (hw.prog ▸ hw.mutFree.prog)]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_resolveCaps hm)
    fun r s1 ⟨hs1, got, hr, hglen, hzip⟩ _ _ => ?_)
  subst hs1 hr
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_matchCapParams hm)
    fun ok s1 ⟨hs1, hok, hcl, hce⟩ _ _ => ?_)
  subst hs1 hok
  have hprog : Check.usesMut s1.prog = false := hw.prog ▸ hw.mutFree.prog
  simp only [Check.callFooting_free hprog, Check.keptOperands_free hprog, Check.callOperands_free hprog, Check.callStores_free hprog, Check.callInst_free hprog,
    Check.callResultOrigins_free hprog, Check.callOwners_free hprog, Check.callAfterArgs_free hprog,
    Check.callTypes_free hprog, Check.entryEnds_free hprog, List.append_nil, CTy.subst_nil, Bool.or_false, bind_assoc, pure_bind]
  have hgsA : GSynL s1 args := hgs.subL rfl (by gpart) (by gpart)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (hCA _ args _ l s1 hin' hw hgsA)
    (hA _ args _ l s1 hd' hin' hw hgsA hkn hlt))
    fun x s2 ⟨⟨hc2, hw2, hk2⟩, hcx⟩ hm2 _ => ?_)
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
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_and call_qs_calleeSummary call_qs_calleePauses)
    fun sm s3 ⟨⟨hs3, _⟩, hsm⟩ _ _ => ?_)
  qs_bindc
  qs_noopc
  intro _ _
  have hw3 := hw2.of_same hs3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_frameAllocCall hw3.mute)
    fun _ s4 hs4 _ _ => ?_)
  subst s4
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_supplyCheck hw3.mute)
    fun _ s4 ⟨hs4, hv⟩ _ _ => ?_)
  subst hs4
  qs_bindc
  qs_noopc
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_noop (by no_tac) ?_
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ =>
    qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ =>
    qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => qs_pure ?_)))
  refine SCov.append (hcx.mono ((sle_join_left _ _).trans (sle_join_left _ _))) ?_
  -- every capability given: through each op the callee pauses through that it lets suspend
  intro u hu ci hci
  obtain ⟨⟨x, j⟩, hx, rfl⟩ := List.mem_map.mp hu
  have hj : caps[j]? = some x := List.mem_zipIdx_iff_getElem?.mp hx
  have hjl : j < caps.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjg : j < got.length := by omega
  have hf := hzip x got[j] (by
    have := call_idx_zip hjl hjg
    rwa [(List.getElem?_eq_some_iff.mp hj).2] at this)
  simp only at hci
  rw [hf] at hci
  simp only [Option.some.injEq, Binding.cap.injEq] at hci
  subst hci
  have hf' : Check.fnDecl p f = some fd := by
    have hf' : Check.fnDecl s1.prog f = some fd := hfd
    rwa [hw.prog] at hf'
  have hfm : fd ∈ p.fns := List.mem_of_find?_eq_some hf'
  have hfn : fd.name = f := by have := List.find?_some hf'; simpa using this
  subst hfn
  have hsm' : ∀ smk, K.lookup (.body fd.name) = some smk → sm.bounds = smk.bounds ∧ sm.pauses = smk.pauses :=
    fun smk hl => hsm smk (by rw [hc2.keeps.known, hkn]; exact hl)
  refine ⟨fun o ho hs => ?_, fun bd hbd => ?_⟩
  · obtain ⟨smk, hl, hp⟩ := ho
    cases hk : got[j].sig.kinds.lookup o with
    | none => rw [hk] at hs; cases hs
    | some k =>
      exact PauseBy.mono ((sle_join_right _ _).trans (sle_join_left _ _))
        (callEff_susp (List.getElem?_eq_getElem hjg) hk (by rw [hk] at hs; simpa using hs)
          (by rw [(hsm' smk hl).2]; exact hp))
  · obtain ⟨smk, hl, hb⟩ := boundK_call hbd
    have hjc : j < fd.caps.length := by omega
    have he := hce _ _ (call_idx_zip hjc hjg)
    have hbs := (hsm' smk hl).1
    obtain ⟨he2, -, hall⟩ := hP.fns fd hfm smk hl (fd.caps[j], bd)
      (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hjc, hb⟩))
    refine ⟨he2.trans he, fun od hod => hall od (by rw [← he2]; exact hod), fun o k bk hk hks hbk => ?_⟩
    rw [← hbs] at hb
    have hbj : j < sm.bounds.length := (List.getElem?_eq_some_iff.mp hb).1
    have hz : j < (fd.caps.zip got).length := by simp; omega
    have hvj := hv _ (call_idx_zip hz hbj)
    rw [(List.getElem?_eq_some_iff.mp hb).2] at hvj
    simp only [List.getElem_zip] at hvj
    exact kindS_of_conforms (fx_conforms hvj hbk hk) hks

/-! ## Variant literals -/

set_option maxHeartbeats 2000000 in
/-- `chkVariant`'s operand loop: the S-uses of the operands checked so far are covered by the
joined effect. -/
theorem svloop_cov {vd : VariantDecl} {B : Expr → VAcc → Check.M (ForInStep VAcc)}
    (hB : VStep n vd B) (hBfr : ∀ a acc, Fr (B a acc)) {s0 : St} {L : List SUse} :
    ∀ (xs : List Expr) (acc : VAcc) (s : St), acc.2.2.1 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun i s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ SCov p K (binds s0.ctx) (suses a) i.eff) →
      call_LR p s0 s → WInv p s → SCov p K (binds s0.ctx) L acc.1 →
      QS (forIn xs acc B) s fun r s' => call_LR p s0 s' ∧ WInv p s' ∧
        SCov p K (binds s0.ctx) (L ++ susesL xs) r.1 := by
  intro xs
  induction xs generalizing L with
  | nil =>
    intro acc s _ _ hl hw hc
    exact qs_pure ⟨hl, hw, by simpa [susesL] using hc⟩
  | cons a xs ih =>
    intro acc s hacc hstep hl hw hc
    rw [List.forIn_cons]
    refine qs_bind' (hBfr a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn hBfr
    refine hB a acc s _ hw.mute (qs_mono (hstep a List.mem_cons_self _ s hl hw)
      fun i s2 ⟨hc2, hw2, hca⟩ => qs_mono (call_qs_hold hw2)
        fun _ s3 ⟨hl3, hw3, _⟩ _ => ?_)
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    refine qs_mono (ih (L := L ++ suses a) _ s3 (by simp [hacc])
      (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hl23 hw3 (hc.join hca))
      fun r s' ⟨h1, h2, h3⟩ => ⟨h1, h2, by simpa [susesL, List.append_assoc] using h3⟩

set_option maxHeartbeats 8000000 in
theorem scovK_variant (hc : CtlE p n) (hE : SCovE p K n) (l : Nat) (v : String) (bare : Bool)
    (args : List Expr) (hd : 3 * wd (.variant l v bare args) < n + 2) :
    SCovAt p K (Check.chkKind (n + 1)) (.variant l v bare args) := by
  intro s hin hw hgs hkn hlt
  have hgsL : GSynL s args := hgs.subL rfl (by gpart) (by gpart)
  have hm := hw.mute
  have hin' : codesS1 args = true := by
    simp only [codeT, codeS1, Bool.and_eq_true] at hin; exact hin.1
  have hd' : 3 * wdL args + 1 < n := by simp only [wd] at hd; omega
  have hu : suses (.variant l v bare args) = susesL args := by simp [suses]
  rw [hu]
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
        (qs_mono (svloop_cov (vd := vd) (K := K) (L := []) ?_ (fun _ _ => by fr_tac)
          args _ s rfl
          (fun a ha nm s1 hl1 hw1 => qs_mono (qs_and
            (call_later_ctl (fr_chkExpr' n a) (hc a) (call_mem_inW2 hin' a ha) hw1
              (hgsL.mem ha hl1.guards))
            (scov_later (fr_chkExpr' n a) (hE a (by have := wd_le_wdL _ ha; omega))
              (w2T (call_mem_inW2 hin' a ha)) hw1 (hgsL.mem ha hl1.guards) (hl1.keeps.known.trans hkn)
              (by rw [call_binds_eq hl1.scopes, hl1.level]; exact hlt)))
            fun _ _ ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, by rw [call_binds_eq hl1.scopes] at h4; exact h4⟩)
          (call_LR.refl p s) hw (SCov.nil _ _ _))
          fun r s1 ⟨hl, hw1, hcv⟩ _ _ => ?_)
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
      exact qs_pure (by simpa using hcv)
  · exact qs_err_bind hm fun _ => by fr_tac

/-! ## `match x { pats => bodies }` by value -/

/-- The S-uses of one arm: its body's, those its binders (`_` binds nothing) shadow filtered out. -/
def sarmU (pb : Pat × Expr) : List SUse :=
  (suses pb.2).filter (fun u => !(pb.1.binders.any fun b => b.1 != "_" && b.1 == u.1))

theorem susesArms_zip : ∀ (pats : List Pat) (bodies : List Expr),
    susesArms pats bodies = (pats.zip bodies).flatMap sarmU
  | [], bs => by cases bs <;> simp [susesArms]
  | _ :: _, [] => by simp [susesArms]
  | pat :: pats, body :: bodies => by
    simp only [susesArms, List.zip_cons_cons, List.flatMap_cons, susesArms_zip pats bodies, sarmU]

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop: the arm's S-uses are covered by its body's effect, whatever its binder
mode (`ArmB`). -/
theorem sstep_covB (hB : SCovB p K n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {bw : Option Bool} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List SUse}
    {D : Option VariantDecl → St → List MDecl} (hA : ArmB sty en? bw nu sOs sOwner pat D)
    (hw2 : WInv p s2) (hgb : GSyn s2 body) (hc2 : Ctl p s s2) (hkn : s.known = K)
    (hlt : CapsLt (binds s.ctx) s.ctx.level) (hwb : codeT body = true)
    (hkb : 3 * wd body + 1 < n) (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hcov : SCov p K (binds s.ctx) L eff) :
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
    (qs_mono (hA.armPat _ hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  change QS _ (seqReset st s2.flow) _
  have hga : GSyn (seqReset st s2.flow) body := hgb.ctl hca
  generalize seqReset st s2.flow = a at hca hwa hga ⊢
  obtain ⟨hka, hla, hba⟩ := cov_pre (hc2.trans hca) hkn hlt
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => by fr_tac)
    (qs_mono (hA.binders _ a hm (hwa.prog ▸ hwa.mutFree.prog)) fun ids s1 ⟨hs1, _, _⟩ _ hK1 => ?_)
  have hnm := hA.names vd? a
  generalize D vd? a = ds at *
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx := by
    rw [hs1, binds_withScopes_cons]; rfl
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1, hbD]) (declsSt_winv sOwner ds a hwa)
      (GStack.arm hwa.stack sOwner ds)
  have hlv : s1.ctx.level = a.ctx.level := by
    rw [hs1]; exact (declsSt_same sOwner ds a).2.2
  have hl1 : CapsLt (binds s1.ctx) s1.ctx.level := by
    rw [hb1, hlv]
    exact hla.append_loc _ fun e he => (declsPs_mem _ ds e (List.mem_reverse.mp he)).2
  have hgb1 : GSyn s1 body := hga.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB body hkb s1 hwb hw1 hgb1 (hK1.known.trans hka) hl1) fun bi _ hcb _ _ => ?_)
  have hcv : SCov p K (binds s.ctx) (L ++ sarmU (pat, body)) (eff.join bi.eff) := by
    refine hcov.join ?_
    rw [hb1, hba] at hcb
    refine hcb.prefix_filter fun u _ hfu q hq e => ?_
    obtain ⟨⟨d, hd, hqd⟩, -⟩ := declsPs_mem _ ds q (List.mem_reverse.mp hq)
    have hdm : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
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

/-- One step of the arm loop: the arm's S-uses are covered by its body's effect. -/
theorem sstep_cov (hB : SCovB p K n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List SUse} (hw2 : WInv p s2) (hgb : GSyn s2 body) (hc2 : Ctl p s s2) (hkn : s.known = K)
    (hlt : CapsLt (binds s.ctx) s.ctx.level) (hwb : codeT body = true)
    (hkb : 3 * wd body + 1 < n) (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hcov : SCov p K (binds s.ctx) L eff) :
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
      fun r _ => ∃ b', r = .yield b' ∧
        SCov p K (binds s.ctx) (L ++ sarmU (pat, body)) b'.1 :=
  sstep_covB hB armB_none hw2 hgb hc2 hkn hlt hwb hkb hI hcov

set_option maxHeartbeats 8000000 in
theorem scovK_match_arms (hCE : CtlE p n) (hE : SCovE p K n) (hCB : CtlB p n) (hB : SCovB p K n)
    (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr)
    (hd : 3 * wd (.match_ l none x pats bodies) < n + 2) :
    SCovAt p K (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro s hw hwi hgs hkn hlt
  have hkx : 3 * wd x < n := by
    simp only [wd] at hd; have := Nat.le_max_left (wd x) (wdL bodies); omega
  simp only [codeT, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hlen, hwx⟩, hwbs⟩ := hw
  have hu : suses (.match_ l none x pats bodies) = suses x ++ (pats.zip bodies).flatMap sarmU := by
    rw [← susesArms_zip]; simp [suses]
  rw [hu]
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  have hgx : GSyn s x := hgs.sub rfl (by gpart) (by gpart)
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hwi.prog ▸ hwi.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (hCE x s (w2T hwx) hwi hgx)
      (hE x hkx s (w2T hwx) hwi hgx hkn hlt)) fun ix s1 ⟨⟨hc1, hw1, _⟩, hcx⟩ => ?_))
  intro _ _
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ _ _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  split
  · rename_i hemp
    have hp : pats = [] := List.isEmpty_iff.mp hemp
    subst hp
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure (by simpa using hcx)
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st ∧
          SCov p K (binds s.ctx) (suses x ++ done.flatMap sarmU) r.1)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, by simpa using hcx⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hF, hC⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hwb := exprsT_mem hwbs body hbm
      refine qs_mono (qs_and
        (step_frame (C := ({} : W2.Cert)) hCB hw2 hwb (match_gsyn_body hgs hc12 hbm)
          (fun y hy hb => by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hF)
        (sstep_cov hB hw2 (match_gsyn_body hgs hc12 hbm) hc12 hkn hlt hwb (wd_match_body hbm hd) hF hC))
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

end

end KW.Refine
