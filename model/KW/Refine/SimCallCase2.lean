/-
The cases `call` and `perform`: `perform`'s frame, `Good` of both, and their simulations.
-/
module

public import KW.Refine.SimCallCase
public import KW.Refine.SimCallCause
public import KW.Refine.SimCallSim
public import KW.Refine.RecDeadSpec
public import KW.Refine.SimGuard
public import KW.Refine.Stale
public import KW.Refine.BCallReentry

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff)

set_option maxHeartbeats 4000000 in
theorem ctlK_perform {p : Program} {n : Nat} (hA : CtlA p n) (hB : CtlB p n) :
    ∀ l c op args, CtlAt p (Check.chkKind (n + 1)) (.perform l c op args) := by
  intro l c op args s hin hw hgs
  have hm := hw.mute
  have hin' : codesS1 args = true := by
    simp only [codeT, codeS1, Bool.and_eq_true] at hin; exact hin.1
  have hasg : asgsL args = [] := by
    simp only [codeT, codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin; exact hin.2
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
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (hA _ args _ l s hin' hw
    (hgs.subL rfl (by gpart) (by gpart)))
    fun x s2 ⟨hc2, hw2, hk2, hst2⟩ hm2 _ => ?_)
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
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_ctl hB hw4)
    (qs_pointCheck_stkQ hB hw4))
    fun _ s5 ⟨⟨hc5, hw5, hk5, _⟩, hst5⟩ _ _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_noop (noop_handedConflict _ _ _ _) fun _ _ => qs_loanResult_any fun _ s6 h6 =>
      qs_pure ⟨((hc2.trans (Ctl.of_sameJ hj.sameJ)).trans hc5).trans ((LoanRes.of_any h6).1.ctl hw5),
        (LoanRes.of_any h6).1.winv hw5, ?_,
        fun _ hq => (((hst2 hasg hq).trans hc2 (StaleK.of_sameJ hj.sameJ)).trans
          (hc2.trans (Ctl.of_sameJ hj.sameJ)) (hst5 (hq.ctl (hc2.trans (Ctl.of_sameJ hj.sameJ))))).trans
          ((hc2.trans (Ctl.of_sameJ hj.sameJ)).trans hc5) ((LoanRes.of_any h6).1.stk hw5)⟩))
  have hfv : W2.fv (.perform l c op args) = W2.fvs args := by simp [W2.fv]
  rw [hfv]
  exact (((hk2.trans (Keep.of_sameJ hj.sameJ) hc2 hw).trans (hk5.mono (by simp))
    (hc2.trans (Ctl.of_sameJ hj.sameJ)) hw).trans ((LoanRes.of_any h6).1.keep hw5 _)
    ((hc2.trans (Ctl.of_sameJ hj.sameJ)).trans hc5) hw)


/-- A step whose outcome the rest does not read. -/
theorem call_qs_skip {α β : Type} {x : Check.M α} {f : α → Check.M β} {s : St} {P : β → St → Prop}
    (hx : Fr x) (hf : ∀ a, Fr (f a)) (h : ∀ a s1, QS (f a) s1 P) : QS (x >>= f) s P :=
  qs_bind hx hf fun _ _ => h _ _

theorem call_wd {l : Nat} {f : String} {ts : List (Ty × Nat)} {caps : List String} {args : List Expr} :
    wd (.call l f ts caps args) = wdL args + 1 := by simp [wd]

theorem call_wd_perform {l : Nat} {c op : String} {args : List Expr} :
    wd (.perform l c op args) = wdL args + 1 := by simp [wd]

set_option maxHeartbeats 4000000 in
theorem goodK_call {p : Program} {C : W2.Cert} {n : Nat} (hG : GoodA p C n) :
    ∀ l f ts caps args, 3 * wd (.call l f ts caps args) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.call l f ts caps args) := by
  intro l f ts caps args hd s sc hin hsyn hw hgs hgl hcs hbt
  have hm := hw.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hin
  obtain ⟨⟨rfl, hin'⟩, -⟩ := hin
  have hsyn' : synOKL args = true := by simpa [synOK] using hsyn
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd] at hd; omega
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
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hG _ args _ l s1 sc hd' hin' hsyn' hw (hgs.subL rfl (by gpart) (by gpart)) hgl hcs hbt)
    fun x s2 _ _ _ => ?_)
  refine call_qs_skip (by fr_tac) (fun _ => by fr_tac) fun _ _ => ?_
  refine call_qs_skip (by fr_tac) (fun _ => by fr_tac) fun _ _ => ?_
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  iterate 11 refine call_qs_skip (by fr_tac) (fun _ => by fr_tac) fun _ _ => ?_
  exact qs_pure (CTy.of_hasErr _)

set_option maxHeartbeats 4000000 in
theorem goodK_perform {p : Program} {C : W2.Cert} {n : Nat} (hG : GoodA p C n) :
    ∀ l c op args, 3 * wd (.perform l c op args) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.perform l c op args) := by
  intro l c op args hd s sc hin hsyn hw hgs hgl hcs hbt
  have hm := hw.mute
  have hin' : codesS1 args = true := by
    simp only [codeS1, Bool.and_eq_true] at hin; exact hin.1
  have hsyn' : synOKL args = true := by simpa [synOK] using hsyn
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd_perform] at hd; omega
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
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hG _ args _ l s sc hd' hin' hsyn' hw (hgs.subL rfl (by gpart) (by gpart)) hgl hcs hbt)
    fun x s2 _ _ _ => ?_)
  iterate 8 refine call_qs_skip (by fr_tac) (fun _ => by fr_tac) fun _ _ => ?_
  refine qs_pure ?_
  split
  · rfl
  · exact CTy.of_hasErr _

theorem call_cap_ne_self {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {c : String} {b : Binding} (hi : Inv p C s Γ cm mk)
    (hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some b) : c ≠ "self" := by
  intro e; subst e
  cases h : (binds s.ctx).find? (·.1 == "self") with
  | none => rw [h] at hb; cases hb
  | some b' => exact hi.noself b' (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)

theorem call_nameLv_cap {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {c : String} {ci : CapInfo} {t : Int} (hi : Inv p C s Γ cm mk)
    (hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci)) (ht : NameLv s c t) :
    t = ci.level := by
  rcases ht with ⟨ci', hb', rfl⟩ | ⟨rfl, _⟩
  · rw [hb] at hb'; cases hb'; rfl
  · exact absurd rfl (call_cap_ne_self hi hb)

/-- The facts of an abort point through capability `c` by ops `O` at the end of a call or a
perform, where `pointCheck` checked an edge at each level the abort point reaches (`ALv`: `c`'s
level, and each escape of the clauses of `O`), the guard in force's run simulated where the abort
crosses it (`EdgeSim` with `CutP`, decision 817): R-Edge as check₂'s context reads it
(`edgeSim_mdOwn`, from the guard in force's entry `hgi`) and after the guard (`crossOk_edge`). -/
theorem call_arrow {p : Program} {C : W2.Cert} {s s2 s3 : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} {ts : List Int} {c : String} {O : List String} {ci : CapInfo}
    (hi : Inv p C s Γ cm mk)
    (hgi : ∀ g ∈ s.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H)
    (hc2 : Ctl p s s2) (hw2 : WInv p s2)
    (hcorr : Corr p s2 s2.flow (Guarded s2) cm (binds s.ctx) Γ' mk) (hlive : s2.flow.dead = false)
    (hgle : KW.Soundness.Ctx.GLe p Γ' Γ)
    (he : EdgeSim p (CutP p C Γ' mk) s2 ts s3)
    (hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci))
    (hts : ∀ t, ALv s c O t → t ∈ ts) :
    W2.Ctx.abortFreeTo p Γ' c = true ∧
    (∀ t, ALv s c O t → t ∈ s.ctx.withs → GuardsLe s t → ∃ F, s3.aborted.lookup t = some F ∧
      F.dead = false ∧ RecRel p s3 F t cm (binds s.ctx) Γ' mk) ∧
    (∀ t, ALv s c O t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
      s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) ∧
    (∀ t, ALv s c O t → CrossOk p C s Γ mk t c Γ') ∧
    (∀ t, ALv s c O t → t ∉ s.ctx.withs → W2.Ctx.abortFree p Γ' = true) ∧
    (∀ t, ALv s c O t → ∀ id ∈ mdOwnIds p (binds s.ctx) Γ' mk, lvlOf s id ≤ t) ∧
    (∀ t, ALv s c O t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s3 t c Γ') := by
  have hb1 : binds s2.ctx = binds s.ctx := guard_binds_ctl hc2
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s2 id = lvlOf s id := fun id hid =>
    LocExt.lvl hc2.locals (hi.winv.bindSz id hid)
  have hgi2 : ∀ g ∈ s2.ctx.guards, ∃ s0 s1 Γ0 cm0 mk0 H, GInst p C g s2 Γ' mk s0 s1 Γ0 cm0 mk0 H :=
    fun g hg => by
      rw [hc2.guards] at hg
      obtain ⟨s0, s1, Γ0, cm0, mk0, H, h⟩ := hgi g hg
      exact ⟨s0, s1, Γ0, cm0, mk0, H, h.ctl hc2 hgle⟩
  have hmd2 := edgeSim_mdOwn hw2 hlive he (by rw [hb1]; exact hcorr) (by rw [hb1]; exact hi.nodup)
    hgi2
  rw [hb1] at hmd2
  have hmd : ∀ t ∈ ts, ∀ id ∈ mdOwnIds p (binds s.ctx) Γ' mk, lvlOf s id ≤ t := fun t ht id hid => by
    rw [← hlv id (mdOwnIds_locIds hid)]; exact hmd2 t ht id hid
  -- a level outside the unit's `with`s is below every local weir binds
  have hlow : ∀ t, ALv s c O t → t ∉ s.ctx.withs → ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id := by
    rintro t (h | ⟨fs, h⟩) htw id hid
    · exact hi.capLow c t h htw id hid
    · exact hi.escLow c O t fs h htw id hid
  have hci : ci.level ∈ ts := hts _ (.inl (.inl ⟨ci, hb, rfl⟩))
  refine ⟨(corr_gle_abortFreeTo hcorr (.inl ⟨ci, hb, rfl⟩) hi.decl.fieldsMd (KW.Soundness.Ctx.GLe.refl _)
    fun id hid => by rw [hlv id (mdOwnIds_locIds hid)]; exact hmd _ hci id hid).2,
    fun t ht htw hG => ?_, fun t ht id hid hlt ho => ?_,
    fun t ht => (crossOk_edge hw2 hlive he (hts t ht)).back_ctl hc2 hgle, fun t ht htw => ?_,
    fun t ht => hmd t (hts t ht), fun t ht htw => ?_⟩
  · have ht' := hts t ht
    have hnc : ∀ id, ¬ Crossed s2.ctx t id := by
      rintro id ⟨g', hg', hlt, _⟩
      rw [hc2.guards] at hg'
      have := hG g' hg'
      omega
    obtain ⟨F, hF, hdF, hU', hD⟩ := he.rcd hlive t ht' (by rw [hc2.withs]; exact htw)
      fun g hg => hG g (by rw [← hc2.guards]; exact hg)
    have hcu := corr_unw hcorr hU'
      (fun id hid h1 h2 _ => he.rep hlive t ht' id (by rw [hb1]; exact .inl hid) h1 h2
        (.inr (.inl (hnc id))))
      (fun id hid => ⟨fun hg => by
        obtain ⟨g, hg1, hg2⟩ := hg
        rw [hc2.guards] at hg1
        have hl := hi.guardLv g hg1 id hg2 hid
        have := hG g hg1
        rw [hlv id hid]; omega, hnc id⟩)
    have hrd : RecDeadL p s3 F t (binds s.ctx) Γ' (nuOf (binds s.ctx) Γ') := by
      have h0 := recDeadL_of_unwDead (s := s2) (Γ := Γ') (by rw [hb1]; exact hcorr) hw2
        (by rw [hb1]; exact hi.noself) hD
      rw [hb1] at h0
      exact h0.ext he.ctl.locals fun id hid => hw2.bindSz id (by rw [hb1]; exact hid)
    exact ⟨F, hF, hdF, RecRel.of_corr (corr_ext he.ctl.locals he.ctl.clause he.ctl.frame hcu
      (call_hb he.ctl.scopes) he.ctl.hdr) hrd⟩
  · have hid1 := hi.winv.pendSz id hid
    have hid2 : id ∈ s2.ctx.pending := by rw [hc2.pending]; exact hid
    have := he.rep hlive t (hts t ht) id (.inr hid2)
      (by rw [LocExt.lvl hc2.locals hid1]; exact hlt) (by rw [hc2.pend id hid]; exact ho) (.inl hid2)
    rwa [LocExt.getD hc2.locals hid1] at this
  · refine corr_gle_abortFree hcorr hi.decl.fieldsMd (KW.Soundness.Ctx.GLe.refl _) fun id hid => ?_
    have h1 := hmd t (hts t ht) id hid
    have h2 := hlow t ht htw id (mdOwnIds_locIds hid)
    omega
  · exact (crossAb_edge hw2 hlive he (hts t ht) (by rw [hc2.withs]; exact htw)).back_ctl hc2 hgle

theorem call_opDecl {p : Program} {e op : String} {od : OpDecl} (hp : DeclW3 p)
    (h : Check.opDecl p e op = some od) :
    W2.findOp p e op = some od ∧ od ∈ W2.effOps p e ∧ (od.params.map (·.ty)).all W4.tyW4 = true ∧
      W4.retW4 od.ret = true ∧ od.name = op := by
  have hf : W2.findOp p e op = some od := h
  refine ⟨hf, ?_⟩
  simp only [W2.findOp, Option.bind_eq_some_iff] at hf
  obtain ⟨ed, hed, hod⟩ := hf
  have hed' := List.mem_of_find?_eq_some hed
  have hod' := List.mem_of_find?_eq_some hod
  have hin : od ∈ W2.effOps p e := by simp [W2.effOps, hed, hod']
  refine ⟨hin, ?_⟩
  have := hp.opSig ed hed' od hod'
  exact ⟨by simpa [List.all_map, List.all_eq_true] using this.1, this.2,
    by simpa using List.find?_some hod⟩

theorem call_opTy_cty (k : Kind) (od : OpDecl) :
    (if (k == Kind.raise || k == Kind.terminal) = true then CTy.never else CTy.of od.ret) =
      CTy.of (W2.opTy k od) := by
  cases k <;> simp [W2.opTy, CTy.of]

theorem call_opTy_w4 {k : Kind} {od : OpDecl} (hr : W4.retW4 od.ret = true)
    (h : W2.opTy k od ≠ .never) : W4.tyW4 (W2.opTy k od) = true := by
  have h' : W2.opTy k od = od.ret := by cases k <;> simp_all [W2.opTy]
  rw [h'] at h ⊢
  exact tyW4_of_retW4 hr h

theorem call_ab_mono {p : Program} {s2 s3 : St} {t : Int} {cm : Int} {bs : List (String × Binding)}
    {c : W2.Ctx} {mk : List Bool} (hc3 : Ctl p s2 s3)
    (h : ∃ F, s2.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s2 F t cm bs c mk) :
    ∃ F, s3.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s3 F t cm bs c mk := by
  obtain ⟨F, hF, hd, hcF⟩ := h
  obtain ⟨F', hF', k⟩ := hc3.ab t F hF
  obtain ⟨hd', h1, h2⟩ := k hd
  exact ⟨F', hF', hd', (hcF.abort_mono h1 h2).ext hc3.locals hc3.clause hc3.frame (call_hb hc3.scopes)
    hc3.hdr⟩

theorem call_zip_ext {α β γ : Type} {xs : List α} {ys : List β} {zs : List γ} {q : α × β}
    (hq : q ∈ xs.zip ys) (hl : ys.length ≤ zs.length) : ∃ z, (q, z) ∈ (xs.zip ys).zip zs := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  have hj' : j < zs.length := by simp at hj; omega
  exact ⟨zs[j], call_idx_zip hj hj'⟩

/-- The operand types `expectTy` accepted, as `SimA` asks them. -/
theorem call_tymatch {ts : List Ty} {tys : List CTy} {args : List Expr} (htw : ts.all W4.tyW4 = true)
    (hlen : tys.length = args.length)
    (hQ : ∀ x ∈ ((ts.map CTy.of).zip tys).zip args, (∀ u k, x.1.1 ≠ .queue u k) →
      x.1.1.hasErr = false → x.1.2 = .never ∨ x.1.2.hasErr = true ∨ x.1.1.same x.1.2 = true) :
    ∀ q ∈ (ts.map CTy.of).zip tys, q.2 = .never ∨ q.2.hasErr = true ∨ q.1.same q.2 = true := by
  intro q hq
  obtain ⟨a, ha⟩ := call_zip_ext (zs := args) hq (by omega)
  obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.of_mem_zip hq).1
  obtain ⟨h1, h2⟩ := call_of_noErr (List.all_eq_true.mp htw t ht)
  rw [he] at h1 h2
  exact hQ (q, a) ha h1 h2



/-- φ of a call's or a perform's value: a `.frame` among check₂'s origins is an operand's, held
there by weir's frame node, which `reach` of the operands' origins keeps (decision 2482); a `.loc`
one, and a `.frame` or `.ext` one a borrow local the operands reach holds, is reached through the
operands' borrows, as weir's `reach` follows the same locals (S1b, `corr_reach_any`: under any
mask, slice G). -/
theorem call_phi {p : Program} {s2 s3 : St} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ' : W2.Ctx} {mk : List Bool} {aos : List W2.Node}
    {oss : List (List Nat)} {ty : Ty} {extra : List Nat}
    (hc : Corr p s2 s2.flow G cm bs Γ' mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hpo : PhiOs s2 (nuOf bs Γ') oss aos)
    (hfr : s3.ctx.frame = s2.ctx.frame) (hcl : s3.ctx.clause = s2.ctx.clause) :
    PhiVal s3 (nuOf bs Γ') (Check.uniq ((StateT.run (Check.reach (Check.uniq oss.flatten)) s2).fst ++ extra)) ty
      (W2.tyOs ty (Γ'.reach aos)) := by
  have hW : ∀ j, (∃ os ∈ oss, j ∈ os) → j ∈ Check.uniq oss.flatten := fun j ⟨os, hos, ho⟩ =>
    List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨os, hos, ho⟩)
  have hout : ∀ j, j ∈ s2.flow.reach (Check.uniq oss.flatten) →
      j ∈ Check.uniq ((StateT.run (Check.reach (Check.uniq oss.flatten)) s2).fst ++ extra) :=
    fun j hj => List.mem_eraseDups.mpr (List.mem_append_left _ hj)
  -- what `Γ'.reach aos` holds, each node on weir's side
  have key : ∀ m ∈ Γ'.reach aos,
      (m = .frame → ∃ fr, s2.ctx.frame = some fr ∧ fr ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
      (m = .ext → s2.ctx.clause = none) ∧
      (∀ n, (m = .loc n ∨ m = .variant n none) →
        ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
      (m = .variantOut → OutK s2) := by
    have base : ∀ m ∈ aos,
        (m = .frame → ∃ fr, s2.ctx.frame = some fr ∧ fr ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
        (m = .ext → s2.ctx.clause = none) ∧
        (∀ n, m = .variant n none →
          ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
        (m = .variantOut → OutK s2) := fun m hm =>
      ⟨fun e => by
        subst e
        obtain ⟨fr, hf, hfo⟩ := hpo.1 hm
        exact ⟨fr, hf, Flow.reach_start (hW fr hfo)⟩, fun e => by subst e; exact hpo.2.1 hm,
        fun n e => by
        subst e
        obtain ⟨j, hj, hjo⟩ := hpo.2.2.1 n (.inr hm)
        exact ⟨j, hj, Flow.reach_start (hW j hjo)⟩, fun e => by subst e; exact hpo.2.2.2 hm⟩
    · have hr := corr_reach_any hc hns (fun _ _ => rfl) (fun n hn =>
        let ⟨j, hj, hjo⟩ := hpo.2.2.1 n (.inl hn); ⟨j, hj, hW j hjo⟩)
      have step : ∀ m' r, (W2.Node.loc m' ∈ Γ'.reach aos ∧
          (W2.Node.loc m' = .frame → ∃ fr, s2.ctx.frame = some fr ∧
            fr ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
          (W2.Node.loc m' = .ext → s2.ctx.clause = none) ∧
          (∀ n, W2.Node.loc m' = .variant n none →
            ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
          (W2.Node.loc m' = .variantOut → OutK s2)) →
          Γ'.ent m' = some (.ref r) →
          ∀ o ∈ r.os, o ∈ Γ'.reach aos ∧
            (o = .frame → ∃ fr, s2.ctx.frame = some fr ∧ fr ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
            (o = .ext → s2.ctx.clause = none) ∧
            (∀ n, o = .variant n none →
              ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
            (o = .variantOut → OutK s2) := by
        rintro m' r ⟨hm', -, -, -, -⟩ he o ho
        obtain ⟨j, hj, hjr⟩ := hr m' hm'
        obtain ⟨_, hφr⟩ := CorrN.refPhi hc hns he hj
        · refine ⟨KW.Soundness.Ctx.reach_closed hm' he ho, fun e => ?_, fun e => ?_, fun n e => ?_,
            fun e => ?_⟩
          · subst e
            obtain ⟨fr, hf, hfo⟩ := hφr.1 ho
            exact ⟨fr, hf, Flow.reach_closed hjr hfo⟩
          · subst e; exact hφr.2.1 ho
          · subst e
            obtain ⟨k, hk, hko⟩ := hφr.2.2.1 n (.inr ho)
            exact ⟨k, hk, Flow.reach_closed hjr hko⟩
          · subst e; exact hφr.2.2.2.2 ho
      have hind := KW.Soundness.Ctx.reachF_ind (Γ := Γ') (fun m => m ∈ Γ'.reach aos ∧
          (m = .frame → ∃ fr, s2.ctx.frame = some fr ∧ fr ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
          (m = .ext → s2.ctx.clause = none) ∧
          (∀ n, m = .variant n none →
            ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten)) ∧
          (m = .variantOut → OutK s2)) step Γ'.length aos
        (fun o ho => ⟨KW.Soundness.Ctx.reachF_self _ _ _ ho, base o ho⟩)
      intro m hm
      refine ⟨(hind m hm).2.1, (hind m hm).2.2.1, fun n e => ?_, (hind m hm).2.2.2.2⟩
      rcases e with e | e
      · subst e; exact hr n hm
      · exact (hind m hm).2.2.2.1 n e
  have k : ∀ n, n ∈ W2.tyOs ty (W2.tyOs ty (Γ'.reach aos)) → n ∈ Γ'.reach aos := fun n hn =>
    tyOs_sub (tyOs_sub hn)
  refine ⟨fun hm => ?_, fun hm => by rw [hcl]; exact (key _ (k _ hm)).2.1 rfl, fun n hn => ?_,
    fun hm => ?_⟩
  · obtain ⟨fr, hf, ho⟩ := (key _ (k _ hm)).1 rfl
    exact ⟨fr, by rw [hfr]; exact hf, hout fr ho⟩
  · obtain ⟨j, hj, ho⟩ : ∃ j, nuOf bs Γ' n = some j ∧ j ∈ s2.flow.reach (Check.uniq oss.flatten) := by
      rcases hn with hn | hn
      · exact (key _ (k _ hn)).2.2.1 n (.inl rfl)
      · exact (key _ (k _ hn)).2.2.1 n (.inr rfl)
    exact ⟨j, hj, hout j ho⟩
  · obtain ⟨cl, h1, h2⟩ := (key _ (k _ hm)).2.2.2 rfl
    exact ⟨cl, by rw [hcl]; exact h1, h2⟩

/-- `Post` of a call or a perform: the operands' abort points `arr`, then those `ca` of the
callee's or the op's edges; the value's φ is `hφ` (decision 2482). -/
theorem call_post {p : Program} {s s2 s3 : St} {Γ Γ' : W2.Ctx} {cm : Int} {mk : List Bool}
    {arr ca : List W2.Arr} {ty : Ty} {i : Check.Info} {e : Eff} {os : List W2.Node}
    (hcS : Ctl p s s2) (hc3 : Ctl p s2 s3) (hw3 : WInv p s3) (hf3 : s3.flow = s2.flow)
    (hok : ty ≠ .never → Corr p s2 s2.flow (Guarded s2) cm (binds s.ctx) Γ' mk ∧
      s2.flow.dead = false ∧ i.ty = CTy.of ty ∧ W4.tyW4 ty = true)
    (hos : ∀ n ∈ os, ValNode n)
    (hφ : ty ≠ .never → PhiVal s3 (nuOf (binds s.ctx) Γ') i.origins ty os)
    (hsub : EffLe e i.eff)
    (heff : ∀ r ∈ arr, ∃ t, NameLv s r.cap t ∧ t ∈ e.aborts.map (·.1))
    (hcause : ∀ r ∈ arr, ∀ ci, ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) →
      ∀ sg, capSig (W2.Ctx.find Γ r.cap) = some sg → CauseOps e ci sg r.ops)
    (hesc : ∀ r ∈ arr, ∀ t fs, EscLv s r.cap r.ops t fs →
      t ∈ e.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ e.abortsWhy (· == t))
    (hab : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → GuardsLe s t →
      ∃ F, s2.aborted.lookup t = some F ∧
      F.dead = false ∧ RecRel p s2 F t cm (binds s.ctx) r.ctx mk)
    (hpend : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
      s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false)
    (hcross : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → CrossOk p C s Γ mk t r.cap r.ctx)
    (hself : ∀ r ∈ arr, r.cap = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible ∧
      (r.val = .never ∨ cl.withTy.hasErr = true ∨
        (cl.withTy.same (CTy.of r.val) = true ∧ W4.tyW4 r.val = true)))
    (hrep : ∀ r ∈ arr, r.cap ≠ "self" → ∀ t, ALv s r.cap r.ops t →
      ∀ id ∈ mdOwnIds p (binds s.ctx) r.ctx mk, lvlOf s id ≤ t)
    (habX : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s2 t r.cap r.ctx)
    (ceff : ∀ r ∈ ca, ∃ t, NameLv s r.cap t ∧ t ∈ i.eff.aborts.map (·.1))
    (cab : ∀ r ∈ ca, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → GuardsLe s t →
      ∃ F, s3.aborted.lookup t = some F ∧
      F.dead = false ∧ RecRel p s3 F t cm (binds s.ctx) r.ctx mk)
    (cpend : ∀ r ∈ ca, ∀ t, ALv s r.cap r.ops t → ∀ id ∈ s.ctx.pending, t < lvlOf s id →
      s.flow.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false)
    (ccross : ∀ r ∈ ca, ∀ t, ALv s r.cap r.ops t → CrossOk p C s Γ mk t r.cap r.ctx)
    (cself : ∀ r ∈ ca, r.cap ≠ "self")
    (ccause : ∀ r ∈ ca, ∀ ci, ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) →
      ∀ sg, capSig (W2.Ctx.find Γ r.cap) = some sg → CauseOps i.eff ci sg r.ops)
    (cesc : ∀ r ∈ ca, ∀ t fs, EscLv s r.cap r.ops t fs →
      t ∈ i.eff.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ i.eff.abortsWhy (· == t))
    (crep : ∀ r ∈ ca, ∀ t, ALv s r.cap r.ops t → ∀ id ∈ mdOwnIds p (binds s.ctx) r.ctx mk,
      lvlOf s id ≤ t)
    (cabX : ∀ r ∈ ca, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s3 t r.cap r.ctx) :
    Post p C s Γ cm mk ⟨ty, Γ', arr ++ ca, os⟩ i s3 := by
  refine ⟨hcS.trans hc3, hw3, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hcorr, hlive, hty, htw⟩ := hok hn
    refine ⟨?_, by rw [hf3]; exact hlive, hty, ⟨htw, hos⟩, hφ hn⟩
    rw [hf3]
    exact CorrN.X_mono (fun _ h => .inr h)
      (corr_G (fun id ⟨g, hg, h⟩ => ⟨g, by rw [← hc3.guards]; exact hg, h⟩)
        (corr_ext hc3.locals hc3.clause hc3.frame hcorr (call_hb hc3.scopes) hc3.hdr))
  all_goals try (intro r hr; simp only [List.mem_append] at hr; rcases hr with hr | hr)
  · obtain ⟨t, h1, h2⟩ := heff r hr; exact ⟨t, h1, hsub.level h2⟩
  · exact ceff r hr
  · exact fun t h1 h2 hG => call_ab_mono hc3 (hab r hr t h1 h2 hG)
  · exact cab r hr
  · exact hpend r hr
  · exact cpend r hr
  · exact hcross r hr
  · exact ccross r hr
  · exact hself r hr
  · exact fun h => absurd h (cself r hr)
  · intro ci hci sg hsg
    exact (hcause r hr ci hci sg hsg).mono (hsub _)
  · exact ccause r hr
  · intro t fs h
    obtain ⟨h1, h2⟩ := hesc r hr t fs h
    exact ⟨hsub.level h1, fun c hc => hsub _ c (h2 c hc)⟩
  · exact cesc r hr
  · exact hrep r hr
  · exact fun _ => crep r hr
  · exact fun t h1 h2 => (habX r hr t h1 h2).ctl hc3
  · exact cabX r hr

/-- What a perform of `op` through `ci` at kind `kind` takes at its site (`chkKind`'s `here`): the
edge at `ci`'s level, and where it aborts, the escapes of `op`'s clause (`escapeInto`). -/
def perfHere (ci : CapInfo) (op : String) (kind : Kind) : Eff :=
  let ed := Check.kindEdges kind
  let dv := ci.sig.diverge
  let here : Eff := { aborts := if ed.a then [(ci.level, none)] else [],
                      whyA := if ed.a then [(ci.level, ci.kindCause op Check.ONLY_A)] else [],
                      susp := if ed.s then [(ci.level, none)] else [],
                      whyS := if ed.s then [(ci.level, [.fixed])] else [],
                      diverge := dv, whyDiv := if dv then ci.cause (.attr .terminates) else [],
                      sched := ed.s || ci.sig.sched, whySched := ci.entrySched ed.s,
                      enters := Check.uniq ci.entered,
                      suspOn := if ed.s then Check.uniq ci.entered else [],
                      pauses := if ed.s then [(ci.uid, op)] else [] }
  if ed.a then ci.escapeInto (some [op]) here else here

theorem perfHere_lvl {ci : CapInfo} {op : String} {k : Kind} (hed : (Check.kindEdges k).a = true) :
    ci.level ∈ (perfHere ci op k).aborts.map (·.1) := by
  unfold perfHere; dsimp only; rw [ite_eq_left hed]
  exact escapeInto_old (by simp [hed])

theorem perfHere_why {ci : CapInfo} {op : String} {k : Kind} (hed : (Check.kindEdges k).a = true)
    {cc : Check.Cause} (hcc : cc ∈ ci.kindCause op Check.ONLY_A) :
    cc ∈ (perfHere ci op k).abortsWhy (· == ci.level) := by
  unfold perfHere; dsimp only; rw [ite_eq_left hed]
  refine escapeInto_keep ?_ (why_single (by simp [hed]) (by simp [hed]) hcc)
  simpa [hed, Check.factAt, List.lookup] using List.ne_nil_of_mem hcc

theorem perfHere_esc {ci : CapInfo} {op : String} {k : Kind} (hed : (Check.kindEdges k).a = true)
    {ls : List (Int × Check.Fact)} {t : Int} {fs : Check.Fact} (hls : (op, ls) ∈ ci.escapes)
    (ht : (t, fs) ∈ ls) :
    t ∈ (perfHere ci op k).aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ (perfHere ci op k).abortsWhy (· == t) := by
  unfold perfHere; dsimp only; rw [ite_eq_left hed]
  exact ⟨escapeInto_level hls (by simp) ht, fun c hc => escapeInto_add hls (by simp) ht hc⟩

/-- What a perform's instance enters, its point enters. -/
theorem perfHere_enters {ci : CapInfo} {op : String} {k : Kind} {u : Nat} (hu : u ∈ ci.entered) :
    u ∈ (perfHere ci op k).enters := by
  unfold perfHere; dsimp only
  split
  · rw [escapeInto_enters]; exact List.mem_eraseDups.mpr hu
  · exact List.mem_eraseDups.mpr hu

/-- A name `find` binds has a level (decision 2483). -/
theorem lvl_of_find : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ l, Γ.lvl x = some l
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    rw [KW.Soundness.Ctx.lvl_cons]
    simp only [W2.Ctx.find, beq_iff_eq] at h
    split
    · exact ⟨_, rfl⟩
    · rw [ite_eq_right ‹_›] at h; exact lvl_of_find h

set_option maxHeartbeats 8000000 in
theorem simK_perform {p : Program} {C : W2.Cert} {n : Nat} (hA : SimA p C n) (hcA : CtlA p n)
    (hcB : CtlB p n) (hcut : CutB p C n) (hFA : FrA p n) (hFB : FrB p n) :
    ∀ l c op args, 3 * wd (.perform l c op args) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.perform l c op args) (n + 1 + 1 - 3 * wd (.perform l c op args)) := by
  intro l c op args hd s Γ cm mk hw2 hsyn hai hvis _ hgi hi hgh
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hm := hi.mute
  have hin' : codesS1 args = true := by
    simp only [codeS1, Bool.and_eq_true] at hw2; exact hw2.1
  have hasg : asgsL args = [] := by
    simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hw2; exact hw2.2
  have hsyn' : synOKL args = true := by simpa [synOK] using hsyn
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd_perform] at hd; omega
  have hfv : W2.fv (.perform l c op args) = W2.fvs args := by simp [W2.fv]
  have hvis' : ∀ a ∈ args, Vis Γ mk a := fun a ha => hvis.sub
    (fun x hx => by rw [hfv]; exact call_mem_fv ha x hx)
    (fun x hx => List.mem_append_left _ (nd_mem ha x hx))
  simp only [noGuard]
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
  rename_i b hb0
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i ci
  have hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci) := hb0
  obtain ⟨sg, hΓc', hcapok, hle⟩ := call_corr_find_cap hi.corr (call_cap_ne_self hi hb) hb
  split
  rotate_left
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i od hod0
  rw [hi.prog] at hod0
  obtain ⟨hfo, hodm, htw, hret, hname⟩ := call_opDecl hi.decl hod0
  obtain ⟨k', hk⟩ := Option.isSome_iff_exists.mp (hname ▸ hcapok od hodm)
  obtain ⟨ks, hks⟩ := hle.2.2 op k' hk
  have hlek : W2.kindLe k' ks = true := by
    obtain ⟨kw, hkw', h⟩ := hle.2.1 op ks hks; rw [hk] at hkw'; cases hkw'; exact h
  have hopTy : W2.opTy ks od = W2.opTy k' od := kindLe_opTy od hlek
  have hpts : od.params.map (fun prm => CTy.of prm.ty) = (od.params.map (·.ty)).map CTy.of := by simp
  rw [hpts]
  have hprog : Check.usesMut s.prog = false := hi.winv.prog ▸ hi.winv.mutFree.prog
  simp only [Check.opsFooting_free hprog, Check.keptOperands_free hprog, Check.performOperands_free hprog, Check.performDeps_free hprog, Check.performTy_free hprog, Check.entryEnds_free hprog, pure_bind]
  have hbl := Soundness.argsOkTs_of_findOp hfo hai.1
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_and
    (hA (od.params.map (·.ty)) args [c] l s Γ cm mk hd' hin' hasg hsyn' hai.2 hvis' htw
      hbl (hgi.sub id id fun h => by
        simpa [Check.takesPayload, Check.takesPayload.go, takesPayload_goList] using h) hi
      (hgh.mono (by gfuel)))
    (hcA _ args [c] l s hin' hi.winv ⟨hsyn', hgh.nt (b := noGuardL args)⟩))
    (hFA _ args [c] l s hin' hi.winv ⟨hsyn', hgh.nt (b := noGuardL args)⟩))
    fun x s2 ⟨h2, hfA2⟩ hm2 _ => ?_)
  obtain ⟨⟨hlen, hW⟩, hcS2, hw2, hk2, -⟩ := h2
  rw [hm] at hm2
  qs_bindc
  qs_noopc
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_forIn_id
    (fun x : (CTy × CTy) × Expr => (∀ u k, x.1.1 ≠ .queue u k) → x.1.1.hasErr = false →
      x.1.2 = .never ∨ x.1.2.hasErr = true ∨ x.1.1.same x.1.2 = true)
    (fun a b => by fr_tac) _ s2 hm2 fun a _ s3 hm3 => ?_) fun _ s3 ⟨hs3, hQ⟩ _ _ => ?_)
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_expectTy hm3)
      fun _ s4 ⟨h4, h4'⟩ _ _ => qs_pure ⟨h4, rfl, h4'⟩)
  subst s3
  obtain ⟨Γ', arr, dead, aos, hch, hcS, _, hdead, heff, hab, hpend, harrOK, hheld, hselfA, hcauseA,
    hescA, hrepA, habXA⟩ := hW (call_tymatch htw hlen hQ)
  qs_bindc
  qs_noopc
  intro _ _
  qs_bindc
  refine qs_noopJ (noopJ_entryCheck _ _ _) fun s2j hj => ?_
  intro _ _
  have hJ := hj.sameJ
  have hcJ : Ctl p s2 s2j := Ctl.of_sameJ hJ
  replace hcS2 := hcS2.trans hcJ
  replace hcS := hcS.trans hcJ
  replace hw2 := hw2.of_sameJ hJ
  have hdead2 := hdead
  replace hdead : dead = false → Corr p s2j s2j.flow (Guarded s2j) cm (binds s.ctx) Γ' mk ∧
      s2j.flow.dead = false ∧ _ ∧ (∀ n ∈ aos, ValNode n) ∧
        PhiOs s2 (nuOf (binds s.ctx) Γ') x.2.2.1 aos := fun h =>
    let ⟨a, b, c, d⟩ := hdead h; ⟨a.of_sameJ hJ, by rw [hJ.flow.dead]; exact b, c, d⟩
  replace hab := fun r hr t h1 h2 h3 => call_ab_mono hcJ (hab r hr t h1 h2 h3)
  replace habXA := fun r hr t h1 h2 => (habXA r hr t h1 h2).ctl hcJ
  qs_bindc
  qs_noopc
  intro _ _
  have hfuel : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n := fun g hg => by
    have := hgh.fuel g hg; rw [call_wd_perform] at this; omega
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_sim hcB hFB hw2
    (pt_cut (L := dead = false) hcut hi hcS hw2 (KW.Soundness.chkArgs_gle args hch) hfuel
      (fun h => ⟨(hdead h).1, (hdead h).2.1⟩) (fun h => FrLive.sameJ hJ (hfA2 h))
      (chkArgs_maskCl hi.frag.frag args hin' (CorrN.len hi.corr) hvis' hgi.1 hch).1
      -- a guard in force in a clause body: the operands are `bfree` over an `ImmCtx` context
      fun hg hcl => (chkArgs_imm (P := ImmNode) hi.decl.inert hi.cert.borrows args hin'
        (by simpa [bfree] using (hgi.2.1 ⟨.inr hg, hcl⟩).1) (hgi.2.1 ⟨.inr hg, hcl⟩).2
        hi.corr.instIn hch).1))
    (qs_pointCheck_reentry hw2.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) hw2.mute))
    fun _ s3 ⟨h3, hre3⟩ _ _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_noop (noop_handedConflict _ _ _ _)
      fun _ _ => qs_loanResult_any fun _ _ h6 => qs_pure (call_loan_post h6 ?_)))
  have hc3 := h3.ctl
  have hw3 := h3.winv
  have hf3 := h3.flow
  simp only [hk, Option.getD_some, call_opTy_cty]
  simp only [hk, Option.getD_some] at h3 hre3
  have hW2 : W2.chk p C Γ (.perform l c op args) =
      if dead then some ⟨.never, Γ', arr, []⟩
      else if W2.kindAb ks then
        (if Γ'.abortFreeTo p c then
          some ⟨W2.opTy k' od, Γ', arr ++ [⟨c, Γ', .never, [op]⟩], W2.tyOs (W2.opTy k' od) (Γ'.reach aos)⟩ else none)
      else some ⟨W2.opTy k' od, Γ', arr, W2.tyOs (W2.opTy k' od) (Γ'.reach aos)⟩ := by
    have hfo' : W2.findOp p sg.effect op = some od := by rw [hle.1]; exact hfo
    rcases capSig_cases hΓc' with hΓc | ⟨i, hΓc, rfl⟩
    · simp only [W2.chk, hΓc, hks, hfo', hch, hopTy]
    · have hs := hi.corr.instIn.find hΓc
      obtain ⟨l, hl⟩ := lvl_of_find hΓc
      have hnr := hi.decl.opTy_noRef hs hfo' k'
      cases dead
      · obtain ⟨hc', -, -, haos', hpo'⟩ := hdead rfl
        have hl' : Γ'.lvl c = some l := by
          rw [KW.Soundness.Ctx.lvl_of_names
            (Soundness.Ctx.GLe.names (KW.Soundness.chkArgs_gle args hch)) c]; exact hl
        have hvo : VarOut Γ' (Γ'.entered [l]) aos := by
          have h := varOut_of_corr hc' hi.noself (KW.Soundness.Ctx.Pw.refl Shrinks.refl Γ')
            (KW.Soundness.Ctx.GLe.refl Γ')
            (fun n hn => let ⟨j, hj, _⟩ := hpo'.2.2.1 n hn; ⟨j, hj⟩) [c] fun c' hc => by
              rw [List.mem_singleton] at hc; subst hc
              exact ⟨_, capSig_gle_rev (KW.Soundness.chkArgs_gle args hch) hΓc'⟩
          rwa [show [c].filterMap Γ'.lvl = [l] by simp [hl']] at h
        -- the perform enters `c`'s instance: where it reaches a `finally` `self`, weir's point
        -- entered the own capability and ran a quiet `reentryCheck`
        have hre : Γ'.reentryOk p (Γ'.entered [l]) = true := by
          have h := corrN_reentryOk hc' hi.noself (caps := [c])
            (fun c' hc => by rw [List.mem_singleton] at hc; subst hc; exact ⟨ci, hb⟩)
            fun c' hc ci' u hb' hu hue => by
              rw [List.mem_singleton] at hc; subst hc
              rw [hb] at hb'; cases hb'
              exact hre3 (any_contains_of hu (perfHere_enters (op := op) (k := k') hue))
          rwa [show [c].filterMap Γ'.lvl = [l] by simp [hl']] at h
        have hu := use_loc (p := p) (E := Γ'.entered [l]) hc'.locCtx (fun n hn => (haos' n hn).locNode)
          hvo hre
        simp only [W2.chk, hΓc, hks, hfo', hl, hch, hu, hopTy, W2.tyOs, hnr, Bool.false_eq_true,
          ite_false]
      · simp only [W2.chk, hΓc, hks, hfo', hl, hch, ite_true]
  have hsub : ∀ o1 o2 : Eff, EffLe x.1 ((x.1.join o1).join o2) :=
    fun _ _ => (effLe_join_left _ _).trans (effLe_join_left _ _)
  cases dead
  · obtain ⟨hcorr, hlive, _, haos, hpo⟩ := hdead rfl
    have hcorr2 := (hdead2 rfl).1
    have hok : W2.opTy k' od ≠ .never → Corr p s2j s2j.flow (Guarded s2j) cm (binds s.ctx) Γ' mk ∧
        s2j.flow.dead = false ∧ CTy.of (W2.opTy k' od) = CTy.of (W2.opTy k' od) ∧
        W4.tyW4 (W2.opTy k' od) = true := fun hn => ⟨hcorr, hlive, rfl, call_opTy_w4 hret hn⟩
    have hos : ∀ n ∈ W2.tyOs (W2.opTy k' od) (Γ'.reach aos), ValNode n :=
      fun n hn => corr_reach_val_alive hcorr2 haos
        (call_chkArgs_alive hi.frag.frag args hch hbl hai.2 (Corr.bnd hi.corr)) n (tyOs_sub hn)
    cases hab' : W2.kindAb ks
    · refine ⟨⟨W2.opTy k' od, Γ', arr ++ [], W2.tyOs (W2.opTy k' od) (Γ'.reach aos)⟩, by rw [hW2]; simp [hab'],
        call_post hcS hc3 hw3 hf3 hok hos
          (fun _ => call_phi hcorr2 hi.noself hpo (hc3.frame.trans hcJ.frame) (hc3.clause.trans hcJ.clause)) (hsub _ _)
          heff hcauseA hescA hab hpend hheld hselfA hrepA habXA
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        fun hng => by simpa using harrOK hng⟩
    · obtain rfl := W2.kindLe_ab_eq hlek hab'
      have hed : (Check.kindEdges k').a = true := kindEdges_ab hab'
      have he' : EdgeSim p (CutP p C Γ' mk) s2j ((perfHere ci op k').aborts.map (·.1)) s3 :=
        h3.live rfl
      obtain ⟨haft, hA1, hA2, hA3, hA4, hA5, hA6⟩ := call_arrow (O := [op]) hi hgh.stack hcS hw2 hcorr hlive
        (KW.Soundness.chkArgs_gle args hch) he' hb (fun t ht => by
          rcases ht with ht | ⟨fs, ci', hci', o, ho, ls, hls, ht⟩
          · obtain rfl := call_nameLv_cap hi hb ht; exact perfHere_lvl hed
          · rw [hb] at hci'; cases hci'
            simp only [List.mem_singleton] at ho; subst ho
            exact (perfHere_esc hed hls ht).1)
      refine ⟨⟨W2.opTy k' od, Γ', arr ++ [⟨c, Γ', .never, [op]⟩], W2.tyOs (W2.opTy k' od) (Γ'.reach aos)⟩,
        by rw [hW2]; simp [hab', haft],
        call_post hcS hc3 hw3 hf3 hok hos
          (fun _ => call_phi hcorr2 hi.noself hpo (hc3.frame.trans hcJ.frame) (hc3.clause.trans hcJ.clause)) (hsub _ _)
          heff hcauseA hescA hab hpend hheld hselfA hrepA habXA
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
        fun hng r hr => ?_⟩
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact ⟨ci.level, .inl ⟨ci, hb, rfl⟩, guard_join_left (guard_join_right (perfHere_lvl hed))⟩
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hA1
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hA2
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hA3
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact call_cap_ne_self hi hb
      · intro r hr ci' hci' sg' hsg'
        simp only [List.mem_singleton] at hr; subst hr
        rw [hb] at hci'; cases hci'
        rw [hΓc'] at hsg'; cases hsg'
        refine ⟨by simp, fun op' hop' => ?_⟩
        simp only [List.mem_singleton] at hop'; subst hop'
        obtain ⟨cc, hcc, hh⟩ := kindCause_holdsOp hk hks hab'
        exact ⟨cc, effLe_join_left _ _ _ cc (effLe_join_right _ _ _ cc (perfHere_why hed hcc)), hh⟩
      · intro r hr t fs hesc
        simp only [List.mem_singleton] at hr; subst hr
        obtain ⟨ci', hci', o, ho, ls, hls, ht⟩ := hesc
        rw [hb] at hci'; cases hci'
        simp only [List.mem_singleton] at ho; subst ho
        obtain ⟨h1, h2⟩ := perfHere_esc hed hls ht
        exact ⟨guard_join_left (guard_join_right h1),
          fun c' hc' => effLe_join_left _ _ _ c' (effLe_join_right _ _ _ c' (h2 c' hc'))⟩
      · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hA5
      · intro r hr t h1 htw; simp only [List.mem_singleton] at hr; subst hr
        exact hA6 t h1 htw
      · simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact harrOK hng r hr
        · exact hA4
  · refine ⟨⟨.never, Γ', arr ++ [], []⟩, by rw [hW2]; simp,
      call_post hcS hc3 hw3 hf3 (fun h => absurd rfl h) (by simp) (fun h => absurd rfl h) (hsub _ _)
        heff hcauseA hescA hab hpend hheld
        hselfA hrepA habXA (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp),
      fun hng => by simpa using harrOK hng⟩

/-! ## `call` -/

theorem call_qs_lookupLocal {x : String} {s : St} :
    QS (Check.lookupLocal x) s fun r s' => s' = s ∧
      (r = none → ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) ≠ some (.loc id)) := by
  unfold Check.lookupLocal
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_lookup ?_)
  intro _ _
  split
  · exact qs_pure ⟨rfl, by simp⟩
  · rename_i h
    exact qs_pure ⟨rfl, fun _ id he => h id he⟩

theorem call_fnDecl {p : Program} {f : String} {fd : FnDecl} (hp : DeclW3 p)
    (h : Check.fnDecl p f = some fd) :
    findFn p f = some fd ∧ fd ∈ p.fns ∧ (fd.params.map (·.ty)).all W4.tyW4 = true ∧
      W4.retW4 fd.ret = true := by
  have hf : findFn p f = some fd := h
  have hm := List.mem_of_find?_eq_some hf
  refine ⟨hf, hm, ?_, (hp.fnSig fd hm).2⟩
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  exact fun q hq => (hp.fnSig fd hm).1 q hq

/-- A supplied capability `supplyCheck` finds no fault with satisfies the bound (R-Bound). -/
theorem call_sat_of {p : Program} {cp : CapParam} {ci : CapInfo} {bd : Check.Bound}
    (hv : bd.violations ci.sig true = []) (he1 : cp.effect = ci.sig.effect)
    (he2 : bd.sig.effect = cp.effect)
    (hops : ∀ op ∈ bd.sig.kinds.map (·.1), op ∈ (W2.effOps p cp.effect).map (·.name))
    (hok : CapOK p ci.sig) : (toSig ci.sig).sat (toSig bd.sig) = true := by
  simp only [Check.Bound.violations, List.append_eq_nil_iff] at hv
  obtain ⟨⟨⟨⟨⟨hks, -⟩, -⟩, -⟩, -⟩, -⟩ := hv
  rw [List.filterMap_eq_nil_iff] at hks
  unfold W2.Sig.sat toSig
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨he1.symm.trans he2.symm, ?_⟩
  rintro ⟨op, kb⟩ hmem
  have hop := hops op (List.mem_map_of_mem (f := (·.1)) hmem)
  obtain ⟨od, hod, rfl⟩ := List.mem_map.mp hop
  obtain ⟨sk, hsk⟩ := Option.isSome_iff_exists.mp (hok od (he1 ▸ hod))
  have := hks (od.name, kb) hmem
  simp only [hsk] at this
  simp only [hsk, Option.any_some]
  rw [← call_kindConforms]
  revert this
  cases Check.kindConforms kb sk <;> simp

theorem call_capArgSat {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {caps : List String} {got : List CapInfo} {fd : FnDecl} {bounds : List Check.Bound}
    (hi : Inv p C s Γ cm mk) (hfd : fd ∈ p.fns) (hgl : got.length = caps.length)
    (hgb : ∀ x c, (x, c) ∈ caps.zip got → ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap c))
    (hpl : fd.caps.length = got.length)
    (heff : ∀ cp c, (cp, c) ∈ fd.caps.zip got → cp.effect = c.sig.effect)
    (hsm : ∀ smk, s.known.lookup (.body fd.name) = some smk → bounds = smk.bounds)
    (hv : ∀ x ∈ (fd.caps.zip got).zip bounds, x.2.violations x.1.2.sig true = []) :
    fd.caps.length = caps.length ∧
      (caps.zip (W2.fnSigs p C fd)).all (fun (c, b) => W2.capArgSat Γ c b) = true ∧
      (caps.zip (W2.fnCalls p C fd)).all (fun (c, b) => W2.capArgSat Γ c b) = true := by
  obtain ⟨smk, hl, hsig, hcalls, hlen, hcb⟩ := hi.known.fns fd hfd
  rw [hsm smk hl] at hv
  -- the capability argument `j` satisfies the full bound `j`
  have core : ∀ j (h1 : j < caps.length), j < smk.bounds.length → ∃ sg,
      capSig (Γ.find caps[j]) = some sg ∧ sg.sat (toSig smk.bounds[j].sig) = true := by
    intro j h1 h2'
    have hjg : j < got.length := by omega
    have hjf : j < fd.caps.length := by omega
    have hbind := hgb caps[j] got[j] (call_idx_zip h1 hjg)
    obtain ⟨sg, hΓ, hok, hle⟩ := call_corr_find_cap hi.corr (call_cap_ne_self hi hbind) hbind
    have hz : j < (fd.caps.zip got).length := by simp; omega
    have hv' := hv _ (call_idx_zip hz h2')
    have hcp := hcb _ (call_idx_zip hjf h2')
    have he1 := heff _ _ (call_idx_zip hjf hjg)
    simp only [List.getElem_zip] at hv'
    exact ⟨sg, hΓ, sat_narrow hle (call_sat_of hv' he1 hcp.1 hcp.2.2 hok)⟩
  refine ⟨by omega, ?_, ?_⟩
  · rw [hsig, List.all_eq_true]
    rintro ⟨c, b⟩ hcb'
    obtain ⟨j, h1, h2, rfl, rfl⟩ := call_zip_idx hcb'
    have h2' : j < smk.bounds.length := by simpa [pauseB_length] using h2
    obtain ⟨sg, hΓ, hsat⟩ := core j h1 h2'
    have hbj : (pauseB smk)[j] = sigPause (toSig smk.bounds[j].sig) (pauseOf smk j) := by
      simp [pauseB]
    rcases capSig_cases hΓ with he | ⟨i, he, rfl⟩ <;>
      simp only [W2.capArgSat, he, hbj] <;>
      exact sat_sub hsat rfl fun x hx => (mem_sigPause.mp hx).1
  · rw [hcalls, List.all_eq_true]
    rintro ⟨c, b⟩ hcb'
    obtain ⟨j, h1, h2, rfl, rfl⟩ := call_zip_idx hcb'
    have h2' : j < smk.bounds.length := by simpa [narrowB_length] using h2
    obtain ⟨sg, hΓ, hsat⟩ := core j h1 h2'
    have hbj : (narrowB smk)[j] =
        sigDrop (sigPause (toSig smk.bounds[j].sig) (pauseOf smk j)) (keepOf smk j) := by
      simp [narrowB]
    rcases capSig_cases hΓ with he | ⟨i, he, rfl⟩ <;>
      simp only [W2.capArgSat, he, hbj] <;>
      exact sat_drop _ (sat_sub hsat rfl fun x hx => (mem_sigPause.mp hx).1)

/-- A call's abort point through a capability is by some op (`abOn`'s witnesses). -/
theorem call_abOps_ne {s b : W2.Sig} (h : s.abOn b = true) : s.abOps b ≠ [] := by
  unfold W2.Sig.abOn at h
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
  unfold W2.Sig.abOps
  exact List.ne_nil_of_mem (List.mem_map_of_mem (f := (·.1)) (List.mem_filter.mpr ⟨hx, hp⟩))

set_option maxHeartbeats 16000000 in
theorem simK_call {p : Program} {C : W2.Cert} {n : Nat} (hA : SimA p C n) (hcA : CtlA p n)
    (hcB : CtlB p n) (hcut : CutB p C n) (hFA : FrA p n) (hFB : FrB p n) :
    ∀ l f ts caps args, 3 * wd (.call l f ts caps args) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.call l f ts caps args) (n + 1 + 1 - 3 * wd (.call l f ts caps args)) := by
  intro l f ts caps args hd s Γ cm mk hw2 hsyn hai hvis _ hgi hi hgh
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hm := hi.mute
  simp only [codeS1, Bool.and_eq_true, List.isEmpty_iff] at hw2
  obtain ⟨⟨rfl, hin'⟩, hasg⟩ := hw2
  have hsyn' : synOKL args = true := by simpa [synOK] using hsyn
  have hd' : 3 * wdL args + 1 < n := by rw [call_wd] at hd; omega
  have hfv : W2.fv (.call l f [] caps args) = W2.fvs args := by simp [W2.fv]
  have hvis' : ∀ a ∈ args, Vis Γ mk a := fun a ha => hvis.sub
    (fun x hx => by rw [hfv]; exact call_mem_fv ha x hx)
    (fun x hx => List.mem_append_left _ (nd_mem ha x hx))
  simp only [noGuard]
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono call_qs_lookupLocal
    fun r s1 h1 _ _ => ?_)
  obtain ⟨hs1, hr⟩ := h1
  subst s1
  split
  · exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i hnl
  have hr' := hr (by simpa using hnl)
  split
  case h_2 => exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
  rename_i fd hfd0
  rw [hi.prog] at hfd0
  obtain ⟨hff, hfdm, htw, hret⟩ := call_fnDecl hi.decl hfd0
  have hsig : (W4.sigOf p).fn f = fd.params.map (·.ty) := by simp [W4.sigOf, hff]
  rw [Check.resolveCapsG_free (hi.winv.prog ▸ hi.winv.mutFree.prog)]
  have hbl : W4.argsOkTs (fd.params.map (·.ty)) args = true := hsig ▸ hai.1
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_resolveCaps hm)
    fun r s1 h1 _ _ => ?_)
  obtain ⟨hs1, got, rfl, hgl, hgb⟩ := h1
  subst s1
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_matchCapParams hm)
    fun ok s1 h1 _ _ => ?_)
  obtain ⟨hs1, rfl, hpl, heffc⟩ := h1
  subst s1
  have hprog : Check.usesMut s.prog = false := hi.winv.prog ▸ hi.winv.mutFree.prog
  simp only [Check.callFooting_free hprog, Check.keptOperands_free hprog, Check.callOperands_free hprog, Check.callStores_free hprog, Check.callInst_free hprog,
    Check.callResultOrigins_free hprog, Check.callOwners_free hprog, Check.callAfterArgs_free hprog,
    Check.callTypes_free hprog, Check.entryEnds_free hprog, List.append_nil, CTy.subst_nil, Bool.or_false, bind_assoc, pure_bind]
  have hpts : fd.params.map (fun prm => CTy.of prm.ty) = (fd.params.map (·.ty)).map CTy.of := by simp
  simp only [hpts]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_and
    (hA (fd.params.map (·.ty)) args (f :: caps) l s Γ cm mk hd' hin' hasg hsyn' hai.2 hvis' htw
      hbl (hgi.sub id id fun h => by
        rw [← takesPayload_goList]; simpa [Check.takesPayload, Check.takesPayload.go] using h) hi
      (hgh.mono (by gfuel)))
    (hcA _ args (f :: caps) l s hin' hi.winv ⟨hsyn', hgh.nt (b := noGuardL args)⟩))
    (hFA _ args (f :: caps) l s hin' hi.winv ⟨hsyn', hgh.nt (b := noGuardL args)⟩))
    fun x s2 ⟨h2, hfA2⟩ hm2 _ => ?_)
  obtain ⟨⟨hlen, hW⟩, _, hw2, hk2, -⟩ := h2
  rw [hm] at hm2
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_noop (by no_tac) ?_
  intro _ _
  qs_bindc
  qs_noopc
  intro _ _
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_forIn_id
    (fun x : (CTy × CTy) × Expr => (∀ u k, x.1.1 ≠ .queue u k) → x.1.1.hasErr = false →
      x.1.2 = .never ∨ x.1.2.hasErr = true ∨ x.1.1.same x.1.2 = true)
    (fun a b => by fr_tac) _ s2 hm2 fun a _ s3 hm3 => ?_) fun _ s3 h3 _ _ => ?_)
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_expectTy hm3)
      fun _ s4 ⟨h4, h4'⟩ _ _ => qs_pure ⟨h4, rfl, h4'⟩)
  obtain ⟨hs3, hQ⟩ := h3
  subst s3
  obtain ⟨Γ', arr, dead, aos, hch, hcS, _, hdead, heff, hab, hpend, harrOK, hheld, hselfA, hcauseA,
    hescA, hrepA, habXA⟩ := hW (call_tymatch htw hlen hQ)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono call_qs_calleeSummary
    fun sm s3 h3 _ _ => ?_)
  obtain ⟨hs3, hsm⟩ := h3
  qs_bindc
  qs_noopc
  intro _ _
  have hw3 := hw2.of_same hs3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_frameAllocCall hw3.mute)
    fun _ s4 hs4 _ _ => ?_)
  subst s4
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_supplyCheck hw3.mute)
    fun _ s4 h4 _ _ => ?_)
  obtain ⟨hs4, hv⟩ := h4
  subst s4
  qs_bindc
  refine qs_noopJ (noopJ_entryCheck _ _ _) fun s3j hj => ?_
  intro _ _
  replace hw3 := hw3.of_sameJ hj.sameJ
  replace hs3 : SameJ s2 s3j := hs3.sameJ.trans hj.sameJ
  qs_bindc
  qs_noopc
  intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_noop (by no_tac) ?_
  intro _ _
  have hfuel : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < n := fun g hg => by
    have := hgh.fuel g hg; rw [call_wd] at this; omega
  have hcS3 : Ctl p s s3j := hcS.trans (Ctl.of_sameJ hs3)
  have hgle := KW.Soundness.chkArgs_gle args hch
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (qs_pointCheck_sim hcB hFB hw3
    (pt_cut (L := dead = false) hcut hi hcS3 hw3 hgle hfuel (fun h => by
      obtain ⟨hcorr, hlive, _⟩ := hdead h
      exact ⟨hcorr.of_sameJ hs3, by rw [hs3.flow.dead]; exact hlive⟩) (fun h => FrLive.sameJ hs3 (hfA2 h))
      (chkArgs_maskCl hi.frag.frag args hin' (CorrN.len hi.corr) hvis' hgi.1 hch).1
      -- a guard in force in a clause: the operands are `bfree` over an `ImmCtx` context (`GImm`)
      fun hg hc => (chkArgs_imm (P := ImmNode) hi.decl.inert hi.cert.borrows args hin'
        (by simpa [bfree] using (hgi.2.1 ⟨.inr hg, hc⟩).1) (hgi.2.1 ⟨.inr hg, hc⟩).2
        hi.corr.instIn hch).1))
    (qs_pointCheck_reentry hw3.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) hw3.mute))
    fun _ s5 ⟨h5, hre5⟩ _ _ => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_noop (noop_handedConflict _ _ _ _)
      fun _ _ => qs_loanResult_any fun _ _ h6 => qs_pure (call_loan_post h6 ?_)))
  have hc5 := h5.ctl
  have hw5 := h5.winv
  have hf5 := h5.flow
  obtain ⟨hcl, hall, hall2⟩ := call_capArgSat hi hfdm hgl hgb hpl heffc
    (fun smk h => (hsm smk (by rw [hcS.keeps.known]; exact h)).1) hv
  have hnf : ∀ t o, Γ.find f ≠ some (.loc t o) := fun t o h => by
    obtain ⟨id, hid⟩ := call_corr_find_loc hi.corr (.inl ⟨t, o, h⟩); exact hr' id hid
  have hnh : ∀ t, Γ.find f ≠ some (.held t) := fun t h => by
    obtain ⟨id, hid⟩ := call_corr_find_loc hi.corr (.inr (.inl ⟨t, h⟩)); exact hr' id hid
  have hnref : ∀ r, Γ.find f ≠ some (.ref r) := fun r h => by
    obtain ⟨id, hid⟩ := call_corr_find_loc hi.corr (.inr (.inr ⟨r, h⟩)); exact hr' id hid
  have hW2 : ∀ Γk, (dead = false → W2.callUse p C Γ' fd.name caps aos = some Γk) →
      W2.chk p C Γ (.call l f [] caps args) =
      if dead then some ⟨.never, Γ', arr, []⟩
      else if (W2.callArrs caps (W2.fnCalls p C fd) Γk).all (fun r => Γk.abortFreeTo p r.cap) then
        some ⟨fd.ret, Γk, arr ++ W2.callArrs caps (W2.fnCalls p C fd) Γk,
          W2.tyOs fd.ret (Γk.reach aos ++ W2.callBorrows C fd.name caps Γk)⟩ else none := by
    intro Γk hk
    rw [W2.chk]
    split
    · exact absurd ‹_› (hnf _ _)
    · exact absurd ‹_› (hnh _)
    · exact absurd ‹_› (hnref _)
    · have h := ‹findFn p f = none›; rw [hff] at h; cases h
    · have h := ‹findFn p f = some _›; rw [hff] at h; cases h
      simp only [hcl, hall, hall2, and_self, ite_true, hch]
      cases dead
      · simp only [Bool.false_eq_true, ite_false, hk rfl]
      · rfl
  have hsub : ∀ o1 o2 : Eff, EffLe x.1 ((x.1.join o1).join o2) :=
    fun _ _ => (effLe_join_left _ _).trans (effLe_join_left _ _)
  have hab3 : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → GuardsLe s t →
      ∃ F, s3j.aborted.lookup t = some F ∧
      F.dead = false ∧ RecRel p s3j F t cm (binds s.ctx) r.ctx mk := by
    intro r hr t h1 h2 hG
    obtain ⟨F, hF, hd, hcF⟩ := hab r hr t h1 h2 hG
    exact ⟨F, by rw [hs3.aborted]; exact hF, hd,
      RecRel.of_ctx (by rw [hs3.ctx]) (by rw [hs3.ctx]) (by rw [hs3.ctx]) hcF
        (call_hb (by rw [hs3.ctx])) (by rw [hs3.ctx]; exact HdrEq.refl _)⟩
  have habX3 : ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs →
      CrossAb p C s Γ mk s3j t r.cap r.ctx := fun r hr t h1 h2 =>
    CrossAb.ext (a := s2) (b := s3j) (AbExt.of_eq hs3.aborted)
      ⟨by rw [hs3.ctx]; exact Nat.le_refl _, fun _ _ h => by rw [hs3.ctx]; exact h⟩ (by rw [hs3.ctx])
      (by rw [hs3.ctx])
      (habXA r hr t h1 h2) (call_hb (by rw [hs3.ctx])) (by rw [hs3.ctx]; exact HdrEq.refl _)
  cases dead
  · obtain ⟨hcorr, hlive, _, haos, hpo⟩ := hdead rfl
    have hcorr3 : Corr p s3j s3j.flow (Guarded s3j) cm (binds s.ctx) Γ' mk := hcorr.of_sameJ hs3
    have hcapj : ∀ c ∈ caps, ∃ j, ∃ hj : j < got.length,
        ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap got[j]) := fun c hc => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
      have hjc : j < caps.length := (List.getElem?_eq_some_iff.mp hj).1
      exact ⟨j, by omega, hgb c _ (List.mem_of_getElem?
        (List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem (by omega)⟩))⟩
    -- the call enters its capability arguments' instances: where one reaches a `finally` `self`,
    -- weir's point entered the own capability and ran a quiet `reentryCheck`
    have hre : Γ'.reentryOk p (Γ'.entered (caps.filterMap Γ'.lvl)) = true :=
      corrN_reentryOk hcorr3 hi.noself
        (fun c hc => let ⟨j, _, hb⟩ := hcapj c hc; ⟨_, hb⟩)
        fun c hc ci u hb hu hue => by
          obtain ⟨j, hj, hb'⟩ := hcapj c hc
          rw [hb] at hb'; cases hb'
          have hmem : (got[j], j) ∈ got.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp
          exact hre5 (any_contains_of hu (callEff_enters hmem hue))
    -- a borrow operand's origins are outside the unit or locals by level: the callee uses
    -- nothing of the context
    have hcu : W2.callUse p C Γ' fd.name caps aos = some Γ' :=
      callUse_loc hcorr.locCtx (fun n hn => (haos n hn).locNode) hi.cert.modes hi.cert.loans
        (varOut_of_corr hcorr hi.noself (KW.Soundness.Ctx.Pw.refl Shrinks.refl Γ')
          (KW.Soundness.Ctx.GLe.refl Γ')
          (fun n hn => let ⟨j, hj, _⟩ := hpo.2.2.1 n hn; ⟨j, hj⟩) caps fun c hc => by
            obtain ⟨j, _, hb⟩ := hcapj c hc
            obtain ⟨sg, h, -⟩ := call_corr_find_cap hcorr (call_cap_ne_self hi hb) hb
            exact ⟨sg, h⟩) hre
    have hlive3 : s3j.flow.dead = false := by rw [hs3.flow.dead]; exact hlive
    have hok : fd.ret ≠ .never → Corr p s3j s3j.flow (Guarded s3j) cm (binds s.ctx) Γ' mk ∧
        s3j.flow.dead = false ∧ CTy.of fd.ret = CTy.of fd.ret ∧ W4.tyW4 fd.ret = true :=
      fun hn => ⟨hcorr3, hlive3, rfl, tyW4_of_retW4 hret hn⟩
    -- each abort point of the call: through argument `j`, by ops the callee may abort through,
    -- each with a cause of the call's edge that holds by it
    have key : ∀ r ∈ W2.callArrs caps (W2.fnCalls p C fd) Γ', ∃ ci j,
        ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) ∧ (ci, j) ∈ got.zipIdx ∧
        r.ctx = Γ' ∧ r.ops ≠ [] ∧ ∀ sg, capSig (Γ.find r.cap) = some sg → ∀ op ∈ r.ops,
          ∃ cc ∈ ci.kindsCause Check.ONLY_A ((some sm).bind (·.abortOps j)),
            ((some sm).bind (·.abortOps j)).all (·.contains op) = true ∧ HoldsOp sg ci.uid op cc := by
      intro r hr
      obtain ⟨j, c, b, sg, hcj, hbj, hΓ'c, hab', rfl⟩ := callArrs_mem_idx hr
      have hjc : j < caps.length := (List.getElem?_eq_some_iff.mp hcj).1
      have hjg : j < got.length := by omega
      have hb : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap got[j]) :=
        hgb c got[j] (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcj, List.getElem?_eq_getElem hjg⟩))
      have hmem : (got[j], j) ∈ got.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp
      refine ⟨got[j], j, hb, hmem, rfl, call_abOps_ne hab', fun sg' hΓc op hop => ?_⟩
      obtain ⟨sg2, hΓ2, -, hle⟩ := call_corr_find_cap hcorr (call_cap_ne_self hi hb) hb
      rw [hΓ'c] at hΓ2; cases hΓ2
      have hΓc' := capSig_gle (KW.Soundness.chkArgs_gle args hch) hΓ'c
      rw [hΓc'] at hΓc; cases hΓc
      obtain ⟨smk, hl, -, hcalls, -, -⟩ := hi.known.fns fd hfdm
      obtain ⟨hsb, hsa⟩ := hsm smk (by rw [hcS.keeps.known]; exact hl)
      rw [hcalls] at hbj
      obtain ⟨bd, -, rfl⟩ := narrowB_get hbj
      unfold W2.Sig.abOps at hop
      obtain ⟨⟨op', kb⟩, hmem', rfl⟩ := List.mem_map.mp hop
      simp only [List.mem_filter, Bool.and_eq_true] at hmem'
      obtain ⟨hmemb, hkb, hsa2⟩ := hmem'
      cases hks : sg.kinds.lookup op' with
      | none => simp [hks] at hsa2
      | some ks =>
        simp only [hks, Option.any_some] at hsa2
        obtain ⟨kw, hkw, hlek⟩ := hle.2.1 op' ks hks
        obtain rfl := W2.kindLe_ab_eq hlek hsa2
        have hkeep : ((some sm).bind (·.abortOps j)).all (·.contains op') = true := by
          have hk : keepOf smk j op' = true := by
            have := (mem_sigDrop.mp hmemb).2
            simpa [hkb] using this
          have hao : sm.abortOps j = smk.abortOps j := by
            unfold Check.Summary.abortOps; rw [hsa]
          simp only [Option.bind_some, hao]
          exact hk
        obtain ⟨cc, hcc, -, hh⟩ := callEff_holdsOp (dv := false) hmem hkw hks hsa2 hkeep
        exact ⟨cc, hcc, hkeep, hh⟩
    -- the levels each reaches: its capability's, and its ops' clauses' escapes, with their causes
    have hlvs : ∀ r ∈ W2.callArrs caps (W2.fnCalls p C fd) Γ', ∃ ci,
        ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) ∧ r.ctx = Γ' ∧ ∀ dv,
          (∀ t, ALv s r.cap r.ops t → t ∈ (Check.callEff got (some sm) dv).aborts.map (·.1)) ∧
          (∀ t fs, EscLv s r.cap r.ops t fs → t ∈ (Check.callEff got (some sm) dv).aborts.map (·.1) ∧
            ∀ c ∈ fs, c ∈ (Check.callEff got (some sm) dv).abortsWhy (· == t)) := by
      intro r hr
      obtain ⟨ci, j, hb, hmem, hctx, hne, hz⟩ := key r hr
      obtain ⟨sg, hΓc, -⟩ := call_corr_find_cap hi.corr (call_cap_ne_self hi hb) hb
      have hesc : ∀ dv t fs, EscLv s r.cap r.ops t fs →
          t ∈ (Check.callEff got (some sm) dv).aborts.map (·.1) ∧
            ∀ c ∈ fs, c ∈ (Check.callEff got (some sm) dv).abortsWhy (· == t) := by
        intro dv t fs hesc
        obtain ⟨ci', hci', o, ho, ls, hls, ht⟩ := hesc
        rw [hb] at hci'; cases hci'
        obtain ⟨cc, hcc, hk, -⟩ := hz sg hΓc o ho
        exact callEff_esc hmem hcc hls hk ht
      refine ⟨ci, hb, hctx, fun dv => ⟨fun t ht => ?_, hesc dv⟩⟩
      rcases ht with ht | ⟨fs, ht⟩
      · obtain rfl := call_nameLv_cap hi hb ht
        obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨cc, hcc, -⟩ := hz sg hΓc op hop
        exact level_of_abortsWhy (callEff_why hmem hcc)
      · exact (hesc dv t fs ht).1
    have he' : EdgeSim p (CutP p C Γ' mk) s3j _ s5 := h5.live rfl
    have hallA : (W2.callArrs caps (W2.fnCalls p C fd) Γ').all (fun r => Γ'.abortFreeTo p r.cap) = true := by
      refine List.all_eq_true.mpr fun r hr => ?_
      obtain ⟨ci, hb, _, hlv⟩ := hlvs r hr
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).1
    -- a borrow result's origins are what its operands reach (`callBorrows` is empty)
    have hcb : W2.callBorrows C fd.name caps Γ' = [] := by simp [W2.callBorrows, hi.cert.borrows]
    refine ⟨⟨fd.ret, Γ', arr ++ W2.callArrs caps (W2.fnCalls p C fd) Γ', W2.tyOs fd.ret (Γ'.reach aos)⟩,
      by rw [hW2 Γ' (fun _ => hcu)]; simp [hallA, hcb],
      call_post hcS3 hc5 hw5 hf5 hok
        (fun n hn => corr_reach_val_alive hcorr haos
          (call_chkArgs_alive hi.frag.frag args hch hbl hai.2 (Corr.bnd hi.corr)) n (tyOs_sub hn))
        (fun _ => call_phi hcorr hi.noself hpo (by rw [hc5.frame, hs3.ctx]) (by rw [hc5.clause, hs3.ctx]))
        (hsub _ _) heff
        hcauseA hescA hab3 hpend hheld hselfA hrepA habX3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun hng r hr => ?_⟩
    · intro r hr
      obtain ⟨ci, hb, _, hlv⟩ := hlvs r hr
      exact ⟨ci.level, .inl ⟨ci, hb, rfl⟩,
        guard_join_left (guard_join_right ((hlv _).1 _ (.inl (.inl ⟨ci, hb, rfl⟩))))⟩
    · intro r hr t h1 h2 hG
      obtain ⟨ci, hb, hctx, hlv⟩ := hlvs r hr
      rw [hctx]
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.1 t h1 h2 hG
    · intro r hr
      obtain ⟨ci, hb, _, hlv⟩ := hlvs r hr
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.2.1
    · intro r hr
      obtain ⟨ci, hb, hctx, hlv⟩ := hlvs r hr
      rw [hctx]
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.2.2.1
    · intro r hr
      obtain ⟨ci, hb, _, _⟩ := hlvs r hr
      exact call_cap_ne_self hi hb
    · intro r hr ci' hci' sg hsg
      obtain ⟨ci, j, hb, hmem, _, hne, hz⟩ := key r hr
      rw [hb] at hci'; cases hci'
      refine ⟨hne, fun op hop => ?_⟩
      obtain ⟨cc, hcc, -, hh⟩ := hz sg hsg op hop
      exact ⟨cc, effLe_join_left _ _ _ cc (effLe_join_right _ _ _ cc (callEff_why hmem hcc)), hh⟩
    · intro r hr t fs hesc
      obtain ⟨ci, hb, _, hlv⟩ := hlvs r hr
      exact ⟨guard_join_left (guard_join_right ((hlv _).2 t fs hesc).1), fun c hc =>
        effLe_join_left _ _ _ c (effLe_join_right _ _ _ c (((hlv _).2 t fs hesc).2 c hc))⟩
    · intro r hr
      obtain ⟨ci, hb, hctx, hlv⟩ := hlvs r hr
      rw [hctx]
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.2.2.2.2.1
    · intro r hr t h1 htw
      obtain ⟨ci, hb, hctx, hlv⟩ := hlvs r hr
      rw [hctx]
      exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.2.2.2.2.2 t h1 htw
    · simp only [List.mem_append] at hr
      rcases hr with hr | hr
      · exact harrOK hng r hr
      · obtain ⟨ci, hb, hctx, hlv⟩ := hlvs r hr
        rw [hctx]
        exact (call_arrow hi hgh.stack hcS3 hw3 hcorr3 hlive3 hgle he' hb (hlv _).1).2.2.2.2.1
  · refine ⟨⟨.never, Γ', arr ++ [], []⟩, by rw [hW2 Γ' (fun h => by cases h)]; simp,
      call_post hcS3 hc5 hw5 hf5 (fun h => absurd rfl h) (by simp) (fun h => absurd rfl h) (hsub _ _) heff
        hcauseA hescA hab3 hpend hheld
        hselfA hrepA habX3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp),
      fun hng => by simpa using harrOK hng⟩

end KW.Refine
