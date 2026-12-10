/-
The case `if c { t } else { f }` of the expression simulation, its frame lemma and its `Good`
lemma: both branches from the flow after `c`, then the join of the two flows (`mergePaths`).
-/
module

public import KW.Refine.SimSeqLet
public import KW.Refine.EdgeSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- The state with its flow replaced. -/
abbrev seqReset (s : St) (f : Flow) : St := { s with flow := f }

/-- A generation of a later state is unowned on an earlier state's flow: an old local keeps its
kind (`LocExt`), and a newer one is past that flow's size. -/
theorem genU_flow_old {s s' : St} (hw : WInv p s) (hL : LocExt s s') {j : Nat}
    (hk : (s'.ctx.locals.getD j default).kind = .generation) : s.flow.get j = false := by
  by_cases hlt : j < s.ctx.locals.size
  · rw [hL.getD hlt] at hk; exact (hw.genU j hlt hk).2.1
  · exact Flow.get_ge (Nat.le_trans hw.flowSz (Nat.le_of_not_lt hlt))

/-- A branch's state with the flow it started from keeps the frame node owned (decision 2482). -/
theorem FrLive.reset {s3 s4 : St} (hfr : s4.ctx.frame = s3.ctx.frame) (h3 : FrLive s3)
    (h4 : FrLive s4) : FrLive (seqReset s4 s3.flow) := fun fr e => by
  have e4 : s4.ctx.frame = some fr := e
  exact ⟨(h3 fr (hfr.symm.trans e4)).1, (h4 fr e4).2⟩

/-- The join of two flows owning the frame node owns it (decision 2482). -/
theorem FrLive.merge {s4 s5 : St} {j : Flow} (hj : SeqMerge s5 s4.flow s5.flow j)
    (hfr : s5.ctx.frame = s4.ctx.frame) (h4 : FrLive s4) (h5 : FrLive s5) :
    FrLive (seqReset s5 j) := fun fr e => by
  have e5 : s5.ctx.frame = some fr := e
  exact ⟨hj.and (h4 fr (hfr.symm.trans e5)).1 (h5 fr e5).1, (h5 fr e5).2⟩

/-! ## The frame facts of the two branches and the join -/

theorem seq_reset_ctl {s3 s4 : St} (hc : Ctl p s3 s4) : Ctl p s3 (seqReset s4 s3.flow) :=
  ⟨hc.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), hc.scopes, hc.level, hc.withs, hc.guards,
   hc.pending, hc.clause, ⟨hc.locals.size, hc.locals.same⟩, fun _ _ => rfl, hc.ab, hc.frame, hc.resumeTy,
   fun fr id hfr hid hu ho => ⟨ho, (hc.forig fr id hfr hid hu ho).2⟩, hc.hdr⟩

theorem seq_reset_stk {s3 s4 : St} (h : StaleK s3 s4) : StaleK s3 (seqReset s4 s3.flow) :=
  fun fr id hfr hid hs => ⟨hs.1, (h fr id hfr hid hs).2⟩

theorem seq_reset_winv {s3 s4 : St} (hw3 : WInv p s3) (hc : Ctl p s3 s4) (hw4 : WInv p s4) :
    WInv p (seqReset s4 s3.flow) :=
  { hw4 with
    abPend := fun u F hF id hid hl => by
      rw [hw4.abPend u F hF id hid hl]
      exact hc.pend id (by rw [← hc.pending]; exact hid)
    flowSz := Nat.le_trans hw3.flowSz hc.locals.size
    genU := fun j hj hk => by
      obtain ⟨k1, -, k3⟩ := hw4.genU j hj hk
      exact ⟨k1, genU_flow_old hw3 hc.locals hk, k3⟩
    stack := hw4.stack.of_ctx rfl }

theorem seq_reset_keep {N : List String} {s3 s4 : St} (hk : Keep N s3 s4) :
    Keep N s3 (seqReset s4 s3.flow) :=
  ⟨fun _ _ _ h => h, hk.paths, hk.old⟩

/-- What the first branch's end shares with the second's: its locals, clause, guards and abort
paths carried on (not a `Ctl`: the second branch starts from the condition's flow). -/
theorem seq_reset_back {s3 s4 s5 : St} (_hc4 : Ctl p s3 s4) (hc5 : Ctl p (seqReset s4 s3.flow) s5) :
    LocExt s4 s5 ∧ s5.ctx.clause = s4.ctx.clause ∧ s5.ctx.guards = s4.ctx.guards ∧ AbExt p s4 s5 :=
  ⟨⟨hc5.locals.1, hc5.locals.2⟩, hc5.clause, hc5.guards,
    (AbExt.of_eq (s' := seqReset s4 s3.flow) rfl).trans hc5.ab ⟨Nat.le_refl _, fun _ _ h => h⟩⟩

theorem seq_merge_pend {s3 s4 s5 : St} {j : Flow} (hc4 : Ctl p s3 s4)
    (hc5 : Ctl p (seqReset s4 s3.flow) s5) (hj : SeqMerge s5 s4.flow s5.flow j) :
    ∀ id ∈ s5.ctx.pending, j.get id = s5.flow.get id := fun id hid => by
  have hc4' := seq_reset_ctl hc4
  rw [(hc4'.trans hc5).pending] at hid
  refine hj.eq ?_
  rw [hc4.pend id hid, hc5.pend id (by rw [hc4'.pending]; exact hid)]

/-- The two branches and the join, from the state after the condition (a join keeps what both
sides have, so the frame relation starts there, not at either branch's end). -/
theorem seq_merge_ctl {s3 s4 s5 : St} {j : Flow} (hc4 : Ctl p s3 s4)
    (hc5 : Ctl p (seqReset s4 s3.flow) s5) (hj : SeqMerge s5 s4.flow s5.flow j) :
    Ctl p s3 (seqReset s5 j) :=
  have hc35 := (seq_reset_ctl hc4).trans hc5
  ⟨hc35.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), hc35.scopes, hc35.level, hc35.withs,
   hc35.guards, hc35.pending, hc35.clause, ⟨hc35.locals.1, hc35.locals.2⟩,
   fun id hid => (seq_merge_pend hc4 hc5 hj id (by rw [hc35.pending]; exact hid)).trans (hc35.pend id hid),
   fun t F hF => hc35.ab t F hF, hc35.frame, hc35.resumeTy,
   fun fr id hfr hid hu ho => by
     have o5 := hc35.forig fr id hfr hid hu ho
     refine ⟨?_, o5.2⟩
     show fr ∈ j.orig id
     cases hd : s4.flow.dead
     · exact hj.orig_l hd id fr (hc4.forig fr id hfr hid hu ho).1
     · rw [hj.eq_of_dead hd]; exact o5.1, hc35.hdr⟩

/-- The two branches and the join keep the dead frame node where both branches do (decision
1722). -/
theorem seq_merge_stk {s3 s4 s5 : St} {j : Flow} (hc4 : Ctl p s3 s4) (hst4 : StaleK s3 s4)
    (hst5 : StaleK (seqReset s4 s3.flow) s5) (hj : SeqMerge s5 s4.flow s5.flow j) :
    StaleK s3 (seqReset s5 j) :=
  have hst35 := (seq_reset_stk hst4).trans (seq_reset_ctl hc4) hst5
  fun fr id hfr hid hs =>
    ⟨hj.stale (hst4 fr id hfr hid hs).1 (hst35 fr id hfr hid hs).1, (hst35 fr id hfr hid hs).2⟩

/-- The two branches and the join: the context shape and the frame invariant. -/
theorem seq_if_cw {s3 s4 s5 : St} {j : Flow}
    (hc4 : Ctl p s3 s4) (hw4 : WInv p s4) (hc5 : Ctl p (seqReset s4 s3.flow) s5) (hw5 : WInv p s5)
    (hj : SeqMerge s5 s4.flow s5.flow j) :
    Ctl p s3 (seqReset s5 j) ∧ WInv p (seqReset s5 j) := by
  have hpe := seq_merge_pend hc4 hc5 hj
  refine ⟨seq_merge_ctl hc4 hc5 hj, ?_⟩
  exact { hw5 with
    abPend := fun u F hF id hid hl => by rw [hpe id hid]; exact hw5.abPend u F hF id hid hl
    flowSz := by
      refine Nat.le_trans hj.size (Nat.max_le.mpr ⟨?_, hw5.flowSz⟩)
      exact Nat.le_trans hw4.flowSz hc5.locals.size
    genU := fun i hi hk => by
      obtain ⟨k1, k2, k3⟩ := hw5.genU i hi hk
      refine ⟨k1, ?_, k3⟩
      show j.get i = false
      have h4 : s4.flow.get i = false := genU_flow_old hw4 ⟨hc5.locals.1, hc5.locals.2⟩ hk
      rcases hj with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, hg, _⟩
      · exact k2
      · exact h4
      · rw [hg, k2, Bool.and_false]
    stack := hw5.stack.of_ctx rfl }

/-- The two branches and the join, as a frame. -/
theorem seq_if_frame {N : List String} {s3 s4 s5 : St} {j : Flow} (hw3 : WInv p s3)
    (hc4 : Ctl p s3 s4) (hw4 : WInv p s4) (hk4 : Keep N s3 s4)
    (hc5 : Ctl p (seqReset s4 s3.flow) s5) (hw5 : WInv p s5) (hk5 : Keep N (seqReset s4 s3.flow) s5)
    (hj : SeqMerge s5 s4.flow s5.flow j) :
    Ctl p s3 (seqReset s5 j) ∧ WInv p (seqReset s5 j) ∧ Keep N s3 (seqReset s5 j) := by
  obtain ⟨hc6, hw6⟩ := seq_if_cw hc4 hw4 hc5 hw5 hj
  have hk35 := (seq_reset_keep hk4).trans hk5 (seq_reset_ctl hc4) hw3
  refine ⟨hc6, hw6, ⟨fun id hid hu ho => ?_, hk35.paths, hk35.old⟩⟩
  exact hj.and (hk4.flow id hid hu ho) (hk35.flow id hid hu ho)

/-! ## `if` as a frame -/

set_option maxHeartbeats 4000000 in
theorem ctlK_if (hCE : CtlE p n) (hCB : CtlB p n) : ∀ (l : Nat) (c t f : Expr),
    CtlAt p (Check.chkKind (n + 1)) (.if_ l c t f) := by
  intro l c t f s hw hwi hgs
  have hm := hwi.mute
  simp only [codeT, Bool.and_eq_true] at hw
  have hfc : ∀ y ∈ W2.fv c, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inl hy)
  have hft : ∀ y ∈ W2.fv t, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inr hy)
  have hff : ∀ y ∈ W2.fv f, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hy
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (hCE c s1 (w2T hw.1.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      fun ic s2 ⟨hc2, hw2, hk2, hst2⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hk3 : Keep (W2.fv (.if_ l c t f)) s s3 :=
    ((h1.keep.trans (hk2.mono hfc) (h1.ctl (p := p)) hwi).trans h3.keep (h1.ctl.trans hc2) hwi)
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, _⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hCB t s3 hw.1.2 hw3 (hgs.sub hc3.guards (by gpart) (by gpart)))
      fun ti s4 ⟨hc4, hw4, hk4, hst4⟩ hm4 _ => ?_)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hCB f (seqReset s4 s3.flow) hw.2 (seq_reset_winv hw3 hc4 hw4)
      (hgs.sub (hc3.trans hc4).guards (by gpart) (by gpart)))
      fun fi s5 ⟨hc5, hw5, hk5, hst5⟩ hm5 _ => ?_)
  have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
    (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
  subst hs6
  obtain ⟨hc6, hw6, hk6⟩ := seq_if_frame hw3 hc4 hw4 (hk4.mono hft) hc5 hw5 (hk5.mono hff) hj
  qs_bindc; apply qs_modifyFlow; intro _ _
  split
  · refine qs_pure ⟨hc3.trans hc6, hw6, hk3.trans hk6 hc3 hwi, fun ha hq => ?_⟩
    simp only [asgs, List.append_eq_nil_iff] at ha
    exact ((h1.stk.trans (h1.ctl (p := p)) (hst2 ha.1.1 (hq.ctl (h1.ctl (p := p))))).trans ((h1.ctl (p := p)).trans hc2)
      h3.stk).trans hc3 (seq_merge_stk hc4 (hst4 ha.1.2 (hq.ctl hc3))
        (hst5 ha.2 (show GuardsQ s4 from hq.ctl (hc3.trans hc4))) hj)
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
      (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

set_option maxHeartbeats 4000000 in
theorem goodK_if (hCE : CtlE p n) (hGE : GoodE p C n) (hCB : CtlB p n) (hGB : GoodB p C n) :
    ∀ (l : Nat) (c t f : Expr), 3 * wd (.if_ l c t f) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.if_ l c t f) := by
  intro l c t f hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hkc : 3 * wd c < n := by simp only [wd] at hk; omega
  have hkt : 3 * wd t + 1 < n := by simp only [wd] at hk; omega
  have hkf : 3 * wd f + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [synOK, Bool.and_eq_true] at hsyn
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hCE c s1 (w2T hw.1.1.1) (h1.winv hwi)
      (hgs.sub h1.guards (by gpart) (by gpart)))
      (hGE c hkc s1 sc hw.1.1.1 hsyn.1.1 (h1.winv hwi) (hgs.sub h1.guards (by gpart) (by gpart))
        (h1.glob hg) (h1.capScope hcs) (h1.bindTy hbt)))
      fun ic s2 ⟨⟨hc2, hw2, _, _⟩, _⟩ s3 h3 hm3 _ => ?_)
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hwi hg hcs hbt hc3
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, _⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB t s3 (w2T hw.1.1.2) hw3 (hgs.sub hc3.guards (by gpart) (by gpart)))
      (hGB t hkt s3 sc hw.1.1.2 hsyn.1.2 hw3 (hgs.sub hc3.guards (by gpart) (by gpart)) hg3 hcs3 hbt3))
      fun ti s4 ⟨⟨hc4, hw4, _, _⟩, hnt⟩ hm4 _ => ?_)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hc4' := hc3.trans (seq_reset_ctl hc4)
  obtain ⟨hg4, hcs4, hbt4⟩ := seq_good_pre hwi hg hcs hbt hc4'
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hGB f hkf (seqReset s4 s3.flow) sc hw.1.2 hsyn.2 (seq_reset_winv hw3 hc4 hw4)
      (hgs.sub hc4'.guards (by gpart) (by gpart)) hg4 hcs4
      hbt4) fun fi s5 hnf hm5 _ => ?_)
  have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
    (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, _⟩ _ _ => ?_)
  subst hs6
  qs_bindc; apply qs_modifyFlow; intro _ _
  split
  · rename_i ty hj
    exact qs_pure (by have := CTy.join_hasErr _ _ hnt hnf; rw [hj] at this; exact this)
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
      (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

/-! ## Types and contexts at the join -/

theorem seq_of_inj : ∀ {u v : Ty}, CTy.of u = CTy.of v → u = v := by
  intro u
  induction u with
  | ref u ih => intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.ref.injEq] at h; rw [ih h]
  | refMut u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.refMut.injEq] at h; rw [ih h]
  | cont u k ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.cont.injEq] at h; rw [ih h.1, h.2]
  | queue u k ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.queue.injEq] at h; rw [ih h.1, h.2]
  | box u ih => intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.box.injEq] at h; rw [ih h]
  | rref r u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.rref.injEq] at h; rw [h.1, ih h.2]
  | rbox r u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.rbox.injEq] at h; rw [h.1, ih h.2]
  | tracked b u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.tracked.injEq] at h; rw [h.1, ih h.2]
  | pool b u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.pool.injEq] at h; rw [h.1, ih h.2]
  | cons a b iha ihb =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.cons.injEq] at h
    rw [iha h.1, ihb h.2]
  | gen r u ih =>
    intro v h; cases v <;> simp only [CTy.of, reduceCtorEq, CTy.gen.injEq] at h; rw [h.1, ih h.2]
  | _ => intro v h; cases v <;> simp_all [CTy.of]

/-- A type `CTy.same` relates to a W₄ local type (a W₂ one or a shared borrow) is that type. -/
theorem seq_same4 {u : Ty} (hu : W4.tyW4 u = true) :
    ∀ {x : CTy}, (x.same (CTy.of u) = true ∨ (CTy.of u).same x = true) → x = CTy.of u := by
  induction u with
  | ref u ih =>
    intro x h
    simp only [W4.tyW4] at hu
    cases x with
    | ref t =>
      simp only [CTy.of, CTy.same] at h
      rw [ih hu h]; rfl
    | _ => simp_all [CTy.of, CTy.same]
  | _ =>
    intro x h
    first
    | (simp only [W4.tyW4, W2.tyW2, Bool.false_eq_true] at hu; done)
    | (cases x <;> simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.same]
       all_goals (rcases h with h | h <;> subst h <;> rfl))

/-- A W₄ type names no tracked or pool owner or `Gen` handle (S6 R6a). -/
theorem CTy.of_ownedIn_W4 {u : Ty} (hu : W4.tyW4 u = true) : (CTy.of u).ownedIn = false := by
  induction u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.ownedIn]

/-- A branch of W₄ type `u` joined with a branch of any other non-error type. -/
theorem seq_join_of {x z : CTy} {u : Ty} (hu : W4.tyW4 u = true) (hx : x ≠ .err)
    (h : x.join (CTy.of u) = some z ∨ (CTy.of u).join x = some z) : z = CTy.of u := by
  have hq : ∀ t k, CTy.of u ≠ .queue t k := fun t k e => by
    cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  have he : CTy.of u ≠ .err := by cases u <;> simp [CTy.of]
  have hn : CTy.of u ≠ .never := fun e => by cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  have hf : CTy.of u ≠ .fresh := by cases u <;> simp [CTy.of]
  have hot : ∀ r s, CTy.of u ≠ .tracked r s := fun r s e => by
    cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  have hop : ∀ r s, CTy.of u ≠ .pool r s := fun r s e => by
    cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  have hog : ∀ r s, CTy.of u ≠ .gen r s := fun r s e => by
    cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  have hoo := CTy.of_ownedIn_W4 hu
  rcases h with h | h <;> unfold CTy.join at h <;>
    simp only at h <;>
    split at h <;> simp_all
  all_goals (obtain ⟨hc, rfl⟩ := h; exact seq_same4 hu hc)

/-- `CorrN` of a flow that owns no more, and as much of every must-destroy local, keeping the
locals' origins (decision 2482, S1b). -/
theorem seq_corrN_flow {s : St} {f f' : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (h1 : ∀ id, f'.get id = true → f.get id = true)
    (h2 : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      f.get id = true → f'.get id = true) (h3 : OKeep s f f') :
    CorrN p s f' G X ν cm bs Γ mk := by
  have hmd : ∀ id t, LocOK s id t → W2.md p t = true → f.get id = true → f'.get id = true :=
    fun id t ⟨l, hl, _, hlt, htw⟩ hm hf => h2 id l hl (by rw [hlt, ← md_of p t htw]; exact hm) hf
  induction h with
  | nil => exact .nil _
  | loc hl hlv ho hg hc _ ih =>
    exact .loc hl hlv ⟨fun hw => ho.1 (h1 _ hw), fun hm ho' => hmd _ _ hl hm (ho.2 hm ho')⟩ hg hc ih
  | masked hl hlv _ ih => exact .masked hl hlv ih
  | held hl hlv hf _ ih => exact .held hl hlv (fun hm => hmd _ _ hl hm (hf hm)) ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst a1 a2 a3 a4 a5 a6 _ ih => exact .inst a1 a2 a3 a4 a5 a6 ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS a1 a2 a3 _ ih => exact .selfS a1 a2 (a3.lose h1) ih
  | ref hl hlv hr hφ _ ih => exact .ref hl hlv hr (hφ.keep hl.lt h3) ih

/-- `Corr` of a flow that owns no more, and as much of every must-destroy local, keeping the
locals' origins (decision 2482, S1b). -/
theorem seq_corr_flow {s : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) (h1 : ∀ id, f'.get id = true → f.get id = true)
    (h2 : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      f.get id = true → f'.get id = true) (h3 : OKeep s f f') :
    Corr p s f' G cm bs Γ mk :=
  CorrN.X_mono_lt (fun _ hi hd => hd.keep (fun k hk _ hj => h3 k _ (hk.elim (· ▸ hi) fun h => h) hj)
      fun j _ hg => Bool.eq_false_iff.mpr fun h => by simp [h1 j h] at hg)
    (seq_corrN_flow h h1 h2 h3)

/-- Joined field ownership lists against one list of field locals (`FieldsRel`): no field needs
destruction, so `joinFields` succeeds entry by entry and ANDs the ownership. -/
theorem seq_fieldsRel_join {s : St} {f1 f2 j : Flow} {hn : String}
    (hfm : ∀ x, W2.fieldMd p hn x = false) (hj : ∀ id, j.get id = (f1.get id && f2.get id)) :
    ∀ (ws : List (String × Nat)) (fs1 fs2 : List (String × Bool)),
      FieldsRel p s f1 hn fs1 ws → FieldsRel p s f2 hn fs2 ws →
      ∃ fs, W2.joinFields p hn fs1 fs2 = some fs ∧ FieldsRel p s j hn fs ws
  | [], [], [], _, _ => ⟨[], rfl, trivial⟩
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | w :: ws, (x, a) :: fs1, (y, b) :: fs2, ⟨hx, hl1, hr1⟩, ⟨hy, hl2, hr2⟩ => by
    obtain ⟨fs, hfs, hr⟩ := seq_fieldsRel_join hfm hj ws fs1 fs2 hr1 hr2
    dsimp only at hx hy hl1 hl2
    subst hx hy
    obtain ⟨t, l, ht, hc, hm, hl, hk, hty, ho1⟩ := hl1
    obtain ⟨t2, l2, _, _, _, _, _, _, ho2⟩ := hl2
    refine ⟨(w.1, a && b) :: fs, ?_, rfl, ⟨t, l, ht, hc, hm, hl, hk, hty, fun hw => ?_,
      fun hm' => by rw [hm] at hm'; cases hm'⟩, hr⟩
    · simp [W2.joinFields, hfm, hfs]
    · rw [hj, Bool.and_eq_true] at hw
      rw [ho1.1 hw.1, ho2.1 hw.2]; rfl

/-- A `FieldsRel` list names the field locals' fields, in order. -/
theorem fieldsRel_names {s : St} {f : Flow} {hn : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s f hn fs ws →
      fs.map (·.1) = ws.map (·.1)
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨h1, _, h3⟩ => by
    simp only [List.map_cons, List.cons.injEq]; exact ⟨h1, fieldsRel_names h3⟩

/-- Slice B stub: joined paths' `self` (`W2.Entry.join` of two `.selfS` entries of the same
handler): both relate to the unit's one field list, so the ownership lists name the same fields in
order, `joinFields` succeeds (no field needs destruction), and its ANDed ownership relates to the
joined flow. -/
theorem seq_selfS_join {s : St} {f1 f2 j : Flow} {hn : String} {o1 o2 : Option (List (String × Bool))}
    (hnm : NoMdFields p) (hj : ∀ id, j.get id = (f1.get id && f2.get id))
    (h1 : SelfRel p s f1 hn o1) (h2 : SelfRel p s f2 hn o2) :
    ∃ o, W2.joinOwn p hn o1 o2 = some o ∧ SelfRel p s j hn o := by
  obtain ⟨hst, hcl, hso1⟩ := h1
  obtain ⟨-, -, hso2⟩ := h2
  obtain ⟨hd, -, hhd, -, -⟩ := id hcl
  have hfm : ∀ x, W2.fieldMd p hn x = false := fun x => by
    have hmem : hd ∈ p.handlers := by
      unfold findHandler at hhd; exact List.mem_of_find?_eq_some hhd
    simp only [W2.fieldMd, hhd, Option.map_some, Option.getD_some, List.any_eq_false,
      Bool.and_eq_true, not_and]
    intro q hq _
    simp [hnm hd hmem q hq]
  cases o1 with
  | none =>
    have e1 : s.ctx.selfFields = none := hso1
    cases o2 with
    | none => exact ⟨none, rfl, hst, hcl, hso1⟩
    | some fs2 =>
      obtain ⟨ws, hw, -⟩ := hso2
      rw [e1] at hw; cases hw
  | some fs1 =>
    obtain ⟨ws, hw1, hre, hr1, hnd1, hcp1⟩ := hso1
    cases o2 with
    | none =>
      have e2 : s.ctx.selfFields = none := hso2
      rw [e2] at hw1; cases hw1
    | some fs2 =>
      obtain ⟨ws2, hw2, -, hr2, -⟩ := hso2
      rw [hw1] at hw2; cases hw2
      obtain ⟨fs, hfs, hr⟩ := seq_fieldsRel_join hfm hj ws fs1 fs2 hr1 hr2
      have hnm : fs.map (·.1) = fs1.map (·.1) := (fieldsRel_names hr).trans (fieldsRel_names hr1).symm
      exact ⟨some fs, by simp [W2.joinOwn, hfs], hst, hcl, ws, hw1, hre, hr, hnm ▸ hnd1,
        fun x t hx hc => hnm ▸ hcp1 x t hx hc⟩

/-- Joined flows' `CorrN` at one level map; the join's origins hold both sides' (decision 2482). -/
theorem seq_corrN_join {s : St} {f1 f2 j : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    (hag : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      f1.get id = f2.get id)
    (hj : ∀ id, j.get id = (f1.get id && f2.get id))
    (hjo : ∀ id x, x ∈ f1.orig id ∨ x ∈ f2.orig id → x ∈ j.orig id) (hnm : NoMdFields p) :
    ∀ (Γ1 Γ2 Γ0 : W2.Ctx) (bs : List (String × Binding)) (mk : List Bool) (cm1 cm2 : Int),
      CorrN p s f1 G X ν cm1 bs Γ1 mk → CorrN p s f2 G X ν cm2 bs Γ2 mk →
      Soundness.Ctx.GLe p Γ1 Γ0 → Soundness.Ctx.GLe p Γ2 Γ0 →
      ∃ J, W2.Ctx.join p Γ1 Γ2 = some J ∧ CorrN p s j G X ν (max cm1 cm2) bs J mk
  | [], Γ2, Γ0, _, _, _, _, h1, _, g1, g2 => by
    cases h1
    cases Γ0 with
    | cons _ _ => exact absurd g1 id
    | nil =>
      cases Γ2 with
      | cons _ _ => exact absurd g2 id
      | nil => exact ⟨[], rfl, .nil _⟩
  | _ :: _, [], Γ0, _, _, _, _, _, _, g1, g2 => by
    cases Γ0 with
    | nil => exact absurd g1 id
    | cons _ _ => exact absurd g2 id
  | _ :: _, _ :: _, [], _, _, _, _, _, _, g1, _ => absurd g1 id
  | (y, e1) :: Γ1, (z, e2) :: Γ2, (w, e0) :: Γ0, bs, mk, cm1, cm2, h1, h2, g1, g2 => by
    obtain ⟨rfl, ge1, g1⟩ := g1
    obtain ⟨rfl, ge2, g2⟩ := g2
    cases h1 with
    | @loc _ x id t o1 bs' _ mk' hl hlv ho hg hcp hr =>
      cases h2 with
      | @loc _ _ _ t2 o2 _ _ _ _ hlv' ho' _ hcp' hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        have e12 : t = t2 := ge1.1.trans ge2.1.symm
        subst e12
        have hoo : o1 = o2 ∨ W2.md p t = false := by
          cases hm : W2.md p t
          · exact Or.inr rfl
          · left
            obtain ⟨l, hl1, -, hlt, htw⟩ := hl
            have he := hag _ l hl1 (by rw [hlt, ← md_of p _ htw]; exact hm)
            rw [Bool.eq_iff_iff.mpr ⟨ho.2 hm, ho.1⟩, Bool.eq_iff_iff.mpr ⟨ho'.2 hm, ho'.1⟩, he]
        refine ⟨(z, .loc t (o1 && o2)) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ, hoo], .loc hl (by omega) ⟨fun hw => ?_,
          fun hm hw => ?_⟩ hg (fun hc0 => by simp [hcp hc0, hcp' hc0]) hc⟩
        · simp only [hj, Bool.and_eq_true] at hw ⊢; exact ⟨ho.1 hw.1, ho'.1 hw.2⟩
        · simp only [hj, Bool.and_eq_true] at hw ⊢; exact ⟨ho.2 hm hw.1, ho'.2 hm hw.2⟩
      | held => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | selfS => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | self => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | ref => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @masked _ x id t bs' _ mk' hl hlv hr =>
      cases h2 with
      | @masked _ _ _ t2 _ _ _ _ hlv' hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        have e12 : t = t2 := ge1.1.trans ge2.1.symm
        subst e12
        exact ⟨(z, .loc t false) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ], .masked hl (by omega) hc⟩
      | ref => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @held _ x id t bs' _ mk' hl hlv hf hr =>
      cases h2 with
      | @held _ _ _ t2 _ _ _ _ hlv' hf' hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        have e12 : t = t2 := ge1.trans ge2.symm
        subst e12
        exact ⟨(z, .held t) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ],
          .held hl (by omega) (fun hm => by rw [hj, hf hm, hf' hm]; rfl) hc⟩
      | loc => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | self => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | ref => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | selfS => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @cap c1 _ x ci sg bs' _ mk' ha hb hok hr =>
      cases h2 with
      | @cap c2 _ _ _ sg' _ _ _ ha' hb' _ hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        subst ge1; subst ge2
        exact ⟨(z, .cap _) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ], .cap (cm := max c1 c2) (by omega) (by omega) hok hc⟩
      | inst => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | self => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | selfS => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @inst c1 _ x ci i bs' _ mk' ha hb hok hst hreach hown hr =>
      cases h2 with
      | @inst c2 _ _ _ i' _ _ _ ha' hb' _ _ _ _ hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        subst ge1; subst ge2
        have hnm := KW.Soundness.Ctx.GLe.names (KW.Soundness.Ctx.GLe.of_le
          (KW.Soundness.Ctx.join_le (p := p) hJ).1)
        exact ⟨(z, .inst _) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ],
          .inst (cm := max c1 c2) (by omega) (by omega) hok hst (instReach_names hnm hreach)
            (hown.names hnm) hc⟩
      | cap => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | self => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | selfS => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @self c1 _ bs' _ mk' ha hb hr =>
      cases h2 with
      | @self c2 _ _ _ _ ha' hb' hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        exact ⟨("self", .other) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ],
          .self (cm := max c1 c2) (by omega) (fun cl hcl => by have := hb cl hcl; omega) hc⟩
      | _ => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @selfS c1 _ hn o1 bs' _ mk' ha hb hsr hr =>
      cases h2 with
      | @selfS c2 _ hn2 o2 _ _ _ ha' hb' hsr' hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
        obtain rfl := ge1.1
        obtain rfl := ge2.1
        obtain ⟨o, ho, hs⟩ := seq_selfS_join hnm hj hsr hsr'
        exact ⟨("self", .selfS _ o) :: J, by simp [W2.Ctx.join, W2.Entry.join, hJ, ho],
          .selfS (cm := max c1 c2) (by omega) (fun cl hcl => by have := hb cl hcl; omega) hs hc⟩
      | _ => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
    | @ref _ x id r1 b bs' _ mk' hl hlv hr1 hφ1 hr =>
      cases h2 with
      | @ref _ _ _ r2 _ _ _ _ _ hlv' hr2 hφ2 hr' =>
        obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 _ Γ0 _ _ _ _ hr hr' g1 g2
        cases e0 <;> simp only [Soundness.Entry.GLe, Soundness.Entry.RefGLe] at ge1 ge2
        obtain ⟨t1, m1, h1'⟩ := ge1
        obtain ⟨t2, m2, h2'⟩ := ge2
        have hjn : W2.Entry.join p (.ref r1) (.ref r2) =
            some (.ref { r1 with os := (r1.os ++ r2.os).eraseDups }) := by
          simp only [W2.Entry.join]
          rw [ite_eq_left ⟨t1.trans t2.symm, m1.trans m2.symm, h1'.trans h2'.symm⟩]
        refine ⟨(z, .ref { r1 with os := (r1.os ++ r2.os).eraseDups }) :: J,
          by simp [W2.Ctx.join, hjn, hJ], ?_⟩
        refine .ref hl (by omega) (hr1.join hr2) ⟨fun hm => ?_, fun hm => ?_, fun n hm => ?_,
          fun hb hm => ?_, fun hm => ?_⟩ hc
        · rcases List.mem_append.mp (List.mem_eraseDups.mp hm) with hm | hm
          · obtain ⟨fr, hf, ho⟩ := hφ1.1 hm; exact ⟨fr, hf, hjo id fr (.inl ho)⟩
          · obtain ⟨fr, hf, ho⟩ := hφ2.1 hm; exact ⟨fr, hf, hjo id fr (.inr ho)⟩
        · rcases List.mem_append.mp (List.mem_eraseDups.mp hm) with hm | hm
          · exact hφ1.2.1 hm
          · exact hφ2.2.1 hm
        · rcases LvIn.append.mp (hm.sub fun _ h => List.mem_eraseDups.mp h) with hm | hm
          · obtain ⟨i, hν, ho⟩ := hφ1.2.2.1 n hm; exact ⟨i, hν, hjo id i (.inl ho)⟩
          · obtain ⟨i, hν, ho⟩ := hφ2.2.2.1 n hm; exact ⟨i, hν, hjo id i (.inr ho)⟩
        · rcases List.mem_append.mp (List.mem_eraseDups.mp hm) with hm | hm
          · exact hφ1.2.2.2.1 hb hm
          · exact hφ2.2.2.2.1 hb hm
        · rcases List.mem_append.mp (List.mem_eraseDups.mp hm) with hm | hm
          · exact hφ1.2.2.2.2 hm
          · exact hφ2.2.2.2.2 hm
      | loc => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | masked => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | held => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | self => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2
      | selfS => cases e0 <;> simp only [Soundness.Entry.GLe] at ge1 ge2

/-- Joined flows' relation; the join's origins hold both sides' (decision 2482). -/
theorem seq_corr_join {s : St} {f1 f2 j : Flow} {G : Nat → Prop}
    (hag : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      f1.get id = f2.get id)
    (hj : ∀ id, j.get id = (f1.get id && f2.get id))
    (hjo : ∀ id x, x ∈ f1.orig id ∨ x ∈ f2.orig id → x ∈ j.orig id) (hnm : NoMdFields p) :
    ∀ (Γ1 Γ2 Γ0 : W2.Ctx) (bs : List (String × Binding)) (mk : List Bool) (cm1 cm2 : Int),
      Corr p s f1 G cm1 bs Γ1 mk → Corr p s f2 G cm2 bs Γ2 mk → Soundness.Ctx.GLe p Γ1 Γ0 →
      Soundness.Ctx.GLe p Γ2 Γ0 → ∃ J, W2.Ctx.join p Γ1 Γ2 = some J ∧ Corr p s j G (max cm1 cm2) bs J mk := by
  intro Γ1 Γ2 Γ0 bs mk cm1 cm2 h1 h2 g1 g2
  -- a holder dead on either side stays dead on the join: ownership ANDed, origins unioned
  have h1j : CorrN p s f1 G (DeadH p s j) (nuOf bs Γ1) cm1 bs Γ1 mk :=
    CorrN.X_mono (fun _ hd => hd.keep (fun k _ _ hx => hjo k _ (.inl hx))
      fun i _ hg => by rw [hj, hg]; rfl) h1
  have e2 : nuOf bs Γ2 = nuOf bs Γ1 :=
    nuOf_names bs ((Soundness.Ctx.GLe.names g2).trans (Soundness.Ctx.GLe.names g1).symm)
  have h2' : CorrN p s f2 G (DeadH p s j) (nuOf bs Γ1) cm2 bs Γ2 mk :=
    e2 ▸ CorrN.X_mono (fun _ hd => hd.keep (fun k _ _ hx => hjo k _ (.inr hx))
      fun i _ hg => by rw [hj, hg, Bool.and_false]) h2
  obtain ⟨J, hJ, hc⟩ := seq_corrN_join hag hj hjo hnm Γ1 Γ2 Γ0 bs mk cm1 cm2 h1j h2' g1 g2
  have eJ : nuOf bs J = nuOf bs Γ1 := nuOf_names bs (Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join hJ))
  exact ⟨J, hJ, show CorrN _ _ _ _ _ (nuOf bs J) _ _ _ _ from eJ ▸ hc⟩

/-! ## The second branch from the flow before the first -/

theorem seq_inv_reset {s3 s4 : St} {Δ : W2.Ctx} {cm : Int} {mk : List Bool}
    (hi : Inv p C s3 Δ cm mk) (hc : Ctl p s3 s4) (hw : WInv p s4)
    (hf : FrLive s3 → FrLive (seqReset s4 s3.flow)) :
    Inv p C (seqReset s4 s3.flow) Δ cm mk := by
  have hc' := seq_reset_ctl hc
  have hb := seq_ctl_binds hc'
  refine { prog := hw.prog, mute := hw.mute, winv := seq_reset_winv hi.winv hc hw, frag := hi.frag,
           decl := hi.decl, cont := hi.cont,
           kinds := hi.kinds, effs := hi.effs, corr := ?_,
           live := hi.live, lvl := by rw [hc'.level]; exact hi.lvl, noself := by rw [hb]; exact hi.noself,
           nodup := by rw [hb]; exact hi.nodup, pendK := ?_, self := ?_, selfF := fun cl hcl => by
             rw [hc'.clause] at hcl
             obtain ⟨h1, h2⟩ := hi.selfF cl hcl
             exact ⟨by rw [hc'.hdr.1]; exact h1, h2⟩,
           clFr := clFr_mono hi.clFr hc'.clause hc'.frame fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
           known := by rw [hc'.keeps.known]; exact hi.known,
           selfOut := hi.selfOut.of_ctx hc'.clause hc'.withs, guardLv := ?_, capLow := ?_,
           capLv := ?_, escLow := ?_, escLv := ?_, outLow := ?_, hnames := hi.hnames,
           answers := by rw [hc'.keeps.known]; exact hi.answers, cert := by rw [hc'.keeps.known]; exact hi.cert, syn := hi.syn, ops := hi.ops,
           capsU := hi.capsU,
           withLow := hi.withLow.of_eq hb hc'.withs fun id hid =>
             LocExt.lvl hc'.locals (hi.winv.bindSz id hid),
           noHeld := fun h0 => hi.noHeld (by rw [← hc'.guards]; exact h0),
           frLive := FrLive.clause hc'.clause hf hi.frLive }
  · rw [hb]
    refine corr_G (fun id h => ?_) (corr_ext hc'.locals hc'.clause hc'.frame hi.corr (hh := hc'.hdr))
    unfold Guarded at h ⊢; rw [hc'.guards] at h; exact h
  · intro id hid
    rw [hc'.pending] at hid
    obtain ⟨l, hl, hk⟩ := hi.pendK id hid
    exact ⟨l, hc'.locals.same id l hl, hk⟩
  · intro cl hcl hk
    rw [hc'.clause] at hcl
    exact hi.self cl hcl hk
  · intro g hgd id hid hbd
    rw [hc'.guards] at hgd; rw [hb] at hbd
    rw [LocExt.lvl hc'.locals (hi.winv.bindSz id hbd)]
    exact hi.guardLv g hgd id hid hbd
  · intro c t hnl hw' id hid
    rw [hb] at hid; rw [hc'.withs] at hw'
    rw [LocExt.lvl hc'.locals (hi.winv.bindSz id hid)]
    exact hi.capLow c t ((seq_nameLv_ctl hc').1 hnl) hw' id hid
  · intro c t hnl hw'
    rw [hc'.level]; rw [hc'.withs] at hw'
    exact hi.capLv c t ((seq_nameLv_ctl hc').1 hnl) hw'
  · intro c O t fs hnl hw' id hid
    rw [hb] at hid; rw [hc'.withs] at hw'
    rw [LocExt.lvl hc'.locals (hi.winv.bindSz id hid)]
    exact hi.escLow c O t fs ((seq_escLv_ctl hc').1 hnl) hw' id hid
  · intro c O t fs hnl hw'
    rw [hc'.level]; rw [hc'.withs] at hw'
    exact hi.escLv c O t fs ((seq_escLv_ctl hc').1 hnl) hw'
  · refine ⟨by rw [hc'.level]; exact hi.outLow.1, fun id hid => ?_⟩
    rw [hb] at hid
    rw [LocExt.lvl hc'.locals (hi.winv.bindSz id hid)]
    exact hi.outLow.2 id hid

/-- The outcome of both branches and the join, from the state after the condition. -/
theorem seq_if_post {s3 s4 s5 : St} {j : Flow} {Δ : W2.Ctx} {cm : Int} {mk : List Bool}
    {ot oe o : W2.Out} {ti fi i : Check.Info} (hw3 : WInv p s3)
    (hpt : Post p C s3 Δ cm mk ot ti s4) (hpe : Post p C (seqReset s4 s3.flow) Δ cm mk oe fi s5)
    (hj : SeqMerge s5 s4.flow s5.flow j) (harr : o.arr = ot.arr ++ oe.arr)
    (hok : o.ty ≠ .never → Corr p (seqReset s5 j) j (Guarded (seqReset s5 j)) cm (binds s3.ctx) o.ctx mk ∧
      j.dead = false ∧ i.ty = CTy.of o.ty ∧ (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
      PhiVal (seqReset s5 j) (nuOf (binds s3.ctx) o.ctx) i.origins o.ty o.os)
    (het : EffLe ti.eff i.eff) (hef : EffLe fi.eff i.eff) :
    Post p C s3 Δ cm mk o i (seqReset s5 j) := by
  have hc4 := hpt.ctl
  have hc4' := seq_reset_ctl hc4
  have hc5 := hpe.ctl
  obtain ⟨hl45, hcl45, -, hab45⟩ := seq_reset_back hc4 hc5
  have hab56 : AbExt p s5 (seqReset s5 j) := AbExt.of_eq rfl
  have hl56 : LocExt s5 (seqReset s5 j) := ⟨Nat.le_refl _, fun _ _ h => h⟩
  obtain ⟨hc6, hw6⟩ := seq_if_cw hc4 hpt.winv hc5 hpe.winv hj
  have hb := seq_ctl_binds hc4'
  have hnl := fun {n : String} {t : Int} => seq_nameLv_ctl (n := n) (t := t) hc4'
  have hal := fun {n : String} {O : List String} {t : Int} => seq_aLv_ctl (n := n) (O := O) (t := t) hc4'
  refine { ctl := hc6, winv := hw6, ok := fun hn => ⟨(hok hn).1.seqX, (hok hn).2⟩, eff := fun r hr => ?_,
           ab := fun r hr t ht hw hG => ?_, pend := fun r hr t ht => ?_,
           crossOk := fun r hr t ht => ?_, selfOk := fun r hr hs => ?_,
           cause := fun r hr ci hci sg hsg => ?_, escEff := fun r hr t fs ht => ?_,
           afT := fun r hr hns t ht => ?_, abX := fun r hr t ht hw => ?_ }
  all_goals try (rw [harr] at hr; rcases List.mem_append.mp hr with hr | hr)
  · obtain ⟨t, h3, h4⟩ := hpt.eff r hr; exact ⟨t, h3, het.level h4⟩
  · obtain ⟨t, h3, h4⟩ := hpe.eff r hr; exact ⟨t, hnl.1 h3, hef.level h4⟩
  · exact seq_ab_carry_of (hab45.trans hab56 hl45) (hl45.trans hl56) hcl45 hc5.frame hc5.hdr
      (hpt.ab r hr t ht hw hG) fun _ _ hj => by
        rw [seq_ctl_binds hc6]; rw [seq_ctl_binds hc4] at hj; exact hj
  · have := hpe.ab r hr t (hal.2 ht) (by rw [hc4'.withs]; exact hw) (hG.of hc4'.guards)
    rw [hb] at this
    exact seq_ab_carry_of hab56 hl56 rfl rfl (HdrEq.refl _) this
  · exact hpt.pend r hr t ht
  · exact seq_pend_back hw3 hc4' (hpe.pend r hr t (hal.2 ht))
  · exact hpt.crossOk r hr t ht
  · exact (hpe.crossOk r hr t (hal.2 ht)).back_ctl hc4' (Soundness.Ctx.GLe.refl Δ)
  · exact hpt.selfOk r hr hs
  · rw [← hc4'.clause]; exact hpe.selfOk r hr hs
  · exact (hpt.cause r hr ci hci sg hsg).mono (het _)
  · exact (hpe.cause r hr ci (by rw [hb]; exact hci) sg hsg).mono (hef _)
  · obtain ⟨h3, h4⟩ := hpt.escEff r hr t fs ht
    exact ⟨het.level h3, fun c hc => het t c (h4 c hc)⟩
  · obtain ⟨h3, h4⟩ := hpe.escEff r hr t fs ((seq_escLv_ctl hc4').2 ht)
    exact ⟨hef.level h3, fun c hc => hef t c (h4 c hc)⟩
  · exact hpt.afT r hr hns t ht
  · exact seq_af_back hw3 hc4' (hpe.afT r hr hns t (hal.2 ht))
  · exact (hpt.abX r hr t ht hw).ext (hab45.trans hab56 hl45) (hl45.trans hl56) hcl45 hc5.frame
      (fun _ _ hj => by
        rw [show binds (seqReset s5 j).ctx = binds s5.ctx from rfl, seq_ctl_binds hc5]; exact hj)
      hc5.hdr
  · exact ((hpe.abX r hr t (hal.2 ht) (by rw [hc4'.withs]; exact hw)).ext hab56 hl56 rfl rfl).back_ctl hc4'
      (Soundness.Ctx.GLe.refl Δ)

theorem SeqMerge.right {s : St} {a b j : Flow} (h : SeqMerge s a b j) (hb : b.dead = false)
    (hp : s.prog = p) : j.dead = false ∧ (∀ id, j.get id = true → b.get id = true) ∧
      ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
        b.get id = true → j.get id = true := by
  rcases h with ⟨_, rfl⟩ | ⟨_, hb', _⟩ | ⟨_, _, hd, hg, hag, _⟩
  · exact ⟨hb, fun _ h => h, fun _ _ _ _ h => h⟩
  · rw [hb] at hb'; cases hb'
  · refine ⟨hd, fun id h => ?_, fun id l hl hm h => ?_⟩
    · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.2
    · rw [hg, hag id l hl (by rw [hp]; exact hm), h]; rfl

theorem SeqMerge.left {s : St} {a b j : Flow} (h : SeqMerge s a b j) (ha : a.dead = false)
    (hp : s.prog = p) : j.dead = false ∧ (∀ id, j.get id = true → a.get id = true) ∧
      ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
        a.get id = true → j.get id = true := by
  rcases h with ⟨ha', _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hd, hg, hag, _⟩
  · rw [ha] at ha'; cases ha'
  · exact ⟨ha, fun _ h => h, fun _ _ _ _ h => h⟩
  · refine ⟨hd, fun id h => ?_, fun id l hl hm h => ?_⟩
    · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.1
    · rw [hg, ← hag id l hl (by rw [hp]; exact hm), h]; rfl

/-- `if` after a condition `chk` types `bool`: both branches simulated, then joined; weir's value
origins are the branches' (decision 2482). -/
theorem seq_if_live {l : Nat} {c t f : Expr} {s s3 s4 s5 : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {oc ot oe : W2.Out} {ic ti fi : Check.Info} {j : Flow} {ty : CTy}
    {ow : Check.Owner}
    (hi : Inv p C s Γ cm mk) (hpc : Post p C s Γ cm mk oc ic s3) (hfc : FrLive s → FrLive s3)
    (hnc : oc.ty ≠ .never) (hbool : oc.ty = .bool) (hoc : W2.chk p C Γ c = some oc)
    (hac : noGuard c = true → SeqArrOk p s oc.arr)
    (hot : W2.chk p C oc.ctx t = some ot) (hpt : Post p C s3 oc.ctx cm mk ot ti s4)
    (hat : noGuard t = true → SeqArrOk p s3 ot.arr) (hnt : ti.ty ≠ .err)
    (hoe : W2.chk p C oc.ctx f = some oe) (hpe : Post p C (seqReset s4 s3.flow) oc.ctx cm mk oe fi s5)
    (haf : noGuard f = true → SeqArrOk p (seqReset s4 s3.flow) oe.arr) (hnf : fi.ty ≠ .err)
    (hj : SeqMerge s5 s4.flow s5.flow j) (hjt : ti.ty.join fi.ty = some ty) :
    SeqSimPost p C s Γ cm mk (.if_ l c t f)
      ⟨ty, (ic.eff.join ti.eff).join fi.eff, Check.uniq (ti.origins ++ fi.origins), ow⟩
      (seqReset s5 j) := by
  have hgle : Soundness.Ctx.GLe p oc.ctx Γ := Soundness.chk_gle (p := p) (C := C) c hoc
  have hgt' : Soundness.Ctx.GLe p ot.ctx oc.ctx := Soundness.chk_gle (p := p) (C := C) t hot
  have hge' : Soundness.Ctx.GLe p oe.ctx oc.ctx := Soundness.chk_gle (p := p) (C := C) f hoe
  have hc4 := hpt.ctl
  have hc4' := seq_reset_ctl hc4
  have hc5 := hpe.ctl
  have hp5 : s5.prog = p := hpe.winv.prog
  have hb4 := seq_ctl_binds hc4'
  have hsc := seq_scope_gle hgle
  have hng3 : noGuard (.if_ l c t f) = true → noGuard c = true ∧ noGuard t = true ∧ noGuard f = true :=
    fun h => by simp only [noGuard, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have harr : noGuard (.if_ l c t f) = true → SeqArrOk p s (oc.arr ++ ot.arr ++ oe.arr) := fun h =>
    seq_arrOk_cat (seq_arrOk_cat (hac (hng3 h).1) hpc.ctl (hat (hng3 h).2.1)) hpc.ctl
      (seq_arrOk_pre hc4' (haf (hng3 h).2.2))
  have he1 : EffLe ic.eff ((ic.eff.join ti.eff).join fi.eff) :=
    (effLe_join_left _ _).trans (effLe_join_left _ _)
  have he2 : EffLe ti.eff ((ic.eff.join ti.eff).join fi.eff) :=
    (effLe_join_right _ _).trans (effLe_join_left _ _)
  have he3 : EffLe fi.eff ((ic.eff.join ti.eff).join fi.eff) := effLe_join_right _ _
  have hi3 := seq_inv_post hi hpc hnc hgle hfc
  have hut : ∀ x ∈ ti.origins, x ∈ Check.uniq (ti.origins ++ fi.origins) := fun x h =>
    List.mem_eraseDups.mpr (List.mem_append_left _ h)
  have huf : ∀ x ∈ fi.origins, x ∈ Check.uniq (ti.origins ++ fi.origins) := fun x h =>
    List.mem_eraseDups.mpr (List.mem_append_right _ h)
  -- the first branch's relation, moved to the final state
  have hmv5 : ∀ {F : Flow} {Δ : W2.Ctx}, Corr p s5 F (Guarded s5) cm (binds s3.ctx) Δ mk →
      Corr p (seqReset s5 j) F (Guarded (seqReset s5 j)) cm (binds s3.ctx) Δ mk :=
    fun h => corr_G (G := Guarded s5) (fun _ h' => h')
      (CorrN.X_mono (fun _ hd => DeadH.seqLocals (s := s5) rfl hd)
        (corr_ctx (s := s5) (s' := seqReset s5 j) rfl rfl rfl h))
  have hmv4 : ∀ {F : Flow} {Δ : W2.Ctx}, Corr p s4 F (Guarded s4) cm (binds s3.ctx) Δ mk →
      Corr p s5 F (Guarded s5) cm (binds s3.ctx) Δ mk := fun h => by
    obtain ⟨hcl, hccl, hcg, -⟩ := seq_reset_back hc4 hc5
    refine corr_G (fun id h' => ?_) (corr_ext hcl hccl hc5.frame h (fun _ _ hj => by
      rw [seq_ctl_binds hc5]; exact hj) hc5.hdr)
    unfold Guarded at h' ⊢; rw [← hcg]; exact h'
  have hmv : ∀ {F : Flow} {Δ : W2.Ctx}, Corr p s4 F (Guarded s4) cm (binds s3.ctx) Δ mk →
      Corr p (seqReset s5 j) F (Guarded (seqReset s5 j)) cm (binds s3.ctx) Δ mk :=
    fun h => hmv5 (hmv4 h)
  have fin : ∀ (o : W2.Out), W2.chk p C Γ (.if_ l c t f) = some o →
      o.arr = oc.arr ++ ot.arr ++ oe.arr →
      (o.ty ≠ .never → Corr p (seqReset s5 j) j (Guarded (seqReset s5 j)) cm (binds s3.ctx) o.ctx mk ∧
        j.dead = false ∧ ty = CTy.of o.ty ∧ (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
        PhiVal (seqReset s5 j) (nuOf (binds s3.ctx) o.ctx) (Check.uniq (ti.origins ++ fi.origins)) o.ty o.os) →
      SeqSimPost p C s Γ cm mk (.if_ l c t f)
        ⟨ty, (ic.eff.join ti.eff).join fi.eff, Check.uniq (ti.origins ++ fi.origins), ow⟩
        (seqReset s5 j) := by
    intro o ho hoa hok
    refine ⟨o, ho, ?_, fun h => by rw [hoa]; exact harr h⟩
    have hb := seq_if_post (o := ⟨o.ty, o.ctx, ot.arr ++ oe.arr, o.os⟩)
      (i := ⟨ty, (ic.eff.join ti.eff).join fi.eff, Check.uniq (ti.origins ++ fi.origins), ow⟩)
      hi3.winv hpt hpe hj rfl hok he2 he3
    exact PostE.cat hi hpc (SeqEq.refl s3) hb hgle rfl (by rw [hoa, List.append_assoc])
      (fun hn => ⟨hn, (hok hn).2.2.1, (hok hn).2.2.2.1,
        by rw [← seq_ctl_binds hpc.ctl]; exact (hok hn).2.2.2.2⟩) he1 (EffLe.refl _)
  by_cases hnt' : ot.ty = .never
  · refine fin ⟨oe.ty, oe.ctx, oc.arr ++ ot.arr ++ oe.arr, oe.os⟩
      (by simp [W2.chk, hoc, hbool, hot, hoe, hnt']) rfl fun hn => ?_
    obtain ⟨c1, c2, c3, c4, c5⟩ := hpe.ok hn
    obtain ⟨hd, h1, h2⟩ := hj.right c2 hp5
    rw [hb4] at c1 c5
    refine ⟨hmv5 (seq_corr_flow c1.seqNil h1 h2 fun id _ _ ho => hj.orig_r c2 id _ ho), hd,
      seq_join_of c4.1 hnt (Or.inl (c3 ▸ hjt)), c4, (c5.mono huf).of_ctx rfl rfl⟩
  by_cases hne' : oe.ty = .never
  · refine fin ⟨ot.ty, ot.ctx, oc.arr ++ ot.arr ++ oe.arr, ot.os⟩
      (by simp [W2.chk, hoc, hbool, hot, hoe, hnt', hne']) rfl fun hn => ?_
    obtain ⟨c1, c2, c3, c4, c5⟩ := hpt.ok hn
    obtain ⟨hd, h1, h2⟩ := hj.left c2 hp5
    exact ⟨hmv5 (seq_corr_flow (hmv4 c1.seqNil) h1 h2 fun id _ _ ho => hj.orig_l c2 id _ ho), hd,
      seq_join_of c4.1 hnf (Or.inr (c3 ▸ hjt)), c4, (c5.mono hut).of_ctx hc5.clause hc5.frame⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hpt.ok hnt'
  obtain ⟨d1, d2, d3, d4, d5⟩ := hpe.ok hne'
  have hty1 : ty = CTy.of oe.ty := seq_join_of d4.1 hnt (Or.inl (d3 ▸ hjt))
  have hty2 : ty = CTy.of ot.ty := seq_join_of c4.1 hnf (Or.inr (c3 ▸ hjt))
  have heq : ot.ty = oe.ty := seq_of_inj (hty2.symm.trans hty1)
  rcases hj with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hjd, hjg, hag, -, hjo⟩
  · rw [c2] at h; cases h
  · rw [d2] at h; cases h
  rw [hb4] at d1 d5
  obtain ⟨J, hJ, hcJ⟩ := seq_corr_join (s := seqReset s5 j) (fun id l hl hm => hag id l hl
      (by rw [hp5]; exact hm)) hjg hjo hi.decl.fieldsMd ot.ctx oe.ctx oc.ctx _ _ cm cm (hmv c1.seqNil) (hmv5 d1.seqNil)
      hgt' hge'
  refine fin ⟨ot.ty, J, oc.arr ++ ot.arr ++ oe.arr, ot.os ++ oe.os⟩
    (by simp [W2.chk, hoc, hbool, hot, hoe, hne', heq, hJ]) rfl fun _ => ?_
  have hmx : max cm cm = cm := by omega
  rw [hmx] at hcJ
  refine ⟨hcJ, hjd, hty2, ⟨c4.1, fun n hn => (List.mem_append.mp hn).elim (c4.2 n) (d4.2 n)⟩, ?_⟩
  have hnJ : nuOf (binds s3.ctx) J = nuOf (binds s3.ctx) ot.ctx :=
    nuOf_names _ (Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join hJ))
  have hne : nuOf (binds s3.ctx) oe.ctx = nuOf (binds s3.ctx) ot.ctx :=
    nuOf_names _ ((Soundness.Ctx.GLe.names hge').trans (Soundness.Ctx.GLe.names hgt').symm)
  rw [hnJ]
  exact (c5.of_ctx hc5.clause hc5.frame).app (heq ▸ hne ▸ d5) fun x hx => hx.elim (hut x) (huf x)


set_option maxHeartbeats 4000000 in
theorem simK_if (hE : SimE p C n) (hB : SimB p C n) (hCB : CtlB p n) (hGB : GoodB p C n)
    (hFE : FrE p n) (hFB : FrB p n) :
    ∀ (l : Nat) (c t f : Expr), 3 * wd (.if_ l c t f) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.if_ l c t f) (n + 1 + 1 - 3 * wd (.if_ l c t f)) := by
  intro l c t f hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  show QS _ s (SeqSimPost p C s Γ cm mk (.if_ l c t f))
  have hm := hi.mute
  have hkc : 3 * wd c < n := by simp only [wd] at hk; omega
  have hkt : 3 * wd t + 1 < n := by simp only [wd] at hk; omega
  have hkf : 3 * wd f + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  have hdj : disj (asgs t) (W4.consumes c ++ borrowsOf c) = true ∧
      disj (asgs f) (W4.consumes c ++ borrowsOf c) = true := by
    simpa only [disj, List.all_append, Bool.and_eq_true] using hw.2
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true] at hsyn'
  have hgsI : GSyn s (.if_ l c t f) := ⟨hsyn, hgh.nest⟩
  have hfc : ∀ y ∈ W2.fv c, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inl hy)
  have hft : ∀ y ∈ W2.fv t, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inr hy)
  have hff : ∀ y ∈ W2.fv f, y ∈ W2.fv (.if_ l c t f) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hy
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono (qs_and (hE c hkc s1 Γ cm mk hw.1.1.1
      hsyn'.1.1 hai.1.1
      (hv.sub hfc)
      (hasg.sub fun y hy => by simp only [asgs]; exact List.mem_append_left _ (List.mem_append_left _ hy))
      ((hgi.sub (fun h => by simp [hasGuard, h])
        (fun h => by simp_all [bfree])
        (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go])).st h1.guards h1.clause)
      (h1.inv hi)
      (hgh.ctlS h1.ctl (by gfuel)))
      (hFE c s1 hw.1.1.1 (h1.winv hi.winv) (hgsI.sub h1.guards (by gpart) (by gpart))))
      fun ic s2 ⟨⟨oc, hoc, hpc, hac⟩, hfc2⟩ s3 h3 hm3 _ => ?_)
  have hpc' : Post p C s Γ cm mk oc ic s3 := (PostE.pre h1 hpc).post h3
  have hfc' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfc2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hac' : noGuard c = true → SeqArrOk p s oc.arr := fun h => seq_arrOk_pre (h1.ctl (p := p)) (hac h)
  have hc3 := hpc'.ctl
  have hw3 := hpc'.winv
  obtain ⟨hg3, hcs3, hbt3⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hc3
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, hcb⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  by_cases hnc : oc.ty = .never
  · refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (hCB t s3 (w2T hw.1.1.2) hw3 (hgsI.sub hc3.guards (by gpart) (by gpart)))
        (hGB t hkt s3 _ hw.1.1.2 hsyn'.1.2 hw3 (hgsI.sub hc3.guards (by gpart) (by gpart)) hg3 hcs3 hbt3))
        fun ti s4 ⟨⟨hc4, hw4, hk4, _⟩, hnt⟩ hm4 _ => ?_)
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_modifyFlow; intro _ _
    have hc4r := hc3.trans (seq_reset_ctl hc4)
    obtain ⟨hg4, hcs4, hbt4⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hc4r
    have hw4' := seq_reset_winv hw3 hc4 hw4
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (hCB f _ (w2T hw.1.2) hw4' (hgsI.sub hc4r.guards (by gpart) (by gpart)))
        (hGB f hkf _ _ hw.1.2 hsyn'.2 hw4' (hgsI.sub hc4r.guards (by gpart) (by gpart)) hg4 hcs4 hbt4))
        fun fi s5 ⟨⟨hc5, hw5, hk5, _⟩, hnf⟩ hm5 _ => ?_)
    have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
      (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
    subst hs6
    obtain ⟨hc6, hw6, -⟩ := seq_if_frame (N := W2.fv t ++ W2.fv f) hw3 hc4 hw4
      (hk4.mono fun y hy => List.mem_append_left _ hy) hc5 hw5
      (hk5.mono fun y hy => List.mem_append_right _ hy) hj
    qs_bindc; apply qs_modifyFlow; intro _ _
    split
    · refine qs_pure ⟨⟨.never, oc.ctx, oc.arr, []⟩, by simp [W2.chk, hoc, hnc], ?_, ?_⟩
      · exact PostE.first hpc' hc6 hw6 rfl rfl ((effLe_join_left _ _).trans (effLe_join_left _ _))
      · intro h
        exact hac' (by simp only [noGuard, Bool.and_eq_true] at h; exact h.1.1)
    · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
        (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)
  · obtain ⟨-, -, htyc, htwc, -⟩ := hpc'.ok hnc
    rw [htyc] at hcb
    have hbool : oc.ty = .bool := (seq_expect_of (u := Ty.bool) htwc.1 rfl hcb).symm
    have hgle : Soundness.Ctx.GLe p oc.ctx Γ := Soundness.chk_gle (p := p) (C := C) c hoc
    have hi3 := seq_inv_post hi hpc' hnc hgle hfc'
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (qs_and (hB t hkt s3 oc.ctx cm mk hw.1.1.2 hsyn'.1.2 hai.1.2
        (seq_vis_gle hgle hv hft)
        (AsgOK.later hi.frag.frag hoc hw.1.1.1 hai.1.1 hi.corr.bnd hdj.1 (hasg.sub fun y hy => by
          simp only [asgs]; exact List.mem_append_left _ (List.mem_append_right _ hy)))
        (GImm.next hi hgi hc3.guards hc3.clause hw.1.1.1 (hv.sub hfc) hoc
          (fun h => by simp [hasGuard, h])
          (fun h => by simp_all [bfree])
          (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go]))
        hi3 (hgh.ctl hc3 hgle (by gfuel)))
        (hGB t hkt s3 _ hw.1.1.2 hsyn'.1.2 hw3 (hgsI.sub hc3.guards (by gpart) (by gpart)) hg3 hcs3 hbt3))
        (hFB t s3 hw.1.1.2 hw3 (hgsI.sub hc3.guards (by gpart) (by gpart))))
        fun ti s4 ⟨⟨⟨ot, hot, hpt, hat⟩, hnt⟩, hft4⟩ hm4 _ => ?_)
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_modifyFlow; intro _ _
    have hc4 := hpt.ctl
    have hc4' := hc3.trans (seq_reset_ctl hc4)
    obtain ⟨hg4, hcs4, hbt4⟩ := seq_good_pre hi.winv hi.glob hi.capScope hi.bindTy hc4'
    have hw4' := seq_reset_winv hw3 hc4 hpt.winv
    have hi4 := seq_inv_reset hi3 hc4 hpt.winv fun h => FrLive.reset hc4.frame h (hft4 h)
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (qs_and (hB f hkf _ oc.ctx cm mk hw.1.2 hsyn'.2 hai.2
        (seq_vis_gle hgle hv hff)
        (AsgOK.later hi.frag.frag hoc hw.1.1.1 hai.1.1 hi.corr.bnd hdj.2 (hasg.sub fun y hy => by
          simp only [asgs]; exact List.mem_append_right _ hy))
        (GImm.next hi hgi hc4'.guards hc4'.clause hw.1.1.1 (hv.sub hfc) hoc
          (fun h => by simp [hasGuard, h])
          (fun h => by simp_all [bfree])
          (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go]))
        hi4 (hgh.ctl hc4' hgle (by gfuel)))
        (hGB f hkf _ _ hw.1.2 hsyn'.2 hw4' (hgsI.sub hc4'.guards (by gpart) (by gpart)) hg4 hcs4 hbt4))
        fun fi s5 ⟨⟨oe, hoe, hpe, haf⟩, hnf⟩ hm5 _ => ?_)
    have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
      (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
    subst hs6
    qs_bindc; apply qs_modifyFlow; intro _ _
    split
    · rename_i ty hjt
      exact qs_pure (seq_if_live hi hpc' hfc' hnc hbool hoc hac' hot hpt hat
        (CTy.ne_err_of_hasErr hnt) hoe hpe haf
        (CTy.ne_err_of_hasErr hnf) hj hjt)
    · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
        (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

end
end KW.Refine
