/-
The tail `if c { t } else { f }` of a suspending clause's body: the condition is W₂ code (`SimE`),
each branch a tail (`TailB`), joined by `mergePaths`. A quiet join keeps every must-destroy local
a live branch owns, so a scope end after the `if` that owes nothing owes nothing after either
branch (`EndFree`).
-/
module

public import KW.Refine.SimTailDefs
public import KW.Refine.SimTailNoDiv
public import KW.Refine.SimSeqIf
public import KW.Refine.SimAllDefs

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- A join of type `!` joins two `!`s. -/
theorem tail_join_never {a b : CTy} (h : a.join b = some .never) : a = .never ∧ b = .never := by
  unfold CTy.join at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first | (simp_all; done) | (rcases CTy.joinOwned_cases h with h | h | ⟨h, -⟩ <;> simp_all)

theorem tail_join_unit_l {b c : CTy} (h : CTy.join .unit b = some c) (hb : b.hasErr = false) :
    c = .unit := by
  cases b <;> simp_all [CTy.join, CTy.hasErr, CTy.ownedIn]

theorem tail_join_unit_r {a c : CTy} (h : a.join .unit = some c) (ha : a.hasErr = false) :
    c = .unit := by
  cases a <;> simp_all [CTy.join, CTy.hasErr, CTy.same, CTy.ownedIn] <;>
    (obtain ⟨h1 | h1, -⟩ := h <;> exact absurd h1 (by simp only [Bool.not_eq_true]; rfl))

theorem SeqMerge.dead_of {s : St} {a b j : Flow} (h : SeqMerge s a b j) (hj : j.dead = true) :
    a.dead = true ∧ b.dead = true := by
  rcases h with ⟨ha, rfl⟩ | ⟨ha, _, rfl⟩ | ⟨_, _, hd, _⟩
  · exact ⟨ha, hj⟩
  · rw [ha] at hj; cases hj
  · rw [hd] at hj; cases hj

/-- A branch's end is `EndFree` when the join's is: the join keeps what a live branch owns. -/
theorem tail_endFree_branch {s s0 s1 s5 : St} {j : Flow} (hw : WInv p s) (hc0 : Ctl p s s0)
    (hc5 : Ctl p s s5) (hdead : j.dead = true → s1.flow.dead = true)
    (hkeep : s1.flow.dead = false → ∀ (id : Nat) (l : Local), s5.ctx.locals[id]? = some l →
      Check.mustDestroy p l.ty = true → s1.flow.get id = true → j.get id = true)
    (hE : EndFree p s (seqReset s5 j)) : EndFree p s0 s1 := by
  rcases hE with hd | hE
  · exact Or.inl (hdead hd)
  cases hd1 : s1.flow.dead
  · refine Or.inr fun id hid hmd => ?_
    rw [seq_ctl_binds hc0] at hid
    have hsz := hw.bindSz id hid
    rw [hc0.locals.getD hsz] at hmd
    have hl : s.ctx.locals[id]? = some (s.ctx.locals.getD id default) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz]; rfl
    cases h1 : s1.flow.get id
    · rfl
    · have h2 := hkeep hd1 id _ (hc5.locals.same id _ hl) hmd h1
      have h3 : j.get id = false := hE id hid hmd
      rw [h3] at h2; cases h2
  · exact Or.inl hd1

end

set_option maxHeartbeats 4000000 in
theorem tailK_if {p C n} (h : AllLe p C n) (hT : TailsLe p C n) (l : Nat) (c t e : Expr) :
    3 * wd (.if_ l c t e) < n + 2 → TailAt p C (Check.chkKind (n + 1)) (.if_ l c t e) := by
  intro hwd s Γ cm mk k T kd htl hsyn hai hcu hwi hgd hres hcl hmask hmk0 hheld hmu hcont hkk hsd hnsf hi
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hA := h n (Nat.le_refl n)
  have hTB := (hT n (Nat.le_refl n)).tailB
  have hm := hi.mute
  have hkc : 3 * wd c < n := by simp only [wd] at hwd; omega
  have hkt : 3 * wd t + 1 < n := by simp only [wd] at hwd; omega
  have hkf : 3 * wd e + 1 < n := by simp only [wd] at hwd; omega
  simp only [tailS, Bool.and_eq_true] at htl
  have hcS := codeS1_of_w2 _ htl.1.1
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true] at hsyn'
  have hcu' := hcu
  simp only [contUseS, Bool.and_eq_true] at hcu'
  have hkN : k ∉ W2.fv c := fun hm' => by
    have h0 := hcu'.1.1
    rw [List.contains_iff_mem.mpr hm'] at h0
    simp at h0
  have hfc : ∀ y ∈ W2.fv c, y ∈ W2.fv (.if_ l c t e) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inl hy)
  have hft : ∀ y ∈ W2.fv t, y ∈ W2.fv (.if_ l c t e) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl (Or.inr hy)
  have hff : ∀ y ∈ W2.fv e, y ∈ W2.fv (.if_ l c t e) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inr hy
  have hvc : Vis Γ mk c := fun x hx =>
    ⟨hmask x, hheld x, fun T' kd' o h' =>
      hcont x (hfc x hx) (fun hxk => hkN (hxk ▸ hx)) T' kd' o h', fun _ => hmu x⟩
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => qs_mono
      (qs_and (qs_and (hA.ctlE c s1 (w2T hcS) (h1.winv hi.winv)
          ⟨hsyn'.1.1, .inl (by rw [h1.guards]; exact hgd)⟩)
        (hA.simE c hkc s1 Γ cm mk hcS hsyn'.1.1 hai.1.1 hvc (AsgOK.of_nil (asgs_w2 _ htl.1.1))
          (tail_gimm (bfree_w2 _ htl.1.1) takesPayload_of_bfree hsd hnsf)
          (h1.inv hi) (GH.nil (by rw [h1.guards]; exact hgd))))
        (hA.frE c s1 hcS (h1.winv hi.winv) ⟨hsyn'.1.1, .inl (by rw [h1.guards]; exact hgd)⟩))
      fun ic s2 ⟨⟨⟨hc2, _, hk2, _⟩, ⟨oc, hoc, hpc, _⟩⟩, hfc2⟩ s3 h3 hm3 _ => ?_)
  have hpc' : Post p C s Γ cm mk oc ic s3 := (PostE.pre h1 hpc).post h3
  have hfc' : FrLive s → FrLive s3 := fun h =>
    FrLive.ctx h3.frame h3.flow h3.aborted (hfc2 (FrLive.ctx h1.frame h1.flow h1.aborted h))
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hc3 := hpc'.ctl
  have hw3 := hpc'.winv
  have hk3 : Keep (W2.fv c) s s3 :=
    ((h1.keep.trans hk2 (h1.ctl (p := p)) hi.winv).trans h3.keep (h1.ctl.trans hc2) hi.winv)
  have harc : TailArr s Γ ic.eff oc.arr := post_tailArr hpc' (fun cl h' => (hcl cl h').1)
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, hcb⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  by_cases hnc : oc.ty = .never
  · -- the condition does not complete: `chk` stops there; the branches run as frames
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (hA.ctlB t s3 (codeT_of_tailS k t htl.1.2) hw3
          ⟨hsyn'.1.2, .inl (by rw [hc3.guards]; exact hgd)⟩)
        fun ti s4 ⟨hc4, hw4, _, _⟩ hm4 _ => ?_)
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_modifyFlow; intro _ _
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (hA.ctlB e _ (codeT_of_tailS k e htl.2) (seq_reset_winv hw3 hc4 hw4)
          ⟨hsyn'.2, .inl (by rw [(hc3.trans (seq_reset_ctl hc4)).guards]; exact hgd)⟩)
        fun fi s5 ⟨hc5, hw5, _, _⟩ hm5 _ => ?_)
    have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
      (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
    subst s6
    obtain ⟨hc6, hw6⟩ := seq_if_cw hc4 hw4 hc5 hw5 hj
    qs_bindc; apply qs_modifyFlow; intro _ _
    split
    · refine qs_pure ⟨hc3.trans hc6, hw6,
        fun _ => ⟨⟨.never, oc.ctx, oc.arr, []⟩, by simp [W2.chk, hoc, hnc], rfl,
          harc.mono ((effLe_join_left _ _).trans (effLe_join_left _ _))⟩, fun hnd => ?_⟩
      exfalso
      simp only [W3.noDiv, Bool.and_eq_true] at hnd
      exact chk_live hi.frag c (ctxLive_of_corr hi.corr) htl.1.1 hnd.1.1 hoc hnc
    · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
        (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)
  · obtain ⟨hcorr3, -, htyc, htwc⟩ := hpc'.ok hnc
    rw [htyc] at hcb
    have hbool : oc.ty = .bool := (seq_expect_of (u := Ty.bool) htwc.1.1 rfl hcb).symm
    have hgle : Soundness.Ctx.GLe p oc.ctx Γ := Soundness.chk_gle (p := p) (C := C) c hoc
    have hi3 := seq_inv_post hi hpc' hnc hgle hfc'
    have hk3' := cont_kept hi hkk (hmask k) hkN hk3
      (CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) hcorr3) hgle
    have hsd3 := (hi.chkImm hcS (bfree_w2 _ htl.1.1) hsd hi.corr.instIn hoc).1
    have hmask3 : ∀ x, maskOf oc.ctx mk x = false := fun x => by
      rw [seq_maskOf_gle mk x hgle]; exact hmask x
    have hheld3 : ∀ x t, W2.Ctx.find oc.ctx x ≠ some (.held t) := fun x t h' =>
      hheld x t (seq_held_find_gle hgle h')
    have hmu3 : ∀ x r, W2.Ctx.find oc.ctx x = some (.ref r) → r.mu = false := fun x r h' =>
      let ⟨r', h'', hm'⟩ := ref_find_gle_mu hgle h'; hm' ▸ hmu x r' h''
    have hcont3 : ∀ x ∈ W2.fv (.if_ l c t e), x ≠ k → ∀ T' kd' o,
        W2.Ctx.find oc.ctx x ≠ some (.loc (.cont T' kd') o) := fun x hx hxk T' kd' o h' =>
      let ⟨o', h''⟩ := seq_loc_find_gle hgle h'
      hcont x hx hxk T' kd' o' h''
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (hTB t hkt s3 oc.ctx cm mk k T kd htl.1.2 hsyn'.1.2 hai.1.2 hcu'.1.2 (hc3.withs.trans hwi)
        (hc3.guards.trans hgd) (hc3.resumeTy.trans hres) (by rw [hc3.clause]; exact hcl) hmask3 hmk0
        hheld3 hmu3 (fun x hx => hcont3 x (hft x hx))
        hk3' hsd3 (hnsf.gle hgle) hi3)
        fun ti s4 ⟨hc4, hw4, hch4, hnd4⟩ hm4 _ => ?_)
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_modifyFlow; intro _ _
    have hc4' := hc3.trans (seq_reset_ctl hc4)
    -- a tail records no abort path (no `with` of the clause encloses it): the second branch's
    -- start owns the frame node where the condition's end does (decision 2482)
    have hi4 := seq_inv_reset hi3 hc4 hw4 fun h fr hfr =>
      ⟨(h fr (hc4.frame.symm.trans hfr)).1, fun u F hF => absurd (hw4.abKeys u F hF)
        (by rw [hc4.withs, hc3.withs, hwi]; exact List.not_mem_nil)⟩
    refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
      (qs_mono (hTB e hkf (seqReset s4 s3.flow) oc.ctx cm mk k T kd htl.2 hsyn'.2 hai.2 hcu'.2
        (hc4'.withs.trans hwi) (hc4'.guards.trans hgd) (hc4'.resumeTy.trans hres)
        (by rw [hc4'.clause]; exact hcl) hmask3 hmk0 hheld3 hmu3 (fun x hx => hcont3 x (hff x hx))
        hk3' hsd3 (hnsf.gle hgle) hi4)
        fun fi s5 ⟨hc5, hw5, hch5, hnd5⟩ hm5 _ => ?_)
    have hm5' : s5.mute = 0 := hm5.trans (hm4.trans hm3')
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
      (qs_mono (seq_qs_merge hm5') fun j s6 ⟨hs6, hj⟩ _ _ => ?_)
    subst s6
    obtain ⟨hc6, hw6⟩ := seq_if_cw hc4 hw4 hc5 hw5 hj
    have hp5 : s5.prog = p := hw5.prog
    have hc5' : Ctl p s s5 := hc4'.trans hc5
    qs_bindc; apply qs_modifyFlow; intro _ _
    split
    · rename_i ty hjt
      refine qs_pure ⟨hc3.trans hc6, hw6, fun hpre => ?_, fun hnd => ?_⟩
      · have hb : (EndFree p s3 s4 ∨ ti.ty = .never) ∧
            (EndFree p (seqReset s4 s3.flow) s5 ∨ fi.ty = .never) := by
          rcases hpre with hE | hn
          · refine ⟨Or.inl (tail_endFree_branch hi.winv hc3 hc5' (fun hd => (hj.dead_of hd).1)
              (fun hd => (hj.left hd hp5).2.2) hE), Or.inl (tail_endFree_branch hi.winv hc4' hc5'
              (fun hd => (hj.dead_of hd).2) (fun hd => (hj.right hd hp5).2.2) hE)⟩
          · have hn' : ty = .never := hn
            subst hn'
            obtain ⟨h1', h2'⟩ := tail_join_never hjt
            exact ⟨Or.inr h1', Or.inr h2'⟩
        obtain ⟨ot, hot, hotn, hota⟩ := hch4 hb.1
        obtain ⟨oe, hoe, hoen, hoea⟩ := hch5 hb.2
        have hta : TailArr s Γ ((ic.eff.join ti.eff).join fi.eff) (oc.arr ++ ot.arr ++ oe.arr) :=
          TailArr.append
            (TailArr.append (harc.mono ((effLe_join_left _ _).trans (effLe_join_left _ _)))
              (((hota.gle hgle).of_binds (seq_ctl_binds hc3)).mono
                ((effLe_join_right _ _).trans (effLe_join_left _ _))))
            (((hoea.gle hgle).of_binds (seq_ctl_binds hc4')).mono (effLe_join_right _ _))
        exact ⟨⟨oe.ty, oe.ctx, oc.arr ++ ot.arr ++ oe.arr, oe.os⟩,
          by simp [W2.chk, hoc, hbool, hot, hoe, hotn], hoen, hta⟩
      · simp only [W3.noDiv, Bool.and_eq_true] at hnd
        obtain ⟨he4, hcan4⟩ := hnd4 hnd.1.2
        obtain ⟨he5, hcan5⟩ := hnd5 hnd.2
        refine ⟨?_, fun hcn => ?_⟩
        · have := CTy.join_hasErr _ _ he4 he5
          rw [hjt] at this; exact this
        · simp only [W2.cancels, Bool.or_eq_true] at hcn
          rcases hcn with hcn | hcn
          · obtain ⟨hu, hd⟩ := hcan4 hcn
            rw [hu] at hjt
            exact ⟨tail_join_unit_l hjt he5, (hj.left hd hp5).1⟩
          · obtain ⟨hu, hd⟩ := hcan5 hcn
            rw [hu] at hjt
            exact ⟨tail_join_unit_r hjt he4, (hj.right hd hp5).1⟩
    · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
        (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm5') fun _ => by fr_tac)

end KW.Refine
