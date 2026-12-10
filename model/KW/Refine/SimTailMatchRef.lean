/-
`match &*o` in tail position (S3, decision 3521): weir's `chkMatch` takes the place `*o` (the
loan of `*o` and the variant node of what `o` borrows, the perform site's frame: `matchScrut`),
then each arm (`armS`: deref reads ending in `resume k(v)` or `cancel k`) from the flow after it, its
binders declared as borrows of the payloads; `check₂` finds the enum behind `o` (`matchPlace`, the
reach of `o`'s origins and their variant nodes, `.variantOut` for `.frame`) and checks each arm with
borrow binders over those (`W2.armRefs`). The scrutinee changes no binding weir or `check₂` has
(`scrutD_inv`); each arm is a tail (`tmr_step`, `SimTailMatchRefArm.lean`).
-/
module

public import KW.Refine.SimTailMatchRefArm

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-! ## The scrutinee -/

/-- `*o` through a W₂ local `o` (no borrow): weir's `placeTy` reports W-Type. -/
theorem qs_matchScrut_derefLoc {chk : Expr → Check.M Check.Info} {lx : Nat} {o : String} {s : St}
    {id : Nat} {t : Ty} {P : CTy × Check.Eff × List Nat × Check.Owner × Bool → St → Prop}
    (hum : Check.usesMut s.prog = false) (hm : s.mute = 0) (ho : o ≠ "self")
    (hb : ((binds s.ctx).find? (·.1 == o)).map (·.2) = some (.loc id))
    (hT : (s.ctx.locals.getD id default).ty = CTy.of t) (hw : W2.tyW2 t = true) :
    QS (Check.matchScrut chk (some false) (.read lx (.deref (.var o)))) s P := by
  unfold Check.matchScrut
  dsimp only
  qs_bindc; apply qs_prog; intro _ _
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  have hk : ∀ Q : CTy → Prop, (∀ u, CTy.of t = .ref u ∨ CTy.of t = .refMut u ∨
      CTy.of t = .box u ∨ (∃ g, CTy.of t = .rbox g u) ∨ (∃ g, CTy.of t = .rref g u) → Q u) ∧
      (CTy.of t = .never → Q .never) ∧ (CTy.of t = .err → Q .err) :=
    fun Q => by cases t <;> simp_all [W2.tyW2, CTy.of]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_mono (qs_placeTy_deref
    (P := fun _ _ => False) hm (qs_placeTy_var hm ho fun id' hb' _ _ => ?_)) fun _ _ h => h.elim)
  have hid : id' = id := by
    rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; exact hb'.symm
  subst hid
  intro _
  rw [hT]; exact hk _

theorem loanStD_corr {s : St} {x : String} {id l : Nat} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size) (h : Corr p s s.flow G cm bs Γ mk) :
    Corr p (loanStD s x id l) (loanStD s x id l).flow G cm bs Γ mk :=
  Corr.push_ext h (pushLoan_locExt s _ l) rfl rfl (pushLoan_oKeep s _ l)
    (fun j hj => by simp only [loanStD]; rw [pushLoan_get, ite_eq_right (by omega)]) hbs

theorem loanStD_dead (s : St) (x : String) (id l : Nat) :
    (loanStD s x id l).flow.dead = s.flow.dead := by
  simp [loanStD, pushLoan, Flow.set, Flow.setOrig]

theorem shapeStep_eq (s : St) (out : List Nat) (i : Nat) :
    (shapeStep s out i).2 = (shapeSt s.prog s i).2 := by
  unfold shapeStep shapeSt
  cases vstor s.prog s.ctx i
  · simp
  · simp only [↓reduceIte]; cases s.ctx.variants.lookup i <;> rfl

theorem shapeSt_dead (s : St) (i : Nat) : (shapeSt p s i).2.flow.dead = s.flow.dead := by
  unfold shapeSt
  split
  · split <;> simp [varSt, Flow.set, Flow.setOrig]
  · rfl

/-- `Corr` across `shapeOf` of storage nodes, one at a time (`shapeSt_corr`); the flow stays live. -/
theorem shapeStL_corr {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} : ∀ (ss out : List Nat) (s : St), WInv p s →
    (∀ j ∈ locIds bs, j < s.ctx.locals.size) → Corr p s s.flow G cm bs Γ mk →
    Corr p (shapeStL out ss s).2 (shapeStL out ss s).2.flow G cm bs Γ mk ∧
      (shapeStL out ss s).2.flow.dead = s.flow.dead
  | [], _, _, _, _, h => ⟨h, rfl⟩
  | i :: is, out, s, hw, hbs, h => by
    have he := shapeStep_eq s out i
    have hw1 : WInv p (shapeStep s out i).2 := by rw [he, hw.prog]; exact shapeSt_winv hw
    have hc1 : Corr p (shapeStep s out i).2 (shapeStep s out i).2.flow G cm bs Γ mk := by
      rw [he, hw.prog]; exact shapeSt_corr hbs h
    have hsz : s.ctx.locals.size ≤ (shapeStep s out i).2.ctx.locals.size := by
      rw [he, hw.prog]; exact (shapeSt_ctl hw).locals.size
    obtain ⟨h1, h2⟩ := shapeStL_corr is _ _ hw1 (fun j hj => by have := hbs j hj; omega) hc1
    refine ⟨h1, h2.trans ?_⟩
    rw [he]; exact shapeSt_dead s i

/-- The invariant after `match &*o`'s scrutinee, in the context before it: its loan, T1's renewal
`s'` after it (decision 7220) and the variant nodes it adds are fresh locals or renew loans. -/
theorem scrutD_inv {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o : String} {id lx : Nat}
    (L : List Nat) (hi : Inv p C s Γ cm mk) (hgs : s.ctx.guards = [])
    (hr : RenewSt (loanStD s o id lx) s') :
    Inv p C (shapeStL [] L s').2 Γ cm mk ∧
      Ctl p s (shapeStL [] L s').2 ∧ WInv p (shapeStL [] L s').2 := by
  have hw0 : WInv p (loanStD s o id lx) := pushLoan_winv _ _ hi.winv
  have hw0' : WInv p s' := hr.winv hw0
  have hsc : ScrutR p s (shapeStL [] L s').2 :=
    ScrutR.trans hi.winv (ScrutR.trans hi.winv
      (scrutR_pushLoan (s := s) _ lx hi.winv : ScrutR p s (loanStD s o id lx))
      ⟨hr.ctl hw0, hw0', fun _ => hr.keep hw0, hr.stk hw0, hr.frLive hw0⟩)
      (scrutR_shapeStL L [] _ hw0')
  obtain ⟨hc1, hw1, -, -, hfr1⟩ := hsc
  have hbs0 : ∀ j ∈ locIds (binds s.ctx), j < (loanStD s o id lx).ctx.locals.size := fun j hj => by
    have := hi.winv.bindSz j hj; simp [loanStD, pushLoan]; omega
  have hc0 := renew_corr hw0 hr hbs0
    (loanStD_corr (x := o) (id := id) (l := lx) (fun j hj => hi.winv.bindSz j hj) hi.corr)
  obtain ⟨hcorr1, hdead1⟩ := shapeStL_corr L [] _ hw0'
    (fun j hj => Nat.lt_of_lt_of_le (hbs0 j hj) hr.ext.size) hc0
  generalize hS : shapeStL [] L s' = S at hcorr1 hdead1 hc1 hw1 hfr1 ⊢
  obtain ⟨sh, s1⟩ := S
  dsimp only at hcorr1 hdead1 hc1 hw1 hfr1 ⊢
  have hdead : s1.flow.dead = false :=
    hdead1.trans (hr.dead.trans ((loanStD_dead s o id lx).trans hi.live))
  have hg1 : s1.ctx.guards = [] := hc1.guards.trans hgs
  have hpx : Post p C s Γ cm mk ⟨.unit, Γ, [], []⟩ ⟨.unit, {}, [], .foreign⟩ s1 := by
    refine ⟨hc1, hw1, fun _ => ⟨?_, hdead, rfl, ⟨rfl, fun _ h => nomatch h⟩, PhiVal.nil⟩,
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
    exact CorrN.X_mono (fun _ h => .inr h) (corr_G (fun _ h => by
      obtain ⟨g, hg, -⟩ := h; rw [hg1] at hg; cases hg) hcorr1)
  exact ⟨seq_inv_post hi hpx (by simp) (Soundness.Ctx.GLe.refl Γ) hfr1, hc1, hw1⟩

/-! ## The arms -/

theorem armsS_mem {k : String} : ∀ {pats : List Pat} {bodies : List Expr},
    armsS k pats bodies = true → ∀ {pat : Pat} {body : Expr}, (pat, body) ∈ pats.zip bodies →
    armS k (pat.binders.map (·.1)) body = true
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | pat :: pats, b :: bodies, h, pat', body', hm => by
    simp only [armsS, Bool.and_eq_true] at h
    rw [List.zip_cons_cons] at hm
    rcases List.mem_cons.mp hm with he | hm'
    · cases he; exact h.1
    · exact armsS_mem h.2 hm'

theorem armRefs_ne_nil {Γ : W2.Ctx} {en : EnumDecl} {sos : List W2.Node} {b : Expr}
    {bs : List Expr} : ∀ {pats : List Pat}, W2.armRefs p C Γ en false sos pats (b :: bs) ≠ some []
  | [] => by simp [W2.armRefs]
  | q :: pats => by
    rw [armRefs_cons]
    intro h
    cases h1 : armRef p C Γ en sos q b with
    | none => rw [h1] at h; cases h
    | some o1 =>
      rw [h1, Option.bind_some] at h
      cases h2 : W2.armRefs p C Γ en false sos pats bs <;> rw [h2] at h <;> cases h

end

set_option maxHeartbeats 16000000 in
/-- `match &*o` in tail position. -/
theorem tailK_matchDeref {p C n} (h : AllLe p C n) (hT : TailsLe p C n) (l lx : Nat) (o : String)
    (pats : List Pat) (bodies : List Expr) :
    3 * wd (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) < n + 2 →
    TailAt p C (Check.chkKind (n + 1)) (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) := by
  intro hk s Γ cm mk k T kd htl hsyn hai hcu hws hgs hrt hcl hmask hmk0 hheld hmu hcont hkk hsd hnsf hi
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hA := h n (Nat.le_refl n)
  have hTB := (hT n (Nat.le_refl n)).tailB
  have hm := hi.mute
  have hk' : 3 * wd (.match_ l none (.read lx (.deref (.var o))) pats bodies) < n + 2 := by
    simpa [wd] using hk
  have htl' := htl
  simp only [tailS, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at htl'
  obtain ⟨⟨⟨ho, hlen⟩, hpk⟩, harms⟩ := htl'
  have hcu' := hcu
  simp only [contUseS, Bool.and_eq_true, Bool.not_eq_true'] at hcu'
  obtain ⟨hkfx, hcus⟩ := hcu'
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn'
  obtain ⟨⟨-, hsynbs⟩, hself⟩ := hsyn'
  have hum : Check.usesMut s.prog = false := hi.winv.prog ▸ hi.winv.mutFree.prog
  have hfo : o ∈ W2.fv (.match_ l (some false) (.read lx (.deref (.var o))) pats bodies) := by
    simp [W2.fv, W2.placeName]
  have hok : o ≠ k := fun e => by
    have : (W2.fv (.read lx (.deref (.var o)))).contains k = true := by
      rw [← e]; simp [W2.fv, W2.placeName]
    rw [hkfx] at this; cases this
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  by_cases hbo : ∃ id, ((binds s.ctx).find? (·.1 == o)).map (·.2) = some (.loc id)
  rotate_left
  · -- no local: `placeTy` reports W-Name
    exact qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
      (qs_mono (qs_matchScrut_deref (P := fun _ _ => False) hi.winv hum hm ho hi.winv.mutFree.shared
        (fun id h => absurd ⟨id, h⟩ hbo) (fun id _ h => absurd ⟨id, h⟩ hbo)) fun _ _ h => h.elim)
  obtain ⟨id, hb⟩ := hbo
  rcases corr_find_vis hi.corr ho hb (hmask o) (hheld o) (fun T' kd' o' => hcont o hfo hok T' kd' o')
    with ⟨t, hl, hw2, -⟩ | ⟨r, hf, hl, -, hφr⟩
  · -- a W₂ local has no referent: W-Type
    exact qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
      (qs_mono (qs_matchScrut_derefLoc (P := fun _ _ => False) hum hm ho hb (LocOK.getD hl).1 hw2)
        fun _ _ h => h.elim)
  -- a borrow local: of an enum, whose origins are the perform site's frame
  replace hl := hl.ok (hmu o r hf)
  have hT0 := (RefLocOK.getD hl).1
  have hlt := RefLocOK.lt hl
  obtain ⟨-, -, -, -, hrt0, htw⟩ := hl
  obtain ⟨t0, ht0⟩ : ∃ t0, r.ty = .ref t0 := by
    cases h : r.ty <;> simp_all [W2.isRefTy, W4.tyW4, W2.tyW2]
  have htw0 : W4.tyW4 t0 = true := by rw [ht0] at htw; simpa [W4.tyW4] using htw
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut_deref hi.winv hum hm ho hi.winv.mutFree.shared (fun id' hb' => ?_)
      fun id' u hb' hu _ hq s' hs' => ?_)
  · rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'
    exact ⟨hlt, CTy.of t0, by rw [hT0, ht0]; rfl⟩
  rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'
  have hu0 : u = CTy.of t0 := by
    rw [hT0, ht0] at hu; simp only [CTy.of, CTy.ref.injEq] at hu; exact hu.symm
  subst hu0
  intro hm1 _
  dsimp only
  -- `check₂`'s `matchPlace`: `o`'s origins are alive, all the perform site's frame
  have hal : Γ.alive p r.os = true :=
    corr_alive hi.corr hi.noself ho hb hf (hmask o)
      (MaskCl.of_false fun b hb' => by cases b; rfl; exact absurd hb' hmk0) (by rw [← hi.prog]; exact hq)
      (locIds_of_find hb)
  have hfr : ∀ m ∈ r.os, m = .frame := by
    intro m hm'
    rcases hsd _ (ctx_find_mem hf) with he | ⟨r', he, hr'⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
    · simp [W2.Entry.old] at he
    · cases he
      rcases hr' m hm' with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hm') fun hs =>
          (hφr.2.2.2.1 rfl hs).not_quiet (by rw [← hi.prog]; exact hq)
    · cases he
    · cases he
  have hreach : Γ.reach r.os = r.os := reach_noLoc Γ fun m hm' j e => by
    rw [hfr m hm'] at e; cases e
  have hsh : W2.Node.shared ∉ r.os := fun h' => by have := hfr _ h'; cases this
  have hs : ∀ m ∈ r.os ++ W2.variantsOf r.os, m = .frame ∨ m = .variantOut := by
    intro m hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · exact .inl (hfr m hm')
    · obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp hm'
      rw [hfr a ha] at hae
      cases hae; exact .inr rfl
  -- the scrutinee's state: its loan, T1's renewal `s'` (decision 7220), the variant nodes
  obtain ⟨hi3, hc1, hw1⟩ := scrutD_inv (C := C) (o := o) (id := id) (lx := lx)
    (Check.uniq (s'.flow.reach (s'.flow.orig id))) hi hgs hs'
  generalize hS : shapeStL [] (Check.uniq (s'.flow.reach (s'.flow.orig id))) s' = S at hi3 hc1 hw1 ⊢
  obtain ⟨sh, s1⟩ := S
  dsimp only at hi3 hc1 hw1 ⊢
  have hg1 : s1.ctx.guards = [] := hc1.guards.trans hgs
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, hnd, _, henum, hnon⟩ _ _ => ?_)
  rw [of_ne_never htw0] at hs2
  simp only [Bool.false_eq_true, ite_false] at hs2
  subst s2
  obtain ⟨nm, hnm⟩ := hnon (of_ne_never htw0) (of_ne_err htw0)
  have hot : t0 = .enum nm := of_enum htw0 hnm
  subst hot
  obtain ⟨en, hen, rfl, hcov⟩ := henum nm hnm
  have hp1 : s1.prog = p := hw1.prog
  rw [hp1] at hen
  have hcovOK : W2.coverOK en pats = true := by
    simp only [W2.coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      beq_iff_eq]
    exact ⟨hnd, hcov⟩
  have htyp := payload_tyW2 hi.frag hen
  have hmp : W2.matchPlace p Γ false (.deref (.var o)) =
      some (nm, r.os ++ W2.variantsOf r.os, false) := by
    simp [W2.matchPlace, hf, ht0, hal, hreach, hsh]
  generalize hsos : r.os ++ W2.variantsOf r.os = sos at hs hmp
  split
  · -- no arm: `!`
    rename_i hemp
    have hp0 : pats = [] := List.isEmpty_iff.mp hemp
    subst hp0
    have hb0 : bodies = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hb0
    have hoN : W2.chk p C Γ (.match_ l (some false) (.read lx (.deref (.var o))) [] []) =
        some ⟨.never, Γ, [], []⟩ := by
      simp [W2.chk, hmp, hen, hcovOK, W2.armRefs]
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure ⟨hc1.trans (seq_ctl_dead p _), seq_winv_dead hw1,
      fun _ => ⟨_, hoN, rfl, TailArr.nil⟩, fun h => by simp [W3.noDiv] at h⟩
  · rename_i hemp
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopF p (W2.fv (.match_ l (some false) (.read lx (.deref (.var o))) pats
            bodies)) False s1 {} r st ∧ TmrLoop p C en Γ sos s1 done r)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s1
        ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hIF, hIT⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hpm := (List.of_mem_zip hmem).1
      have hab := armsS_mem harms hmem
      have hcontb : ∀ y ∈ W2.fv body, y ≠ k → (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) →
          ∀ T' kd' o', W2.Ctx.find Γ y ≠ some (.loc (.cont T' kd') o') := fun y hy hyk hyb =>
        hcont y (by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hyb)) hyk
      have hkb' : ∀ b ∈ pat.binders, b.1 ≠ k := by
        intro b hb e
        have := hpk pat hpm
        simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
        exact this b hb e
      refine qs_mono (qs_and
        (step_frameB (C := C) hA.ctlB armB_ref hw1 (armS_codeT k _ body hab)
          ⟨synOKL_mem hsynbs body hbm, .inl hg1⟩
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hIF)
        (tmr_step hTB hs hi3 (wd_match_body hbm hk') hab (synOKL_mem hsynbs body hbm)
          (argsIns_mem hai.2 body hbm) (tm_contUses_mem hcus body hbm)
          (by rw [hc1.withs]; exact hws) hg1 (by rw [hc1.resumeTy]; exact hrt)
          (fun cl h => hcl cl (by rw [← hc1.clause]; exact h))
          hmask hmk0 hheld hmu hcontb hkb' hkk hsd hnsf (fun b hb => hself pat hpm b hb) htyp hIF hIT))
        fun r st' ⟨⟨b1, h1, hf1⟩, ⟨b2, h2, hf2⟩⟩ => ?_
      subst h1
      cases h2
      exact ⟨b1, rfl, hf1, hf2⟩
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨hle, hIF⟩, hIT⟩ := hI
      have hz1 : (pats.zip bodies).map (·.1) = pats := List.map_fst_zip (Nat.le_of_eq hlen)
      have hz2 : (pats.zip bodies).map (·.2) = bodies := List.map_snd_zip (Nat.le_of_eq hlen.symm)
      rcases hIT with ⟨hd0, -, -⟩ | ⟨jf, t, ow, hj0, hJ0, hA', hB'⟩
      · exfalso
        cases pats with
        | nil => exact hemp rfl
        | cons q pats =>
          cases bodies with
          | nil => simp at hlen
          | cons b bodies => simp at hd0
      · simp only at hj0 hJ0
        subst hj0 hJ0
        rcases hIF with ⟨-, h1, -⟩ | ⟨jf', hjf, hc3, hw3, -, -⟩
        · cases h1
        · cases hjf
          dsimp only
          qs_bindc; apply qs_modifyFlow; intro _ _
          qs_bindc; apply qs_getFlow; intro _ _
          refine qs_pure ⟨hc1.trans hc3, hw3, fun hE => ?_, fun hnd => ?_⟩
          · have h' : TmFree p s1 jf ∨ t = .never := by
              rcases hE with hE | hE
              · rcases hE with hd | hall
                · exact Or.inl (Or.inl hd)
                · refine Or.inl (Or.inr fun id hid hmdt => ?_)
                  rw [seq_ctl_binds hc1] at hid
                  rw [tm_getD_of hc1.locals.same (hi.winv.bindSz id hid)] at hmdt
                  exact hall id hid hmdt
              · by_cases hd : jf.dead = true
                · exact Or.inl (Or.inl hd)
                · right; simpa [hd] using hE
            obtain ⟨os, hos, hall⟩ := hA' h'
            rw [hz1, hz2] at hos
            cases os with
            | nil =>
              exfalso
              cases bodies with
              | nil =>
                cases pats with
                | nil => exact hemp rfl
                | cons => simp at hlen
              | cons b bs => exact armRefs_ne_nil hos
            | cons o1 os' =>
              have hta : ∀ x ∈ o1 :: os', x.ty = .never ∧ TailArr s Γ eff x.arr := fun x hx =>
                ⟨(hall x hx).1, by rw [(hall x hx).2]; exact TailArr.nil⟩
              obtain ⟨J, hJ, hJt, hJa⟩ := tm_joinArms_never (p := p) os' o1
                (hta o1 (by simp)).1 (hta o1 (by simp)).2 (fun y hy => hta y (by simp [hy]))
              refine ⟨J, ?_, hJt, hJa⟩
              simp [W2.chk, hmp, hen, hcovOK, hos, hJ]
          · simp only [W3.noDiv, Bool.and_eq_true] at hnd
            rw [hz2] at hB'
            obtain ⟨ht, hc⟩ := hB' hnd.2
            refine ⟨by split <;> simp [ht, CTy.hasErr], fun hcan => ?_⟩
            simp only [W2.cancels] at hcan
            obtain ⟨rfl, hl⟩ := hc hcan
            simp [hl]

/-- A by-borrow `match` in tail position is `match &*o`. -/
theorem tailK_matchSome {p C n} (h : AllLe p C n) (hT : TailsLe p C n) (l : Nat) (b : Bool)
    (x : Expr) (pats : List Pat) (bodies : List Expr) :
    3 * wd (.match_ l (some b) x pats bodies) < n + 2 →
    TailAt p C (Check.chkKind (n + 1)) (.match_ l (some b) x pats bodies) := by
  intro hk s Γ cm mk k T kd htl
  have key : b = false ∧ ∃ lx o, x = .read lx (.deref (.var o)) := by
    cases b with
    | true => simp [tailS, tailNT, W2.exprInW2, derefRead] at htl
    | false =>
      cases x with
      | read lx q =>
        cases q with
        | deref q =>
          cases q with
          | var o => exact ⟨rfl, lx, o, rfl⟩
          | _ => simp [tailS, tailNT, W2.exprInW2, derefRead] at htl
        | _ => simp [tailS, tailNT, W2.exprInW2, derefRead] at htl
      | _ => simp [tailS, tailNT, W2.exprInW2, derefRead] at htl
  obtain ⟨rfl, lx, o, rfl⟩ := key
  exact tailK_matchDeref h hT l lx o pats bodies hk s Γ cm mk k T kd htl

end KW.Refine
