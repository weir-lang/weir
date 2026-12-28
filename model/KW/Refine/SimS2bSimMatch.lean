/-
S2b (decision 3522): the simulation of `match &mut x` (`check₂`'s `matchPlace` and `W2.armRefs` at
`mt = true` push `mu` borrow entries over `[.loc n, .variant n none]`; `vis_pushR` at `mt = true`
gives the arms' `Vis` from `Check.muWhole` false). `All p C n` at the fuel below.
-/
module

public import KW.Refine.SimAllDefs
public import KW.Refine.MatchMutArm
public import KW.Refine.SimMatchRefSim

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

section
variable {p : Program} {C : W2.Cert} {n : Nat}

set_option maxHeartbeats 16000000 in
/-- The simulation of `match &mut x` (S2b, as `simK_matchRef`): the scrutinee's exclusive loan,
the renewal of `x`'s other loans and its variant node, then each arm by `stepM_sim`. -/
theorem simK_matchMut (hn : All p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l (some true) x pats bodies) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.match_ l (some true) x pats bodies)
        (n + 1 + 1 - 3 * wd (.match_ l (some true) x pats bodies)) := by
  have hB := hn.simB
  have hCB := hn.ctlB
  have hGB := hn.goodB
  have hFB := hn.frB
  intro l x pats bodies hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  obtain ⟨hmw0, lx, y, rfl, hy, hlen, hwbs, hdisj⟩ := codeS1_matchSome hw
  have hmw := hmw0 rfl
  have hm := hi.mute
  -- the code takes a payload borrow: no guard in force (`GImm`'s last conjunct, `guardSide`)
  have hbf : bfree (.match_ l (some true) (.read lx (.var y)) pats bodies) = false := rfl
  have hgd : s.ctx.guards = [] := Classical.byContradiction fun h =>
    absurd (hgi.2.2.1 h) (by simp [Check.takesPayload, Check.takesPayload.go])
  -- an arm holding a guard runs outside a clause body (`GImm`'s clause conjunct: the code is not
  -- `bfree`)
  have hcl0 : hasGuardL bodies = true → s.ctx.clause = none := fun h =>
    Classical.byContradiction fun hc =>
      absurd (hgi.2.1 ⟨.inl (by simp [hasGuard, h]), hc⟩).1 (by rw [hbf]; simp)
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn'
  obtain ⟨⟨-, hsynbs⟩, hself⟩ := hsyn'
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hdy : ∀ z ∈ asgsL bodies, z ≠ y := fun z hz e => by
    simp only [disj, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_singleton] at hdisj
    exact hdisj z hz e
  have hfy : y ∈ W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies) := by
    simp [W2.fv]
  obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv y hfy
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut_mut hi.winv hy fun id hb hown hq s' hs' => ?_)
  intro hm1 _
  dsimp only
  have hp : s.prog = p := hi.prog
  rw [hp] at hown hq
  -- the state after the scrutinee: `&mut x`'s loan, the renewal of `x`'s loans, `x`'s variant node
  have hw0 : WInv p (pushLoan s ⟨true, [id], [], [], [], [], []⟩ lx) := pushLoan_winv _ _ hi.winv
  have hscr := scrutM hi.winv hs'
  have hc1 : Ctl p s (shapeSt p s' id).2 := hscr.1
  have hw1 : WInv p (shapeSt p s' id).2 := hscr.2.1
  have hbs0 : ∀ j ∈ locIds (binds s.ctx), j < (pushLoan s ⟨true, [id], [], [], [], [], []⟩ lx).ctx.locals.size :=
    fun j hj => by have := hi.winv.bindSz j hj; simp [pushLoan]; omega
  have hbs' : ∀ j ∈ locIds (binds s.ctx), j < s'.ctx.locals.size := fun j hj =>
    Nat.lt_of_lt_of_le (hbs0 j hj) hs'.ext.size
  have hcorr1 := shapeSt_corr (id := id) hbs' (renew_corr hw0 hs' hbs0
    (pushLoan_corr (L := ⟨true, [id], [], [], [], [], []⟩) (l := lx) (fun j hj => hi.winv.bindSz j hj) hi.corr))
  have hdead1' : (shapeSt p s' id).2.flow.dead = false := by
    rw [shapeSt_dead, hs'.dead]
    simp only [pushLoan]
    exact hi.live
  have hfr1' : FrLive s → FrLive (shapeSt p s' id).2 := hscr.2.2.2.2
  generalize hS : shapeSt p s' id = S at hc1 hw1 hcorr1 hdead1' hfr1' ⊢
  obtain ⟨sh, s1⟩ := S
  dsimp only at hc1 hw1 hcorr1 hdead1' hfr1' ⊢
  have hdead1 : s1.flow.dead = false := hdead1'
  have hfr1 : FrLive s → FrLive s1 := hfr1'
  have hg1 : s1.ctx.guards = [] := hc1.guards.trans hgd
  have hb1 : binds s1.ctx = binds s.ctx := seq_ctl_binds hc1
  have hpx : Post p C s Γ cm mk ⟨.unit, Γ, [], []⟩ ⟨.unit, {}, [], .foreign⟩ s1 := by
    refine ⟨hc1, hw1, fun _ => ⟨?_, hdead1, rfl, ⟨rfl, fun _ h => nomatch h⟩, PhiVal.nil⟩,
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
    exact CorrN.X_mono (fun _ h => Or.inr h) (corr_G (fun _ h => by
      obtain ⟨g, hg, -⟩ := h; rw [hg1] at hg; cases hg) hcorr1)
  have hi3 : Inv p C s1 Γ cm mk :=
    seq_inv_post hi hpx (by simp) (Soundness.Ctx.GLe.refl Γ) hfr1
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, hnd, hnev, henum, hnon⟩ hm2 _ => ?_)
  rcases corr_find_vis hi.corr hy hb hmask hnh hncv with
    ⟨t, hl, hw2, o, hf, ho, -, -⟩ | ⟨r, hf, hl, -, -, -⟩
  case inr =>
    -- a borrow local: weir's scrutinee type is a borrow, no enum (W-Type)
    exfalso
    have hl := hl.ok (hmuv (by simp [Check.nonDerefNames, Check.placeVar]) r hf)
    obtain ⟨hlt, -⟩ := RefLocOK.getD hl
    obtain ⟨-, -, -, -, hrt, htw⟩ := hl
    obtain ⟨u, hu⟩ : ∃ u, r.ty = .ref u := by
      cases h : r.ty <;> simp_all [W2.isRefTy, W4.tyW4, W2.tyW2]
    rw [hlt, hu] at hnon
    obtain ⟨_, h⟩ := hnon rfl rfl
    simp [CTy.of] at h
  obtain ⟨hlt, -⟩ := LocOK.getD hl
  have htw := W4.tyW4_of_tyW2 hw2
  rw [hlt] at hs2 hnev henum hnon
  rw [of_ne_never htw] at hs2
  simp only [Bool.false_eq_true, ite_false] at hs2
  subst s2
  obtain ⟨nm, hnm⟩ := hnon (of_ne_never htw) (of_ne_err htw)
  have hot : t = .enum nm := of_enum htw hnm
  subst hot
  obtain ⟨en, hen, rfl, hcov⟩ := henum nm hnm
  have hp1 : s1.prog = p := hw1.prog
  rw [hp1] at hen
  have hcovOK : W2.coverOK en pats = true := by
    simp only [W2.coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      beq_iff_eq]
    exact ⟨hnd, hcov⟩
  -- check₂'s `matchPlace`: the enum at `x`'s level, owned or of a copy type
  obtain ⟨n', hlv⟩ := ctx_lvl_of_find hf
  have hν := nuOf_lvl hi.corr hi.noself hy hb hlv
  have hcp : W2.copyTy p (.enum nm) = Check.isCopy p (CTy.of (.enum nm)) :=
    copy_of p _ (Exists.choose_spec hl).2.2.2
  have hoc : (o || W2.copyTy p (.enum nm)) = true := by
    cases hg : s.flow.get id
    · rw [hcp, ← hlt]
      cases hcc : Check.isCopy p (s.ctx.locals.getD id default).ty
      · exact absurd ⟨hg, hcc⟩ hown
      · simp
    · simp [ho.1 hg]
  have hmp : W2.matchPlace p Γ true (.var y) = some (nm, [.loc n', .variant n' none], false) := by
    simp [W2.matchPlace, hlv, hf, hoc]
  have htyp : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.payloadW2 t = true :=
    (fragR_enum hi.frag en (List.mem_of_find?_eq_some hen)).2
  let sos : List W2.Node := [.loc n', .variant n' none]
  -- the binders' origins name `x`'s level, unmasked (`Vis`, `maskOf_maskAt`)
  have hvs : ValCl mk sos := by
    intro m hm
    simp only [sos, List.mem_cons, List.not_mem_nil, or_false, W2.Node.loc.injEq,
      reduceCtorEq] at hm
    rw [hm, ← maskOf_maskAt (CorrN.len hi.corr) hlv]; exact hmask
  let sOs : List Nat := Check.uniq (Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id]) ++
    [s.ctx.locals.size]) ++ sh)
  have hso : SosOK s1 Γ sOs sos := by
    refine ⟨fun m hm => ?_, by simp [sos], by simp [sos], fun k hk => ?_, fun hm => by simp [sos] at hm⟩
    · simp only [sos, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> trivial
    · have hk' : k = n' := by
        simp only [LvIn, sos, List.mem_cons, List.not_mem_nil, or_false,
          W2.Node.loc.injEq, W2.Node.variant.injEq, reduceCtorEq, and_true, false_or, or_self] at hk
        exact hk
      subst hk'
      exact ⟨id, by rw [hb1]; exact hν, mem_matchOs (.inr rfl)⟩
  have hox : ∀ body ∈ bodies, ∀ z ∈ asgs body, OsNoX Γ z sos := fun body hbm z hz k hk => by
    have hk' : k = n' := by
      simp only [LvIn, sos, List.mem_cons, List.not_mem_nil, or_false,
        W2.Node.loc.injEq, W2.Node.variant.injEq, reduceCtorEq, and_true, false_or, or_self] at hk
      exact hk
    subst hk'
    rw [nameAt_of_lvl hlv]
    exact fun e => hdy z (asgsL_mem_sub hbm z hz) (Option.some.inj e).symm
  split
  · -- no arm: `!`
    rename_i hemp
    have hp0 : pats = [] := List.isEmpty_iff.mp hemp
    subst hp0
    have hb0 : bodies = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hb0
    have hoN : W2.chk p C Γ (.match_ l (some true) (.read lx (.var y)) [] []) =
        some ⟨.never, Γ, [], []⟩ := by
      simp [W2.chk, hmp, hen, hcovOK, W2.armRefs]
    qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure ⟨_, hoN, PostE.first hpx (seq_ctl_dead p _) (seq_winv_dead hw1) rfl rfl
      (EffLe.refl _), fun _ r hr => nomatch hr⟩
  · rename_i hemp
    qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun done r st => LoopSM p C en Γ sos cm mk s1 {}
          (noGuard (.match_ l (some true) (.read lx (.var y)) pats bodies) = true) done r st ∧
          LoopFr s1 r st)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s1
        ⟨⟨[], by simp [W2.armRefs], EffLe.refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ h => nomatch h⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hI, hF⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hpm := (List.of_mem_zip hmem).1
      have hwb := call_mem_inW2 hwbs body hbm
      have hgb : GSyn s1 body := ⟨synOKL_mem hsynbs body hbm, .inl hg1⟩
      have hkb : 3 * wd body + 1 < n := by
        have := wd_le_wdL bodies hbm
        simp only [wd] at hk
        have := Nat.le_max_right (wd (.read lx (.var y))) (wdL bodies)
        omega
      have hmwb : ∀ b ∈ pat.binders, b.1 ∉ Check.nonDerefNames body := fun b hb hc => by
        have h := hmw
        simp only [Check.muWhole, Bool.or_eq_false_iff, List.any_eq_false] at h
        exact h.2 (pat, body) hmem (List.any_eq_true.mpr ⟨b, hb, by simpa using hc⟩)
      refine qs_mono (qs_and (stepM_sim hB hGB hi3 hso hg1 hgi.1 hvs
        (fun h => hc1.clause.trans (hcl0 (hasGuardL_mem hbm h)))
        (fun h => by simp only [noGuard, Bool.and_eq_true] at h; exact noGuardL_mem h.2 body hbm)
        hkb hwb (synOKL_mem hsynbs body hbm) (argsIns_mem hai.2 body hbm)
        (fun b hb => hself pat hpm b hb) hmwb ?_
        (hasg.sub fun z hz => by
          simp only [asgs, List.mem_append]; exact .inr (asgsL_mem_sub hbm z hz))
        (hox body hbm)
        htyp hI hF)
        (step_frM hCB hFB hw1 hwb hgb hI.pre hF))
        fun r st' ⟨⟨b', hr, hI'⟩, ⟨b'', hr', hF'⟩⟩ => ⟨b', hr, hI', by subst hr; cases hr'; exact hF'⟩
      intro z hz
      by_cases hzb : z ∈ pat.binders.map (·.1) ∧ z ≠ "_"
      · exact Or.inl hzb
      · right
        have hzf : z ∈ W2.fv (.match_ l (some true) (.read lx (.var y)) pats bodies) := by
          simp only [W2.fv, List.mem_append]
          refine Or.inr (armsFv_mem hmem hz fun b hb hb_ e => hzb ⟨?_, ?_⟩)
          · rw [e]; exact List.mem_map_of_mem hb
          · rw [e]; exact hb_
        obtain ⟨h1, h2, h3, h4⟩ := hv z hzf
        exact ⟨h1, h2, h3, fun hd => h4 (by
          simp only [Check.nonDerefNames]; exact List.mem_append_right _ (nd_mem hbm z hd))⟩
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨⟨os, hos, he, hI⟩, -⟩ := hI
      rw [List.map_fst_zip (Nat.le_of_eq hlen), List.map_snd_zip (Nat.le_of_eq hlen.symm)] at hos
      rcases hI with ⟨rfl, -, -, -⟩ | ⟨o, os', J, t, ow, jf, rfl, hJ, rfl, rfl, ht, hpJ, hJarr⟩
      · exfalso
        cases pats with
        | nil => exact hemp rfl
        | cons q pats =>
          cases bodies with
          | nil => simp at hlen
          | cons b bodies =>
            rw [armRefsT_cons] at hos
            cases h1 : armRefT p C Γ en true sos q b with
            | none => rw [h1] at hos; cases hos
            | some o1 =>
              rw [h1, Option.bind_some] at hos
              cases h2 : W2.armRefs p C Γ en true sos pats bodies <;> rw [h2] at hos <;> cases hos
      · have hos' : W2.armRefs p C Γ en true [.loc n', .variant n' none] pats bodies =
            some (o :: os') := hos
        have hoS : W2.chk p C Γ (.match_ l (some true) (.read lx (.var y)) pats bodies) = some J := by
          simp [W2.chk, hmp, hen, hcovOK, hos', hJ]
        dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        have hpJ' := hpJ.retype (o' := J) (i' := ⟨if jf.dead = true then .never else t, eff,
          Check.uniq jos, ow⟩) rfl rfl (fun hn => by
            obtain ⟨-, c2, c3, c4⟩ := hpJ.ok hn
            refine ⟨hn, ?_, c4.1, c4.2.mono fun _ h => List.mem_eraseDups.mpr h⟩
            simp only at c2 c3 ⊢
            rw [c2]; exact c3) (EffLe.refl _)
        have hpost := PostE.cat hi hpx (SeqEq.refl s1) hpJ' (Soundness.Ctx.GLe.refl Γ)
          rfl (by simp)
          (fun hn => ⟨hn, (hpJ'.ok hn).2.2.1, (hpJ'.ok hn).2.2.2.1, by
            have h5 := (hpJ'.ok hn).2.2.2.2
            rw [hb1] at h5
            exact h5⟩) he (EffLe.refl _)
        exact qs_pure ⟨_, hoS, hpost, fun h => by
          have h' := seq_arrOk_cat (a := []) (fun _ h => nomatch h) hc1 (hJarr h)
          rw [List.nil_append] at h'
          exact h'⟩

end

end KW.Refine
