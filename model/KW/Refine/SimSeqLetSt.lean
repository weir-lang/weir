/-
Facts about the states of `let x = init; body`: the declaration (`seqDecl`) keeps the frame
invariant and extends the simulation invariant by the new local; the end of the scope (`seqEnd`)
restores the context shape, the frame invariant and the ownership of the outer locals.
-/
module

public import KW.Refine.SimSeqLetBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {C : W2.Cert}

theorem seq_locIds_append : ∀ (a b : List (String × Binding)), locIds (a ++ b) = locIds a ++ locIds b
  | [], _ => rfl
  | (_, .loc _) :: a, b => by simp [locIds, seq_locIds_append a b]
  | (_, .cap _) :: a, b => by simp [locIds, seq_locIds_append a b]

/-! ## The declaration -/

section decl
variable {s : St} {x : String} {t : CTy} {l : Nat} {os : List Nat} {o : Check.Owner}

theorem seqDecl_binds : binds (seqDecl s x t l os o).ctx = (x, .loc s.ctx.locals.size) :: binds s.ctx := by
  simp [seqDecl, binds]

theorem seqDecl_get (j : Nat) :
    (seqDecl s x t l os o).flow.get j = if j = s.ctx.locals.size then true else s.flow.get j :=
  Flow.get_set _ _ _ _

theorem seqDecl_getElem? (j : Nat) : (seqDecl s x t l os o).ctx.locals[j]? =
    if j = s.ctx.locals.size then some ⟨x, .var, t, s.ctx.level, l⟩ else s.ctx.locals[j]? := by
  simp only [seqDecl, Array.getElem?_push]

theorem seqDecl_locExt : LocExt s (seqDecl s x t l os o) :=
  ⟨by simp [seqDecl], fun j l' h => by
    rw [seqDecl_getElem?, ite_eq_right]; exact h
    intro e; subst e; simp at h⟩

theorem seqDecl_getD_old {j : Nat} (hj : j < s.ctx.locals.size) :
    (seqDecl s x t l os o).ctx.locals.getD j default = s.ctx.locals.getD j default :=
  LocExt.getD seqDecl_locExt hj

theorem seqDecl_lvlOf_old {j : Nat} (hj : j < s.ctx.locals.size) :
    lvlOf (seqDecl s x t l os o) j = lvlOf s j :=
  LocExt.lvl seqDecl_locExt hj

theorem seqDecl_getD_new :
    (seqDecl s x t l os o).ctx.locals.getD s.ctx.locals.size default = ⟨x, .var, t, s.ctx.level, l⟩ := by
  simp [Array.getD_eq_getD_getElem?, seqDecl_getElem?]

theorem seqDecl_lvlOf_new : lvlOf (seqDecl s x t l os o) s.ctx.locals.size = s.ctx.level := by
  unfold lvlOf; rw [seqDecl_getD_new]

theorem seqDecl_winv (hw : WInv p s) : WInv p (seqDecl s x t l os o) := by
  have hb := seqDecl_binds (s := s) (x := x) (t := t) (l := l) (os := os) (o := o)
  refine { prog := hw.prog, mute := hw.mute, kb := hw.kb,
           loanK := loanK_ext hw.loanK seqDecl_locExt rfl, varK := varK_ext hw.varK seqDecl_locExt rfl,
           genU := genU_ext hw.genU seqDecl_locExt
             (fun j hj hm => by
               rw [hb] at hm
               simp only [locIds, List.mem_cons] at hm
               rcases hm with rfl | hm
               · omega
               · exact hm)
             (fun j hj h => by rw [seqDecl_get, ite_eq_right (by omega)]; exact h)
             (fun _ _ h => h) (kind_push_ne rfl nofun),
           abKeys := hw.abKeys,
           withsLt := hw.withsLt, pendLe := ?_, pendSz := ?_, pendFresh := ?_, pendNG := hw.pendNG,
           abPend := ?_, guardIds := ?_, flowSz := ?_, bindSz := ?_, bindLe := ?_,
           guardLe := hw.guardLe, abSz := ?_, outer := hw.outer, capsLe := ?_, frame := ?_,
           selfIds := ?_,
           ownW := hw.ownW, mutFree := MutFree.of_ctx hw.mutFree,
           stack := hw.stack.extend (s' := seqDecl s x t l os o) (xs := [[(x, .loc s.ctx.locals.size)]])
             (ws := []) (ps := []) rfl rfl rfl (fun _ _ _ h => nomatch h) rfl (fun _ h => nomatch h)
             (Int.le_refl _)
             seqDecl_locExt rfl rfl }
  · intro j hj; rw [seqDecl_lvlOf_old (hw.pendSz j hj)]; exact hw.pendLe j hj
  · intro j hj; have := hw.pendSz j hj; simp [seqDecl]; omega
  · intro j hj; rw [hb]
    simp only [locIds, List.mem_cons, not_or]
    exact ⟨fun e => by have := hw.pendSz j hj; omega, hw.pendFresh j hj⟩
  · intro u F hF j hj hl
    rw [seqDecl_lvlOf_old (hw.pendSz j hj)] at hl
    rw [seqDecl_get, ite_eq_right (by have := hw.pendSz j hj; omega)]
    exact hw.abPend u F hF j hj hl
  · intro g hg j hj; have := hw.guardIds g hg j hj; simp [seqDecl]; omega
  · show (s.flow.set s.ctx.locals.size true).owned.size ≤ (s.ctx.locals.push _).size
    simp only [Array.size_push]
    exact setAt_size_le _ _ _ _ _ (by have := hw.flowSz; omega) (by omega)
  · rw [hb]; intro j hj
    simp only [locIds, List.mem_cons] at hj
    simp only [seqDecl, Array.size_push]
    rcases hj with rfl | hj
    · omega
    · have := hw.bindSz j hj; omega
  · rw [hb]; intro j hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact Int.le_refl _
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hw.bindLe j hj
  · intro u F hF; have := hw.abSz u F hF; simp [seqDecl]; omega
  · intro y ci h; rw [hb] at h
    simp only [List.find?_cons] at h
    split at h
    · cases h
    · exact hw.capsLe y ci h
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by simp [seqDecl]; omega, ?_, h3, h4.of_ctx seqDecl_locExt.size
      (fun _ hn => seqDecl_getD_old hn) rfl rfl rfl (fun t ht => .inl ht) rfl⟩
    rw [hb]; simp only [locIds, List.mem_cons, not_or]
    exact ⟨by omega, h2⟩
  · intro ws hws y j hm
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws y j hm
    refine ⟨by simp [seqDecl]; omega, ?_, h3, h4⟩
    rw [hb]; simp only [locIds, List.mem_cons, not_or]
    exact ⟨by omega, h2⟩

/-- A `let`'s declaration adds a fresh local, not the frame node (decision 2482). -/
theorem FrLive.seqDecl (hw : WInv p s) : FrLive s → FrLive (seqDecl s x t l os o) :=
  FrLive.of_eq rfl (fun fr hfr => by
    rw [seqDecl_get, ite_eq_right (by have := (hw.frame fr hfr).1; omega)]) rfl

/-- The declaration keeps a dead frame node (the new local is neither it nor an older one). -/
theorem seqDecl_stale {fr id : Nat} (hw : WInv p s) (hf : s.ctx.frame = some fr)
    (hid : id < s.ctx.locals.size) (h : StaleAll s fr id) : StaleAll (seqDecl s x t l os o) fr id := by
  have hfs := (hw.frame fr hf).1
  have e1 : ∀ (F : Flow) i o', (F.setOwner i o').orig id = F.orig id := fun _ _ _ => rfl
  have e2 : ∀ (F : Flow) h os' l' b, (F.recordStores h os' l' b).orig id = F.orig id :=
    fun _ _ _ _ _ => rfl
  refine ⟨⟨?_, ?_⟩, h.2⟩
  · rw [seqDecl_get, ite_eq_right (by omega)]; exact h.1.1
  · show fr ∈ (seqDecl s x t l os o).flow.orig id
    simp only [seqDecl, e1, e2, Flow.orig_setOrig, Flow.orig_set,
      ite_eq_right (show id ≠ s.ctx.locals.size by omega)]
    exact h.1.2

/-- The declaration keeps an older local's origins (decision 2482). -/
theorem seqDecl_orig {id : Nat} (hid : id < s.ctx.locals.size) :
    (seqDecl s x t l os o).flow.orig id = s.flow.orig id := by
  have e1 : ∀ (F : Flow) i o', (F.setOwner i o').orig id = F.orig id := fun _ _ _ => rfl
  have e2 : ∀ (F : Flow) h os' l' b, (F.recordStores h os' l' b).orig id = F.orig id :=
    fun _ _ _ _ _ => rfl
  simp only [seqDecl, e1, e2, Flow.orig_setOrig, Flow.orig_set,
    ite_eq_right (show id ≠ s.ctx.locals.size by omega)]

/-- The declared local's origins are the value's (decision 2482). -/
theorem seqDecl_orig_new : (seqDecl s x t l os o).flow.orig s.ctx.locals.size = os := by
  have e1 : ∀ (F : Flow) i o', (F.setOwner i o').orig s.ctx.locals.size = F.orig s.ctx.locals.size :=
    fun _ _ _ => rfl
  simp only [seqDecl, e1, Flow.orig_setOrig, ite_true]

theorem seqDecl_capScope {sc : W2.Scope} (hc : CapScope p s sc) (_hx : x ≠ "self") :
    CapScope p (seqDecl s x t l os o) ((x, none) :: sc) := by
  intro y hy
  rw [seqDecl_binds]
  by_cases e : x = y
  · subst e; simp [List.lookup]
  · have hxy : (x == y) = false := by simpa using e
    have hyx : (y == x) = false := beq_false_of_ne (Ne.symm e)
    have := hc y hy
    simp only [List.find?_cons, hxy, List.lookup, hyx]
    exact this

theorem seqDecl_bindTy (hb : BindTy s) (ht : t.hasErr = false) (hw : WInv p s) :
    BindTy (seqDecl s x t l os o) := by
  intro j hj
  rw [seqDecl_binds] at hj
  simp only [locIds, List.mem_cons] at hj
  rcases hj with rfl | hj
  · rw [seqDecl_getD_new]; exact ht
  · rw [seqDecl_getD_old (hw.bindSz j hj)]; exact hb j hj

theorem seqDecl_glob (hg : Glob p C s) : Glob p C (seqDecl s x t l os o) := { hg with }

end decl

/-! ## The end of the scope -/

section scopeEnd

/-- From the state before `let`'s declaration to the end of its scope. -/
theorem seq_let_ctl {s3 s7 s8 : St} {x : String} {t : CTy} {l : Nat} {os : List Nat}
    (hw : WInv p s3) (hc : Ctl p (seqDecl s3 x t l os o) s7) (hs8 : s8 = s7 ∨ s8 = seqDead s7) :
    Ctl p s3 (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have h78 : Ctl p s7 s8 := by
    rcases hs8 with rfl | rfl
    · exact Ctl.refl p _
    · exact seq_ctl_dead p _
  have hc8 := hc.trans h78
  refine ⟨?_, rfl, hc8.level, hc8.withs, hc8.guards, hc8.pending, hc8.clause, ?_, ?_, ?_, hc8.frame,
    hc8.resumeTy, ?_, hc8.hdr⟩
  · exact (keeps_triv rfl rfl rfl rfl rfl rfl rfl : Keeps s3 (seqDecl s3 x t l os o)).trans
      (hc8.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl))
  · exact seqDecl_locExt.trans ⟨hc8.locals.size, hc8.locals.same⟩
  · intro j hj
    have hsz := hw.pendSz j hj
    show (s8.flow.set s3.ctx.locals.size false).get j = s3.flow.get j
    rw [Flow.get_set, ite_eq_right (by omega), hc8.pend j hj, seqDecl_get, ite_eq_right (by omega)]
  · exact ((AbExt.of_eq rfl : AbExt p s3 (seqDecl s3 x t l os o)).trans hc8.ab seqDecl_locExt).trans
      (AbExt.of_eq rfl) (seqDecl_locExt.trans hc8.locals)
  · intro fr id hf hid hu ho
    have o1 : OrigOn s3 (seqDecl s3 x t l os o) fr id :=
      OrigOn.of_eq (by rw [seqDecl_orig hid]; exact ho) rfl
    have hu' : Unbound (seqDecl s3 x t l os o) id := by
      unfold Unbound; rw [seqDecl_binds]; simp only [locIds, List.mem_cons, not_or]
      exact ⟨by omega, hu⟩
    have o8 := o1.trans (hc8.forig fr id hf (by simp [seqDecl]; omega) hu' o1.1) hc8.ab
    exact o8.trans (OrigOn.of_eq (by show fr ∈ (s8.flow.set _ false).orig id; rw [Flow.orig_set]; exact o8.1)
      rfl) (AbExt.of_eq (p := p) rfl)

/-- From the state before `let`'s declaration to the end of its scope, the dead frame node is
kept where the body keeps it (decision 1722). -/
theorem seq_let_stk {s3 s7 s8 : St} {x : String} {t : CTy} {l : Nat} {os : List Nat}
    (hw : WInv p s3) (hc : Ctl p (seqDecl s3 x t l os o) s7)
    (hst : StaleK (seqDecl s3 x t l os o) s7) (hs8 : s8 = s7 ∨ s8 = seqDead s7) :
    StaleK s3 (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have h78 : StaleK s7 s8 := by
    rcases hs8 with rfl | rfl
    · exact StaleK.refl _
    · exact seq_stk_dead _
  intro fr id hf hid hs
  have h1 := hst.trans hc h78 fr id hf (by simp [seqDecl]; omega) (seqDecl_stale hw hf hid hs)
  exact ⟨h1.1.set (by have := (hw.frame fr hf).1; omega), h1.2⟩

theorem seq_let_winv {s3 s7 s8 : St} {x : String} {t : CTy} {l : Nat} {os : List Nat}
    (hw3 : WInv p s3) (hc : Ctl p (seqDecl s3 x t l os o) s7) (hw : WInv p s7)
    (hs8 : s8 = s7 ∨ s8 = seqDead s7) :
    WInv p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have hw8 : WInv p s8 := by
    rcases hs8 with rfl | rfl
    · exact hw
    · exact seq_winv_dead hw
  have hc8 : Ctl p (seqDecl s3 x t l os o) s8 := by
    rcases hs8 with rfl | rfl
    · exact hc
    · exact hc.trans (seq_ctl_dead p _)
  have hsc : s8.ctx.scopes = [(x, .loc s3.ctx.locals.size)] :: s3.ctx.scopes := hc8.scopes
  have hbinds : binds s8.ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx := by
    unfold binds; rw [hsc]; simp
  have hb9 : binds (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx = binds s3.ctx := rfl
  have hsub : ∀ j ∈ locIds (binds s3.ctx), j ∈ locIds (binds s8.ctx) := fun j hj => by
    rw [hbinds]; exact List.mem_cons_of_mem _ hj
  have hidsz : s3.ctx.locals.size < s8.ctx.locals.size := by
    have := hc8.locals.size; simp [seqDecl] at this; omega
  have hpend : ∀ j ∈ s8.ctx.pending, j ≠ s3.ctx.locals.size := fun j hj e => by
    rw [hc8.pending] at hj; have := hw3.pendSz j hj; omega
  refine { prog := hw8.prog, mute := hw8.mute, kb := hw8.kb, loanK := hw8.loanK, varK := hw8.varK,
           genU := genU_ext hw8.genU ⟨Nat.le_refl _, fun _ _ h => h⟩ (fun j _ hm => hsub j (hb9 ▸ hm))
             (fun j _ h => by
               show (s8.flow.set _ false).get j = false
               rw [Flow.get_set, h, ite_self])
             (fun _ _ h => h) (kind_same_size rfl),
           abKeys := hw8.abKeys,
           withsLt := hw8.withsLt, pendLe := hw8.pendLe, pendSz := hw8.pendSz, pendFresh := ?_,
           pendNG := hw8.pendNG, abPend := ?_, guardIds := hw8.guardIds, flowSz := ?_,
           bindSz := ?_, bindLe := ?_, guardLe := hw8.guardLe, abSz := hw8.abSz, outer := hw8.outer,
           capsLe := CapsLe.of_ctx (s := s3) rfl hc8.level hw3.capsLe, frame := ?_,
           selfIds := ?_, ownW := hw8.ownW,
           mutFree := MutFree.of_ctx hw8.mutFree,
           stack := hw3.stack.lex hc8.guards rfl hc8.withs hc8.pending (Int.le_of_eq hc8.level.symm)
             (let h := seqDecl_locExt.trans ⟨hc8.locals.1, hc8.locals.2⟩; ⟨h.1, h.2⟩) hc8.frame hc8.clause }
  · intro j hj hb; exact hw8.pendFresh j hj (hsub j (hb9 ▸ hb))
  · intro u F hF j hj hl
    show F.get j = (s8.flow.set _ false).get j
    rw [Flow.get_set, ite_eq_right (hpend j hj)]; exact hw8.abPend u F hF j hj hl
  · exact setAt_size_le _ _ _ _ _ hw8.flowSz hidsz
  · intro j hj; exact hw8.bindSz j (hsub j hj)
  · intro j hj; exact hw8.bindLe j (hsub j hj)
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw8.frame f hf
    exact ⟨h1, fun hb => h2 (hsub f (hb9 ▸ hb)), h3, h4⟩
  · intro ws hws y j hm
    obtain ⟨h1, h2, h3, h4⟩ := hw8.selfIds ws hws y j hm
    exact ⟨h1, fun hb => h2 (hsub j (hb9 ▸ hb)), h3, h4⟩

/-- Locals bound outside the `let` keep ownership unless the body names them (not as `x`). -/
theorem seq_let_keep {s3 s7 s8 : St} {x : String} {t : CTy} {l : Nat} {os : List Nat}
    {N : List String} (hw3 : WInv p s3) (hc : Ctl p (seqDecl s3 x t l os o) s7)
    (hk : Keep N (seqDecl s3 x t l os o) s7) (hs8 : s8 = s7 ∨ s8 = seqDead s7) :
    Keep (N.filter (· != x)) s3 (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have hget : ∀ j, j ≠ s3.ctx.locals.size →
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow.get j = s7.flow.get j := by
    intro j hj
    show (s8.flow.set _ false).get j = _
    rw [Flow.get_set, ite_eq_right hj]
    rcases hs8 with rfl | rfl <;> rfl
  have hab : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).aborted = s7.aborted := by
    rcases hs8 with rfl | rfl <;> rfl
  have hne : ∀ j ∈ locIds (binds s3.ctx), j ≠ s3.ctx.locals.size := fun j hj e => by
    have := hw3.bindSz j hj; omega
  have hmem : ∀ j ∈ locIds (binds s3.ctx), j ∈ locIds (binds (seqDecl s3 x t l os o).ctx) :=
    fun j hj => by rw [seqDecl_binds]; exact List.mem_cons_of_mem _ hj
  have hun : ∀ j ∈ locIds (binds s3.ctx), Unnamed s3 (N.filter (· != x)) j →
      Unnamed (seqDecl s3 x t l os o) N j := by
    intro j hj hu y hy hb
    rw [seqDecl_binds] at hb
    by_cases e : x = y
    · subst e
      have hyy : (x == x) = true := beq_self_eq_true x
      simp only [List.find?_cons, hyy, Option.map_some, Option.some.injEq, Binding.loc.injEq] at hb
      exact hne j hj hb.symm
    · have hxy : (x == y) = false := by simpa using e
      simp only [List.find?_cons, hxy] at hb
      exact hu y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr (Ne.symm e)⟩) hb
  have hcr : ∀ u j, j ∈ locIds (binds s3.ctx) → ¬ Crossed s3.ctx u j →
      ¬ Crossed (seqDecl s3 x t l os o).ctx u j := fun _ j hj h hc =>
    h ((Crossed.push (c := s3.ctx) (c' := (seqDecl s3 x t l os o).ctx)
      (sc := [[(x, .loc s3.ctx.locals.size)]]) rfl rfl hw3.depthLe
      (fun b hb y hy => by
        simp only [List.mem_singleton] at hb; subst hb
        simp only [List.mem_singleton, Prod.mk.injEq, Binding.loc.injEq] at hy
        exact hne j hj hy.2)).mp hc)
  have hlv : ∀ j ∈ locIds (binds s3.ctx), lvlOf (seqDecl s3 x t l os o) j = lvlOf s3 j :=
    fun j hj => seqDecl_lvlOf_old (hw3.bindSz j hj)
  have hg0 : ∀ j ∈ locIds (binds s3.ctx), (seqDecl s3 x t l os o).flow.get j = s3.flow.get j :=
    fun j hj => by rw [seqDecl_get, ite_eq_right (hne j hj)]
  refine ⟨fun j hj hu ho => ?_, fun u F hF hn j hj hl hu hc' ho => ?_,
    fun u F F' hF hF' j hj hl hu hc' ho hF0 => ?_⟩
  · rw [hget j (hne j hj)]
    exact hk.flow j (hmem j hj) (hun j hj hu) (by rw [hg0 j hj]; exact ho)
  · rw [hab] at hF
    exact hk.paths u F hF hn j (hmem j hj) (by rw [hlv j hj]; exact hl) (hun j hj hu) (hcr u j hj hc')
      (by rw [hg0 j hj]; exact ho)
  · rw [hab] at hF'
    exact hk.old u F F' hF hF' j (hmem j hj) (by rw [hlv j hj]; exact hl) (hun j hj hu) (hcr u j hj hc')
      (by rw [hg0 j hj]; exact ho) hF0

end scopeEnd

end

end KW.Refine
