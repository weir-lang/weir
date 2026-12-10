/-
Where the escapes of a capability's inline clauses go (decision 747): `CapInfo.escapeInto` adds
each escape's edge with its causes and keeps every edge with a recorded cause; `siteEscapes` (the
last step of `siteEff` and `preSiteEff`) is a run of `escapeInto`s; neither touches an S edge.
-/
module

public import KW.Refine.EffWhy

@[expose] public section

namespace KW.Refine
open KW.Check

/-- The escapes `escapeInto` adds for ops `O` (`none`: any). -/
def escOf (ci : CapInfo) (O : Option (List String)) : List (Int × Fact) :=
  (ci.escapes.filter fun (op, _) => O.all (·.contains op)).flatMap (·.2)

theorem escapeInto_eq (ci : CapInfo) (O : Option (List String)) (e : Eff) :
    ci.escapeInto O e = (escOf ci O).foldl (fun b x => b.addAbort x.1 x.2 none) e := rfl

theorem mem_escOf {ci : CapInfo} {O : Option (List String)} {t : Int} {fs : Fact} :
    (t, fs) ∈ escOf ci O ↔ ∃ op ls, (op, ls) ∈ ci.escapes ∧ O.all (·.contains op) = true ∧ (t, fs) ∈ ls := by
  unfold escOf
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨⟨op, ls⟩, ⟨hm, ho⟩, ht⟩; exact ⟨op, ls, hm, ho, ht⟩
  · rintro ⟨op, ls, hm, ho, ht⟩; exact ⟨(op, ls), ⟨hm, ho⟩, ht⟩

/-- `addAbort` keeps a cause of an edge whose cause is recorded, and its record. -/
theorem addAbort_keep {o : Eff} {t u : Int} {g : Fact} {s : Option Nat} {c : Cause}
    (hu : factAt o.whyA u ≠ []) (hc : c ∈ o.abortsWhy (· == u)) :
    c ∈ (o.addAbort t g s).abortsWhy (· == u) ∧ factAt (o.addAbort t g s).whyA u ≠ [] := by
  rw [mem_abortsWhy'] at hc
  obtain ⟨hl, hc⟩ := hc
  rw [held_of_ne hu] at hc
  have hl' := (addAbort_levels o t g s u).mpr (.inl hl)
  rw [mem_abortsWhy', addAbort_factAt]
  by_cases e : u = t
  · subst e
    have hm : c ∈ uniq ((if o.aborts.any (·.1 == u) then factAt o.whyA u else []) ++ g) := by
      rw [ite_eq_left (any_level hl)]; exact uniq_mem.mpr (List.mem_append_left _ hc)
    simp only [ite_true]
    exact ⟨⟨hl', by rwa [held_of_ne (List.ne_nil_of_mem hm)]⟩, List.ne_nil_of_mem hm⟩
  · simp only [e, ite_false]
    exact ⟨⟨hl', by rwa [held_of_ne hu]⟩, hu⟩

/-- `addAbort` records its causes. -/
theorem addAbort_add {o : Eff} {t : Int} {g : Fact} {s : Option Nat} {c : Cause} (hc : c ∈ g) :
    c ∈ (o.addAbort t g s).abortsWhy (· == t) ∧ factAt (o.addAbort t g s).whyA t ≠ [] := by
  refine ⟨addAbort_new hc s, ?_⟩
  rw [addAbort_factAt, ite_eq_left rfl]
  exact List.ne_nil_of_mem (uniq_mem.mpr (List.mem_append_right _ hc))

theorem foldl_addAbort_keep {s : Option Nat} : ∀ (ts : List (Int × Fact)) (o : Eff) (u : Int)
    (c : Cause), factAt o.whyA u ≠ [] → c ∈ o.abortsWhy (· == u) →
    c ∈ (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).abortsWhy (· == u) ∧
      factAt (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).whyA u ≠ []
  | [], _, _, _, hu, hc => ⟨hc, hu⟩
  | x :: ts, o, u, c, hu, hc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := addAbort_keep (t := x.1) (g := x.2) (s := s) hu hc
    exact foldl_addAbort_keep ts _ u c h2 h1

theorem foldl_addAbort_add {s : Option Nat} : ∀ (ts : List (Int × Fact)) (o : Eff) (t : Int)
    (g : Fact) (c : Cause), (t, g) ∈ ts → c ∈ g →
    c ∈ (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).abortsWhy (· == t) ∧
      factAt (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).whyA t ≠ []
  | [], _, _, _, _, h, _ => nomatch h
  | x :: ts, o, t, g, c, hm, hc => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨h1, h2⟩ := addAbort_add (o := o) (s := s) hc
      exact foldl_addAbort_keep ts _ _ c h2 h1
    · exact foldl_addAbort_add ts _ t g c hm hc

theorem foldl_addAbort_levels {s : Option Nat} : ∀ (ts : List (Int × Fact)) (o : Eff) (u : Int),
    u ∈ (ts.foldl (fun b x => b.addAbort x.1 x.2 s) o).aborts.map (·.1) ↔
      u ∈ o.aborts.map (·.1) ∨ u ∈ ts.map (·.1)
  | [], _, _ => by simp
  | x :: ts, o, u => by
    simp only [List.foldl_cons]
    rw [foldl_addAbort_levels ts _ u, addAbort_levels]
    simp only [List.map_cons, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h

/-- `addAbort` touches only the A edges. -/
theorem foldl_addAbort_rest {s : Option Nat} : ∀ (ts : List (Int × Fact)) (o : Eff),
    let r := ts.foldl (fun b x => b.addAbort x.1 x.2 s) o
    r.susp = o.susp ∧ r.whyS = o.whyS ∧ r.diverge = o.diverge ∧ r.divSite = o.divSite ∧
      r.enters = o.enters ∧ r.suspOn = o.suspOn ∧ r.cleanupOn = o.cleanupOn ∧ r.loans = o.loans ∧
      r.whyDiv = o.whyDiv
  | [], _ => by simp
  | x :: ts, o => by
    simp only [List.foldl_cons]
    have := foldl_addAbort_rest (s := s) ts (o.addAbort x.1 x.2 s)
    simpa [Eff.addAbort] using this

/-! ## `escapeInto` -/

theorem escapeInto_keep {ci : CapInfo} {O : Option (List String)} {e : Eff} {u : Int} {c : Cause}
    (hu : factAt e.whyA u ≠ []) (hc : c ∈ e.abortsWhy (· == u)) :
    c ∈ (ci.escapeInto O e).abortsWhy (· == u) := by
  rw [escapeInto_eq]; exact (foldl_addAbort_keep _ _ _ _ hu hc).1

theorem escapeInto_keepF {ci : CapInfo} {O : Option (List String)} {e : Eff} {u : Int} {c : Cause}
    (hu : factAt e.whyA u ≠ []) (hc : c ∈ e.abortsWhy (· == u)) :
    factAt (ci.escapeInto O e).whyA u ≠ [] := by
  rw [escapeInto_eq]; exact (foldl_addAbort_keep _ _ _ _ hu hc).2

theorem escapeInto_add {ci : CapInfo} {O : Option (List String)} {e : Eff} {op : String}
    {ls : List (Int × Fact)} {t : Int} {fs : Fact} {c : Cause} (hm : (op, ls) ∈ ci.escapes)
    (ho : O.all (·.contains op) = true) (ht : (t, fs) ∈ ls) (hc : c ∈ fs) :
    c ∈ (ci.escapeInto O e).abortsWhy (· == t) := by
  rw [escapeInto_eq]
  exact (foldl_addAbort_add _ _ _ _ _ (mem_escOf.mpr ⟨op, ls, hm, ho, ht⟩) hc).1

theorem escapeInto_addF {ci : CapInfo} {O : Option (List String)} {e : Eff} {op : String}
    {ls : List (Int × Fact)} {t : Int} {fs : Fact} {c : Cause} (hm : (op, ls) ∈ ci.escapes)
    (ho : O.all (·.contains op) = true) (ht : (t, fs) ∈ ls) (hc : c ∈ fs) :
    factAt (ci.escapeInto O e).whyA t ≠ [] := by
  rw [escapeInto_eq]
  exact (foldl_addAbort_add _ _ _ _ _ (mem_escOf.mpr ⟨op, ls, hm, ho, ht⟩) hc).2

theorem escapeInto_levels {ci : CapInfo} {O : Option (List String)} {e : Eff} {u : Int} :
    u ∈ (ci.escapeInto O e).aborts.map (·.1) ↔ u ∈ e.aborts.map (·.1) ∨ u ∈ (escOf ci O).map (·.1) := by
  rw [escapeInto_eq]; exact foldl_addAbort_levels _ _ _

theorem escapeInto_level {ci : CapInfo} {O : Option (List String)} {e : Eff} {op : String}
    {ls : List (Int × Fact)} {t : Int} {fs : Fact} (hm : (op, ls) ∈ ci.escapes)
    (ho : O.all (·.contains op) = true) (ht : (t, fs) ∈ ls) :
    t ∈ (ci.escapeInto O e).aborts.map (·.1) :=
  escapeInto_levels.mpr (.inr (List.mem_map.mpr ⟨(t, fs), mem_escOf.mpr ⟨op, ls, hm, ho, ht⟩, rfl⟩))

theorem escapeInto_old {ci : CapInfo} {O : Option (List String)} {e : Eff} {u : Int}
    (h : u ∈ e.aborts.map (·.1)) : u ∈ (ci.escapeInto O e).aborts.map (·.1) :=
  escapeInto_levels.mpr (.inl h)

theorem escapeInto_susp (ci : CapInfo) (O : Option (List String)) (e : Eff) :
    (ci.escapeInto O e).susp = e.susp ∧ (ci.escapeInto O e).whyS = e.whyS :=
  let h := foldl_addAbort_rest (s := none) (escOf ci O) e
  ⟨h.1, h.2.1⟩

theorem escapeInto_suspWhy (ci : CapInfo) (O : Option (List String)) (e : Eff) (pick : Int → Bool) :
    (ci.escapeInto O e).suspWhy pick = e.suspWhy pick := by
  unfold Eff.suspWhy
  rw [(escapeInto_susp ci O e).1, (escapeInto_susp ci O e).2]

/-! ## `siteEscapes` -/

/-- One step of `siteEscapes`. -/
def seStep (e : Eff) (out : Eff) (x : CapInfo × Nat) : Eff :=
  if !(e.aborts.any (·.1 == (x.2 : Int))) || !(out.aborts.any (·.1 == x.1.level)) then out
  else
    let why := e.abortsWhy (· == (x.2 : Int))
    let ops := why.filterMap fun cause => match cause with
      | .cap j (.kind op _) => if j == x.2 then some op else none
      | _ => none
    let any := why.any fun cause => match cause with
      | .cap j (.kind _ _) => j != x.2
      | _ => true
    x.1.escapeInto (if any then none else some ops) out

theorem siteEscapes_eq (inst : List CapInfo) (e out : Eff) :
    siteEscapes inst e out = inst.zipIdx.foldl (seStep e) out := rfl

theorem seStep_keep {e out : Eff} {x : CapInfo × Nat} {u : Int} {c : Cause}
    (hu : factAt out.whyA u ≠ []) (hc : c ∈ out.abortsWhy (· == u)) :
    c ∈ (seStep e out x).abortsWhy (· == u) ∧ factAt (seStep e out x).whyA u ≠ [] := by
  unfold seStep
  split
  · exact ⟨hc, hu⟩
  · exact ⟨escapeInto_keep hu hc, escapeInto_keepF hu hc⟩

theorem foldl_seStep_keep {e : Eff} : ∀ (xs : List (CapInfo × Nat)) (out : Eff) (u : Int) (c : Cause),
    factAt out.whyA u ≠ [] → c ∈ out.abortsWhy (· == u) →
    c ∈ (xs.foldl (seStep e) out).abortsWhy (· == u) ∧ factAt (xs.foldl (seStep e) out).whyA u ≠ []
  | [], _, _, _, hu, hc => ⟨hc, hu⟩
  | x :: xs, out, u, c, hu, hc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := seStep_keep (x := x) hu hc
    exact foldl_seStep_keep xs _ u c h2 h1

theorem siteEscapes_keep {inst : List CapInfo} {e out : Eff} {u : Int} {c : Cause}
    (hu : factAt out.whyA u ≠ []) (hc : c ∈ out.abortsWhy (· == u)) :
    c ∈ (siteEscapes inst e out).abortsWhy (· == u) := by
  rw [siteEscapes_eq]; exact (foldl_seStep_keep _ _ _ _ hu hc).1

theorem foldl_seStep_levels {e : Eff} : ∀ (xs : List (CapInfo × Nat)) (out : Eff) (u : Int),
    u ∈ out.aborts.map (·.1) → u ∈ (xs.foldl (seStep e) out).aborts.map (·.1)
  | [], _, _, h => h
  | x :: xs, out, u, h => by
    simp only [List.foldl_cons]
    refine foldl_seStep_levels xs _ u ?_
    unfold seStep
    split
    · exact h
    · exact escapeInto_old h

theorem siteEscapes_old {inst : List CapInfo} {e out : Eff} {u : Int}
    (h : u ∈ out.aborts.map (·.1)) : u ∈ (siteEscapes inst e out).aborts.map (·.1) := by
  rw [siteEscapes_eq]; exact foldl_seStep_levels _ _ _ h

theorem foldl_seStep_susp {e : Eff} : ∀ (xs : List (CapInfo × Nat)) (out : Eff),
    (xs.foldl (seStep e) out).susp = out.susp ∧ (xs.foldl (seStep e) out).whyS = out.whyS
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, out => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_seStep_susp xs (seStep e out x)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> unfold seStep <;> split
    · rfl
    · exact (escapeInto_susp _ _ _).1
    · rfl
    · exact (escapeInto_susp _ _ _).2

theorem siteEscapes_suspWhy (inst : List CapInfo) (e out : Eff) (pick : Int → Bool) :
    (siteEscapes inst e out).suspWhy pick = out.suspWhy pick := by
  unfold Eff.suspWhy
  rw [siteEscapes_eq, (foldl_seStep_susp _ _).1, (foldl_seStep_susp _ _).2]

/-- A renamed effect records a cause for each of its edges (`Eff.rename`'s loop adds an edge only
with a non-empty cause). -/
theorem rename_wf (e : Eff) (r : Renaming) : WFWhy (e.rename r) := by
  have key : ∀ (xs : List (Int × Option Nat)) (b : Eff), WFWhy b → WFWhy (xs.foldl (renStepA e r) b) := by
    intro xs
    induction xs with
    | nil => intro b h; exact h
    | cons a xs ih => intro b h; exact ih _ (renStepA_wf e r h a).1
  intro t ht
  rw [(rename_aborts e r).2]
  rw [(rename_aborts e r).1] at ht
  exact key e.aborts {} (fun _ h => by simp at h) t ht

theorem wf_factAt {o : Eff} (hw : WFWhy o) {u : Int} {c : Cause} (hc : c ∈ o.abortsWhy (· == u)) :
    factAt o.whyA u ≠ [] :=
  hw u (level_of_abortsWhy hc)

/-- `siteEff` keeps every cause of the renamed facts. -/
theorem siteRen_le_siteEff (w : WithSite) (e : Eff) {u : Int} {c : Cause}
    (hc : c ∈ (siteRen w e).abortsWhy (· == u)) : c ∈ (siteEff w e).abortsWhy (· == u) := by
  unfold siteEff siteRen at *
  exact siteEscapes_keep (wf_factAt (rename_wf _ _) hc) hc

theorem siteEff_suspWhy (w : WithSite) (e : Eff) (pick : Int → Bool) :
    (siteEff w e).suspWhy pick = (siteRen w e).suspWhy pick :=
  siteEscapes_suspWhy _ _ _ _

end KW.Refine
