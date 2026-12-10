/-
What a function body's summary keeps of its capability parameters' aborting ops (`keepOf`), from
the causes of its body's A edges (`abortFacts`): a `fixed` cause keeps every op, a cause naming an
op of parameter `j` keeps that op.
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.EffWhy

@[expose] public section

namespace KW.Refine
open KW.Check (Eff Cause Summary)

theorem unit_lookup_map_self {β : Type} (f : Nat → β) (j : Nat) :
    ∀ L : List Nat, (L.map fun i => (i, f i)).lookup j = if j ∈ L then some (f j) else none
  | [] => by simp
  | i :: L => by
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : j = i
    · subst h; simp
    · have : (j == i) = false := by simpa using h
      simp only [this, h, false_or]
      exact unit_lookup_map_self f j L

theorem unit_mem_abortsWhy_all {e : Eff} {t : Int} {c : Cause} (h : c ∈ e.abortsWhy (· == t)) :
    c ∈ e.abortsWhy fun _ => true := by
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  unfold Eff.abortsWhy
  exact uniq_mem.mpr (List.mem_flatMap.mpr ⟨(t, s), List.mem_filter.mpr ⟨hm, rfl⟩, hc⟩)

/-- A `fixed` cause anywhere makes every parameter abort by any op. -/
theorem unit_abortOps_fixed {e : Eff} {uids : List Nat} {sm : Summary} {j : Nat}
    (ha : sm.aborts = Check.abortFacts e uids) (hj : j < uids.length)
    (h : Cause.fixed ∈ e.abortsWhy fun _ => true) : sm.abortOps j = none := by
  unfold Summary.abortOps
  rw [ha]
  unfold Check.abortFacts
  dsimp only
  split
  · rw [unit_lookup_map_self (fun _ => [Cause.fixed]) j, ite_eq_left (List.mem_range.mpr hj)]
    rfl
  · rename_i hn
    exact absurd (List.any_eq_true.mpr ⟨_, h, rfl⟩) hn

theorem unit_mapM_ops {g : Cause → Option String} (hg : ∀ i op k, g (.cap i (.kind op k)) = some op)
    {l : List Cause} (h : ∀ c ∈ l, ∃ i op k, c = .cap i (.kind op k)) :
    ∃ r, l.mapM g = some r ∧ ∀ i op k, Cause.cap i (.kind op k) ∈ l → op ∈ r := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ _ _ h => nomatch h⟩
  | cons c l ih =>
    obtain ⟨r, hr, hm⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨i, op, k, rfl⟩ := h c List.mem_cons_self
    refine ⟨op :: r, by simp [List.mapM_cons, hr, hg], fun i' op' k' hc => ?_⟩
    rcases List.mem_cons.mp hc with hc | hc
    · cases hc; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hm i' op' k' hc)

theorem unit_mapM_all_contains {g : Cause → Option String}
    (hg : ∀ i op k, g (.cap i (.kind op k)) = some op)
    {l : List Cause} (h : ∀ c ∈ l, ∃ i op k, c = .cap i (.kind op k)) {o : String} {i : Nat}
    {k : Kind} (hm : Cause.cap i (.kind o k) ∈ l) : Option.all (·.contains o) (l.mapM g) = true := by
  obtain ⟨r, hr, hm'⟩ := unit_mapM_ops hg h
  rw [hr]; simpa using hm' i o k hm

/-- A cause naming op `o` of parameter `j` makes `j` abort by `o` (or by any op). -/
theorem unit_abortOps_op {e : Eff} {uids : List Nat} {sm : Summary} {j u : Nat} {o : String}
    {k : Kind} (ha : sm.aborts = Check.abortFacts e uids) (hu : uids[j]? = some u)
    (hnd : uids.Nodup) (h : Cause.cap u (.kind o k) ∈ e.abortsWhy fun _ => true) :
    keepOf sm j o = true := by
  unfold keepOf Summary.abortOps
  rw [ha]
  unfold Check.abortFacts
  have hjl : j < uids.length := (List.getElem?_eq_some_iff.mp hu).1
  have huj : uids[j] = u := (List.getElem?_eq_some_iff.mp hu).2
  have hidx : uids.idxOf? u = some j := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hjl, huj, fun j' hj' he => ?_⟩
    have := hnd.eq_of_getElem_eq (i := j') (j := j) (by omega) hjl (he.trans huj.symm)
    omega
  dsimp only
  split
  · rw [unit_lookup_map_self (fun _ => [Cause.fixed]) j, ite_eq_left (List.mem_range.mpr hjl)]
    rfl
  · generalize hcs : (e.abortsWhy fun _ => true).filterMap _ = cs
    have hjc : (j, Cause.cap j (.kind o k)) ∈ cs := by
      rw [← hcs]
      exact List.mem_filterMap.mpr ⟨_, h, by simp [hidx]⟩
    have hform : ∀ x ∈ cs, ∃ op k, x.2 = Cause.cap x.1 (.kind op k) := by
      intro x hx
      rw [← hcs] at hx
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hx
      cases c with
      | cap u' n =>
        cases n with
        | kind op k' =>
          simp only at hc
          cases hi : uids.idxOf? u' with
          | none => rw [hi] at hc; cases hc
          | some i => rw [hi] at hc; cases hc; exact ⟨op, k', rfl⟩
        | _ => cases hc
      | _ => cases hc
    have hjm : j ∈ ((Check.uniq (cs.map (·.1))).mergeSort (· ≤ ·)) := by
      rw [List.mem_mergeSort, Check.uniq, List.mem_eraseDups]
      exact List.mem_map.mpr ⟨_, hjc, rfl⟩
    rw [unit_lookup_map_self _ j, ite_eq_left hjm]
    refine unit_mapM_all_contains (fun _ _ _ => rfl) (by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (uniq_mem.mp hc)
      obtain ⟨op, k', he⟩ := hform x (List.mem_filter.mp hx).1
      exact ⟨x.1, op, k', he⟩) (i := j) (k := k)
      (uniq_mem.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hjc, by simp⟩, rfl⟩))

/-- `keepOf` reads only a summary's `aborts`. -/
theorem unit_keepOf_congr {a b : Summary} (h : a.aborts = b.aborts) : keepOf a = keepOf b := by
  funext j o
  unfold keepOf Summary.abortOps
  rw [h]

/-- What a cause of a body's A edge to parameter `j` (uid `uids[j]`) that holds by op `op` keeps. -/
theorem unit_keep_of_holdsOp {e : Eff} {uids : List Nat} {sm : Summary} {j u : Nat} {op : String}
    {sg : W2.Sig} {c : Cause} {t : Int} (ha : sm.aborts = Check.abortFacts e uids)
    (hu : uids[j]? = some u) (hnd : uids.Nodup) (hc : c ∈ e.abortsWhy (· == t))
    (hh : HoldsOp sg u op c) : keepOf sm j op = true := by
  obtain ⟨ks, -, -, hc'⟩ := hh
  have hall := unit_mem_abortsWhy_all hc
  rcases hc' with rfl | ⟨k, rfl, -⟩
  · have hjl : j < uids.length := (List.getElem?_eq_some_iff.mp hu).1
    simp [keepOf, unit_abortOps_fixed ha hjl hall]
  · exact unit_abortOps_op ha hu hnd hall

end KW.Refine
