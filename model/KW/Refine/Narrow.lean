/-
A signature without some of its aborting ops (decision 341): what the certificate gives each
function's capability parameters, its bound without the aborting ops its summary never aborts
through (`narrowB`, `Check.bodyBounds`).
-/
module

public import KW.Refine.Rel

@[expose] public section

namespace KW.Refine
open KW.W2

/-- `s` without the ops at an aborting kind that `keep` rejects. -/
def sigDrop (s : Sig) (keep : String → Bool) : Sig :=
  ⟨s.effect, s.kinds.filter fun x => !kindAb x.2 || keep x.1⟩

theorem lookup_filter_of {α : Type} {P : String × α → Bool} {op : String} {k : α} :
    ∀ {l : List (String × α)}, l.lookup op = some k → P (op, k) = true →
      (l.filter P).lookup op = some k
  | [], h, _ => by simp [List.lookup] at h
  | (a, b) :: l, h, hp => by
    by_cases ha : op = a
    · subst ha
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [List.filter, hp]
    · have hne : (op == a) = false := by simpa using ha
      simp only [List.lookup, hne] at h
      simp only [List.filter]
      split
      · simp only [List.lookup, hne]; exact lookup_filter_of h hp
      · exact lookup_filter_of h hp

/-- A lookup that `sigDrop` keeps: a non-aborting kind, or a kept op. -/
theorem sigDrop_lookup {s : Sig} {keep : String → Bool} {op : String} {k : Kind}
    (h : s.kinds.lookup op = some k) (hk : kindAb k = false ∨ keep op = true) :
    (sigDrop s keep).kinds.lookup op = some k :=
  lookup_filter_of h (by rcases hk with hk | hk <;> simp [hk])

theorem sigDrop_true (s : Sig) : sigDrop s (fun _ => true) = s := by
  cases s; simp [sigDrop]

theorem mem_sigDrop {s : Sig} {keep : String → Bool} {x : String × Kind} :
    x ∈ (sigDrop s keep).kinds ↔ x ∈ s.kinds ∧ (!kindAb x.2 || keep x.1) = true := by
  simp [sigDrop]

theorem kindLe_nab {a b : Kind} (h : kindLe a b = true) (ha : kindAb a = false) : kindAb b = false := by
  cases a <;> cases b <;> revert h ha <;> decide

/-- A signature that satisfies a bound satisfies it without some of its ops. -/
theorem sat_drop {s b : Sig} (keep : String → Bool) (h : s.sat b = true) : s.sat (sigDrop b keep) = true := by
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => h.2 x (mem_sigDrop.mp hx).1⟩

/-- The ops of capability parameter `j` a summary's A edges come from (any op, without facts). -/
def keepOf (sm : Check.Summary) (j : Nat) (op : String) : Bool := (sm.abortOps j).all (·.contains op)

/-- A function's bounds as the certificate gives them: each without the aborting ops its summary
never aborts through. -/
def narrowB (sm : Check.Summary) : List Sig :=
  sm.bounds.zipIdx.map fun x => sigDrop (toSig x.1.sig) (keepOf sm x.2)

theorem narrowB_length (sm : Check.Summary) : (narrowB sm).length = sm.bounds.length := by
  simp [narrowB]

theorem narrowB_get {sm : Check.Summary} {j : Nat} {b : Sig} (h : (narrowB sm)[j]? = some b) :
    ∃ bd, sm.bounds[j]? = some bd ∧ b = sigDrop (toSig bd.sig) (keepOf sm j) := by
  have hj : j < sm.bounds.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa [narrowB] using this
  refine ⟨sm.bounds[j], List.getElem?_eq_getElem hj, ?_⟩
  simp only [narrowB, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at h
  simp at h
  exact h.symm

end KW.Refine
