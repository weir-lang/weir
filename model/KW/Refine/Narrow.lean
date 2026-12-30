/-
A signature without some of its ops: what the certificate gives each function's capability
parameters. Its body is checked at its bounds without the suspending ops its summary never pauses
through (`pauseB`, decision 16956); a call takes abort points by those without the aborting ops it
never aborts through either (`narrowB`, `Check.bodyBounds`, decision 341).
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

/-- A kind a suspending kind conforms to suspends. -/
theorem kindLe_s {a b : Kind} (h : kindLe a b = true) (hb : kindS b = true) : kindS a = true := by
  cases a <;> cases b <;> revert h hb <;> decide

theorem kindLe_nab {a b : Kind} (h : kindLe a b = true) (ha : kindAb a = false) : kindAb b = false := by
  cases a <;> cases b <;> revert h ha <;> decide

/-- A signature that satisfies a bound satisfies it without some of its ops. -/
theorem sat_drop {s b : Sig} (keep : String → Bool) (h : s.sat b = true) : s.sat (sigDrop b keep) = true := by
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => h.2 x (mem_sigDrop.mp hx).1⟩

/-- A signature that satisfies a bound satisfies one that lists no other op. -/
theorem sat_sub {s b b' : Sig} (h : s.sat b = true) (he : b'.effect = b.effect)
    (hk : ∀ x ∈ b'.kinds, x ∈ b.kinds) : s.sat b' = true := by
  simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨by rw [he]; exact h.1, fun x hx => h.2 x (hk x hx)⟩

theorem lookup_filter_key {α : Type} (P : String → Bool) (op : String) : ∀ l : List (String × α),
    (l.filter fun x => P x.1).lookup op = if P op = true then l.lookup op else none
  | [] => by simp
  | (a, b) :: l => by
    have ih := lookup_filter_key P op l
    by_cases ha : op = a
    · subst ha
      cases hp : P op
      · simp only [List.filter, hp, ih, Bool.false_eq_true, ite_false]
      · simp [List.filter, hp, List.lookup]
    · have hne : (op == a) = false := by simpa using ha
      simp only [List.filter]
      split
      · simp only [List.lookup, hne, ih]
      · simp only [List.lookup, hne, ih]

/-- `s` without the ops it lets suspend that `keep` rejects. -/
def sigPause (s : Sig) (keep : String → Bool) : Sig :=
  ⟨s.effect, s.kinds.filter fun x => !((s.kinds.lookup x.1).any kindS) || keep x.1⟩

theorem mem_sigPause {s : Sig} {keep : String → Bool} {x : String × Kind} :
    x ∈ (sigPause s keep).kinds ↔
      x ∈ s.kinds ∧ (!((s.kinds.lookup x.1).any kindS) || keep x.1) = true := by
  simp [sigPause]

theorem sigPause_lookup (s : Sig) (keep : String → Bool) (op : String) :
    (sigPause s keep).kinds.lookup op =
      if (!((s.kinds.lookup op).any kindS) || keep op) = true then s.kinds.lookup op else none :=
  lookup_filter_key (fun o => !((s.kinds.lookup o).any kindS) || keep o) op s.kinds

/-- A signature none of whose ops may suspend loses none. -/
theorem sigPause_none {s : Sig} (keep : String → Bool) (h : ∀ x ∈ s.kinds, kindS x.2 = false) :
    sigPause s keep = s := by
  obtain ⟨e, ks⟩ := s
  simp only [sigPause, Sig.mk.injEq, true_and]
  refine List.filter_eq_self.mpr fun x _ => ?_
  cases hl : ks.lookup x.1 with
  | none => simp
  | some k => simp [h _ (lookup_mem hl)]

/-- The ops of capability parameter `j` a summary pauses through. -/
def pauseOf (sm : Check.Summary) (j : Nat) (op : String) : Bool := sm.pauses.contains (j, op)

/-- The ops of capability parameter `j` a summary's A edges come from (any op, without facts). -/
def keepOf (sm : Check.Summary) (j : Nat) (op : String) : Bool := (sm.abortOps j).all (·.contains op)

/-- The bounds the certificate checks a function's body at: each without the suspending ops its
summary never pauses through. -/
def pauseB (sm : Check.Summary) : List Sig :=
  sm.bounds.zipIdx.map fun x => sigPause (toSig x.1.sig) (pauseOf sm x.2)

theorem pauseB_length (sm : Check.Summary) : (pauseB sm).length = sm.bounds.length := by
  simp [pauseB]

theorem pauseB_get {sm : Check.Summary} {j : Nat} {b : Sig} (h : (pauseB sm)[j]? = some b) :
    ∃ bd, sm.bounds[j]? = some bd ∧ b = sigPause (toSig bd.sig) (pauseOf sm j) := by
  have hj : j < sm.bounds.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa [pauseB] using this
  refine ⟨sm.bounds[j], List.getElem?_eq_getElem hj, ?_⟩
  simp only [pauseB, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at h
  simp at h
  exact h.symm

/-- The bounds a call takes a function's abort points by: those its body is checked at, each
without the aborting ops its summary never aborts through. -/
def narrowB (sm : Check.Summary) : List Sig :=
  sm.bounds.zipIdx.map fun x => sigDrop (sigPause (toSig x.1.sig) (pauseOf sm x.2)) (keepOf sm x.2)

theorem narrowB_length (sm : Check.Summary) : (narrowB sm).length = sm.bounds.length := by
  simp [narrowB]

theorem narrowB_get {sm : Check.Summary} {j : Nat} {b : Sig} (h : (narrowB sm)[j]? = some b) :
    ∃ bd, sm.bounds[j]? = some bd ∧
      b = sigDrop (sigPause (toSig bd.sig) (pauseOf sm j)) (keepOf sm j) := by
  have hj : j < sm.bounds.length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa [narrowB] using this
  refine ⟨sm.bounds[j], List.getElem?_eq_getElem hj, ?_⟩
  simp only [narrowB, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at h
  simp at h
  exact h.symm

end KW.Refine
