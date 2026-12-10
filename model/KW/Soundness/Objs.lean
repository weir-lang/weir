/-
Object ownership (§8.2 object-liveness (b)): every object a value position holds is held once and
not destroyed. Steps move objects between positions, drop them, or create fresh ones; these
lemmas turn a count comparison into `ObjInv`.
-/
module

public import KW.Soundness.Machine

@[expose] public section

namespace KW.Soundness

theorem cellObjs_append (l l' : List Cell) : cellObjs (l ++ l') = cellObjs l ++ cellObjs l' := by
  simp [cellObjs]

theorem cellObjs_cons (c : Cell) (l : List Cell) :
    cellObjs (c :: l) = cellValObjs c ++ cellObjs l := by
  simp [cellObjs]

theorem count_cellObjs_upd (x : Nat) :
    ∀ (l : List Cell) (c : Nat) (f : Cell → Cell) (cell : Cell), l[c]? = some cell →
      (cellObjs (upd l c f)).count x + (cellValObjs cell).count x =
        (cellObjs l).count x + (cellValObjs (f cell)).count x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, f, cell, h => by
    simp at h; subst h
    simp only [upd, cellObjs_cons, List.count_append]; omega
  | a :: l, c + 1, f, cell, h => by
    simp at h
    have := count_cellObjs_upd x l c f cell h
    simp only [upd, cellObjs_cons, List.count_append]; omega

theorem count_cellObjs_kill (x : Nat) :
    ∀ (cs : List Nat) (l : List Cell), (cellObjs (killCells l cs)).count x ≤ (cellObjs l).count x
  | [], _ => Nat.le_refl _
  | c :: cs, l => by
    simp only [killCells, List.foldl]
    refine Nat.le_trans (count_cellObjs_kill x cs (killCell l c)) ?_
    cases hc : l[c]? with
    | none =>
      have : killCell l c = l := by
        unfold killCell
        apply List.ext_getElem? ; intro m
        rw [getElem?_upd]; split <;> simp_all
      rw [this]; exact Nat.le_refl _
    | some cell =>
      have := count_cellObjs_upd x l c (fun x => { x with live := false, val := none }) cell hc
      simp only [cellValObjs, List.count_nil] at this
      unfold killCell; omega

theorem count_lt_len {s : State} (h : ObjInv s) (o : Nat) (ho : s.objs.length ≤ o) :
    (heldObjs s).count o = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨ob, h1, -⟩ := h.2 o hm
  have := (List.getElem?_eq_some_iff.mp h1).1
  omega

/-- Positions only lose or exchange objects, and none they keep was destroyed. -/
theorem objInv_le {s s' : State} (h : ObjInv s)
    (hc : ∀ o, (heldObjs s').count o ≤ (heldObjs s).count o)
    (hd : ∀ o ∈ heldObjs s', ∀ ob, s.objs[o]? = some ob → ob.destroyed = false →
      ∃ ob', s'.objs[o]? = some ob' ∧ ob'.destroyed = false) : ObjInv s' := by
  refine ⟨List.nodup_iff_count.mpr fun o =>
    Nat.le_trans (hc o) (List.nodup_iff_count.mp h.1 o), fun o ho => ?_⟩
  have : o ∈ heldObjs s := by
    have := hc o
    have h1 : 0 < (heldObjs s').count o := List.count_pos_iff.mpr ho
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨ob, h1, h2⟩ := h.2 o this
  exact hd o ho ob h1 h2

/-- As `objInv_le`, with one fresh object appended. -/
theorem objInv_fresh {s s' : State} (h : ObjInv s) (ty : String)
    (hobjs : s'.objs = s.objs ++ [⟨ty, false, false, none⟩])
    (hc : ∀ o, (heldObjs s').count o ≤ (heldObjs s).count o + if o = s.objs.length then 1 else 0) :
    ObjInv s' := by
  refine ⟨List.nodup_iff_count.mpr fun o => ?_, fun o ho => ?_⟩
  · have := hc o
    have h0 := List.nodup_iff_count.mp h.1 o
    split at this
    · subst_vars; have := count_lt_len h s.objs.length (Nat.le_refl _); omega
    · omega
  · rw [hobjs]
    by_cases hoe : o = s.objs.length
    · subst hoe; exact ⟨⟨ty, false, false, none⟩, by simp, rfl⟩
    · have := hc o
      simp only [hoe, ite_false, Nat.add_zero] at this
      have h1 : 0 < (heldObjs s').count o := List.count_pos_iff.mpr ho
      obtain ⟨ob, h2, h3⟩ := h.2 o (List.count_pos_iff.mp (by omega))
      exact ⟨ob, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2, h3⟩

theorem getElem?_upd_ne {α : Type} (l : List α) {n m : Nat} (f : α → α) (h : m ≠ n) :
    (upd l n f)[m]? = l[m]? := by
  rw [getElem?_upd]; simp [h]

theorem getElem?_upd_eq {α : Type} (l : List α) (n : Nat) (f : α → α) :
    (upd l n f)[n]? = l[n]?.map f := by
  rw [getElem?_upd]; simp

/-! ## Handler state's objects (W₄) -/

/-- The objects a present field value holds. -/
def optObjs : Option Value → List Nat
  | some v => valObjs v
  | none => []

/-- The objects instance `x`'s present fields hold. -/
def fieldObjs (x : Inst) : List Nat := x.fields.flatMap fun f => optObjs f.2

theorem instObjs_eq (insts : List Inst) : instObjs insts = insts.flatMap fieldObjs := by
  unfold instObjs fieldObjs
  congr 1

theorem instObjs_append (l l' : List Inst) : instObjs (l ++ l') = instObjs l ++ instObjs l' := by
  simp [instObjs_eq]

theorem instObjs_cons (x : Inst) (l : List Inst) : instObjs (x :: l) = fieldObjs x ++ instObjs l := by
  simp [instObjs_eq]

theorem count_instObjs_upd (o : Nat) :
    ∀ (l : List Inst) (i : Nat) (f : Inst → Inst) (inst : Inst), l[i]? = some inst →
      (instObjs (upd l i f)).count o + (fieldObjs inst).count o =
        (instObjs l).count o + (fieldObjs (f inst)).count o
  | [], _, _, _, h => by simp at h
  | a :: l, 0, f, inst, h => by
    simp at h; subst h
    simp only [upd, instObjs_cons, List.count_append]; omega
  | a :: l, c + 1, f, inst, h => by
    simp at h
    have := count_instObjs_upd o l c f inst h
    simp only [upd, instObjs_cons, List.count_append]; omega

/-- Updating an instance without touching its fields keeps the objects handler state holds. -/
theorem instObjs_upd_same {f : Inst → Inst} (hf : ∀ x, (f x).fields = x.fields) :
    ∀ (l : List Inst) (i : Nat), instObjs (upd l i f) = instObjs l
  | [], _ => rfl
  | a :: l, 0 => by simp only [upd, instObjs_cons, fieldObjs, hf]
  | a :: l, c + 1 => by simp only [upd, instObjs_cons, instObjs_upd_same hf l c]

/-- Emptying an instance's fields (`finishWith`) leaves it no object. -/
theorem fieldObjs_none (x : Inst) (h : ∀ f ∈ x.fields, f.2 = none) : fieldObjs x = [] := by
  unfold fieldObjs
  rw [List.flatMap_eq_nil_iff]
  intro f hf; rw [h f hf]; rfl

private theorem count_setField_list (o : Nat) (g : String) (v : Value) :
    ∀ fs : List (String × Option Value), (fs.map (·.1)).Nodup → g ∈ fs.map (·.1) →
      ((fs.map fun (n, old) => if n == g then (n, some v) else (n, old)).flatMap
          fun f => optObjs f.2).count o +
        (optObjs ((fs.find? (·.1 == g)).bind (·.2))).count o =
      (fs.flatMap fun f => optObjs f.2).count o + (valObjs v).count o
  | [], _, h => by simp at h
  | (n, old) :: fs, hnd, hg => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hn : n = g
    · subst hn
      have htail : (fs.map fun (n', old') => if n' == n then (n', some v) else (n', old')) = fs := by
        refine (List.map_congr_left fun e he => ?_).trans (List.map_id fs)
        obtain ⟨n', old'⟩ := e
        have : n' ≠ n := fun h => hnd.1 (h ▸ List.mem_map_of_mem (f := (·.1)) he)
        simp [this]
      simp only [List.map_cons, beq_self_eq_true, ite_true, htail, List.flatMap_cons,
        List.find?_cons, Option.bind_some, List.count_append, optObjs]
      omega
    · have hng : (n == g) = false := by simpa using hn
      have hg' : g ∈ fs.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hg
        exact hg.resolve_left (Ne.symm hn)
      have ih := count_setField_list o g v fs hnd.2 hg'
      simp only [List.map_cons, hng, Bool.false_eq_true, ite_false, List.flatMap_cons,
        List.find?_cons, List.count_append] at ih ⊢
      omega

/-- Writing field `g` (`setSlot (.field i g)`), a field of the instance, whose names are distinct:
the value written replaces the one there, if any. -/
theorem count_fieldObjs_setField (o : Nat) (g : String) (v : Value) (x : Inst)
    (hnd : (x.fields.map (·.1)).Nodup) (hg : g ∈ x.fields.map (·.1)) :
    (fieldObjs (setFieldInst g (some v) x)).count o + (optObjs (FieldAt x g)).count o =
      (fieldObjs x).count o + (valObjs v).count o :=
  count_setField_list o g v x.fields hnd hg

end KW.Soundness
