/-
Weakest preconditions over the interpreter monad `M`, and the specs of the machine helpers W₂
reaches. `WP m s Q`: running `m` from `s` fires no monitor, and if it completes, `Q` holds of its
result. A halt, an ill-formed construct or a reference cycle satisfies every `WP`: none is a stuck
state.
-/
module

public import KW.Soundness.Defs

@[expose] public section

namespace KW.Soundness

open KW.W2

def WP {α : Type} (m : M α) (s : State) (Q : α → State → Prop) : Prop :=
  match m s with
  | .ok (a, s') => Q a s'
  | .error (.viol _ _) => False
  | .error _ => True

section
variable {α β : Type} {s : State} {Q : α → State → Prop}

theorem wp_pure (a : α) : WP (pure a : M α) s Q ↔ Q a s := Iff.rfl

theorem wp_bind (x : M β) (f : β → M α) :
    WP (x >>= f) s Q ↔ WP x s (fun b s' => WP (f b) s' Q) := by
  unfold WP
  show (match (x s >>= fun (p : β × State) => f p.1 p.2) with
    | .ok (a, s') => Q a s' | .error (.viol _ _) => False | .error _ => True) ↔ _
  cases x s with
  | error e => cases e <;> rfl
  | ok p => rfl

theorem wp_mono {m : M α} {Q' : α → State → Prop} (h : WP m s Q) (hq : ∀ a s', Q a s' → Q' a s') :
    WP m s Q' := by
  unfold WP at *
  split at h <;> simp_all

theorem wp_get {Q : State → State → Prop} : WP (get : M State) s Q ↔ Q s s := Iff.rfl
theorem wp_set (s' : State) {Q : PUnit → State → Prop} : WP (set s' : M PUnit) s Q ↔ Q () s' :=
  Iff.rfl
theorem wp_modify (f : State → State) {Q : PUnit → State → Prop} :
    WP (modify f : M PUnit) s Q ↔ Q () (f s) := Iff.rfl
theorem wp_modifyGet (f : State → α × State) :
    WP (modifyGet f : M α) s Q ↔ Q (f s).1 (f s).2 := Iff.rfl

theorem wp_ill (w : String) : WP (ill w : M α) s Q := trivial
theorem wp_halt (m : String) (t : List String) : WP (throw (Stop.halt m t) : M α) s Q := trivial

end

/-! ## Lists -/

theorem getElem?_upd {α : Type} (l : List α) (n : Nat) (f : α → α) (m : Nat) :
    (upd l n f)[m]? = if m = n then l[m]?.map f else l[m]? := by
  induction l generalizing n m with
  | nil => simp [upd]
  | cons a l ih =>
    cases n <;> cases m <;> simp [upd, ih]

theorem length_upd {α : Type} (l : List α) (n : Nat) (f : α → α) : (upd l n f).length = l.length := by
  induction l generalizing n with
  | nil => simp [upd]
  | cons a l ih => cases n <;> simp [upd, ih]

def killCell (cells : List Cell) (c : Nat) : List Cell :=
  upd cells c fun x => { x with live := false, val := none }

def killCells (cells : List Cell) (cs : List Nat) : List Cell := cs.foldl killCell cells

theorem length_killCells (cells : List Cell) (cs : List Nat) :
    (killCells cells cs).length = cells.length := by
  induction cs generalizing cells with
  | nil => rfl
  | cons c cs ih => simp [killCells, List.foldl] at *; rw [ih]; simp [killCell, length_upd]

theorem killCells_other (cells : List Cell) (cs : List Nat) (c : Nat) (h : c ∉ cs) :
    (killCells cells cs)[c]? = cells[c]? := by
  induction cs generalizing cells with
  | nil => rfl
  | cons d cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [killCells, List.foldl] at *
    rw [ih _ h.2, killCell, getElem?_upd]
    simp [h.1]

/-! ## Helper specs -/

section
variable {α : Type} {s : State}

theorem wp_cellAt (c : Nat) {Q : Cell → State → Prop}
    (h : ∀ cell, s.cells[c]? = some cell → Q cell s) : WP (cellAt c) s Q := by
  unfold cellAt
  rw [wp_bind, wp_get]
  cases hc : s.cells[c]? with
  | none => exact wp_ill _
  | some x => exact h x hc

theorem wp_objAt (o : Nat) {Q : Obj → State → Prop}
    (h : ∀ ob, s.objs[o]? = some ob → Q ob s) : WP (objAt o) s Q := by
  unfold objAt
  rw [wp_bind, wp_get]
  cases hc : s.objs[o]? with
  | none => exact wp_ill _
  | some x => exact h x hc

theorem wp_instAt (i : Nat) {Q : Inst → State → Prop}
    (h : ∀ inst, s.insts[i]? = some inst → Q inst s) : WP (instAt i) s Q := by
  unfold instAt
  rw [wp_bind, wp_get]
  cases hc : s.insts[i]? with
  | none => exact wp_ill _
  | some x => exact h x hc

theorem wp_modifyCell (c : Nat) (f : Cell → Cell) {Q : Unit → State → Prop}
    (h : Q () { s with cells := upd s.cells c f }) : WP (modifyCell c f) s Q := h

theorem wp_modifyObj (o : Nat) (f : Obj → Obj) {Q : Unit → State → Prop}
    (h : Q () { s with objs := upd s.objs o f }) : WP (modifyObj o f) s Q := h

theorem wp_newCell (x : String) (v : Value) {Q : Nat → State → Prop}
    (h : Q s.cells.length { s with cells := s.cells ++ [⟨x, some v, true⟩] }) :
    WP (newCell x v) s Q := h

theorem wp_newObj (ty : String) {Q : Nat → State → Prop}
    (h : Q s.objs.length { s with objs := s.objs ++ [⟨ty, false, false, none⟩] }) :
    WP (newObj ty) s Q := h

theorem wp_push (f : Frame) {Q : Unit → State → Prop} (h : Q () { s with k := f :: s.k }) :
    WP (push f) s Q := h

theorem wp_emit (t : String) {Q : Unit → State → Prop}
    (h : Q () { s with trace := s.trace ++ [t] }) : WP (emit t) s Q := h

theorem wp_choose {Q : Bool → State → Prop}
    (h : ∀ b, Q b { s with made := s.made ++ [b] }) : WP choose s Q := h _

/-! ### `ownsT`'s walk reaches what `Check.heldAny`'s does (`wp_dropped`'s `.fobj` arm) -/

/-- The struct and enum types `p` declares; every type `ownsT` steps through is one. -/
private def declTys (p : Program) : List Ty :=
  p.structs.map (fun sd => Ty.struct sd.name) ++ p.enums.map (fun e => Ty.enum e.name)

private theorem ownsT_mono (p : Program) : ∀ k t, ownsT p k t = true → ownsT p (k + 1) t = true := by
  intro k
  induction k with
  | zero => intro t h; cases t <;> simp_all [ownsT]
  | succ k ih =>
    intro t h
    cases t with
    | struct s =>
      simp only [ownsT] at h ⊢
      cases hs : findStruct p s with
      | none => simp [hs] at h
      | some sd =>
        simp only [hs, Option.any_some, Bool.or_eq_true, List.any_eq_true] at h ⊢
        rcases h with h | ⟨f, hf, h⟩
        · exact .inl h
        · exact .inr ⟨f, hf, ih _ h⟩
    | enum x =>
      simp only [ownsT] at h ⊢
      cases hs : findEnum p x with
      | none => simp [hs] at h
      | some e =>
        simp only [hs, Option.any_some, Bool.or_eq_true, List.any_eq_true] at h ⊢
        rcases h with h | ⟨v, hv, t, ht, h⟩
        · exact .inl h
        · exact .inr ⟨v, hv, t, ht, ih _ h⟩
    | _ => simp [ownsT] at h ⊢

/-- A type `p` does not declare is walked the same at every fuel. -/
private theorem ownsT_mem (p : Program) {k : Nat} {t : Ty} (h : ownsT p k t ≠ ownsT p (k + 1) t) :
    t ∈ declTys p := by
  cases t with
  | struct s =>
    cases hs : findStruct p s with
    | none => cases k <;> simp [ownsT, hs] at h
    | some sd =>
      have hs2 : p.structs.find? (fun x : StructDecl => x.name == s) = some sd := hs
      have he := List.find?_some hs2
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_append_left _ (List.mem_map.mpr ⟨sd, List.mem_of_find?_eq_some hs2, rfl⟩)
  | enum x =>
    cases hs : findEnum p x with
    | none => cases k <;> simp [ownsT, hs] at h
    | some e =>
      have hs2 : p.enums.find? (fun y : EnumDecl => y.name == x) = some e := hs
      have he := List.find?_some hs2
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hs2, rfl⟩)
  | _ => cases k <;> simp [ownsT] at h

private theorem countP_lt {α : Type} (f g : α → Bool) : ∀ (l : List α),
    (∀ x ∈ l, f x = true → g x = true) → (∃ x ∈ l, f x = false ∧ g x = true) →
    l.countP f < l.countP g
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, hfg, ⟨x, hx, hfx, hgx⟩ => by
    have hm : l.countP f ≤ l.countP g :=
      List.countP_mono_left fun y hy => hfg y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hfx, hgx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := countP_lt f g l (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hfx, hgx⟩
      have ha := hfg a List.mem_cons_self
      cases hfa : f a <;> cases hga : g a <;>
        simp only [hfa, hga, Bool.false_eq_true, ↓reduceIte, true_implies] at ha ⊢ <;> omega

private theorem ownsT_succ (p : Program) {k : Nat} (he : ownsT p k = ownsT p (k + 1)) :
    ownsT p (k + 1) = ownsT p (k + 1 + 1) := by
  funext t
  cases t <;> simp only [ownsT] <;> rw [he]

private theorem ownsT_stable_up (p : Program) {j : Nat} (he : ownsT p j = ownsT p (j + 1)) :
    ∀ d, ownsT p (j + d) = ownsT p (j + d + 1)
  | 0 => he
  | d + 1 => ownsT_succ p (ownsT_stable_up p he d)

/-- The walk is done by the number of declarations: each fuel step that changes it reaches one
more declared type. -/
private theorem ownsT_stable (p : Program) :
    ownsT p (p.structs.length + p.enums.length) = ownsT p (p.structs.length + p.enums.length + 1) := by
  have claim : ∀ k, (∃ j < k, ownsT p j = ownsT p (j + 1)) ∨
      k ≤ (declTys p).countP (ownsT p k) := by
    intro k
    induction k with
    | zero => exact .inr (Nat.zero_le _)
    | succ k ih =>
      rcases ih with ⟨j, hj, he⟩ | hc
      · exact .inl ⟨j, by omega, he⟩
      by_cases hs : ownsT p k = ownsT p (k + 1)
      · exact .inl ⟨k, by omega, hs⟩
      obtain ⟨t, ht⟩ : ∃ t, ownsT p k t ≠ ownsT p (k + 1) t :=
        Classical.byContradiction fun hne =>
          hs (funext fun t => Classical.byContradiction fun h => hne ⟨t, h⟩)
      have hf : ownsT p k t = false := by
        cases hk : ownsT p k t with
        | false => rfl
        | true => exact absurd (hk.trans (ownsT_mono p k t hk).symm) ht
      have hg : ownsT p (k + 1) t = true := by
        cases hk : ownsT p (k + 1) t with
        | false => exact absurd (hf.trans hk.symm) ht
        | true => rfl
      have hlt := countP_lt (ownsT p k) (ownsT p (k + 1)) (declTys p)
        (fun x _ hx => ownsT_mono p k x hx) ⟨t, ownsT_mem p ht, hf, hg⟩
      exact .inr (by omega)
  have hL : (declTys p).length = p.structs.length + p.enums.length := by simp [declTys]
  have hle := List.countP_le_length (p := ownsT p (p.structs.length + p.enums.length + 1))
    (l := declTys p)
  rcases claim (p.structs.length + p.enums.length + 1) with ⟨j, hj, he⟩ | hc
  · have := ownsT_stable_up p he (p.structs.length + p.enums.length - j)
    rwa [show j + (p.structs.length + p.enums.length - j) = p.structs.length + p.enums.length by
      omega] at this
  · omega

/-- What `ownsT`'s walk reaches at fuel `k`, `Check.namedAny` of `Check.ownsOne` does. -/
private theorem ownsT_held (p : Program) : ∀ k t, ownsT p k t = true →
    (Check.ownsOne p t || Check.namedAny p (Check.ownsOne p) k t) = true := by
  intro k
  induction k with
  | zero => intro t h; cases t <;> simp_all [ownsT, Check.ownsOne]
  | succ k ih =>
    intro t h
    cases t with
    | struct s =>
      simp only [ownsT] at h
      have e1 : Check.ownsOne p (.struct s) =
        (Check.structDecl p s).any (fun sd => sd.destr == .linear || sd.drop.isSome) := rfl
      rw [e1]
      simp only [Check.namedAny]
      cases hs : findStruct p s with
      | none => simp [hs] at h
      | some sd =>
        have hs' : Check.structDecl p s = some sd := hs
        simp only [hs, Option.any_some, Bool.or_eq_true, List.any_eq_true] at h
        simp only [hs', Option.any_some, Bool.or_eq_true, List.any_eq_true]
        rcases h with h | ⟨f, hf, h⟩
        · exact .inl h
        · exact .inr ⟨f, hf, by simpa only [Bool.or_eq_true] using ih _ h⟩
    | enum x =>
      simp only [ownsT] at h
      have e1 : Check.ownsOne p (.enum x) = (Check.enumDecl p x).any (·.destr == .linear) := rfl
      rw [e1]
      simp only [Check.namedAny]
      cases hs : findEnum p x with
      | none => simp [hs] at h
      | some e =>
        have hs' : Check.enumDecl p x = some e := hs
        simp only [hs, Option.any_some, Bool.or_eq_true, List.any_eq_true] at h
        simp only [hs', Option.any_some, Bool.or_eq_true, List.any_eq_true]
        rcases h with h | ⟨v, hv, t, ht, h⟩
        · exact .inl h
        · exact .inr ⟨v, hv, t, ht, by simpa only [Bool.or_eq_true] using ih _ h⟩
    | _ => simp [ownsT, Check.ownsOne] at h ⊢

/-- A struct that is neither linear nor glued and holds nothing its destruction must reach
(`md`'s parts) needs no drop by `ownsT`'s walk either. -/
private theorem needsDropT_false {p : Program} {ty : String} (h1 : needsDrop p ty = false)
    (h2 : Check.heldAny p (Check.ownsOne p) (.struct ty) = false) : needsDropT p ty = false := by
  cases hn : needsDropT p ty with
  | false => rfl
  | true =>
    have hx := ownsT_held p (p.structs.length + p.enums.length) (.struct ty)
      (by rw [ownsT_stable p]; exact hn)
    have e1 : Check.ownsOne p (.struct ty) = needsDrop p ty := rfl
    have e2 : Check.namedAny p (Check.ownsOne p) (p.structs.length + p.enums.length) (.struct ty) =
      Check.heldAny p (Check.ownsOne p) (.struct ty) := rfl
    rw [e1, e2, h1, h2] at hx
    exact absurd hx (by decide)

theorem wp_droppedOwn (p : Program) (name : String) (v : Value) {Q : Unit → State → Prop}
    {g : Ghost} (hp : s.prog = p) (hv : DropOwnOK p (s.store g) v) (h : Q () s) :
    WP (droppedOwn name v) s Q := by
  cases v with
  | obj o =>
    obtain ⟨ob, hob, hok⟩ := hv
    unfold droppedOwn
    rw [wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    have : ob' = ob := by simp [State.store] at hob; rw [hob] at hob'; exact (Option.some.inj hob').symm
    subst this
    split
    · exact h
    · rename_i hnd
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnd
      have hmd : md p (.struct ob'.ty) = false := by
        rcases hok with h1 | h1 | h1 <;> simp_all
      simp only [md, Bool.or_eq_false_iff] at hmd
      split
      · exact h
      · rename_i sd hsd
        have hl : (sd.destr == .linear) = false := by
          have := hmd.1.1; simp [isLinear, ← hp, hsd] at this; simpa using this
        have hn : needsDrop s.prog ob'.ty = false := by rw [hp]; exact hmd.1.2
        simp only [hl, hn]
        exact h
  | fobj o _ =>
    obtain ⟨ob, hob, hok⟩ := hv
    unfold droppedOwn
    rw [wp_bind, wp_get, wp_bind]
    refine wp_objAt o fun ob' hob' => ?_
    have : ob' = ob := by simp [State.store] at hob; rw [hob] at hob'; exact (Option.some.inj hob').symm
    subst this
    split
    · exact h
    · rename_i hnd
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnd
      have hmd : md p (.struct ob'.ty) = false := by
        rcases hok with h1 | h1 | h1 <;> simp_all
      simp only [md, Bool.or_eq_false_iff] at hmd
      split
      · exact h
      · rename_i sd hsd
        have hl : (sd.destr == .linear) = false := by
          have := hmd.1.1; simp [isLinear, ← hp, hsd] at this; simpa using this
        have hn : needsDropT s.prog ob'.ty = false := by
          rw [hp]; exact needsDropT_false hmd.1.2 hmd.2
        simp only [hl, hn]
        exact h
  | cont c => exact absurd hv id
  | queue q => exact absurd hv id
  | box _ => exact absurd hv id
  | gen _ _ _ => exact absurd hv id
  | enum ty _ _ =>
    obtain ⟨h1, h2⟩ := hv
    unfold droppedOwn
    rw [wp_bind, wp_get]
    simp only [hp, h1, h2, Bool.false_eq_true, ite_false]
    exact h
  | unit | int _ | bool _ | str _ | ref _ _ => exact h

theorem wp_dropped (p : Program) (name : String) (v : Value) {Q : Unit → State → Prop} {g : Ghost}
    (hp : s.prog = p) (hv : DropOK p (s.store g) v) (h : Q () s) : WP (dropped name v) s Q := by
  unfold dropped
  rw [droppedAt_eq (fun o ho => by subst ho; exact hv.1) hv.2]
  exact wp_droppedOwn p name v hp hv.1 h

end

end KW.Soundness
