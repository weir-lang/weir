/-
What `checkDecls p = []` says of the declarations the refinement reads: item names are unique
(W-Name), a copy struct is `forget` without glue (R-Kinds), every handler's effect is declared, and
function and handler capability parameters have distinct names.
-/
module

public import KW.Refine.Bridge

@[expose] public section

namespace KW.Refine
open KW.Check

theorem unit_ite_yield {σ} (c : Prop) [Decidable c] (x y : σ) :
    (if c then pure (ForInStep.yield x) else pure (ForInStep.yield y) : Id (ForInStep σ)) =
      pure (ForInStep.yield (if c then x else y)) := by split <;> rfl

theorem unit_pre_app {b e x : List Diag} (h : b <+: e) : b <+: e ++ x :=
  h.trans (List.prefix_append _ _)

theorem unit_pre_foldl {α} {F : List Diag → α → List Diag} (hF : ∀ b a, b <+: F b a) :
    ∀ (l : List α) {b init : List Diag}, b <+: init → b <+: l.foldl F init
  | [], _, _, h => h
  | a :: l, _, _, h => unit_pre_foldl hF l (h.trans (hF _ a))

theorem unit_pre_foldl_fst {α β} {G : List Diag × β → α → List Diag × β}
    (hG : ∀ b a, b.1 <+: (G b a).1) :
    ∀ (l : List α) {b : List Diag} {init : List Diag × β}, b <+: init.1 → b <+: (l.foldl G init).1
  | [], _, _, h => h
  | a :: l, _, _, h => unit_pre_foldl_fst hG l (h.trans (hG _ a))

/-- Proves `b <+: E` for the folds `checkDecls` normalises to: they only append. -/
macro "unit_mono" : tactic => `(tactic| repeat' (first
  | exact List.prefix_refl _
  | (apply unit_pre_app)
  | (refine unit_pre_foldl_fst (fun _ _ => ?_) _ ?_)
  | (refine unit_pre_foldl (fun _ _ => ?_) _ ?_)
  | split
  | (dsimp only)))

theorem unit_foldl_nil {α} {F : List Diag → α → List Diag} (hF : ∀ b a, b <+: F b a) :
    ∀ (l : List α) {init : List Diag}, l.foldl F init = [] → init = [] ∧ ∀ a ∈ l, F [] a = []
  | [], _, h => ⟨h, fun _ h => nomatch h⟩
  | a :: l, init, h => by
    obtain ⟨h1, h2⟩ := unit_foldl_nil hF l h
    have hi : init = [] := List.prefix_nil.mp (h1 ▸ hF init a)
    subst hi
    exact ⟨rfl, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h1) (h2 x)⟩

/-- No element repeats the key of one before it: the keys are distinct. -/
theorem unit_nodup_take {β} (k : β → String) (l : List β)
    (h : ∀ i (h : i < l.length), (l.take i).any (fun x => k x == k l[i]) = false) :
    (l.map k).Nodup := by
  suffices ∀ n, n ≤ l.length → ((l.take n).map k).Nodup by
    simpa using this l.length (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.map_append,
      List.nodup_append]
    refine ⟨ih (by omega), by simp, ?_⟩
    have := h n (by omega)
    simp only [List.any_eq_false, beq_iff_eq] at this
    simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton]
    rintro _ ⟨x, hx, rfl⟩ _ rfl e
    exact this x hx e

theorem unit_nodup_zipIdx {β} (k : β → String) (l : List β)
    (h : ∀ a ∈ l.zipIdx, (l.take a.2).any (fun x => k x == k a.1) = false) : (l.map k).Nodup :=
  unit_nodup_take k l fun i hi => h (l[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))

theorem unit_repeats_nil {xs : List String} (h : repeats xs = []) : xs.Nodup := by
  have := unit_nodup_zipIdx id xs fun a ha => by
    unfold repeats at h
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    have := h a ha
    simp only [List.any_eq_false, beq_iff_eq, id]
    intro x hx e
    exact this (by simpa [e] using hx)
  simpa using this

theorem unit_foldl_repeats {α} {d : Diag} {l : List α} (h : l.foldl (fun b _ => b ++ [d]) [] = []) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    exfalso
    rw [List.foldl_cons] at h
    have := unit_pre_foldl (F := fun b (_ : α) => b ++ [d]) (fun _ _ => List.prefix_append _ _) l
      (List.prefix_refl ([] ++ [d]))
    rw [h] at this
    simpa using List.prefix_nil.mp this

theorem unit_pair_nil {α β γ} {F : List Diag → α → List Diag} {G : List Diag × β → γ → List Diag × β}
    {xs : List α} {ys : List γ} {init : List Diag} {e : β} (hF : ∀ b a, b <+: F b a)
    (hG : ∀ b a, b.1 <+: (G b a).1) (h : xs.foldl F (ys.foldl G (init, e)).1 = []) : init = [] :=
  List.prefix_nil.mp (h ▸ unit_pre_foldl hF xs (unit_pre_foldl_fst hG ys (List.prefix_refl _)))

/-- What `checkDecls p = []` gives the refinement. -/
structure DeclsOK (p : Program) : Prop where
  names : NamesUnique p
  kinds : ∀ s ∈ p.structs, s.copy = true → s.destr = .forget ∧ s.drop = none
  effs : ∀ h ∈ p.handlers, (effectDecl p h.effect).isSome = true
  fnCaps : ∀ f ∈ p.fns, (f.caps.map (·.name) ++ f.params.map (·.name)).Nodup
  hCaps : ∀ h ∈ p.handlers, (h.caps.map (·.name)).Nodup
  hNames : (p.handlers.map (·.name)).Nodup
  enums : (p.enums.map fun e => e.name).Nodup
  variants : (p.enums.flatMap fun e => e.variants.map fun v => v.name).Nodup

set_option maxHeartbeats 4000000 in
theorem unit_declsOK {p : Program} (h : checkDecls p = []) : DeclsOK p := by
  unfold checkDecls at h
  simp only [Id.run, unit_ite_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    bind_pure] at h
  replace h := (h : _ = [])
  -- R-FrameAlloc over the clauses' non-tail `resume`s: not read here (W₂ has none).
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, hH⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  -- The enums' payloads: not read here (W₂ has none).
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  -- W-Type over each struct and enum holding itself: not read here.
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, hS⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  -- W-Name over each unit's binders (drop glue, handlers, functions): not read here.
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, hH2⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, hF⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨-, hI⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  have hN := unit_nodup_zipIdx Prod.fst _ fun a ha => by
    have := hI a ha
    split at this
    · simp at this
    · exact Bool.eq_false_iff.mpr ‹_›
  have hS' : ∀ s ∈ p.structs, s.copy = true → s.destr = .forget ∧ s.drop = none := by
    intro s hs hc
    have := hS s hs
    simp only [hc] at this
    split at this <;> (try split at this) <;> (try split at this) <;> simp at this
    all_goals rename_i _ hd _; simpa using hd
  have hE : ∀ h ∈ p.handlers, (effectDecl p h.effect).isSome = true := by
    intro hd hh
    have := hH hd hh
    split at this
    · simp at this
    · rename_i hc
      cases e : effectDecl p hd.effect
      · simp [e] at hc
      · rfl
  simp only [List.map_append, List.map_map, List.nodup_append] at hN
  refine ⟨⟨?_, ?_⟩, hS', hE, fun f hf => ?_, fun hd hh => ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using hN.1.2.1
  · simpa [Function.comp_def] using hN.1.1.1.1.2.1
  · exact unit_repeats_nil (unit_foldl_repeats (hF f hf))
  · exact (List.nodup_append.mp (unit_repeats_nil (unit_foldl_repeats
      (unit_pair_nil (fun _ _ => by unit_mono) (fun _ _ => by unit_mono) (hH2 hd hh))))).1
  · simpa [Function.comp_def] using hN.2.1
  · simpa [Function.comp_def] using hN.1.1.1.2.1
  · simpa [Function.comp_def, List.map_flatMap] using hN.1.1.2.1

end KW.Refine
