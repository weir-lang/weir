/-
Why an A edge holds, through the effect algebra (`Check.Eff`): `EffLe a b` says every cause of an
edge of `a` is a cause of `b`'s edge to the same level. Joins, marks and `joinHere` keep causes;
`withoutLevel` keeps those of every other level. The simulation reads them to keep, at a `with`,
the clause escapes whose causes hold at the capabilities supplied (decision 334).
-/
module

public import KW.Check

@[expose] public section

namespace KW.Refine
open KW.Check

deriving instance ReflBEq, LawfulBEq for Kind
deriving instance ReflBEq, LawfulBEq for BoundAttr
deriving instance ReflBEq, LawfulBEq for Narrowing
deriving instance ReflBEq, LawfulBEq for Edges
deriving instance ReflBEq, LawfulBEq for IfaceStep
deriving instance ReflBEq, LawfulBEq for Cause

/-- Every cause of an edge of `a` is a cause of `b`'s edge to the same level. -/
def EffLe (a b : Eff) : Prop := ∀ (t : Int) (c : Cause), c ∈ a.abortsWhy (· == t) → c ∈ b.abortsWhy (· == t)

theorem EffLe.refl (a : Eff) : EffLe a a := fun _ _ h => h

theorem EffLe.trans {a b c : Eff} (h1 : EffLe a b) (h2 : EffLe b c) : EffLe a c :=
  fun t x h => h2 t x (h1 t x h)

theorem held_ne_nil (f : Fact) : held f ≠ [] := by
  unfold held; split <;> simp_all

theorem mem_abortsWhy {e : Eff} {t : Int} {c : Cause} :
    c ∈ e.abortsWhy (· == t) ↔ (∃ s, (t, s) ∈ e.aborts) ∧ c ∈ held (factAt e.whyA t) := by
  unfold Eff.abortsWhy uniq
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨l, s⟩, ⟨hm, rfl⟩, hc⟩; exact ⟨⟨s, hm⟩, hc⟩
  · rintro ⟨⟨s, hm⟩, hc⟩; exact ⟨(t, s), ⟨hm, rfl⟩, hc⟩

/-- A level with an edge has a cause (`held`). -/
theorem abortsWhy_of_level {e : Eff} {t : Int} (h : t ∈ e.aborts.map (·.1)) :
    ∃ c, c ∈ e.abortsWhy (· == t) := by
  obtain ⟨⟨l, s⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (held_ne_nil (factAt e.whyA l))
  exact ⟨c, mem_abortsWhy.mpr ⟨⟨s, hm⟩, hc⟩⟩

theorem level_of_abortsWhy {e : Eff} {t : Int} {c : Cause} (h : c ∈ e.abortsWhy (· == t)) :
    t ∈ e.aborts.map (·.1) := by
  obtain ⟨⟨s, hm⟩, -⟩ := mem_abortsWhy.mp h
  exact List.mem_map.mpr ⟨(t, s), hm, rfl⟩

theorem EffLe.level {a b : Eff} (h : EffLe a b) {t : Int} (ht : t ∈ a.aborts.map (·.1)) :
    t ∈ b.aborts.map (·.1) := by
  obtain ⟨c, hc⟩ := abortsWhy_of_level ht
  exact level_of_abortsWhy (h t c hc)

/-! ## Levels of a join -/

theorem find_level {xs : List (Int × Option Nat)} {l : Int} {y : Int × Option Nat}
    (hf : xs.find? (·.1 == l) = some y) : l ∈ xs.map (·.1) := by
  have h1 := List.find?_some hf
  have h2 := List.mem_of_find?_eq_some hf
  simp only [beq_iff_eq] at h1
  exact List.mem_map.mpr ⟨y, h2, h1⟩

theorem addLevel_levels (xs : List (Int × Option Nat)) (l : Int) (s : Option Nat) (t : Int) :
    t ∈ (addLevel xs l s).map (·.1) ↔ t ∈ xs.map (·.1) ∨ t = l := by
  unfold addLevel
  cases hf : xs.find? (·.1 == l) with
  | none => simp
  | some y =>
    have hl := find_level hf
    obtain ⟨a, b⟩ := y
    cases b with
    | none =>
      dsimp only
      have e : (xs.map fun x => if x.1 == l then (l, s) else x).map (·.1) = xs.map (·.1) := by
        rw [List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp_apply]
        split
        · rename_i h; simp only [beq_iff_eq] at h; exact h.symm
        · rfl
      rw [e]
      exact ⟨.inl, fun h => h.elim id fun h => h ▸ hl⟩
    | some v =>
      dsimp only
      exact ⟨.inl, fun h => h.elim id fun h => h ▸ hl⟩

theorem foldl_addLevel_levels (ys xs : List (Int × Option Nat)) (t : Int) :
    t ∈ (ys.foldl (fun acc (x : Int × Option Nat) => addLevel acc x.1 x.2) xs).map (·.1) ↔
      t ∈ xs.map (·.1) ∨ t ∈ ys.map (·.1) := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, addLevel_levels]
    simp only [List.map_cons, List.mem_cons, or_assoc]

/-! ## Causes of a join -/

theorem lookup_filter_append (acc : List (Int × Fact)) (l t : Int) (F : Fact) :
    ((acc.filter (·.1 != l)) ++ [(l, F)]).lookup t = if t = l then some F else acc.lookup t := by
  induction acc with
  | nil =>
    by_cases h : t = l
    · subst h; simp
    · have hb : (t == l) = false := by simpa using h
      simp [List.lookup, h, hb]
  | cons a acc ih =>
    obtain ⟨k, v⟩ := a
    by_cases hk : k = l
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases ht : t = k
      · simp [ht]
      · have hb : (t == k) = false := by simpa using ht
        simp [List.lookup, ht, hb]
    · have hkl : (k != l) = true := by simpa using hk
      simp only [List.filter_cons, hkl, ↓reduceIte, List.cons_append, List.lookup]
      by_cases ht : t = k
      · subst ht; simp [hk]
      · have : (t == k) = false := by simpa using ht
        simp only [this, ih]

theorem factAt_step (acc : List (Int × Fact)) (l t : Int) (F : Fact) :
    factAt ((acc.filter (·.1 != l)) ++ [(l, F)]) t = if t = l then F else factAt acc t := by
  unfold factAt; rw [lookup_filter_append]; split <;> rfl

theorem mem_joinFact {holds : Bool} {mine theirs : Fact} {c : Cause} :
    c ∈ joinFact holds mine theirs ↔ (holds = true ∧ c ∈ held mine) ∨ c ∈ held theirs := by
  unfold joinFact uniq
  simp only [List.mem_eraseDups, List.mem_append]
  cases holds <;> simp

theorem held_joinFact {holds : Bool} {mine theirs : Fact} : joinFact holds mine theirs ≠ [] := by
  intro h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (held_ne_nil theirs)
  have := (mem_joinFact (holds := holds) (mine := mine)).mpr (.inr hc)
  rw [h] at this; cases this

theorem held_of_ne {f : Fact} (h : f ≠ []) : held f = f := by
  unfold held; simp [h]

/-- One step of `joinWhy`'s fold. -/
abbrev jwStep (xs : List (Int × Option Nat)) (wy : List (Int × Fact)) (acc : List (Int × Fact))
    (x : Int × Option Nat) : List (Int × Fact) :=
  (acc.filter (·.1 != x.1)) ++ [(x.1, joinFact (xs.any (·.1 == x.1)) (factAt acc x.1) (factAt wy x.1))]

/-- The fold of `joinWhy` keeps the causes of the accumulator at levels of `xs` or at levels it no
longer visits, and those of `wy` at the levels it visits. -/
theorem joinWhy_keeps (xs : List (Int × Option Nat)) (wy : List (Int × Fact)) :
    ∀ (rest : List (Int × Option Nat)) (acc : List (Int × Fact)) (t : Int) (c : Cause),
      ((t ∈ xs.map (·.1) ∧ c ∈ held (factAt acc t)) ∨ (t ∈ rest.map (·.1) ∧ c ∈ held (factAt wy t)) ∨
        (t ∉ rest.map (·.1) ∧ c ∈ held (factAt acc t))) →
      c ∈ held (factAt (rest.foldl (jwStep xs wy) acc) t)
  | [], acc, t, c, h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · simp at h
    · exact h
  | (l, s) :: rest, acc, t, c, h => by
    rw [List.foldl_cons]
    apply joinWhy_keeps xs wy rest
    simp only [jwStep]
    rw [factAt_step]
    by_cases htl : t = l
    · subst htl
      simp only [↓reduceIte]
      rw [held_of_ne held_joinFact]
      rcases h with ⟨hx, hc⟩ | ⟨-, hc⟩ | ⟨hn, -⟩
      · have hxa : (xs.any (·.1 == t)) = true := by
          obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hx
          exact List.any_eq_true.mpr ⟨(a, b), hm, by simp⟩
        exact .inl ⟨hx, mem_joinFact.mpr (.inl ⟨hxa, hc⟩)⟩
      · by_cases hr : t ∈ rest.map (·.1)
        · exact .inr (.inl ⟨hr, hc⟩)
        · exact .inr (.inr ⟨hr, mem_joinFact.mpr (.inr hc)⟩)
      · exact absurd (by simp) hn
    · simp only [htl, ↓reduceIte]
      rcases h with ⟨hx, hc⟩ | ⟨hy, hc⟩ | ⟨hy, hc⟩
      · exact .inl ⟨hx, hc⟩
      · simp only [List.map_cons, List.mem_cons, htl, false_or] at hy
        exact .inr (.inl ⟨hy, hc⟩)
      · simp only [List.map_cons, List.mem_cons, htl, false_or] at hy
        exact .inr (.inr ⟨hy, hc⟩)

theorem joinWhy_eq (xs ys : List (Int × Option Nat)) (wx wy : List (Int × Fact)) :
    joinWhy xs ys wx wy = ys.foldl (jwStep xs wy) wx := rfl

theorem effLe_join_left (e o : Eff) : EffLe e (e.join o) := by
  intro t c h
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  have ht : t ∈ e.aborts.map (·.1) := List.mem_map.mpr ⟨(t, s), hm, rfl⟩
  have hl : t ∈ (e.join o).aborts.map (·.1) := by
    unfold Eff.join; exact (foldl_addLevel_levels _ _ t).mpr (.inl ht)
  obtain ⟨⟨_, s'⟩, hm', he⟩ := List.mem_map.mp hl
  simp only at he; subst he
  refine mem_abortsWhy.mpr ⟨⟨s', hm'⟩, ?_⟩
  unfold Eff.join; dsimp only; rw [joinWhy_eq]
  exact joinWhy_keeps _ _ _ _ _ _ (.inl ⟨ht, hc⟩)

theorem effLe_join_right (e o : Eff) : EffLe o (e.join o) := by
  intro t c h
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  have ht : t ∈ o.aborts.map (·.1) := List.mem_map.mpr ⟨(t, s), hm, rfl⟩
  have hl : t ∈ (e.join o).aborts.map (·.1) := by
    unfold Eff.join; exact (foldl_addLevel_levels _ _ t).mpr (.inr ht)
  obtain ⟨⟨_, s'⟩, hm', he⟩ := List.mem_map.mp hl
  simp only at he; subst he
  refine mem_abortsWhy.mpr ⟨⟨s', hm'⟩, ?_⟩
  unfold Eff.join; dsimp only; rw [joinWhy_eq]
  exact joinWhy_keeps _ _ _ _ _ _ (.inr (.inl ⟨ht, hc⟩))

/-- `EffLe` depends only on the levels and causes of the A edges. -/
theorem effLe_of_aborts {a b : Eff} (hl : ∀ t, t ∈ a.aborts.map (·.1) → t ∈ b.aborts.map (·.1))
    (hw : b.whyA = a.whyA) : EffLe a b := by
  intro t c h
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  obtain ⟨⟨_, s'⟩, hm', he⟩ := List.mem_map.mp (hl t (List.mem_map.mpr ⟨(t, s), hm, rfl⟩))
  simp only at he; subst he
  exact mem_abortsWhy.mpr ⟨⟨s', hm'⟩, by rw [hw]; exact hc⟩

theorem effLe_mark (e : Eff) (l : Nat) : EffLe e (e.mark l) :=
  effLe_of_aborts (fun t ht => by simpa [Eff.mark, List.map_map, Function.comp_def] using ht) rfl

theorem effLe_joinHere_left (e o : Eff) : EffLe e (e.joinHere o) := effLe_join_left _ _

theorem effLe_joinHere_right (e o : Eff) : EffLe o (e.joinHere o) := by
  unfold Eff.joinHere
  refine EffLe.trans ?_ (effLe_join_right _ _)
  exact effLe_of_aborts (fun t ht => by simpa [List.map_map, Function.comp_def] using ht) rfl

/-- `withoutLevel` keeps the causes of every other level. -/
theorem withoutLevel_why {e : Eff} {l t : Int} {c : Cause} (hne : t ≠ l)
    (h : c ∈ e.abortsWhy (· == t)) : c ∈ (e.withoutLevel l).abortsWhy (· == t) := by
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  exact mem_abortsWhy.mpr ⟨⟨s, List.mem_filter.mpr ⟨hm, by simpa using hne⟩⟩, hc⟩

/-! ## Causes of a renaming (`Eff.rename`) -/

theorem forIn_id_yield' {α β : Type} (l : List α) (init : β) (g : α → β → β) :
    forIn (m := Id) l init (fun a b => ForInStep.yield (g a b)) = l.foldl (fun b a => g a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih _

theorem forIn_id_ite_yield {α β : Type} (l : List α) (init : β) (c : α → β → Prop)
    [∀ a b, Decidable (c a b)] (x y : α → β → β) :
    forIn (m := Id) l init (fun a b => if c a b then ForInStep.yield (x a b) else ForInStep.yield (y a b)) =
      l.foldl (fun b a => if c a b then x a b else y a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    by_cases h : c a init <;> simp only [h, ite_true, ite_false] <;> exact ih _

/-- The levels and causes `Eff.rename` gives an A edge of `e` to level `l`. -/
def renTargets (e : Eff) (r : Renaming) (l : Int) : List (Int × Fact) :=
  match l == OUTER, r.outer with
  | true, some o => List.map (fun (x : Int × Option Nat) => (x.fst, o.abortsWhy fun x_1 => x_1 == x.fst)) o.aborts
  | _, _ => List.map (fun x => (x, r.fact (e.abortsWhy fun x => x == l))) (r.level l).toList

/-- One step of `Eff.rename`'s loop over the A edges. -/
def renStepA (e : Eff) (r : Renaming) (b : Eff) (a : Int × Option Nat) : Eff :=
  if List.isEmpty (r.fact (e.abortsWhy fun x => x == a.fst)) = true then b
  else List.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd a.snd) b (renTargets e r a.fst)

theorem renTargets_ne (e : Eff) (r : Renaming) (l : Int) (hne : r.fact (e.abortsWhy (· == l)) ≠ []) :
    ∀ tg ∈ renTargets e r l, tg.2 ≠ [] := by
  intro tg htg
  unfold renTargets at htg
  split at htg
  · obtain ⟨⟨t, s⟩, hm, rfl⟩ := List.mem_map.mp htg
    obtain ⟨c, hc⟩ := abortsWhy_of_level (List.mem_map.mpr ⟨(t, s), hm, rfl⟩)
    exact List.ne_nil_of_mem hc
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp htg
    exact hne

theorem foldl_addSusp_keeps (b : Eff) (s : Option Nat) (ts : List (Int × Fact)) :
    (ts.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd s) b).aborts = b.aborts ∧
    (ts.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd s) b).whyA = b.whyA := by
  induction ts generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => exact ih _

theorem susp_loop_keeps (xs : List (Int × Option Nat)) (X : Eff) (F : Eff → Int × Option Nat → Eff)
    (hF : ∀ o x, (F o x).aborts = o.aborts ∧ (F o x).whyA = o.whyA) :
    (xs.foldl F X).aborts = X.aborts ∧ (xs.foldl F X).whyA = X.whyA := by
  induction xs generalizing X with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (F X x)
    exact ⟨h1.trans (hF X x).1, h2.trans (hF X x).2⟩

theorem rename_aborts (e : Eff) (r : Renaming) :
    (e.rename r).aborts = (e.aborts.foldl (renStepA e r) {}).aborts ∧
    (e.rename r).whyA = (e.aborts.foldl (renStepA e r) {}).whyA := by
  unfold Eff.rename
  simp only [Id.run, bind, pure, forIn_id_yield', forIn_id_ite_yield]
  have k := susp_loop_keeps e.susp (e.aborts.foldl (renStepA e r) {})
    (fun b a => if List.isEmpty (r.fact (e.suspWhy fun x => x == a.fst)) = true then b
      else List.foldl (fun b a_1 => b.addSusp a_1.fst a_1.snd a.snd) b
        (match a.fst == OUTER, r.outer with
        | true, some o => List.map (fun x => (x.fst, o.suspWhy fun x_1 => x_1 == x.fst)) o.susp
        | _, _ => List.map (fun x => (x, r.fact (e.suspWhy fun x => x == a.fst))) (r.level a.fst).toList))
    (fun o x => by
      split
      · exact ⟨rfl, rfl⟩
      · exact foldl_addSusp_keeps _ _ _)
  split <;> (try split) <;> (try split) <;> (try split) <;> exact k

/-- Every A edge of `o` has a recorded cause. -/
def WFWhy (o : Eff) : Prop := ∀ t, t ∈ o.aborts.map (·.1) → factAt o.whyA t ≠ []

theorem uniq_mem {c : Cause} {xs : List Cause} : c ∈ uniq xs ↔ c ∈ xs := by
  unfold uniq; exact List.mem_eraseDups

theorem addAbort_levels (o : Eff) (t : Int) (g : Fact) (s : Option Nat) (u : Int) :
    u ∈ (o.addAbort t g s).aborts.map (·.1) ↔ u ∈ o.aborts.map (·.1) ∨ u = t :=
  addLevel_levels _ _ _ _

theorem addAbort_factAt (o : Eff) (t : Int) (g : Fact) (s : Option Nat) (u : Int) :
    factAt (o.addAbort t g s).whyA u =
      if u = t then uniq ((if o.aborts.any (·.1 == t) then factAt o.whyA t else []) ++ g)
      else factAt o.whyA u :=
  factAt_step _ _ _ _

theorem any_level {xs : List (Int × Option Nat)} {t : Int} (h : t ∈ xs.map (·.1)) :
    xs.any (·.1 == t) = true := by
  obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp h
  exact List.any_eq_true.mpr ⟨(a, b), hm, by simp⟩

theorem mem_abortsWhy' {e : Eff} {t : Int} {c : Cause} :
    c ∈ e.abortsWhy (· == t) ↔ t ∈ e.aborts.map (·.1) ∧ c ∈ held (factAt e.whyA t) := by
  rw [mem_abortsWhy]
  constructor
  · rintro ⟨⟨s, hs⟩, hc⟩; exact ⟨List.mem_map.mpr ⟨(t, s), hs, rfl⟩, hc⟩
  · rintro ⟨ht, hc⟩
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp ht
    exact ⟨⟨b, hm⟩, hc⟩

theorem addAbort_wf {o : Eff} (hw : WFWhy o) {t : Int} {g : Fact} (hg : g ≠ []) (s : Option Nat) :
    WFWhy (o.addAbort t g s) := by
  intro u hu
  rw [addAbort_factAt]
  split
  · intro h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hg
    have : c ∈ uniq ((if o.aborts.any (·.1 == t) then factAt o.whyA t else []) ++ g) :=
      uniq_mem.mpr (List.mem_append_right _ hc)
    rw [h] at this; cases this
  · rename_i hne
    rcases (addAbort_levels o t g s u).mp hu with h | h
    · exact hw u h
    · exact absurd h hne

theorem addAbort_new {o : Eff} {t : Int} {g : Fact} {c : Cause} (hc : c ∈ g) (s : Option Nat) :
    c ∈ (o.addAbort t g s).abortsWhy (· == t) := by
  rw [mem_abortsWhy']
  refine ⟨(addAbort_levels o t g s t).mpr (.inr rfl), ?_⟩
  rw [addAbort_factAt, ite_eq_left rfl]
  have hm : c ∈ uniq ((if o.aborts.any (·.1 == t) then factAt o.whyA t else []) ++ g) :=
    uniq_mem.mpr (List.mem_append_right _ hc)
  rwa [held_of_ne (List.ne_nil_of_mem hm)]

theorem addAbort_old {o : Eff} (hw : WFWhy o) {t u : Int} {g : Fact} {c : Cause}
    (hc : c ∈ o.abortsWhy (· == u)) (s : Option Nat) :
    c ∈ (o.addAbort t g s).abortsWhy (· == u) := by
  rw [mem_abortsWhy'] at hc ⊢
  obtain ⟨hu, hc⟩ := hc
  refine ⟨(addAbort_levels o t g s u).mpr (.inl hu), ?_⟩
  rw [held_of_ne (hw u hu)] at hc
  rw [addAbort_factAt]
  split
  · rename_i e; subst e
    have hm : c ∈ uniq ((if o.aborts.any (·.1 == u) then factAt o.whyA u else []) ++ g) := by
      rw [ite_eq_left (any_level hu)]; exact uniq_mem.mpr (List.mem_append_left _ hc)
    rwa [held_of_ne (List.ne_nil_of_mem hm)]
  · rwa [held_of_ne (hw u hu)]

theorem foldl_addAbort {s : Option Nat} :
    ∀ (ts : List (Int × Fact)) (o : Eff), WFWhy o → (∀ tg ∈ ts, tg.2 ≠ []) →
      WFWhy (ts.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd s) o) ∧
      (∀ u c, c ∈ o.abortsWhy (· == u) → c ∈ (ts.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd s) o).abortsWhy (· == u)) ∧
      (∀ tg ∈ ts, ∀ c ∈ tg.2, c ∈ (ts.foldl (fun b a_1 => b.addAbort a_1.fst a_1.snd s) o).abortsWhy (· == tg.1))
  | [], o, hw, _ => ⟨hw, fun _ _ h => h, fun _ h => nomatch h⟩
  | tg :: ts, o, hw, hne => by
    simp only [List.foldl_cons]
    have hw1 := addAbort_wf hw (hne tg List.mem_cons_self) (t := tg.1) s
    obtain ⟨h1, h2, h3⟩ := foldl_addAbort ts _ hw1 fun x hx => hne x (List.mem_cons_of_mem _ hx)
    refine ⟨h1, fun u c hc => h2 u c (addAbort_old hw hc s), fun x hx c hc => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h2 _ c (addAbort_new hc s)
    · exact h3 x hx c hc

theorem renStepA_wf (e : Eff) (r : Renaming) {b : Eff} (hw : WFWhy b) (a : Int × Option Nat) :
    WFWhy (renStepA e r b a) ∧
      ∀ u c, c ∈ b.abortsWhy (· == u) → c ∈ (renStepA e r b a).abortsWhy (· == u) := by
  unfold renStepA
  split
  · exact ⟨hw, fun _ _ h => h⟩
  · rename_i hne
    have hne' : r.fact (e.abortsWhy fun x => x == a.fst) ≠ [] := by
      intro h; rw [h] at hne; exact hne rfl
    have hts := renTargets_ne e r a.fst hne'
    obtain ⟨h1, h2, -⟩ := foldl_addAbort _ b hw hts
    exact ⟨h1, h2⟩

/-- A cause the renaming keeps for an edge to level `l`, which it maps to `t`, is a cause of the
renamed effect's edge to `t` (an edge to `OUTER` only when no handled body replaces it). -/
theorem rename_why {e : Eff} {r : Renaming} {l t : Int} {c : Cause}
    (hl : l ∈ e.aborts.map (·.1)) (hout : (l == OUTER) = false ∨ r.outer = none)
    (ht : r.level l = some t) (hc : c ∈ r.fact (e.abortsWhy (· == l))) :
    c ∈ (e.rename r).abortsWhy (· == t) := by
  have key : ∀ (xs : List (Int × Option Nat)) (b : Eff), WFWhy b →
      ((∃ s, (l, s) ∈ xs) ∨ c ∈ b.abortsWhy (· == t)) →
      c ∈ (xs.foldl (renStepA e r) b).abortsWhy (· == t) := by
    intro xs
    induction xs with
    | nil =>
      intro b _ h
      rcases h with ⟨s, hs⟩ | h
      · cases hs
      · exact h
    | cons a xs ih =>
      intro b hw h
      simp only [List.foldl_cons]
      obtain ⟨hw1, hmono⟩ := renStepA_wf e r hw a
      refine ih _ hw1 ?_
      rcases h with ⟨s, hs⟩ | h
      · rcases List.mem_cons.mp hs with rfl | hs
        · right
          unfold renStepA
          have hne : List.isEmpty (r.fact (e.abortsWhy fun x => x == l)) = false := by
            cases h' : r.fact (e.abortsWhy fun x => x == l) with
            | nil => rw [h'] at hc; cases hc
            | cons _ _ => rfl
          simp only [hne, Bool.false_eq_true, ite_false]
          have hts := renTargets_ne e r l (List.ne_nil_of_mem hc)
          obtain ⟨-, -, h3⟩ := foldl_addAbort (s := s) _ b hw hts
          refine h3 (t, r.fact (e.abortsWhy fun x => x == l)) ?_ c hc
          unfold renTargets
          split
          · rename_i o h1 h2
            rcases hout with h | h
            · rw [h] at h1; cases h1
            · rw [h] at h2; cases h2
          · rw [ht]; simp
        · exact .inl ⟨s, hs⟩
      · exact .inr (hmono t c h)
  rw [mem_abortsWhy', (rename_aborts e r).1, (rename_aborts e r).2, ← mem_abortsWhy']
  obtain ⟨⟨a, s⟩, hm, rfl⟩ := List.mem_map.mp hl
  exact key e.aborts {} (fun _ h => by simp at h) (.inl ⟨s, hm⟩)

end KW.Refine
