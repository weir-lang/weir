/-
Static facts behind the configuration typing: the context orders `Ctx.Le` (what a frame continues
with asks no more than the code above leaves) and `Ctx.GLe` (`chk_gle`: every context `chk` passes
through is below the one it starts in, so an abort point's context is below its code's), joins,
what a guard does to a context (`hold`, `view`, `restore`), how a context's realisation (`Real`)
survives store changes, and the ways a frame stack's typing (`KTy`, `UTy`, `AbOK`) is reused:
under a smaller abort flag, at type `!`, and after stores that leave the callers' cells alone.
-/
module

public import KW.Soundness.Wp

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

deriving instance ReflBEq, LawfulBEq for Node

/-! ## The context order -/

theorem OsLe.refl (a : List Node) : OsLe a a := .inl fun _ h => h

theorem OsLe.trans {a b c : List Node} (h1 : OsLe a b) (h2 : OsLe b c) : OsLe a c := by
  rcases h2 with h2 | h2
  · rcases h1 with h1 | h1
    · exact .inl fun o h => h2 o (h1 o h)
    · exact .inr (h2 _ h1)
  · exact .inr h2

theorem OsLe.of_sub {a b : List Node} (h : a ⊆ b) : OsLe a b := .inl fun _ ho => h ho

/-- An association list's lookup finds one of its members. -/
theorem mem_of_lookup {fs : List (String × Bool)} {f : String} {b : Bool}
    (h : fs.lookup f = some b) : (f, b) ∈ fs := by
  induction fs with
  | nil => simp at h
  | cons e fs ih =>
    obtain ⟨x, y⟩ := e
    by_cases hx : f = x
    · subst hx; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hb : (f == x) = false := by simpa using hx
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)


theorem lookup_isSome_of_names :
    ∀ {fs gs : List (String × Bool)}, fs.map (·.1) = gs.map (·.1) → ∀ f,
      (fs.lookup f).isSome = (gs.lookup f).isSome
  | [], [], _, _ => rfl
  | (a, x) :: fs, (b, y) :: gs, h, f => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hf : f = a
    · subst hf; simp [List.lookup]
    · have hb : (f == a) = false := by simpa using hf
      simp only [List.lookup, hb]
      exact lookup_isSome_of_names h f
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

/-- No field of `h` named `f` must be destroyed. -/
theorem fieldMd_false {h f : String} {hd : HandlerDecl} (hh : findHandler p h = some hd)
    (hm : fieldMd p h f = false) : ∀ q ∈ hd.fields, q.name = f → md p q.ty = false := by
  intro q hq hn
  simp only [fieldMd, hh, Option.map_some, Option.getD_some, List.any_eq_false,
    Bool.and_eq_true, beq_iff_eq, not_and] at hm
  cases h' : md p q.ty
  · rfl
  · exact absurd h' (by simpa using hm q hq hn)

/-- What `finally` owes depends only on the fields that must be destroyed. -/
theorem selfOwes_eq_of_md {h : String} {fs gs : List (String × Bool)}
    (hmd : ∀ f, fieldMd p h f = true → fs.lookup f = gs.lookup f) :
    selfOwes p h fs = selfOwes p h gs := by
  unfold selfOwes
  cases hh : findHandler p h with
  | none => rfl
  | some hd =>
    simp only [Option.map_some, Option.getD_some]
    have hq : ∀ q ∈ hd.fields, ((fs.lookup q.name).getD false && md p q.ty) =
        ((gs.lookup q.name).getD false && md p q.ty) := by
      intro q hq
      cases hm : md p q.ty
      · simp
      · have : fieldMd p h q.name = true := by
          simp only [fieldMd, hh, Option.map_some, Option.getD_some, List.any_eq_true,
            Bool.and_eq_true, beq_iff_eq]
          exact ⟨q, hq, rfl, hm⟩
        rw [hmd _ this]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨q, hm, he⟩; exact ⟨q, hm, (hq q hm) ▸ he⟩
    · rintro ⟨q, hm, he⟩; exact ⟨q, hm, (hq q hm).symm ▸ he⟩

theorem Entry.SelfLe.refl (h : String) (a : Option (List (String × Bool))) :
    Entry.SelfLe p h a h a :=
  ⟨rfl, rfl, fun _ _ h1 h2 _ => by
    obtain rfl := Option.some.inj (h1.symm.trans h2); exact ⟨id, fun _ => rfl⟩⟩

theorem Entry.SelfLe.trans {h g k : String} {a b c : Option (List (String × Bool))}
    (h1 : Entry.SelfLe p h a g b) (h2 : Entry.SelfLe p g b k c) : Entry.SelfLe p h a k c := by
  obtain ⟨rfl, n1, o1⟩ := h1
  obtain ⟨rfl, n2, o2⟩ := h2
  refine ⟨rfl, n1.trans n2, fun fs hs ha hc f => ?_⟩
  cases b with
  | none => subst ha; simp at n1
  | some gs =>
    obtain ⟨a1, a2⟩ := o1 fs gs ha rfl f
    obtain ⟨b1, b2⟩ := o2 gs hs rfl hc f
    exact ⟨fun h => a1 (b1 h), fun hm => (a2 hm).trans (b2 hm)⟩

/-- The `self` `SelfLe` puts above has the fields of the one below; it owes what that owes. -/
theorem Entry.SelfLe.owes {h g : String} {fs gs : List (String × Bool)}
    (hl : Entry.SelfLe p h (some fs) g (some gs)) : selfOwes p h fs = selfOwes p h gs :=
  selfOwes_eq_of_md fun f hm => (hl.2.2 fs gs rfl rfl f).2 hm

theorem Entry.SelfLe.guarded_eq {h g : String} {a b : Option (List (String × Bool))}
    (hl : Entry.SelfLe p h a g b) : (Entry.selfS h a).guarded p = (Entry.selfS g b).guarded p := by
  have hl' := hl
  obtain ⟨rfl, hn, -⟩ := hl
  cases a <;> cases b <;> simp at hn
  · rfl
  · simp [Entry.guarded, hl'.owes]

theorem Entry.SelfLe.free_eq {h g : String} {a b : Option (List (String × Bool))}
    (hl : Entry.SelfLe p h a g b) : (Entry.selfS h a).free p = (Entry.selfS g b).free p := by
  have hl' := hl
  obtain ⟨rfl, hn, -⟩ := hl
  cases a <;> cases b <;> simp at hn
  · rfl
  · simp [Entry.free, hl'.owes]

/-- Two `finally` `self`s joined are above each. -/
theorem joinFields_spec {h : String} :
    ∀ {fs gs js : List (String × Bool)}, joinFields p h fs gs = some js →
      fs.map (·.1) = js.map (·.1) ∧ gs.map (·.1) = js.map (·.1) ∧ ∀ f,
        (js.lookup f = some true → fs.lookup f = some true ∧ gs.lookup f = some true) ∧
        (fieldMd p h f = true → fs.lookup f = js.lookup f ∧ gs.lookup f = js.lookup f)
  | [], [], js, hj => by simp [joinFields] at hj; subst hj; simp
  | (a, x) :: fs, (b, y) :: gs, js, hj => by
    simp only [joinFields] at hj
    split at hj
    · rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      cases hr : joinFields p h fs gs with
      | none => simp [hr] at hj
      | some rs =>
        simp only [hr, Option.map_some, Option.some.injEq] at hj
        subst hj
        obtain ⟨n1, n2, hl⟩ := joinFields_spec hr
        refine ⟨by simp [n1], by simp [n2], fun f => ?_⟩
        by_cases hf : f = a
        · subst hf
          simp only [List.lookup, beq_self_eq_true]
          refine ⟨fun hh => ?_, fun hm => ?_⟩
          · simp only [Option.some.injEq, Bool.and_eq_true] at hh ⊢; exact hh
          · rcases hc with rfl | hc
            · simp
            · rw [hc] at hm; cases hm
        · have hb : (f == a) = false := by simpa using hf
          simp only [List.lookup, hb]
          exact hl f
    · cases hj
  | [], _ :: _, _, hj | _ :: _, [], _, hj => by simp [joinFields] at hj

theorem joinOwn_le {h : String} {a b c : Option (List (String × Bool))}
    (hj : joinOwn p h a b = some c) : Entry.SelfLe p h a h c ∧ Entry.SelfLe p h b h c := by
  cases a <;> cases b <;> simp only [joinOwn, reduceCtorEq, Option.some.injEq] at hj
  · subst hj; exact ⟨Entry.SelfLe.refl _ _, Entry.SelfLe.refl _ _⟩
  · rename_i fs gs
    cases hr : joinFields p h fs gs with
    | none => simp [hr] at hj
    | some js =>
      simp only [hr, Option.map_some, Option.some.injEq] at hj
      subst hj
      obtain ⟨n1, n2, hl⟩ := joinFields_spec hr
      refine ⟨⟨rfl, by simp [n1], fun fs' gs' h1 h2 f => ?_⟩, ⟨rfl, by simp [n2], fun fs' gs' h1 h2 f => ?_⟩⟩ <;>
        cases h1 <;> cases h2
      · exact ⟨fun h => (hl f).1 h |>.1, fun hm => ((hl f).2 hm).1⟩
      · exact ⟨fun h => (hl f).1 h |>.2, fun hm => ((hl f).2 hm).2⟩

theorem Entry.Le.refl (e : Entry) : Entry.Le p e e := by
  cases e
  case selfS h a => exact Entry.SelfLe.refl h a
  all_goals simp [Entry.Le, Entry.RefLe, OsLe.refl]

theorem Entry.Le.trans {a b c : Entry} (h1 : Entry.Le p a b) (h2 : Entry.Le p b c) :
    Entry.Le p a c := by
  cases a <;> cases b <;> cases c <;> simp only [Entry.Le] at * <;> try contradiction
  · obtain ⟨rfl, h12, h13⟩ := h1
    obtain ⟨rfl, h22, h23⟩ := h2
    exact ⟨rfl, fun h => h12 (h22 h), fun h => (h13 h).trans (h23 h)⟩
  all_goals first
    | exact Entry.SelfLe.trans h1 h2
    | exact h1.trans h2
    | trivial
    | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
        h1.2.2.2.trans h2.2.2.2⟩
    | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Ctx.Le.refl : ∀ Γ : Ctx, Ctx.Le p Γ Γ
  | [] => trivial
  | (_, e) :: Γ => ⟨rfl, Entry.Le.refl e, Ctx.Le.refl Γ⟩

theorem Ctx.Le.trans : ∀ {Γ Δ Θ : Ctx}, Ctx.Le p Γ Δ → Ctx.Le p Δ Θ → Ctx.Le p Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩ =>
    ⟨h1.trans h4, h2.trans h5, Ctx.Le.trans h3 h6⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => absurd h id

theorem Entry.join_le {a b j : Entry} (h : Entry.join p a b = some j) :
    Entry.Le p a j ∧ Entry.Le p b j := by
  cases a <;> cases b <;> simp only [Entry.join] at h <;> try contradiction
  · rename_i t o u o'
    split at h
    · rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      cases h
      refine ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩⟩
      · intro h; simp at h; exact h.1
      · intro hm; rcases hc with rfl | hc
        · simp
        · simp [hc] at hm
      · intro h; simp at h; exact h.2
      · intro hm; rcases hc with rfl | hc
        · simp
        · simp [hc] at hm
    · contradiction
  · split at h
    · rename_i htu; cases h; exact ⟨rfl, htu.symm⟩
    · contradiction
  · split at h
    · cases h; rename_i e f hef; subst hef; exact ⟨rfl, rfl⟩
    · contradiction
  · cases h; exact ⟨trivial, trivial⟩
  · split at h
    · rename_i hc; cases h
      exact ⟨⟨rfl, rfl, rfl, .inl fun o ho => List.mem_eraseDups.mpr (List.mem_append_left _ ho)⟩,
        ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm,
          .inl fun o ho => List.mem_eraseDups.mpr (List.mem_append_right _ ho)⟩⟩
    · contradiction
  · split at h
    · rename_i hc; cases h; subst hc; exact ⟨rfl, rfl⟩
    · contradiction
  · split at h
    · rename_i hc; subst hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨c, hj, rfl⟩ := h
      exact joinOwn_le hj
    · contradiction

theorem Ctx.join_le : ∀ {Γ Δ J : Ctx}, Ctx.join p Γ Δ = some J → Ctx.Le p Γ J ∧ Ctx.Le p Δ J
  | [], [], J, h => by simp [Ctx.join] at h; subst h; exact ⟨trivial, trivial⟩
  | (x, a) :: Γ, (y, b) :: Δ, J, h => by
    simp only [Ctx.join] at h
    split at h
    · rename_i hxy
      simp at hxy; subst hxy
      split at h
      · rename_i e r he hr
        cases h
        have ⟨h1, h2⟩ := Entry.join_le he
        have ⟨h3, h4⟩ := Ctx.join_le hr
        exact ⟨⟨rfl, h1, h3⟩, ⟨rfl, h2, h4⟩⟩
      · contradiction
    · contradiction
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Ctx.join] at h

theorem Ctx.mdFree_cons (x : String) (e : Entry) (Γ : Ctx) :
    Ctx.mdFree p ((x, e) :: Γ) = (e.free p && Ctx.mdFree p Γ) := rfl

/-! ## The abort order -/

theorem Entry.SelfGLe.refl (h : String) (a : Option (List (String × Bool))) :
    Entry.SelfGLe h a h a :=
  ⟨rfl, rfl, fun fs gs h1 h2 _ hf => by rw [h1] at h2; cases h2; exact hf⟩

theorem Entry.SelfGLe.trans {h g k : String} {a b c : Option (List (String × Bool))}
    (h1 : Entry.SelfGLe h a g b) (h2 : Entry.SelfGLe g b k c) : Entry.SelfGLe h a k c := by
  obtain ⟨rfl, n1, o1⟩ := h1
  obtain ⟨rfl, n2, o2⟩ := h2
  refine ⟨rfl, n1.trans n2, fun fs hs ha hc f hf => ?_⟩
  cases hb : b with
  | none => rw [ha, hb] at n1; cases n1
  | some gs => exact o2 gs hs hb hc f (o1 fs gs ha hb f hf)

/-- A disowned `finally` `self` owns no field. -/
theorem lookup_disownFs (f : String) : ∀ fs : List (String × Bool),
    (fs.map fun (g, _) => (g, false)).lookup f ≠ some true
  | [] => by simp
  | (g, b) :: fs => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · simp
    · exact lookup_disownFs f fs

theorem Entry.SelfGLe.disown (h : String) (fs : List (String × Bool)) :
    Entry.SelfGLe h (some (fs.map fun (f, _) => (f, false))) h (some fs) :=
  ⟨rfl, by simp [Function.comp_def], fun _ _ h1 _ f hf => by
    cases h1; exact absurd hf (lookup_disownFs f fs)⟩

theorem Entry.GLe.refl (e : Entry) : Entry.GLe p e e := by
  cases e
  case selfS h o => exact Entry.SelfGLe.refl h o
  all_goals simp [Entry.GLe, Entry.RefGLe]

theorem Entry.GLe.trans {a b c : Entry} (h1 : Entry.GLe p a b) (h2 : Entry.GLe p b c) :
    Entry.GLe p a c := by
  cases a <;> cases b <;> cases c <;> simp only [Entry.GLe] at * <;> try contradiction
  · obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    exact ⟨rfl, fun hm h => h2 hm (h1 hm h)⟩
  all_goals first
    | exact h1.trans h2
    | trivial
    | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
    | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Ctx.GLe.refl : ∀ Γ : Ctx, Ctx.GLe p Γ Γ
  | [] => trivial
  | (_, e) :: Γ => ⟨rfl, Entry.GLe.refl e, Ctx.GLe.refl Γ⟩

theorem Ctx.GLe.trans : ∀ {Γ Δ Θ : Ctx}, Ctx.GLe p Γ Δ → Ctx.GLe p Δ Θ → Ctx.GLe p Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩ =>
    ⟨h1.trans h4, h2.trans h5, Ctx.GLe.trans h3 h6⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => absurd h id

theorem Ctx.GLe.names : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Γ.map Prod.fst = Δ.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨hxy, _, hg⟩ => by simp [hxy, Ctx.GLe.names hg]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Entry.GLe.of_le {a b : Entry} (h : Entry.Le p a b) : Entry.GLe p b a := by
  cases a <;> cases b <;> try exact absurd h id
  · obtain ⟨rfl, h2, -⟩ := h; exact ⟨rfl, fun _ => h2⟩
  · exact Eq.symm h
  · exact Eq.symm h
  · trivial
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩
  · exact Eq.symm h
  · obtain ⟨rfl, hn, ho⟩ := h
    exact ⟨rfl, hn.symm, fun fs gs hb ha f hf => (ho gs fs ha hb f).1 hf⟩

theorem Ctx.GLe.of_le : ∀ {Γ Δ : Ctx}, Ctx.Le p Γ Δ → Ctx.GLe p Δ Γ
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1.symm, Entry.GLe.of_le h2, Ctx.GLe.of_le h3⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Entry.GLe.disown (e : Entry) : Entry.GLe p e.disown e := by
  cases e with
  | selfS h o =>
    cases o with
    | none => exact Entry.SelfGLe.refl h none
    | some fs => exact Entry.SelfGLe.disown h fs
  | ref r =>
    simp only [Entry.disown]
    split <;> simp [Entry.GLe, Entry.RefGLe, RefE.kill]
  | _ => simp [Entry.disown, Entry.GLe]

theorem Ctx.GLe.disown (x : String) : ∀ Γ : Ctx, Ctx.GLe p (Γ.disown x) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.disown]
    split
    · exact ⟨rfl, Entry.GLe.disown e, Ctx.GLe.refl Γ⟩
    · exact ⟨rfl, Entry.GLe.refl e, Ctx.GLe.disown x Γ⟩

theorem Ctx.GLe.join {Γ Δ J : Ctx} (h : Ctx.join p Γ Δ = some J) : Ctx.GLe p J Γ :=
  Ctx.GLe.of_le (Ctx.join_le h).1

/-- The join of a context with the contexts aborts arrive with is above each. -/
theorem joinAll_spec : ∀ {Γ J : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J →
    Ctx.Le p Γ J ∧ (∀ L ∈ Ls, Ctx.Le p L J)
  | Γ, J, [], h => by simp only [joinAll, Option.some.injEq] at h; subst h; exact ⟨Ctx.Le.refl _, by simp⟩
  | Γ, J, L :: Ls, h => by
    simp only [joinAll] at h
    split at h
    · rename_i M hM
      obtain ⟨h1, h2⟩ := Ctx.join_le hM
      obtain ⟨h3, h4⟩ := joinAll_spec h
      refine ⟨Ctx.Le.trans h1 h3, fun L' hL' => ?_⟩
      rcases List.mem_cons.mp hL' with rfl | hL'
      · exact Ctx.Le.trans h2 h3
      · exact h4 L' hL'
    · contradiction

theorem Entry.free_of_gle {e : Entry} {T : Ty} {b : Bool} (h : Entry.GLe p e (.loc T b))
    (hg : e.guarded p = true) : e.free p = true := by
  cases e <;> try exact absurd h id
  exact hg

/-! ## Guards -/

theorem Ctx.GLe.length : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Γ.length = Δ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [Ctx.GLe.length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Ctx.GLe.view (H : List String) : ∀ Γ : Ctx, Ctx.GLe p (Γ.view H) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    rw [Ctx.view_cons]
    refine ⟨rfl, ?_, Ctx.GLe.view H Γ⟩
    split
    · exact Entry.GLe.refl e
    · exact Entry.GLe.disown e

theorem Entry.GLe.restore {a b : Entry} {c : Bool} (h : Entry.GLe p a (if c then b.hold else b)) :
    Entry.GLe p (a.restore b) b := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases a <;> cases b <;> first | exact absurd h id | exact h | exact ⟨h.1, h.2.1, rfl⟩
  · cases b with
    | loc t o =>
      cases o
      · cases a <;> first | exact absurd h id | exact h
      · cases a with
        | held u => exact ⟨h, fun _ _ => rfl⟩
        | _ => exact absurd h id
    | ref r0 => cases a <;> first | exact absurd h id | exact h
    | _ => cases a <;> first | exact absurd h id | exact h

/-- What the guarded expression leaves, with the guard's locals owned again, is below what it
started in. -/
theorem Ctx.GLe.restore (H : List String) :
    ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ (Δ.hold H) → Ctx.GLe p (Ctx.restore Γ Δ) Δ
  | [], [], _ => trivial
  | (x, a) :: Γ, (y, b) :: Δ, h => by
    rw [Ctx.hold_cons] at h
    obtain ⟨hxy, hab, h⟩ := h
    exact ⟨hxy, Entry.GLe.restore hab, Ctx.GLe.restore H h⟩
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

/-! ## Values -/

theorem dropOK_of_vty {σ : Store} {v : Value} {t : Ty} (hv : VTy p σ v t) (hm : md p t = false) :
    DropOK p σ v := by
  refine ⟨?_, holdsBox_of_vty hv⟩
  cases v <;> cases t <;> simp only [VTy] at hv <;> try trivial
  all_goals first
    | (obtain ⟨rfl, h1, h2, -⟩ := hv; exact ⟨h1, h2⟩)
    | (obtain ⟨ob, h1, h2⟩ := hv; exact ⟨ob, h1, .inr (.inr (by rw [h2]; exact hm))⟩)
    | (obtain ⟨ob, -, h1, h2, -⟩ := hv; exact ⟨ob, h1, .inr (.inr (by rw [h2]; exact hm))⟩)

/-- A value that is no object, continuation, queue or enum, and no writing borrow (whose copy is a
reborrow with a fresh tag, `copyV`; amended for per-borrow tags, per-borrow-tags.md): its copy is
itself, and it is copyable without the heap. -/
def FlatV : Value → Prop
  | .obj _ | .fobj .. | .cont _ | .queue _ | .enum _ _ _ | .box _ => False
  | .ref _ _ true => False
  | _ => True

/-- The payloads of an enum value are all flat (scalars in W₂). -/
def FlatPs (ps : List (Option Value)) : Prop := ∀ pl ∈ ps, ∀ w, pl = some w → FlatV w

theorem flatV_of_scalarVTy {v : Value} {t : Ty} (h : ScalarVTy v t) : FlatV v := by
  cases v <;> cases t <;> simp_all [ScalarVTy, FlatV]

theorem flatPs_of_payVTy : ∀ {pl : List (Option Value)} {ts : List Ty}, PayVTy pl ts → FlatPs pl := by
  intro pl
  induction pl with
  | nil => intro ts _ pl' h; simp at h
  | cons o pl ih =>
    intro ts h pl' hm w hw
    cases ts with
    | nil => simp [PayVTy] at h
    | cons t ts =>
      cases o with
      | none => simp [PayVTy] at h
      | some v =>
        rcases List.mem_cons.mp hm with rfl | hm
        · cases hw; exact flatV_of_scalarVTy h.1
        · exact ih h.2 pl' hm w hw

theorem flatPs_of_vty {σ : Store} {v : Value} {t : Ty} (hv : VTy p σ v t) :
    ∀ ty x ps, v = .enum ty x ps → FlatPs ps := by
  intro ty x ps rfl
  cases t <;> simp only [VTy] at hv
  obtain ⟨-, -, -, en, vd, -, -, -, h⟩ := hv
  exact flatPs_of_payVTy h

theorem vty_never {σ : Store} {v : Value} : ¬ VTy p σ v .never := by
  cases v <;> simp [VTy]

theorem vty_ne_never {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) : t ≠ .never := by
  rintro rfl; exact vty_never h

/-- The store only grows: objects keep their type, new ones may appear, and no cell or instance is
removed (what a borrow's root needs, `RootIn`). -/
structure ObjsLe (σ σ' : Store) : Prop where
  ty : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob', σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty
  cells : σ.cells.length ≤ σ'.cells.length
  insts : σ.insts.length ≤ σ'.insts.length

theorem ObjsLe.refl (σ : Store) : ObjsLe σ σ :=
  ⟨fun _ ob h => ⟨ob, h, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩

/-- The objects as they are, the cells and instances not fewer. -/
theorem ObjsLe.of_objs {σ σ' : Store} (ho : σ'.objs = σ.objs)
    (hc : σ.cells.length ≤ σ'.cells.length) (hi : σ.insts.length ≤ σ'.insts.length) :
    ObjsLe σ σ' :=
  ⟨fun _ ob h => ⟨ob, by rw [ho]; exact h, rfl⟩, hc, hi⟩

theorem ObjsLe.trans {σ σ' σ'' : Store} (h1 : ObjsLe σ σ') (h2 : ObjsLe σ' σ'') : ObjsLe σ σ'' :=
  ⟨fun o ob h => by
    obtain ⟨ob', h', e'⟩ := h1.ty o ob h
    obtain ⟨ob'', h'', e''⟩ := h2.ty o ob' h'
    exact ⟨ob'', h'', e''.trans e'⟩, Nat.le_trans h1.cells h2.cells,
    Nat.le_trans h1.insts h2.insts⟩

theorem rootIn_mono {σ σ' : Store} (hσ : ObjsLe σ σ') : ∀ {l : Loc}, RootIn σ l → RootIn σ' l
  | .cell _, h => Nat.lt_of_lt_of_le h hσ.cells
  | .field _ _, h => Nat.lt_of_lt_of_le h hσ.insts
  | .obj o, h => by
    obtain ⟨ob', h', -⟩ := hσ.ty o _ (List.getElem?_eq_getElem h)
    exact (List.getElem?_eq_some_iff.mp h').1
  | .payload b _ _, h => rootIn_mono hσ (l := b) h
  | .member b _, h => rootIn_mono hσ (l := b) h
  | .box o, h => by
    obtain ⟨ob', h', -⟩ := hσ.ty o _ (List.getElem?_eq_getElem h)
    exact (List.getElem?_eq_some_iff.mp h').1

mutual
theorem dataVTy_mono {σ σ' : Store} (hσ : ObjsLe σ σ') :
    ∀ {v : Value} {t : Ty}, DataVTy p σ v t → DataVTy p σ' v t
  | .fobj _ _, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, sd, h1, h2, h3, hd, h4⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
    exact ⟨ob', sd, h1', h2'.trans h2, h3, hd, fieldsVTy_mono hσ h4⟩
  | .obj _, t, h => by
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, h1, h2⟩ := h
    obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
    exact ⟨ob', h1', h2'.trans h2⟩
  | .enum _ _ _, t, h => by cases t <;> simp only [DataVTy] at h ⊢; exact h
  | .unit, t, h | .int _, t, h | .bool _, t, h | .str _, t, h | .ref _ _ _, t, h | .cont _, t, h
  | .queue _, t, h | .box _, t, h | .gen .., t, h => by cases t <;> simp only [DataVTy] at h ⊢

theorem fieldsVTy_mono {σ σ' : Store} (hσ : ObjsLe σ σ') :
    ∀ {fs : List (Option Value)} {ts : List Ty}, FieldsVTy p σ fs ts → FieldsVTy p σ' fs ts
  | [], [], _ => by simp only [FieldsVTy]
  | some _ :: _, _ :: _, h => by
    simp only [FieldsVTy] at h ⊢
    exact ⟨dataVTy_mono hσ h.1, fieldsVTy_mono hσ h.2⟩
  | none :: _, _, h | some _ :: _, [], h | [], _ :: _, h => by simp only [FieldsVTy] at h
end

theorem vty_mono {σ σ' : Store} (hσ : ObjsLe σ σ') {v : Value} {t : Ty} (h : VTy p σ v t) :
    VTy p σ' v t := by
  cases v <;> cases t <;> simp only [VTy] at h ⊢ <;> try trivial
  all_goals first
    | exact rootIn_mono hσ h
    | (obtain ⟨ob, h1, h2⟩ := h
       obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
       exact ⟨ob', h1', h2'.trans h2⟩)
    | (obtain ⟨ob, sd, h1, h2, h3, hd, h4⟩ := h
       obtain ⟨ob', h1', h2'⟩ := hσ.ty _ _ h1
       exact ⟨ob', sd, h1', h2'.trans h2, h3, hd, fieldsVTy_mono hσ h4⟩)

/-- Instances keep their kind and their pair; new ones may appear, and flags may change. -/
def InstsLe (σ σ' : Store) : Prop :=
  ∀ (i : Nat) (inst : Inst), σ.insts[i]? = some inst →
    ∃ inst', σ'.insts[i]? = some inst' ∧ inst'.kind = inst.kind ∧ σ'.pairs i = σ.pairs i

theorem InstsLe.refl (σ : Store) : InstsLe σ σ := fun _ inst h => ⟨inst, h, rfl, rfl⟩

theorem InstsLe.trans {σ σ' σ'' : Store} (h1 : InstsLe σ σ') (h2 : InstsLe σ' σ'') :
    InstsLe σ σ'' :=
  fun i inst h => by
    obtain ⟨inst', h', e', p'⟩ := h1 i inst h
    obtain ⟨inst'', h'', e'', p''⟩ := h2 i inst' h'
    exact ⟨inst'', h'', e''.trans e', p''.trans p'⟩

theorem InstsLe.of_eq {σ σ' : Store} (h : σ'.insts = σ.insts) (hp : σ'.pairs = σ.pairs) :
    InstsLe σ σ' :=
  fun _ inst hi => ⟨inst, h ▸ hi, rfl, by rw [hp]⟩

theorem excl_mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} (h : Excl σ i) : Excl σ' i := by
  obtain ⟨inst, hd, caps, h1, h2, h3⟩ := h
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  exact ⟨inst', hd, caps, h1', e'.trans h2, h3⟩

theorem excl_back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : Excl σ' i) : Excl σ i := by
  obtain ⟨inst0, h0⟩ := hx
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h0
  obtain ⟨inst, hd, caps, h1, h2, h3⟩ := h
  rw [h1'] at h1; cases h1
  exact ⟨inst0, hd, caps, h0, e'.symm.trans h2, h3⟩

theorem enters_lt {σ : Store} : ∀ {i j : Nat}, Enters σ i j → i < σ.insts.length → j < σ.insts.length
  | _, _, .refl _, h => h
  | _, _, .cap _ _ _ h4 h5, h => enters_lt h5 (Nat.lt_trans h4 h)

theorem enters_back {σ σ' : Store} (hi : InstsLe σ σ') :
    ∀ {i j : Nat}, i < σ.insts.length → Enters σ' i j → Enters σ i j
  | _, _, _, .refl i => .refl i
  | i, j, hlt, .cap (inst := inst) (c := c) h1 h2 h3 h4 h5 => by
    obtain ⟨inst0, h0⟩ : ∃ inst0, σ.insts[i]? = some inst0 :=
      ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨inst', h1', e', -⟩ := hi _ _ h0
    rw [h1] at h1'; cases h1'
    exact .cap h0 (e'.symm.trans h2) h3 h4 (enters_back hi (Nat.lt_trans h4 hlt) h5)

theorem enters_mono {σ σ' : Store} (hi : InstsLe σ σ') : ∀ {i j : Nat}, Enters σ i j → Enters σ' i j
  | _, _, .refl i => .refl i
  | _, _, .cap h1 h2 h3 h4 h5 => by
    obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
    exact .cap h1' (e'.trans h2) h3 h4 (enters_mono hi h5)

theorem FieldOf.mono {σ σ' : Store} (hi : InstsLe σ σ') {j : Nat} {f : String} {u : Ty}
    (h : FieldOf p σ j f u) : FieldOf p σ' j f u := by
  obtain ⟨inst, hd, caps, q, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨inst', h1', e, -⟩ := hi _ _ h1
  exact ⟨inst', hd, caps, q, h1', e.trans h2, h3, h4, h5, h6⟩

/-- A field of an instance that exists is the same field in a store with the same kinds. -/
theorem FieldOf.back {σ σ' : Store} (hi : InstsLe σ σ') {j : Nat} {f : String} {u : Ty}
    (hj : j < σ.insts.length) (h : FieldOf p σ' j f u) : FieldOf p σ j f u := by
  obtain ⟨inst, hd, caps, q, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨inst', h1', e, -⟩ := hi j (σ.insts[j]'hj) (List.getElem?_eq_getElem hj)
  rw [h1] at h1'; cases h1'
  exact ⟨σ.insts[j]'hj, hd, caps, q, List.getElem?_eq_getElem hj, e.symm.trans h2, h3, h4, h5, h6⟩

/-- `Enters` only reaches older instances. -/
theorem enters_le {σ : Store} : ∀ {i j : Nat}, Enters σ i j → j ≤ i
  | _, _, .refl _ => Nat.le_refl _
  | _, _, .cap _ _ _ h4 h5 => Nat.le_of_lt (Nat.lt_of_le_of_lt (enters_le h5) h4)

/-- A pair's modes keep their promise across a store change that keeps the instances' kinds
(5c-op-c-excl: the capabilities exist). -/
theorem InstModes.mono {σ σ' : Store} (hi : InstsLe σ σ') {caps : List Nat} {ce : HCert}
    (h : InstModes p σ caps ce) : InstModes p σ' caps ce := by
  refine ⟨fun c hc => ?_, fun hor a c j f u hm hca hen hf hx => ?_⟩
  · have hlt := h.1 c hc
    obtain ⟨inst', h1, -⟩ := hi c (σ.insts[c]'hlt) (List.getElem?_eq_getElem hlt)
    exact (List.getElem?_eq_some_iff.mp h1).1
  · have hlt := h.1 c (List.mem_of_getElem? hca)
    have hen' := enters_back hi hlt hen
    have hj := Nat.lt_of_le_of_lt (enters_le hen') hlt
    exact h.2 hor a c j f u hm hca hen' (hf.back hi hj)
      (excl_back hi ⟨_, List.getElem?_eq_getElem hj⟩ hx)

/-- A pair's loans keep their promise across a store change that keeps the instances' kinds, for
capabilities that exist (5c-op-c-excl). -/
theorem InstLoans.mono {σ σ' : Store} (hi : InstsLe σ σ') {caps : List Nat} {ce : HCert}
    (hc : ∀ c ∈ caps, c < σ.insts.length) (h : InstLoans p σ caps ce) : InstLoans p σ' caps ce :=
  fun hor a b ca cb j f u hab hca hcb hea heb hf hx => by
    have hlta := hc ca (List.mem_of_getElem? hca)
    have hltb := hc cb (List.mem_of_getElem? hcb)
    have hea' := enters_back hi hlta hea
    have hj := Nat.lt_of_le_of_lt (enters_le hea') hlta
    exact h hor a b ca cb j f u hab hca hcb hea' (enters_back hi hltb heb) (hf.back hi hj)
      (excl_back hi ⟨_, List.getElem?_eq_getElem hj⟩ hx)

theorem serves_mono {σ σ' : Store} (hi : InstsLe σ σ') {s : Sig} {i : Nat}
    (h : Serves p C σ s i) : Serves p C σ' s i := by
  induction h with
  | root h1 h2 h3 h4 h5 h6 =>
    obtain ⟨inst', h1', e, -⟩ := hi _ _ h1
    exact .root h1' (e.trans h2) h3 h4 h5 h6
  | user h1 h2 h3 h4 h5 h6 _ h8 h9 h10 h11 h12 h13 ih =>
    obtain ⟨inst', h1', e, ep⟩ := hi _ _ h1
    exact .user h1' (e.trans h2) h3 h4 h5 h6 ih h8 h9 (ep.trans h10) h11 (h12.mono hi)
      (h13.mono hi h12.1)

theorem withInst_mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat}
    {P Q : HandlerDecl → HCert → Prop} (hpq : ∀ h ce, P h ce → Q h ce)
    (h : WithInst p C σ i P) : WithInst p C σ' i Q := by
  obtain ⟨inst, h, caps, ce, h1, h2, hg, h3, h4, h5, h6, h7, hfc, h8⟩ := h
  obtain ⟨inst', h1', e, ep⟩ := hi _ _ h1
  exact ⟨inst', h, caps, ce, h1', e.trans h2, ep.trans hg, h3, h4, h5, h6,
    fun j s c hs hc => serves_mono hi (h7 j s c hs hc), hfc, hpq h ce h8⟩

/-- What covers `finally`'s entry survives a store change that keeps the instances' kinds and
pairs (decision 684). -/
theorem FinCover.mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {Γ : Ctx} {env : Env}
    {os : List Node} (h : FinCover p σ i Γ env os) : FinCover p σ' i Γ env os := by
  obtain ⟨inst, hd, caps, ce, h1, h2, hg, hmo, hlo, hk⟩ := h
  obtain ⟨inst', h1', e, ep⟩ := hi _ _ h1
  exact ⟨inst', hd, caps, ce, h1', e.trans h2, ep.trans hg, hmo.mono hi, hlo.mono hi hmo.1, hk⟩

/-- A `with`'s value of fewer origins is handed to `finally` as safely. -/
theorem FinCover.os_sub {σ : Store} {i : Nat} {Γ : Ctx} {env : Env} {os os' : List Node}
    (hs : os ⊆ os') (h : FinCover p σ i Γ env os') : FinCover p σ i Γ env os := by
  obtain ⟨inst, hd, caps, ce, h1, h2, hg, hmo, hlo, hk⟩ := h
  exact ⟨inst, hd, caps, ce, h1, h2, hg, hmo, hlo, fun hf c hc => by
    obtain ⟨l, hl, hkl, hm⟩ := hk hf c hc
    exact ⟨l, hl, hkl, fun m hm' => hm m (hs hm')⟩⟩

theorem serves_inst {σ : Store} {s : Sig} {i : Nat} (h : Serves p C σ s i) :
    ∃ inst, σ.insts[i]? = some inst :=
  match h with
  | .root h1 _ _ _ _ _ => ⟨_, h1⟩
  | .user h1 _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, h1⟩

theorem inst_below {σ : Store} {i c : Nat} (hc : c < i) (h : ∃ inst, σ.insts[i]? = some inst) :
    ∃ inst, σ.insts[c]? = some inst := by
  obtain ⟨inst, h⟩ := h
  have := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨σ.insts[c], List.getElem?_eq_getElem (by omega)⟩

theorem abAt_mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (h : AbAt σ i op) : AbAt σ' i op := by
  obtain ⟨inst, h1, h2⟩ := h
  obtain ⟨inst', h1', e, -⟩ := hi _ _ h1
  exact ⟨inst', h1', by rw [e]; exact h2⟩

theorem abAt_back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : AbAt σ' i op) : AbAt σ i op := by
  obtain ⟨inst0, h0⟩ := hx
  obtain ⟨inst, h1, h2⟩ := h
  obtain ⟨inst', h1', e, -⟩ := hi _ _ h0
  rw [h1] at h1'; cases h1'
  exact ⟨inst0, h0, by rw [← e]; exact h2⟩

theorem canAb_mono {σ σ' : Store} (hi : InstsLe σ σ') {s : Sig} {O : List String} {i : Nat}
    (h : CanAb σ s O i) : CanAb σ' s O i := by
  obtain ⟨op, k, h1, h2, h3, h4⟩ := h
  exact ⟨op, k, h1, h2, abAt_mono hi h3, h4⟩

theorem canAb_back {σ σ' : Store} (hi : InstsLe σ σ') {s : Sig} {O : List String} {i : Nat}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : CanAb σ' s O i) : CanAb σ s O i := by
  obtain ⟨op, k, h1, h2, h3, h4⟩ := h
  exact ⟨op, k, h1, h2, abAt_back hi hx h3, h4⟩

/-- More ops can abort. -/
theorem CanAb.sub {σ : Store} {s : Sig} {O O' : List String} {i : Nat} (h : CanAb σ s O i)
    (hs : ∀ o ∈ O, o ∈ O') : CanAb σ s O' i := by
  obtain ⟨op, k, h1, h2, h3, h4⟩ := h
  exact ⟨op, k, h1, h2, h3, hs op h4⟩

/-- Unwinds by more ops end wherever those by fewer do: only the ops `i` runs at an aborting kind
matter. -/
theorem Tgt.sub {σ : Store} {i t : Nat} {O : List String} (h : Tgt σ i O t) {O' : List String}
    (hs : ∀ o ∈ O, AbAt σ i o → o ∈ O') : Tgt σ i O' t := by
  cases h with
  | refl => exact .refl _ _
  | esc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .esc h1 h2 h3 (hs _ h4 h5) h5 h6 h7 h8 h9 h10 h11

/-- An unwind by ops `O` ends at `i` or where one of them, run at an aborting kind, alone leads. -/
theorem Tgt.single {σ : Store} {i t : Nat} {O : List String} (h : Tgt σ i O t) :
    t = i ∨ ∃ o ∈ O, AbAt σ i o ∧ Tgt σ i [o] t := by
  cases h with
  | refl => exact .inl rfl
  | esc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .inr ⟨_, h4, h5, .esc h1 h2 h3 (List.mem_singleton_self _) h5 h6 h7 h8 h9 h10 h11⟩

theorem tgt_mono {σ σ' : Store} (hi : InstsLe σ σ') {i t : Nat} {O : List String}
    (h : Tgt σ i O t) : Tgt σ' i O t := by
  induction h with
  | refl i O => exact .refl i O
  | esc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    obtain ⟨inst', h1', e, ep⟩ := hi _ _ h1
    exact .esc h1' (e.trans h2) (ep.trans h3) h4 (abAt_mono hi h5) h6 h7 h8 (canAb_mono hi h9) h10 ih

/-- Unwind targets read only instances older than `i`, so a later store gives none new. -/
theorem tgt_back {σ σ' : Store} (hi : InstsLe σ σ') {i t : Nat} {O : List String}
    (h : Tgt σ' i O t) : (∃ inst, σ.insts[i]? = some inst) → Tgt σ i O t := by
  induction h with
  | refl i O => exact fun _ => .refl i O
  | esc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    rintro ⟨inst0, h0⟩
    obtain ⟨inst', h1', e, ep⟩ := hi _ _ h0
    rw [h1] at h1'
    cases h1'
    have hc := inst_below h10 ⟨_, h0⟩
    exact .esc h0 (e.symm.trans h2) (ep.symm.trans h3) h4 (abAt_back hi ⟨_, h0⟩ h5) h6 h7 h8
      (canAb_back hi hc h9) h10 (ih hc)

theorem escVia_back {σ σ' : Store} (hi : InstsLe σ σ')
    {Q : HandlerDecl → HCert → Nat → List String → Prop} {i t : Nat}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : EscVia σ' Q i t) : EscVia σ Q i t := by
  obtain ⟨inst, hd, ids, ce, j, c, s, O', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨inst0, h0⟩ := hx
  obtain ⟨inst', h1', e, ep⟩ := hi _ _ h0
  rw [h1] at h1'
  cases h1'
  have hc := inst_below h8 ⟨_, h0⟩
  exact ⟨inst0, hd, ids, ce, j, c, s, O', h0, e.symm.trans h2, ep.symm.trans h3, h4, h5, h6,
    canAb_back hi hc h7, h8, tgt_back hi h9 hc⟩

theorem lookup_cap_mem : ∀ {env : Env} {n : String} {i : Nat},
    lookup env n = some (.cap i) → i ∈ envCaps env
  | [], _, _, h => by simp [lookup] at h
  | (y, b) :: env, n, i, h => by
    simp only [lookup, List.find?_cons] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [envCaps]
    · have := lookup_cap_mem (env := env) (n := n) h
      cases b <;> simp [envCaps, this]

theorem tgtOf_back {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env}
    (he : ∀ i ∈ envCaps env, ∃ inst, σ.insts[i]? = some inst) {n : String} {O : List String}
    {t : Nat} (h : TgtOf σ' Γ env n O t) : TgtOf σ Γ env n O t := by
  rcases h with ⟨i, s, h1, h2, h3, h4⟩ | h
  · have hx := he i (lookup_cap_mem h1)
    exact .inl ⟨i, s, h1, h2, canAb_back hi hx h3, tgt_back hi h4 hx⟩
  · exact .inr h

theorem thenTgt_back {σ σ' : Store} (hi : InstsLe σ σ') {th : Then} {ts : List Ty} {R : Ty}
    (hth : ThenTy p C σ th ts R) {t : Nat} (h : ThenTgt p C σ' th t) :
    ThenTgt p C σ th t := by
  cases th with
  | fn fd ids =>
    simp only [ThenTgt, ThenTy] at h hth ⊢
    obtain ⟨j, b, c, o, h1, h2, h3, h4⟩ := h
    obtain ⟨-, -, -, hids, hsl, hserv⟩ := hth
    have hj : j < (fnSigs p C fd).length := by
      rw [hsl, ← hids]; exact (List.getElem?_eq_some_iff.mp h2).1
    have hx := serves_inst (hserv j _ c (List.getElem?_eq_getElem hj) h2)
    exact ⟨j, b, c, o, h1, h2, canAb_back hi hx h3, tgt_back hi h4 hx⟩
  | perform i op =>
    simp only [ThenTgt, ThenTy] at h hth ⊢
    obtain ⟨s, k, od, h1, -⟩ := hth
    exact ⟨abAt_back hi (serves_inst h1) h.1, tgt_back hi h.2 (serves_inst h1)⟩
  | _ => simp [ThenTgt] at h

theorem valOK_mono {σ σ' : Store} (hi : InstsLe σ σ') {env : Env} {r : Arr}
    (h : ValOK p C σ env r) : ValOK p C σ' env r :=
  fun hv i hl => withInst_mono hi (fun _ _ x => x) (h hv i hl)

theorem payOK_mono {σ σ' : Store} (hi : InstsLe σ σ') (ho : ObjsLe σ σ') {u : Unwind}
    (h : PayOK p C σ u) : PayOK p C σ' u := by
  unfold PayOK at h ⊢
  cases hp : u.payload with
  | abort v =>
    simp only [hp] at h ⊢
    exact withInst_mono hi (fun _ _ x => ⟨vty_mono ho x.1, x.2⟩) h
  | raise op as =>
    simp only [hp] at h ⊢
    rcases h with ⟨inst, e, h1, h2⟩ | h
    · obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
      exact .inl ⟨inst', e, h1', e'.trans h2⟩
    · exact .inr (withInst_mono hi (fun _ _ ⟨cl, a, b, c, d⟩ =>
        ⟨cl, a, b, c, fun j q v x y => vty_mono ho (d j q v x y)⟩) h)
  | cancel =>
    simp only [hp] at h ⊢
    exact withInst_mono hi (fun _ _ x => x) h

/-- An abort path survives a later store and a weaker unwind typing. -/
theorem abOKw_mono {σ σ' : Store} (hi : InstsLe σ σ') {U U' : Nat → Ctx → Prop}
    (hU : ∀ t Γa, U t Γa → U' t Γa) {A : List Arr} {Γ : Ctx} {env : Env}
    (h : AbOKw p C σ U A Γ env) : AbOKw p C σ' U' A Γ env := by
  refine ⟨fun i hm => ?_, fun r hr => ⟨valOK_mono hi (h.2 r hr).1, fun Γa h1 h2 h3 t ht => ?_⟩⟩
  · obtain ⟨inst, h1⟩ := h.1 i hm
    obtain ⟨inst', h1', -⟩ := hi _ _ h1
    exact ⟨inst', h1'⟩
  · exact hU t Γa ((h.2 r hr).2 Γa h1 h2 h3 t (tgtOf_back hi h.1 ht))

/-- A `with`'s rest survives a later store and a weaker unwind typing. -/
theorem WithK.mono {σ σ' : Store} (hi : InstsLe σ σ') {U U' : Nat → Ctx → Prop}
    (hU : ∀ t Γa, U t Γa → U' t Γa) {Γf : Ctx} {env : Env} {h : HandlerDecl} {c : String}
    {ids : List Nat} {body : Expr} {ab2 : Bool} {Γk : Ctx} {T2 : Ty} {os2 : List Node}
    (hw : WithK p C σ U Γf env h c ids body ab2 Γk T2 os2) :
    WithK p C σ' U' Γf env h c ids body ab2 Γk T2 os2 := by
  obtain ⟨caps, sigs, ce, ow, h1, h2, h3, h4, h5, h6, hso, ha, h7, h8, h9, h10⟩ := hw
  exact ⟨caps, sigs, ce, ow, h1, h2, h3, h4, h5, h6, hso, ha, h7, h8, abOKw_mono hi hU h9, h10⟩

/-- What operands are for survives a later store (in which the old store's targets are the
only ones, `ThenTy`) and a weaker unwind typing. -/
theorem ThenK.mono {σ σ' : Store} (hi : InstsLe σ σ') {U U' : Nat → Ctx → Prop}
    (hU : ∀ t Γa, U t Γa → U' t Γa) {th : Then} {ts : List Ty} {R : Ty}
    (hth : ThenTy p C σ th ts R) {Γf : Ctx} {env : Env} {ab2 : Bool} {Γk : Ctx} {T2 : Ty}
    {os2 aos : List Node} (h : ThenK p C σ U th Γf env R ab2 Γk T2 os2 aos) :
    ThenK p C σ' U' th Γf env R ab2 Γk T2 os2 aos := by
  cases th with
  | with_ => exact WithK.mono hi hU h
  | _ =>
    obtain ⟨Γu, hle, hkill, hab, hR⟩ := h
    exact ⟨Γu, hle, hkill, fun t ht => hU t Γu (hab t (thenTgt_back hi hth ht)), hR⟩

/-- The same in one store. -/
theorem ThenK.imp {σ : Store} {U U' : Nat → Ctx → Prop} (hU : ∀ t Γa, U t Γa → U' t Γa)
    {th : Then} {Γf : Ctx} {env : Env} {R : Ty} {ab2 : Bool} {Γk : Ctx} {T2 : Ty}
    {os2 aos : List Node} (h : ThenK p C σ U th Γf env R ab2 Γk T2 os2 aos) :
    ThenK p C σ U' th Γf env R ab2 Γk T2 os2 aos := by
  cases th with
  | with_ => exact WithK.mono (InstsLe.refl σ) hU h
  | _ =>
    obtain ⟨Γu, hle, hkill, hab, hR⟩ := h
    exact ⟨Γu, hle, hkill, fun t ht => hU t Γu (hab t ht), hR⟩

theorem Ctx.GLe.find_cap : ∀ {Γ Δ : Ctx} {n : String} {s : Sig}, Ctx.GLe p Γ Δ →
    Γ.find n = some (.cap s) → Δ.find n = some (.cap s)
  | [], [], _, _, _, h => h
  | (x, a) :: Γ, (y, b) :: Δ, n, s, ⟨hxy, hab, hg⟩, h => by
    subst hxy
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h
      cases b <;> simp only [Entry.GLe] at hab
      subst hab; simp_all
    · simp_all [Ctx.GLe.find_cap hg h]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem Ctx.GLe.find_cap_rev : ∀ {Γ Δ : Ctx} {n : String} {s : Sig}, Ctx.GLe p Γ Δ →
    Δ.find n = some (.cap s) → Γ.find n = some (.cap s)
  | [], [], _, _, _, h => h
  | (x, a) :: Γ, (y, b) :: Δ, n, s, ⟨hxy, hab, hg⟩, h => by
    subst hxy
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h
      cases a <;> simp only [Entry.GLe] at hab
      subst hab; simp_all
    · simp_all [Ctx.GLe.find_cap_rev hg h]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem Entry.hold_cap {e : Entry} {s : Sig} (h : e.hold = .cap s) : e = .cap s := by
  cases e with
  | loc t o => cases o <;> simp [Entry.hold] at h
  | _ => simp only [Entry.hold] at h; first | exact h | cases h

theorem Ctx.find_hold_cap {H : List String} : ∀ {Γ : Ctx} {n : String} {s : Sig},
    (Γ.hold H).find n = some (.cap s) → Γ.find n = some (.cap s)
  | [], _, _, h => h
  | (y, e) :: Γ, n, s, h => by
    have h' : Ctx.find ((y, if H.contains y then e.hold else e) :: Ctx.hold Γ H) n =
        some (.cap s) := h
    simp only [Ctx.find] at h' ⊢
    split at h'
    · rename_i hy
      simp only [hy, ite_true, Option.some.injEq] at h' ⊢
      split at h'
      · exact Entry.hold_cap h'
      · exact h'
    · rename_i hy
      simp only [hy, Bool.false_eq_true, ite_false]
      exact Ctx.find_hold_cap h'

theorem Ctx.capSig_cons (y : String) (e : Entry) (Γ : Ctx) (n : String) :
    Ctx.capSig ((y, e) :: Γ) n = if y == n then
      (match e with | .cap s => some s | .inst ie => some ie.sig | _ => none) else Ctx.capSig Γ n := by
  unfold Ctx.capSig
  simp only [Ctx.find]
  cases y == n
  · rfl
  · cases e <;> rfl

/-- The abort order keeps every capability and capability instance. -/
theorem Ctx.GLe.capSig : ∀ {Γ Δ : Ctx} (n : String), Ctx.GLe p Γ Δ → Ctx.capSig Γ n = Ctx.capSig Δ n
  | [], [], _, _ => rfl
  | (x, a) :: Γ, (y, b) :: Δ, n, ⟨hxy, hab, hg⟩ => by
    subst hxy
    rw [Ctx.capSig_cons, Ctx.capSig_cons, Ctx.GLe.capSig n hg]
    split
    · cases a <;> cases b <;> simp only [Entry.GLe] at hab <;> first | rfl | (subst hab; rfl) | skip
    · rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id

theorem Ctx.capSig_hold (H : List String) :
    ∀ (Γ : Ctx) (n : String), Ctx.capSig (Γ.hold H) n = Ctx.capSig Γ n
  | [], _ => rfl
  | (y, e) :: Γ, n => by
    have h' : Ctx.hold ((y, e) :: Γ) H = (y, if H.contains y then e.hold else e) :: Ctx.hold Γ H := rfl
    rw [h', Ctx.capSig_cons, Ctx.capSig_cons, Ctx.capSig_hold H Γ n]
    cases y == n
    · rfl
    · cases H.contains y
      · rfl
      · cases e with
        | loc t o => cases o <;> rfl
        | _ => rfl

theorem tgtOf_hold {σ : Store} {H : List String} {Γ : Ctx} {env : Env} {n : String}
    {O : List String} {t : Nat} (h : TgtOf σ (Γ.hold H) env n O t) : TgtOf σ Γ env n O t := by
  rcases h with ⟨i, s, h1, h2, h3⟩ | h
  · exact .inl ⟨i, s, h1, by rw [← Ctx.capSig_hold H]; exact h2, h3⟩
  · exact .inr h

theorem tgtOf_gle {σ : Store} {Γ Γ' : Ctx} {env : Env} {n : String} {O : List String} {t : Nat}
    (hg : Ctx.GLe p Γ' Γ) (h : TgtOf σ Γ' env n O t) : TgtOf σ Γ env n O t := by
  rcases h with ⟨i, s, h1, h2, h3⟩ | h
  · exact .inl ⟨i, s, h1, by rw [← hg.capSig n]; exact h2, h3⟩
  · exact .inr h

/-- Code that starts below `Γ` aborts only to contexts below `Γ`. -/
theorem abOKw_gle {σ : Store} {U : Nat → Ctx → Prop} {A : List Arr} {Γ Γ' : Ctx} {env : Env}
    (hg : Ctx.GLe p Γ' Γ) (h : AbOKw p C σ U A Γ env) : AbOKw p C σ U A Γ' env :=
  ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun Γa h1 h2 h3 t ht =>
    (h.2 r hr).2 Γa (Ctx.GLe.trans h1 hg) h2 h3 t (tgtOf_gle hg ht)⟩⟩

/-- Frozen-referent (decision 6510): the writes `σ'` logs past `σ`'s lie in no cell `S` names, and
those of handler state in fields `F` names, so a borrow of storage in those cells, or of a field
`F` does not name, that was calm stays calm. A write of handler state (`self.f = e`, logged since
decision 7842) is in `F`: the step that makes it kills the borrows it meets (`Ctx.writtenField`),
and the live borrows below it hold no state of its footprint (`LiveOff`, from `Avoid`). -/
def WritesOffE (S : Nat → Prop) (F : Nat → String → Prop) (σ σ' : Store) : Prop :=
  ∃ ws, σ'.writes = ws ++ σ.writes ∧
    ∀ l ∈ ws, (∀ c, l.root = .cell c → ¬ S c) ∧ ∀ i f, l.root = .field i f → F i f

/-- `WritesOffE` logging no write of handler state. -/
abbrev WritesOff (S : Nat → Prop) (σ σ' : Store) : Prop := WritesOffE S (fun _ _ => False) σ σ'

/-- A store change that leaves the cells satisfying `S` alone. Every transition of the machine is
one for the cells of the code below the running activation; and every one keeps every cell, only
ever removing a value from it, never undoes an object's destruction or leak, keeps the
continuations, and leaves the cells holding them alone; it writes none of those cells
(`WritesOff`). -/
structure StoreAgree (S : Nat → Prop) (σ σ' : Store) : Prop where
  cells : ∀ c, S c → σ'.cells[c]? = σ.cells[c]?
  objs : ObjsLe σ σ'
  insts : InstsLe σ σ'
  vals : ∀ (c : Nat) (cell : Cell), σ.cells[c]? = some cell →
    ∃ cell' : Cell, σ'.cells[c]? = some cell' ∧ (cell'.val = cell.val ∨ cell'.val = none)
  flags : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧
    (ob.destroyed = true → ob'.destroyed = true) ∧ (ob.leaked = true → ob'.leaked = true)
  conts : σ'.conts = σ.conts
  contc : ∀ (c : Nat) (cell : Cell) (k : Nat), σ.cells[c]? = some cell →
    cell.val = some (.cont k) → k < σ.conts.length → σ'.cells[c]? = some cell
  holds : ∀ (c : Nat) (cell' : Cell) (k : Nat), σ'.cells[c]? = some cell' →
    cell'.val = some (.cont k) → ∃ cell : Cell, σ.cells[c]? = some cell ∧ cell.val = cell'.val
  /-- The hops recorded for a watermark whose cells below are left alone: none is added (what a
  callee's call arm roots in its caller stays rooted), and while the watermark is below the cell
  count none is removed (what a chain through them is stays one) (5c-res). -/
  hops : ∀ x, (∀ c, c < x → S c) → (∀ c u, σ'.gh.hops x c u → σ.gh.hops x c u) ∧
    (x < σ.cells.length → ∀ c u, σ.gh.hops x c u → σ'.gh.hops x c u)
  writes : WritesOff S σ σ'

/-- The cells only grow. -/
theorem StoreAgree.length {S : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ') :
    σ.cells.length ≤ σ'.cells.length := by
  cases hl : σ.cells.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨cell', h', -⟩ := h.vals n (σ.cells[n]'(by omega)) (List.getElem?_eq_getElem _)
    exact (List.getElem?_eq_some_iff.mp h').1

/-- A watermark's hops only grow as the store does (5c-res). -/
theorem StoreAgree.hops_grow {S : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ') {x : Nat}
    (hx : ∀ c, c < x → S c) : ∀ c u, σ.hops x c u → σ'.hops x c u := fun c u ⟨hl, hh⟩ =>
  ⟨Nat.lt_of_lt_of_le hl h.length, (h.hops x hx).2 hl c u hh⟩

/-- A store with at least the cells and the same ghost hops has at least the hops. -/
theorem hops_grow_of {σ σ' : Store} (ho : ObjsLe σ σ') (hg : σ'.gh.hops = σ.gh.hops := by rfl)
    {x : Nat} : ∀ c u, σ.hops x c u → σ'.hops x c u := fun _ _ ⟨hl, hh⟩ =>
  ⟨Nat.lt_of_lt_of_le hl ho.cells, by rw [hg]; exact hh⟩

theorem WritesOff.refl (S : Nat → Prop) (σ : Store) : WritesOff S σ σ :=
  ⟨[], rfl, fun _ h => nomatch h⟩

theorem WritesOffE.trans {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' σ'' : Store}
    (h1 : WritesOffE S F σ σ') (h2 : WritesOffE S F σ' σ'') : WritesOffE S F σ σ'' := by
  obtain ⟨ws1, e1, h1⟩ := h1
  obtain ⟨ws2, e2, h2⟩ := h2
  refine ⟨ws2 ++ ws1, by rw [e2, e1, List.append_assoc], fun l hl => ?_⟩
  rcases List.mem_append.mp hl with hl | hl
  · exact h2 l hl
  · exact h1 l hl

theorem WritesOffE.weaken {S S' : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (h : WritesOffE S F σ σ') (hs : ∀ c, S' c → S c) : WritesOffE S' F σ σ' :=
  let ⟨ws, e, h⟩ := h
  ⟨ws, e, fun l hl => ⟨fun c hc hs' => (h l hl).1 c hc (hs c hs'), (h l hl).2⟩⟩

/-- A wider field footprint. -/
theorem WritesOffE.widen {S : Nat → Prop} {F F' : Nat → String → Prop} {σ σ' : Store}
    (h : WritesOffE S F σ σ') (hf : ∀ i f, F i f → F' i f) : WritesOffE S F' σ σ' :=
  let ⟨ws, e, h⟩ := h
  ⟨ws, e, fun l hl => ⟨(h l hl).1, fun i f hr => hf i f ((h l hl).2 i f hr)⟩⟩

/-- Structurally equal places have one root. -/
theorem Loc.root_of_eqb : ∀ {a b : Loc}, a.eqb b = true → a.root = b.root
  | .cell c, .cell d, h => by simp only [Loc.eqb, beq_iff_eq] at h; subst h; rfl
  | .field i f, .field j g, h => by
    simp only [Loc.eqb, Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .obj o, .obj q, h => by simp only [Loc.eqb, beq_iff_eq] at h; subst h; rfl
  | .box o, .box q, h => by simp only [Loc.eqb, beq_iff_eq] at h; subst h; rfl
  | .payload a _ _, .payload b _ _, h => by
    simp only [Loc.eqb, Bool.and_eq_true] at h; exact Loc.root_of_eqb (a := a) (b := b) h.1.1
  | .member a _, .member b _, h => by
    simp only [Loc.eqb, Bool.and_eq_true] at h; exact Loc.root_of_eqb (a := a) (b := b) h.1
  | .cell _, .field .., h | .cell _, .obj _, h | .cell _, .payload .., h | .cell _, .member .., h
  | .cell _, .box _, h | .field .., .cell _, h | .field .., .obj _, h | .field .., .payload .., h
  | .field .., .member .., h | .field .., .box _, h | .obj _, .cell _, h | .obj _, .field .., h
  | .obj _, .payload .., h | .obj _, .member .., h | .obj _, .box _, h | .payload .., .cell _, h
  | .payload .., .field .., h | .payload .., .obj _, h | .payload .., .member .., h
  | .payload .., .box _, h | .member .., .cell _, h | .member .., .field .., h
  | .member .., .obj _, h | .member .., .payload .., h | .member .., .box _, h
  | .box _, .cell _, h | .box _, .field .., h | .box _, .obj _, h | .box _, .payload .., h
  | .box _, .member .., h => by simp [Loc.eqb] at h

/-- Places that meet have one root (frozen-referent: a write meets only places of its root). -/
theorem Loc.root_of_within : ∀ {a b : Loc}, a.within b = true → a.root = b.root
  | .payload a _ _, b, h => by
    unfold Loc.within at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Loc.root_of_eqb h
    · exact Loc.root_of_within (a := a) (b := b) h
  | .member a _, b, h => by
    unfold Loc.within at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Loc.root_of_eqb h
    · exact Loc.root_of_within (a := a) (b := b) h
  | .cell _, b, h | .field .., b, h | .obj _, b, h | .box _, b, h => by
    unfold Loc.within at h
    simp only [Bool.or_false] at h
    exact Loc.root_of_eqb h

/-- The writes logged after stamp `ep` past `σ`'s log are new ones or `σ`'s after `ep`. -/
theorem writesAfter_mem_append {ws ws' : List Loc} {ep : Nat} {x : Loc}
    (h : x ∈ writesAfter (ws ++ ws') ep) : x ∈ ws ∨ x ∈ writesAfter ws' ep := by
  unfold writesAfter at h
  rw [List.take_append] at h
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_of_mem_take h)
  · refine .inr ?_
    have e : (ws ++ ws').length - ep - ws.length = ws'.length - ep := by
      simp only [List.length_append]; omega
    rwa [e] at h

/-- Writes logged past `σ` rooted away from `l` keep `l` calm since any stamp it was calm since. -/
theorem calm_of_roots {σ σ' : Store} {ws : List Loc} {e : Nat} {l : Loc}
    (hwr : σ'.writes = ws ++ σ.writes) (hws : ∀ x ∈ ws, x.root ≠ l.root)
    (h : Calm σ.writes e l) : Calm σ'.writes e l := by
  intro x hx
  rw [hwr] at hx
  rcases writesAfter_mem_append hx with hx | hx
  · have hxr := hws x hx
    exact ⟨Bool.eq_false_iff.mpr fun h' => hxr (Loc.root_of_within h').symm,
      Bool.eq_false_iff.mpr fun h' => hxr (Loc.root_of_within h')⟩
  · exact h x hx

/-- A place rooted in a cell no new write is in stays calm. -/
theorem calm_of_writesOff {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (hwr : WritesOffE S F σ σ') {ep c : Nat} {l : Loc}
    (hr : l.root = .cell c) (hs : S c) (h : Calm σ.writes ep l) : Calm σ'.writes ep l := by
  obtain ⟨ws, e, hws⟩ := hwr
  exact calm_of_roots e (fun x hx h' => (hws x hx).1 c (h'.trans hr) hs) h

/-- A place rooted in a field no new write of handler state is of stays calm. -/
theorem calm_of_writesOff_field {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (hwr : WritesOffE S F σ σ') {ep i : Nat} {f : String} {l : Loc}
    (hr : l.root = .field i f) (hn : ¬ F i f) (h : Calm σ.writes ep l) : Calm σ'.writes ep l := by
  obtain ⟨ws, e, hws⟩ := hwr
  exact calm_of_roots e (fun x hx h' => hn ((hws x hx).2 i f (h'.trans hr))) h

/-- A place rooted in a cell holds what it held where the cell is the same. -/
theorem locHolds_root_cells {σ σ' : Store} {c : Nat} (hc : σ'.cells[c]? = σ.cells[c]?) :
    ∀ {l : Loc} {v : Value}, l.root = .cell c → (LocHolds σ' l v ↔ LocHolds σ l v)
  | .cell d, v, hr => by
    simp only [Loc.root, Loc.cell.injEq] at hr; subst hr; simp only [LocHolds, hc]
  | .payload b x j, v, hr => by
    simp only [LocHolds]
    have ih := fun v => locHolds_root_cells hc (l := b) (v := v) hr
    simp only [ih]
  | .member b f, v, hr => by
    simp only [LocHolds]
    have ih := fun v => locHolds_root_cells hc (l := b) (v := v) hr
    simp only [ih]
  | .field .., _, hr => by simp [Loc.root] at hr
  | .obj _, _, _ => Iff.rfl
  | .box _, _, _ => Iff.rfl

/-- What `FrozenOK`'s field clause (decision 7842) needs of a store change `σ → σ'` for `v`: an
instance whose state `v` borrows that is exclusive in `σ'` was so in `σ`, and keeps its clause-entry
count. -/
def FzKeep (σ σ' : Store) (v : Value) : Prop :=
  ∀ l ep i f, v = .ref l ep false → l.root = .field i f → Excl σ' i →
    Excl σ i ∧ ∀ inst, σ.insts[i]? = some inst →
      ∃ inst', σ'.insts[i]? = some inst' ∧ inst'.entries = inst.entries

theorem FzKeep.of_insts {σ σ' : Store} {v : Value} (h : σ'.insts = σ.insts) : FzKeep σ σ' v :=
  fun _ _ i _ _ _ hx => ⟨by unfold Excl at hx ⊢; rw [h] at hx; exact hx,
    fun inst hi => ⟨inst, by rw [h]; exact hi, rfl⟩⟩

/-- A value borrowing no handler state keeps `FrozenOK`'s field clause vacuously. -/
theorem FzKeep.of_noField {σ σ' : Store} {v : Value}
    (h : ∀ l ep wr, v = .ref l ep wr → ∀ i f, l.root ≠ .field i f) : FzKeep σ σ' v :=
  fun l ep i f hv hr _ => absurd hr (h l ep false hv i f)

/-- What `FrozenOK`'s field clause asks of `σ'` for `v` it asked of `σ` (`FzKeep`). -/
theorem FzKeep.field {σ σ' : Store} {v : Value} (hz : FzKeep σ σ' v) {l : Loc} {ep : Access}
    {i : Nat} {f : String} (hv : v = .ref l ep false) (hr : l.root = .field i f) (hx' : Excl σ' i)
    (he' : ∃ inst, σ'.insts[i]? = some inst ∧ inst.entries = ep.seen) :
    Excl σ i ∧ ∃ inst, σ.insts[i]? = some inst ∧ inst.entries = ep.seen := by
  obtain ⟨inst', hi', he'⟩ := he'
  obtain ⟨hx, hkp⟩ := hz l ep i f hv hr hx'
  obtain ⟨inst, hd, caps, hi, hkd, hsh⟩ := hx
  obtain ⟨inst'', hi'', he''⟩ := hkp inst hi
  rw [hi'] at hi''; cases hi''
  exact ⟨⟨inst, hd, caps, hi, hkd, hsh⟩, inst, hi, he''.symm.trans he'⟩

/-- A borrow is calm where its referent is rooted in a cell no new write is in and that holds
what it held (frozen-referent: `ValExt` roots a shared borrow so), or in the state of an instance
that keeps its kind and clause-entry count (`FzKeep`) in a field no new write is of (`hF`). -/
theorem frozenOK_mono {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store} {v : Value}
    (hwr : WritesOffE S F σ σ')
    (hk : ∀ l ep, v = .ref l ep false → ep.freezes → (∀ i f, l.root ≠ .field i f) →
      ∃ c, l.root = .cell c ∧ S c ∧ σ'.cells[c]? = σ.cells[c]?)
    (hz : FzKeep σ σ' v)
    (hF : ∀ l ep i f, v = .ref l ep false → l.root = .field i f → Excl σ i → ¬ F i f)
    (h : FrozenOK σ v) : FrozenOK σ' v :=
  ⟨h.1, fun l ep hv he hf => by
    obtain ⟨c, hr, hs, hc⟩ := hk l ep hv he hf
    obtain ⟨h1, h2⟩ := h.2.1 l ep hv he hf
    exact ⟨calm_of_writesOff hwr hr hs h1, fun u hu => h2 u ((locHolds_root_cells hc hr).mp hu)⟩,
  fun l ep i f hv hr hp hx' he' => by
    obtain ⟨hx, he⟩ := hz.field hv hr hx' he'
    exact calm_of_writesOff_field hwr hr (hF l ep i f hv hr hx) (h.2.2 l ep i f hv hr hp hx he)⟩

/-- `frozenOK_mono` of a borrow of a place rooted in a kept cell. -/
theorem frozenOK_mono_ref {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store} {l : Loc}
    {ep : Access} {c : Nat} {wr : Bool}
    (hwr : WritesOffE S F σ σ') (hr : l.root = .cell c) (hs : S c)
    (hc : σ'.cells[c]? = σ.cells[c]?) (h : FrozenOK σ (.ref l ep wr)) :
    FrozenOK σ' (.ref l ep wr) :=
  frozenOK_mono hwr (fun _ _ hv _ _ => by cases hv; exact ⟨c, hr, hs, hc⟩)
    (FzKeep.of_noField fun _ _ _ hv i f => by cases hv; rw [hr]; exact fun h => by cases h)
    (fun _ _ _ _ hv hr' _ => by cases hv; rw [hr] at hr'; cases hr') h

/-- A borrow made past a handle is calm in any store. -/
theorem frozenOK_atFree {σ : Store} {l : Loc} :
    FrozenOK σ (.ref l { epoch := 0, past := .handle } false) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h hne => (by cases h; rcases hne with h | h <;> cases h),
    fun _ _ _ _ h _ hp => by cases h; obtain ⟨_, hp⟩ := hp; cases hp⟩

theorem StoreAgree.refl (S : Nat → Prop) (σ : Store) : StoreAgree S σ σ :=
  ⟨fun _ _ => rfl, ObjsLe.refl σ, InstsLe.refl σ, fun _ cell h => ⟨cell, h, .inl rfl⟩,
    fun _ ob h => ⟨ob, h, id, id⟩, rfl, fun _ _ _ h _ _ => h, fun _ cell _ h _ => ⟨cell, h, rfl⟩,
    fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, .refl S σ⟩

theorem StoreAgree.trans {S : Nat → Prop} {σ σ' σ'' : Store} (h1 : StoreAgree S σ σ')
    (h2 : StoreAgree S σ' σ'') : StoreAgree S σ σ'' := by
  refine ⟨fun c hc => (h2.cells c hc).trans (h1.cells c hc), h1.objs.trans h2.objs,
    h1.insts.trans h2.insts, fun c cell h => ?_, fun o ob h => ?_, h2.conts.trans h1.conts,
    fun c cell k h hv hk => h2.contc c cell k (h1.contc c cell k h hv hk) hv
      (by rw [h1.conts]; exact hk), fun c cell' k h hv => ?_,
    fun x hx => ⟨fun c u h => (h1.hops x hx).1 c u ((h2.hops x hx).1 c u h),
      fun hl c u h => (h2.hops x hx).2 (Nat.lt_of_lt_of_le hl h1.length) c u
        ((h1.hops x hx).2 hl c u h)⟩, h1.writes.trans h2.writes⟩
  · obtain ⟨c1, e1, v1⟩ := h1.vals c cell h
    obtain ⟨c2, e2, v2⟩ := h2.vals c c1 e1
    refine ⟨c2, e2, ?_⟩
    rcases v2 with v2 | v2
    · rw [v2]; exact v1
    · exact .inr v2
  · obtain ⟨o1, e1, d1, l1⟩ := h1.flags o ob h
    obtain ⟨o2, e2, d2, l2⟩ := h2.flags o o1 e1
    exact ⟨o2, e2, fun h => d2 (d1 h), fun h => l2 (l1 h)⟩
  · obtain ⟨c1, e1, v1⟩ := h2.holds c cell' k h hv
    obtain ⟨c0, e0, v0⟩ := h1.holds c c1 k e1 (v1.trans hv)
    exact ⟨c0, e0, v0.trans v1⟩

theorem StoreAgree.weaken {S S' : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ')
    (hs : ∀ c, S' c → S c) : StoreAgree S' σ σ' :=
  ⟨fun c hc => h.cells c (hs c hc), h.objs, h.insts, h.vals, h.flags, h.conts, h.contc, h.holds,
    fun x hx => h.hops x fun c hc => hs c (hx c hc), h.writes.weaken hs⟩

/-- A change that also records hops `R` at watermark `L`, where it covers `L` only if they are what
was there for the cells it keeps (5c-res: a call at a watermark no realization below reads). -/
theorem StoreAgree.setHops {S : Nat → Prop} {σ : Store} {cells : List Cell} {objs : List Obj}
    {insts : List Inst} {g : Ghost} {conts : List Cont} {writes : List Loc} {acts : List Act}
    {par wv : List Nat}
    (h : StoreAgree S σ ⟨cells, objs, insts, g, conts, writes, acts, par, wv⟩) (L : Nat)
    (R : Loc → Ty → Prop)
    (hR : (∀ c, c < L → S c) → (∀ c u, R c u → σ.gh.hops L c u) ∧
      (L < σ.cells.length → ∀ c u, σ.gh.hops L c u → R c u)) :
    StoreAgree S σ ⟨cells, objs, insts, g.setHops L R, conts, writes, acts, par, wv⟩ := by
  refine ⟨h.cells, ⟨h.objs.ty, h.objs.cells, h.objs.insts⟩, fun i inst hi => h.insts i inst hi,
    h.vals, h.flags, h.conts, h.contc, h.holds, fun x hx => ?_, h.writes⟩
  by_cases hxL : x = L
  · subst hxL
    simp only [Ghost.setHops]
    exact hR hx
  · simp only [Ghost.setHops, ite_eq_right hxL]
    exact h.hops x hx

/-- The same change, seen from a continuation's store: the continuations created later are not
visible on either side. -/
theorem StoreAgree.trunc {S : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ') (c : Nat) :
    StoreAgree S (σ.trunc c) (σ'.trunc c) :=
  ⟨h.cells, ⟨h.objs.ty, h.objs.cells, h.objs.insts⟩, h.insts, h.vals, h.flags,
    by simp [Store.trunc, h.conts],
    fun x cell k hx hv hk => h.contc x cell k hx hv (by
      simp only [Store.trunc, List.length_take] at hk; omega), h.holds, h.hops, h.writes⟩

/-- Instance `inst`'s present field values are of their handler's declared types. -/
def FieldsTy (p : Program) (σ : Store) (inst : Inst) : Prop :=
  ∀ h caps, inst.kind = .user h caps → ∀ f v, (f, some v) ∈ inst.fields →
    ∃ q ∈ h.fields, q.name = f ∧ VTy p σ v q.ty

/-- The instance side of a step's footprint `E` (w4-kernel.md §4 item 3): an instance outside `E`
keeps its fields, clause-entry count and activity (its loan flag may change); one in `E` holds
field values of their declared types. -/
structure InstsAgreeE (p : Program) (E : Nat → Prop) (σ σ' : Store) : Prop where
  same : ∀ i inst, σ.insts[i]? = some inst → ¬ E i → ∃ inst', σ'.insts[i]? = some inst' ∧
    inst'.fields = inst.fields ∧ inst'.entries = inst.entries ∧ inst'.active = inst.active
  typed : ∀ i inst', E i → σ'.insts[i]? = some inst' → FieldsTy p σ' inst'

/-- `StoreAgree S` within footprint `E`: outside `E` the instances' state is as it was
(`InstsAgreeE`). What a step of the activation above a boundary frame changes, which keeps the
clause `self`s below (`Under`, `ClauseEnt`). -/
structure StoreAgreeE (p : Program) (S : Nat → Prop) (E : Nat → Prop) (σ σ' : Store) : Prop
    extends StoreAgree S σ σ' where
  inE : InstsAgreeE p E σ σ'

/-- A step that keeps every instance's state has the empty footprint. -/
theorem InstsAgreeE.of_state {σ σ' : Store}
    (h : ∀ (i : Nat) (inst : Inst), σ.insts[i]? = some inst → ∃ inst' : Inst,
      σ'.insts[i]? = some inst' ∧
      inst'.fields = inst.fields ∧ inst'.entries = inst.entries ∧ inst'.active = inst.active) :
    InstsAgreeE p (fun _ => False) σ σ' :=
  ⟨fun i inst hi _ => h i inst hi, fun _ _ he => he.elim⟩

theorem InstsAgreeE.of_eq {σ σ' : Store} (h : σ'.insts = σ.insts) :
    InstsAgreeE p (fun _ => False) σ σ' :=
  .of_state fun _ inst hi => ⟨inst, by rw [h]; exact hi, rfl, rfl, rfl⟩

/-- New instances: the old ones keep their state. -/
theorem InstsAgreeE.append {σ σ' : Store} {new : List Inst} (h : σ'.insts = σ.insts ++ new) :
    InstsAgreeE p (fun _ => False) σ σ' :=
  .of_state fun _ inst hi => ⟨inst, by
    rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, rfl, rfl, rfl⟩

/-- Updating instance `i` by `f`: the footprint is `i`, or nothing when `f` keeps the state. -/
theorem InstsAgreeE.upd_state {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (hf : ∀ x, (f x).fields = x.fields ∧ (f x).entries = x.entries ∧ (f x).active = x.active)
    (h : σ'.insts = upd σ.insts i f) : InstsAgreeE p (fun _ => False) σ σ' :=
  .of_state fun j inst hj => by
    rw [h]
    by_cases hji : j = i
    · subst hji; refine ⟨f inst, ?_, hf inst⟩; rw [getElem?_upd]; simp [hj]
    · refine ⟨inst, ?_, rfl, rfl, rfl⟩; rw [getElem?_upd]; simp [hji, hj]

theorem InstsAgreeE.upd {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f)
    (ht : ∀ inst, σ.insts[i]? = some inst → FieldsTy p σ' (f inst)) :
    InstsAgreeE p (· = i) σ σ' := by
  refine ⟨fun j inst hj hn => ⟨inst, ?_, rfl, rfl, rfl⟩, fun j inst' he hi => ?_⟩
  · rw [h, getElem?_upd]; simp [hn, hj]
  · subst he
    rw [h, getElem?_upd] at hi
    simp only [ite_true, Option.map_eq_some_iff] at hi
    obtain ⟨inst, hx, rfl⟩ := hi
    exact ht inst hx

theorem InstsAgreeE.trunc {E : Nat → Prop} {σ σ' : Store} (h : InstsAgreeE p E σ σ') (c : Nat) :
    InstsAgreeE p E (σ.trunc c) (σ'.trunc c) :=
  ⟨h.same, fun i inst' he hi g caps hk f v hm => by
    obtain ⟨q, hq, h1, h2⟩ := h.typed i inst' he hi g caps hk f v hm
    exact ⟨q, hq, h1, vty_mono (σ := σ') (σ' := σ'.trunc c)
      (ObjsLe.of_objs rfl (Nat.le_refl _) (Nat.le_refl _)) h2⟩⟩

theorem StoreAgree.e0 {S : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ')
    (hi : σ'.insts = σ.insts) : StoreAgreeE p S (fun _ => False) σ σ' :=
  ⟨h, .of_eq hi⟩

theorem StoreAgreeE.weaken {S S' E : Nat → Prop} {σ σ' : Store} (h : StoreAgreeE p S E σ σ')
    (hs : ∀ c, S' c → S c) : StoreAgreeE p S' E σ σ' :=
  ⟨h.toStoreAgree.weaken hs, h.inE⟩

theorem StoreAgreeE.trunc {S E : Nat → Prop} {σ σ' : Store} (h : StoreAgreeE p S E σ σ')
    (c : Nat) : StoreAgreeE p S E (σ.trunc c) (σ'.trunc c) :=
  ⟨h.toStoreAgree.trunc c, h.inE.trunc c⟩

/-! ## Realisation -/

theorem vtyC_mono {σ σ' : Store} (hσ : ObjsLe σ σ') {v : Value} {t : Ty} (h : VTyC p σ v t) :
    VTyC p σ' v t := by
  cases v <;> cases t <;> simp only [VTyC] at h ⊢ <;> first | trivial | exact vty_mono hσ h

/-- A cell's value at a type that is not a continuation's is a value of that type. -/
theorem vty_of_vtyC {σ : Store} {v : Value} {t : Ty} (h : VTyC p σ v t) (ht : isCont t = false) :
    VTy p σ v t := by
  cases v <;> cases t <;> simp_all [VTyC, isCont]

theorem vtyC_of_vty {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) : VTyC p σ v t := by
  cases v <;> cases t <;> simp_all [VTyC, VTy]

theorem vty_ne_cont {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) (c : Nat) : v ≠ .cont c := by
  rintro rfl; cases t <;> simp [VTy] at h

theorem vty_ne_box {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) (o : Nat) :
    v ≠ .box o := by
  rintro rfl; cases t <;> simp [VTy] at h

theorem dropOK_of_vtyC {σ : Store} {v : Value} {t : Ty} (hv : VTyC p σ v t) (hm : md p t = false) :
    DropOK p σ v := by
  cases v <;> cases t <;> simp only [VTyC] at hv <;> first
    | exact dropOK_of_vty hv hm | simp [md] at hm | simp [VTy] at hv

theorem cellReal_mono {σ σ' : Store} {c : Nat} {t : Ty} {o : Bool}
    (hc : σ'.cells[c]? = σ.cells[c]?) (ho : ObjsLe σ σ') (h : CellReal p σ c t o) :
    CellReal p σ' c t o := by
  obtain ⟨cell, h1, h2, h3, h4, h5⟩ := h
  exact ⟨cell, hc.trans h1, h2, h3, fun v hv => vtyC_mono ho (h4 v hv), h5⟩

theorem selfReal_mono {σ σ' : Store} (hi : InstsLe σ σ') {h : String}
    {own : Option (List (String × Bool))} {i : Nat} (hk : InstKeep p σ σ' i)
    (hs : SelfReal p σ h own i) : SelfReal p σ' h own i := by
  obtain ⟨inst, hd, caps, h1, h2, h3, ha, h4, h5⟩ := hs
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  obtain ⟨inst'', h1'', ha', hf', hn'⟩ := hk inst h1
  rw [h1'] at h1''; cases h1''
  refine ⟨inst', hd, caps, h1', e'.trans h2, h3, ha' ha, fun fs hfs =>
    ⟨(h4 fs hfs).1, fun f hf => ?_, fun f v hv => ?_, (h4 fs hfs).2.2.2⟩, h5⟩
  · obtain ⟨v, hv⟩ := (h4 fs hfs).2.1 f hf
    exact hf' f v hv
  · cases hfi : FieldAt inst f with
    | none => exact .inr (hn' hd caps h2 f v hfi hv)
    | some v0 => exact (h4 fs hfs).2.2.1 f v0 hfi

theorem entryReal_mono {σ σ' : Store} {e : Entry} {b : Bind}
    (hc : ∀ c, b = .cell c → σ'.cells[c]? = σ.cells[c]?) (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hk : ∀ j, b = .selfInst j → InstKeep p σ σ' j)
    (h : EntryReal p C σ e b) : EntryReal p C σ' e b := by
  cases e <;> cases b <;> simp only [EntryReal] at h ⊢ <;> try trivial
  case other.selfInst =>
    obtain ⟨inst, h1, ha⟩ := h
    obtain ⟨inst', h2, ha', -⟩ := hk _ rfl inst h1
    exact ⟨inst', h2, ha' ha⟩
  case ref.cell => exact ⟨h.1, cellReal_mono (hc _ rfl) ho h.2⟩
  case inst.cap => exact serves_mono hi h
  case selfS.selfInst => exact selfReal_mono hi (hk _ rfl) h
  all_goals first | exact cellReal_mono (hc _ rfl) ho h | exact serves_mono hi h

/-- An instance bound below the top of an environment is bound there once the top is pushed. -/
theorem envInst_cons_of {y : String} {b : Bind} {env : Env} {n i : Nat}
    (h : envInst env n = some i) : envInst ((y, b) :: env) n = some i := by
  have hlt : n < env.length := by
    unfold envInst at h
    cases hb : envAt env n with
    | none => rw [hb] at h; cases h
    | some b' =>
      unfold envAt at hb
      obtain ⟨yb, hyb, -⟩ := Option.map_eq_some_iff.mp hb
      simpa using (List.getElem?_eq_some_iff.mp hyb).1
  unfold envInst envAt at *
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using hlt)]
  exact h

/-- Realisation reads only the environment's cells, the objects' types and the instances, and of
the instances it binds as `self`, their activity and present fields (`SelfKeep`). -/
theorem real_mono' {σ σ' : Store} (ho : ObjsLe σ σ') (hi : InstsLe σ σ') :
    ∀ {Γ : Ctx} {env : Env}, (∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?) →
      SelfKeep p env σ σ' → Real p C σ Γ env → Real p C σ' Γ env
  | [], [], _, _, _ => trivial
  | (x, e) :: Γ, (y, b) :: env, hσ, hk, ⟨hxy, he, hr⟩ => by
    refine ⟨hxy, entryReal_mono ?_ ho hi ?_ he,
      real_mono' ho hi (fun c hc => hσ c ?_) (fun j hj => hk j ?_) hr⟩
    · rintro c rfl; exact hσ c (by simp [cellsOf])
    · rintro j rfl; exact hk j (.inl (by simp [envSelfs]))
    · cases b <;> simp [cellsOf, hc]
    · rcases hj with hj | ⟨n, i, h1, h2⟩
      · exact .inl (by cases b <;> simp [envSelfs, hj])
      · exact .inr ⟨n, i, envInst_cons_of h1, h2⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => absurd h id

theorem real_mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hσ : StoreAgree (· ∈ cellsOf env) σ σ')
    (hk : SelfKeep p env σ σ') (h : Real p C σ Γ env) : Real p C σ' Γ env :=
  real_mono' hσ.objs hσ.insts (fun c hc => hσ.cells c hc) hk h

/-! ## Instance state a step keeps, and instance bounds (W₄ handler state) -/

/-- A field present after that was absent before, when the instance's fields did not change. -/
private theorem fieldAt_fill_none {inst : Inst} {f : String} {v : Value}
    (hn : FieldAt inst f = none) (hs : FieldAt inst f = some v) : False := by
  rw [hn] at hs; cases hs

theorem InstKeep.refl (σ : Store) (i : Nat) : InstKeep p σ σ i :=
  fun inst h => ⟨inst, h, id, fun _ v hv => ⟨v, hv⟩,
    fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

theorem InstKeep.of_insts {σ σ' : Store} (h : σ'.insts = σ.insts) (i : Nat) :
    InstKeep p σ σ' i :=
  fun inst hi => ⟨inst, h ▸ hi, id, fun _ v hv => ⟨v, hv⟩,
    fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

/-- The first change must keep the instance's kind (`InstsLe`): the second's filled fields are
of the handler's types. -/
theorem InstKeep.trans {σ σ' σ'' : Store} {i : Nat} (hi : InstsLe σ σ') (h1 : InstKeep p σ σ' i)
    (h2 : InstKeep p σ' σ'' i) : InstKeep p σ σ'' i := fun inst hx => by
  obtain ⟨inst', h', a', f', n'⟩ := h1 inst hx
  obtain ⟨inst'', h'', a'', f'', n''⟩ := h2 inst' h'
  obtain ⟨inst0, h0, e0, -⟩ := hi _ _ hx
  rw [h'] at h0; cases h0
  refine ⟨inst'', h'', fun ha => a'' (a' ha), fun f v hv => ?_, fun hd caps hk f v'' hn hs => ?_⟩
  · obtain ⟨v', hv'⟩ := f' f v hv
    exact f'' f v' hv'
  · cases hm : FieldAt inst' f with
    | none => exact n'' hd caps (e0.trans hk) f v'' hm hs
    | some v' => exact n' hd caps hk f v' hn hm

theorem PresKeep.of_insts {D : Nat → Prop} {σ σ' : Store} (h : σ'.insts = σ.insts) :
    PresKeep p D σ σ' := fun i _ => InstKeep.of_insts h i

theorem PresKeep.of_keep {D : Nat → Prop} {σ σ' : Store} (h : ∀ i, InstKeep p σ σ' i) :
    PresKeep p D σ σ' := fun i _ => h i

theorem PresKeep.append {D : Nat → Prop} {σ σ' : Store} {new : List Inst}
    (h : σ'.insts = σ.insts ++ new) : PresKeep p D σ σ' := fun _ _ inst hi =>
  ⟨inst, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, id,
    fun _ v hv => ⟨v, hv⟩, fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

/-- Updating instance `i` by an `f` that keeps it active and its present fields present, and fills
only fields of types that need no destruction (a write), keeps every instance. -/
theorem PresKeep.upd {D : Nat → Prop} {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f)
    (hf : ∀ x, (x.active = true → (f x).active = true) ∧
      (∀ g v, FieldAt x g = some v → ∃ v', FieldAt (f x) g = some v') ∧
      ∀ hd caps, x.kind = .user hd caps → ∀ g v', FieldAt x g = none →
        FieldAt (f x) g = some v' → ∃ q ∈ hd.fields, q.name = g ∧ md p q.ty = false) :
    PresKeep p D σ σ' := fun j _ inst hj => by
  rw [h, getElem?_upd]
  by_cases hji : j = i
  · subst hji; exact ⟨f inst, by simp [hj], (hf inst).1, (hf inst).2.1, (hf inst).2.2⟩
  · exact ⟨inst, by simp [hji, hj], id, fun _ v hv => ⟨v, hv⟩,
      fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

theorem PresKeep.weaken {D D' : Nat → Prop} {σ σ' : Store} (hk : PresKeep p D σ σ')
    (h : ∀ i, D i → D' i) : PresKeep p D' σ σ' := fun i hi => hk i fun hd => hi (h i hd)

theorem PresKeep.trans {D : Nat → Prop} {σ σ' σ'' : Store} (hi : InstsLe σ σ')
    (h1 : PresKeep p D σ σ') (h2 : PresKeep p D σ' σ'') : PresKeep p D σ σ'' :=
  fun i hd => (h1 i hd).trans hi (h2 i hd)

theorem PresKeep.trunc {D : Nat → Prop} {σ σ' : Store} (h : PresKeep p D σ σ') (c : Nat) :
    PresKeep p D (σ.trunc c) (σ'.trunc c) := h

theorem envSelfs_mem : ∀ {env : Env} {x : Nat}, x ∈ envSelfs env → ∃ y, (y, .selfInst x) ∈ env
  | [], _, h => by simp [envSelfs] at h
  | (y, b) :: env, x, h => by
    cases b with
    | selfInst i =>
      simp only [envSelfs, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨y, List.mem_cons_self⟩
      · obtain ⟨z, hz⟩ := envSelfs_mem h; exact ⟨z, List.mem_cons_of_mem _ hz⟩
    | _ => obtain ⟨z, hz⟩ := envSelfs_mem (by simpa [envSelfs] using h)
           exact ⟨z, List.mem_cons_of_mem _ hz⟩

theorem envAt_of_mem {env : Env} {y : String} {b : Bind} (h : (y, b) ∈ env) :
    ∃ m, envAt env m = some b := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr h)
  exact ⟨m, by simp [envAt, hm]⟩

/-- An instance bound at a level of `env` is below `SelfLt`'s bound. -/
theorem SelfLt.at {env : Env} {n m j : Nat} (hs : SelfLt env n)
    (hb : envAt env m = some (.selfInst j)) : j < n := hs m j (by simp [envInst, hb])

theorem SelfLt.cap {env : Env} {n m j : Nat} (hs : SelfLt env n)
    (hb : envAt env m = some (.cap j)) : j < n := hs m j (by simp [envInst, hb])

/-- A `self` instance `env` binds is below `SelfLt`'s bound. -/
theorem SelfLt.self {env : Env} {n j : Nat} (hs : SelfLt env n) (hj : j ∈ envSelfs env) :
    j < n := by
  obtain ⟨y, hy⟩ := envSelfs_mem hj
  obtain ⟨m, hm⟩ := envAt_of_mem hy
  exact hs.at hm

theorem SelfKeep.of_pres {D : Nat → Prop} {σ σ' : Store} {env : Env} {n : Nat}
    (hk : PresKeep p D σ σ') (hs : SelfLt env n) (hD : ∀ j, D j → n ≤ j) :
    SelfKeep p env σ σ' :=
  fun j hj => hk j fun hd => by
    have hlt : j < n := hj.elim hs.self fun ⟨m, i, h1, h2⟩ =>
      Nat.lt_of_le_of_lt (enters_le h2) (hs m i h1)
    exact absurd hlt (Nat.not_lt.mpr (hD j hd))

theorem SelfKeep.of_insts {σ σ' : Store} {env : Env} (h : σ'.insts = σ.insts) :
    SelfKeep p env σ σ' := fun j _ => InstKeep.of_insts h j

theorem SelfKeep.of_keep {σ σ' : Store} {env : Env} (h : ∀ i, InstKeep p σ σ' i) :
    SelfKeep p env σ σ' := fun j _ => h j

theorem SelfLt.mono {env : Env} {n n' : Nat} (h : n ≤ n') (hs : SelfLt env n) : SelfLt env n' :=
  fun m j hj => Nat.lt_of_lt_of_le (hs m j hj) h

/-- Updating instance `i` by an `f` that keeps activity and fields keeps every instance. -/
theorem InstKeep.of_upd {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f) (hf : ∀ x, (f x).active = x.active ∧ (f x).fields = x.fields)
    (j : Nat) : InstKeep p σ σ' j :=
  PresKeep.upd (D := fun _ => False) h (fun x => ⟨fun ha => (hf x).1 ▸ ha,
    fun g v hv => ⟨v, by unfold FieldAt at hv ⊢; rw [(hf x).2]; exact hv⟩,
    fun _ _ _ g v' hn hs => by
      unfold FieldAt at hn hs; rw [(hf x).2] at hs; rw [hn] at hs; cases hs⟩) j id

/-- What `setSlot (.field i g) v` does to instance `i`. -/
def setFieldInst (g : String) (v : Option Value) (x : Inst) : Inst :=
  { x with fields := x.fields.map fun (n, old) => if n == g then (n, v) else (n, old) }

@[simp] theorem setFieldInst_kind (g : String) (v : Option Value) (x : Inst) :
    (setFieldInst g v x).kind = x.kind := rfl
@[simp] theorem setFieldInst_active (g : String) (v : Option Value) (x : Inst) :
    (setFieldInst g v x).active = x.active := rfl

private theorem fieldAt_setField_list (g f : String) (v : Option Value) :
    ∀ fs : List (String × Option Value),
      ((fs.map fun (n, old) => if n == g then (n, v) else (n, old)).find? (·.1 == f)).bind (·.2) =
        (fs.find? (·.1 == f)).bind fun e => if f == g then v else e.2
  | [] => rfl
  | (n, old) :: fs => by
    have ih := fieldAt_setField_list g f v fs
    by_cases hn : n = f
    · subst hn; by_cases hg : n = g
      · subst hg; simp
      · simp [hg]
    · have hnf : (n == f) = false := by simpa using hn
      have hfst : (if (n == g) = true then (n, v) else (n, old)).1 = n := by split <;> rfl
      simp only [List.map_cons, List.find?_cons, hfst, hnf]
      exact ih

/-- Field `f` after writing `v` into field `g`: `v` if `f` is `g` and the instance has it, else as
it was. -/
theorem fieldAt_setFieldInst (g : String) (v : Option Value) (x : Inst) (f : String) :
    FieldAt (setFieldInst g v x) f =
      (x.fields.find? (·.1 == f)).bind fun e => if f == g then v else e.2 :=
  fieldAt_setField_list g f v x.fields

theorem fieldAt_setFieldInst_ne {g f : String} (v : Option Value) (x : Inst) (h : f ≠ g) :
    FieldAt (setFieldInst g v x) f = FieldAt x f := by
  rw [fieldAt_setFieldInst]; simp [h, FieldAt]

/-- Emptying field `f` keeps every other field and empties `f` (`finally`'s move). -/
theorem fieldAt_setFieldInst_none (f : String) (x : Inst) (g : String) :
    FieldAt (setFieldInst f none x) g = FieldAt x g ∨ FieldAt (setFieldInst f none x) g = none := by
  by_cases h : g = f
  · subst h; right; rw [fieldAt_setFieldInst]; cases x.fields.find? _ <;> simp
  · exact .inl (fieldAt_setFieldInst_ne none x h)

/-- Writing field `g` of instance `i` (`setSlot (.field i g)`), of a type that needs no
destruction, keeps every instance: it fills only that field. -/
theorem InstKeep.of_setField {σ σ' : Store} {i : Nat} {g : String} {v : Value}
    (h : σ'.insts = upd σ.insts i (setFieldInst g (some v)))
    (ht : ∀ inst hd caps, σ.insts[i]? = some inst → inst.kind = .user hd caps →
      ∃ q ∈ hd.fields, q.name = g ∧ md p q.ty = false)
    (j : Nat) : InstKeep p σ σ' j := by
  by_cases hji : j = i
  · subst hji
    refine fun inst hj => ⟨setFieldInst g (some v) inst, by rw [h, getElem?_upd]; simp [hj], id,
      fun f w hw => ?_, fun hd caps hk f w hn hs => ?_⟩
    · by_cases hfg : f = g
      · subst hfg
        refine ⟨v, ?_⟩
        rw [fieldAt_setFieldInst]
        unfold FieldAt at hw
        cases hfind : inst.fields.find? (·.1 == f) with
        | none => rw [hfind] at hw; cases hw
        | some e => simp
      · exact ⟨w, by rw [fieldAt_setFieldInst_ne _ _ hfg]; exact hw⟩
    · by_cases hfg : f = g
      · subst hfg; exact ht inst hd caps hj hk
      · rw [fieldAt_setFieldInst_ne _ _ hfg, hn] at hs; cases hs
  · exact fun inst hi => ⟨inst, by rw [h, getElem?_upd]; simp [hji, hi], id, fun _ v hv => ⟨v, hv⟩,
      fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

/-- New instances keep the old ones. -/
theorem InstKeep.of_append {σ σ' : Store} {new : List Inst} (h : σ'.insts = σ.insts ++ new)
    (j : Nat) : InstKeep p σ σ' j :=
  PresKeep.append (D := fun _ => False) h j id

/-- Updating instance `i` keeps every other one. -/
theorem PresKeep.upd_at {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = KW.upd σ.insts i f) : PresKeep p (· = i) σ σ' := fun j hj inst hi =>
  ⟨inst, by rw [h, getElem?_upd]; simp [hj, hi], id, fun _ v hv => ⟨v, hv⟩,
    fun _ _ _ _ _ hn hs => (fieldAt_fill_none hn hs).elim⟩

theorem FinAll.cons_iff {P : Nat → Prop} {x y : String} {e : Entry} {b : Bind} {Γ : Ctx}
    {env : Env} :
    FinAll P ((x, e) :: Γ) ((y, b) :: env) ↔
      (∀ h fs j, e = .selfS h (some fs) → b = .selfInst j → P j) ∧ FinAll P Γ env := by
  cases e with
  | selfS h o =>
    cases o with
    | none => cases b <;> simp [FinAll]
    | some fs => cases b <;> simp [FinAll]
  | _ => cases b <;> simp [FinAll]

theorem FinAll.nil_left {P : Nat → Prop} {env : Env} : FinAll P [] env := by
  cases env <;> simp [FinAll]

theorem FinAll.nil_right {P : Nat → Prop} {Γ : Ctx} : FinAll P Γ [] := by
  cases Γ <;> simp [FinAll]

theorem FinAll.imp {P Q : Nat → Prop} (h : ∀ j, P j → Q j) :
    ∀ {Γ : Ctx} {env : Env}, FinAll P Γ env → FinAll Q Γ env
  | [], _, _ => FinAll.nil_left
  | _ :: _, [], _ => FinAll.nil_right
  | (_, _) :: _, (_, _) :: _, hf => by
    rw [FinAll.cons_iff] at hf ⊢
    exact ⟨fun h' fs j he hb => h j (hf.1 h' fs j he hb), FinAll.imp h hf.2⟩

theorem FinBound.cons_iff {x y : String} {e : Entry} {b : Bind} {Γ : Ctx} {env : Env} {n : Nat} :
    FinBound ((x, e) :: Γ) ((y, b) :: env) n ↔
      (∀ h fs j, e = .selfS h (some fs) → b = .selfInst j → j = n) ∧ FinBound Γ env n :=
  FinAll.cons_iff

theorem FinBound.nil_left {env : Env} {n : Nat} : FinBound [] env n := FinAll.nil_left

theorem FinBound.nil_right {Γ : Ctx} {n : Nat} : FinBound Γ [] n := FinAll.nil_right

/-- `FinAll` reads only which entries are a `self` whose fields the context owns. -/
private theorem finAll_pw {R : Entry → Entry → Prop}
    (hR : ∀ a b, R a b → ∀ h fs, b = .selfS h (some fs) → ∃ h' fs', a = .selfS h' (some fs'))
    {P : Nat → Prop} :
    ∀ {Γ Δ : Ctx} {env : Env}, Γ.length = Δ.length →
      (∀ (k : Nat) (a b : String × Entry), Γ[k]? = some a → Δ[k]? = some b → R a.2 b.2) →
      FinAll P Γ env → FinAll P Δ env
  | [], [], _, _, _, _ => FinAll.nil_left
  | _ :: _, _ :: _, [], _, _, _ => FinAll.nil_right
  | (_, a) :: Γ, (_, b) :: Δ, (_, bd) :: env, hl, hp, hf => by
    rw [FinAll.cons_iff] at hf ⊢
    refine ⟨fun h fs j hb hbd => ?_, finAll_pw hR (by simpa using hl)
      (fun k a b ha hb => hp (k + 1) a b (by simpa using ha) (by simpa using hb)) hf.2⟩
    obtain ⟨h', fs', ha⟩ := hR a b (hp 0 _ _ rfl rfl) h fs hb
    exact hf.1 h' fs' j ha hbd
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl

private theorem Ctx.Le.pw :
    ∀ {Γ Δ : Ctx}, Ctx.Le p Γ Δ → Γ.length = Δ.length ∧
      ∀ (k : Nat) (a b : String × Entry), Γ[k]? = some a → Δ[k]? = some b → Entry.Le p a.2 b.2
  | [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | (_, _) :: _, (_, _) :: _, ⟨_, he, hl⟩ => by
    obtain ⟨h1, h2⟩ := Ctx.Le.pw hl
    refine ⟨by simp [h1], fun k a b ha hb => ?_⟩
    cases k with
    | zero => simp at ha hb; subst ha hb; exact he
    | succ k => exact h2 k a b (by simpa using ha) (by simpa using hb)
  | [], _ :: _, h | _ :: _, [], h => absurd h id

private theorem Ctx.GLe.pw :
    ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Γ.length = Δ.length ∧
      ∀ (k : Nat) (a b : String × Entry), Γ[k]? = some a → Δ[k]? = some b → Entry.GLe p a.2 b.2
  | [], [], _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | (_, _) :: _, (_, _) :: _, ⟨_, he, hl⟩ => by
    obtain ⟨h1, h2⟩ := Ctx.GLe.pw hl
    refine ⟨by simp [h1], fun k a b ha hb => ?_⟩
    cases k with
    | zero => simp at ha hb; subst ha hb; exact he
    | succ k => exact h2 k a b (by simpa using ha) (by simpa using hb)
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- `Δ` owns `self`'s fields where `Γ` does (`SelfLe` keeps ownership). -/
theorem FinAll.le {P : Nat → Prop} {Γ Δ : Ctx} {env : Env} (h : Ctx.Le p Γ Δ)
    (hf : FinAll P Γ env) : FinAll P Δ env := by
  obtain ⟨h1, h2⟩ := Ctx.Le.pw h
  refine finAll_pw (fun a b hab h fs hb => ?_) h1 h2 hf
  subst hb
  cases a <;> simp only [Entry.Le] at hab
  rename_i own
  obtain ⟨rfl, hn, -⟩ := hab
  cases own with
  | none => simp at hn
  | some fs' => exact ⟨_, _, rfl⟩

theorem FinBound.le {Γ Δ : Ctx} {env : Env} {n : Nat} (h : Ctx.Le p Γ Δ)
    (hf : FinBound Γ env n) : FinBound Δ env n := FinAll.le h hf

/-- `FinFrame` survives frames pushed on, inserted into or dropped from the stack, as long as its
`finally` frames stay. -/
theorem FinFrame.sub {Γ : Ctx} {env : Env} {k k' : List Frame}
    (hk : ∀ j v, Frame.finally j v ∈ k → Frame.finally j v ∈ k') (h : FinFrame Γ env k) :
    FinFrame Γ env k' :=
  FinAll.imp (fun _ ⟨v, hv⟩ => ⟨v, hk _ _ hv⟩) h

theorem FinFrame.push {Γ : Ctx} {env : Env} {k : List Frame} (X : List Frame)
    (h : FinFrame Γ env k) : FinFrame Γ env (X ++ k) :=
  h.sub fun _ _ hv => List.mem_append_right _ hv

theorem FinFrame.cons {Γ : Ctx} {env : Env} {k : List Frame} (f : Frame)
    (h : FinFrame Γ env k) : FinFrame Γ env (f :: k) :=
  h.sub fun _ _ hv => List.mem_cons_of_mem _ hv

theorem FinFrame.pop {Γ : Ctx} {env : Env} {f : Frame} {k : List Frame}
    (h : FinFrame Γ env (f :: k)) (hf : ∀ j v, f ≠ .finally j v) : FinFrame Γ env k :=
  h.sub fun j v hv => by
    rcases List.mem_cons.mp hv with he | hv
    · exact absurd he.symm (hf j v)
    · exact hv

theorem FinOK.le {Γ Δ : Ctx} {env : Env} {n : Nat} {k : List Frame} (h : Ctx.Le p Γ Δ)
    (hf : FinOK Γ env n k) : FinOK Δ env n k := ⟨FinAll.le h hf.1, FinAll.le h hf.2⟩

theorem FinOK.cons {Γ : Ctx} {env : Env} {n : Nat} {k : List Frame} (f : Frame)
    (h : FinOK Γ env n k) : FinOK Γ env n (f :: k) := ⟨h.1, h.2.cons f⟩

theorem FinOK.push {Γ : Ctx} {env : Env} {n : Nat} {k : List Frame} (X : List Frame)
    (h : FinOK Γ env n k) : FinOK Γ env n (X ++ k) := ⟨h.1, h.2.push X⟩

theorem FinOK.pop {Γ : Ctx} {env : Env} {n : Nat} {f : Frame} {k : List Frame}
    (h : FinOK Γ env n (f :: k)) (hf : ∀ j v, f ≠ .finally j v) : FinOK Γ env n k :=
  ⟨h.1, h.2.pop hf⟩

theorem FinSelfAt.cons_iff {x y : String} {e : Entry} {b : Bind} {Γ : Ctx} {env : Env} {i : Nat}
    {hn : String} {fs : List (String × Bool)} :
    FinSelfAt ((x, e) :: Γ) ((y, b) :: env) i hn fs ↔
      (e = .selfS hn (some fs) ∧ b = .selfInst i) ∨ FinSelfAt Γ env i hn fs := by
  cases e with
  | selfS h o =>
    cases o with
    | none => cases b <;> simp [FinSelfAt]
    | some fs' =>
      cases b with
      | selfInst j =>
        simp only [FinSelfAt, Entry.selfS.injEq, Option.some.injEq, Bind.selfInst.injEq]
        constructor
        · rintro (⟨rfl, rfl, rfl⟩ | h)
          · exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
          · exact .inr h
        · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | h)
          · exact .inl ⟨rfl, rfl, rfl⟩
          · exact .inr h
      | _ => simp [FinSelfAt]
  | _ => cases b <;> simp [FinSelfAt]

theorem FinSelfAt.nil_left {env : Env} {i : Nat} {hn : String} {fs : List (String × Bool)} :
    ¬ FinSelfAt [] env i hn fs := by
  cases env <;> simp [FinSelfAt]

theorem FinSelfAt.nil_right {Γ : Ctx} {i : Nat} {hn : String} {fs : List (String × Bool)} :
    ¬ FinSelfAt Γ [] i hn fs := by
  cases Γ <;> simp [FinSelfAt]

/-- A context's `FinAll` gives `P` of every `self` it owns fields of. -/
theorem FinAll.of_finSelfAt {P : Nat → Prop} {i : Nat} {hn : String}
    {fs : List (String × Bool)} :
    ∀ {Γ : Ctx} {env : Env}, FinAll P Γ env → FinSelfAt Γ env i hn fs → P i
  | [], _, _, h => absurd h FinSelfAt.nil_left
  | _ :: _, [], _, h => absurd h FinSelfAt.nil_right
  | (_, e) :: Γ, (_, b) :: env, hf, h => by
    rw [FinAll.cons_iff] at hf
    rw [FinSelfAt.cons_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact hf.1 _ _ _ rfl rfl
    · exact FinAll.of_finSelfAt hf.2 h

/-- `SelfLe` keeps a `self` entry, owing what it owed. -/
theorem FinSelfAt.le {i : Nat} {hn : String} {fs : List (String × Bool)} :
    ∀ {Γ Δ : Ctx} {env : Env}, Ctx.Le p Γ Δ → FinSelfAt Γ env i hn fs →
      ∃ fs', FinSelfAt Δ env i hn fs' ∧ selfOwes p hn fs' = selfOwes p hn fs
  | [], [], _, _, h => ⟨_, h, rfl⟩
  | _ :: _, _ :: _, [], _, h => absurd h FinSelfAt.nil_right
  | (_, a) :: Γ, (_, b) :: Δ, (_, bd) :: env, ⟨_, hab, hl⟩, h => by
    rw [FinSelfAt.cons_iff] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · cases b <;> simp only [Entry.Le] at hab
      rename_i g own
      have hl' := hab
      obtain ⟨rfl, hn', -⟩ := hab
      cases own with
      | none => simp at hn'
      | some gs =>
        exact ⟨gs, FinSelfAt.cons_iff.mpr (.inl ⟨rfl, rfl⟩), hl'.owes.symm⟩
    · obtain ⟨fs', h1, h2⟩ := FinSelfAt.le hl h
      exact ⟨fs', FinSelfAt.cons_iff.mpr (.inr h1), h2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id

/-- `finally` being done with its fields survives `Ctx.Le`. -/
theorem FinDone.le {σ : Store} {Γ Δ : Ctx} {env : Env} {i : Nat} (h : Ctx.Le p Γ Δ)
    (hf : FinDone p σ Γ env i) : FinDone p σ Δ env i := fun inst hd caps h1 h2 h3 => by
  obtain ⟨hn, fs, h4, h5⟩ := hf inst hd caps h1 h2 h3
  obtain ⟨fs', h6, h7⟩ := FinSelfAt.le h h4
  exact ⟨hn, fs', h6, h7.trans h5⟩

/-- It reads only instance `i`'s kind, which a store change keeps. -/
theorem FinDone.mono {σ σ' : Store} {Γ : Ctx} {env : Env} {i : Nat} (hi : InstsLe σ σ')
    (hx : ∃ inst, σ.insts[i]? = some inst) (hf : FinDone p σ Γ env i) : FinDone p σ' Γ env i :=
  fun inst h caps h1 h2 h3 => by
    obtain ⟨inst0, h0⟩ := hx
    obtain ⟨inst', h1', e', -⟩ := hi _ _ h0
    rw [h1] at h1'; cases h1'
    exact hf inst0 h caps h0 (e'.symm.trans h2) h3

/-- It reads only instance `i`'s kind, which a store change keeps. -/
theorem ExOK.mono {σ σ' : Store} {i : Nat} {ex : Bool} (hi : InstsLe σ σ') (h : ExOK σ i ex) :
    ExOK σ' i ex := by
  obtain ⟨inst, h, caps, h1, h2, h3⟩ := h
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  exact ⟨inst', h, caps, h1', e'.trans h2, h3⟩

/-- A clause frame's loan flag is its handler's exclusivity, so two agree. -/
theorem ExOK.uniq {σ : Store} {i : Nat} {ex ex' : Bool} (h : ExOK σ i ex) (h' : ExOK σ i ex') :
    ex = ex' := by
  obtain ⟨inst, h, caps, h1, h2, h3⟩ := h
  obtain ⟨inst', h', caps', h1', h2', h3'⟩ := h'
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  rw [h3, h3']

/-- `SelfGLe` keeps which `self` the context owns fields of, either way. -/
theorem FinAll.gle {P : Nat → Prop} {Γ Δ : Ctx} {env : Env} (h : Ctx.GLe p Γ Δ) :
    (FinAll P Γ env → FinAll P Δ env) ∧ (FinAll P Δ env → FinAll P Γ env) := by
  obtain ⟨h1, h2⟩ := Ctx.GLe.pw h
  refine ⟨finAll_pw (fun a b hab h fs hb => ?_) h1 h2,
    finAll_pw (R := fun b a => Entry.GLe p a b) (fun b a hab h fs ha => ?_) h1.symm
      (fun k b a hb ha => h2 k a b ha hb)⟩
  · subst hb
    cases a with
    | selfS h' a0 =>
      obtain ⟨-, hn, -⟩ := hab
      cases a0 with
      | none => cases hn
      | some fs' => exact ⟨_, _, rfl⟩
    | _ => simp only [Entry.GLe] at hab
  · subst ha
    cases b with
    | selfS h' b0 =>
      obtain ⟨-, hn, -⟩ := hab
      cases b0 with
      | none => cases hn
      | some fs' => exact ⟨_, _, rfl⟩
    | _ => simp only [Entry.GLe] at hab

theorem FinBound.gle {Γ Δ : Ctx} {env : Env} {n : Nat} (h : Ctx.GLe p Γ Δ) :
    (FinBound Γ env n → FinBound Δ env n) ∧ (FinBound Δ env n → FinBound Γ env n) := FinAll.gle h

theorem FinOK.gle {Γ Δ : Ctx} {env : Env} {n : Nat} {k : List Frame} (h : Ctx.GLe p Γ Δ) :
    (FinOK Γ env n k → FinOK Δ env n k) ∧ (FinOK Δ env n k → FinOK Γ env n k) :=
  ⟨fun hf => ⟨(FinAll.gle h).1 hf.1, (FinAll.gle h).1 hf.2⟩,
    fun hf => ⟨(FinAll.gle h).2 hf.1, (FinAll.gle h).2 hf.2⟩⟩

/-- Holding a guard's locals changes no `self`. -/
theorem FinAll.hold_iff {P : Nat → Prop} (H : List String) :
    ∀ {Γ : Ctx} {env : Env}, FinAll P (Γ.hold H) env ↔ FinAll P Γ env
  | [], _ => ⟨fun _ => FinAll.nil_left, fun _ => FinAll.nil_left⟩
  | _ :: _, [] => ⟨fun _ => FinAll.nil_right, fun _ => FinAll.nil_right⟩
  | (y, e) :: Γ, (x, b) :: env => by
    have h' : Ctx.hold ((y, e) :: Γ) H = (y, if H.contains y then e.hold else e) :: Ctx.hold Γ H :=
      rfl
    rw [h', FinAll.cons_iff, FinAll.cons_iff, FinAll.hold_iff H]
    have he : ∀ h fs, (if H.contains y then e.hold else e) = .selfS h (some fs) ↔
        e = .selfS h (some fs) := by
      intro h fs
      split
      · cases e with
        | loc t o => cases o <;> simp [Entry.hold]
        | _ => simp [Entry.hold]
      · exact Iff.rfl
    simp only [he]

theorem FinBound.hold_iff (H : List String) {Γ : Ctx} {env : Env} {n : Nat} :
    FinBound (Γ.hold H) env n ↔ FinBound Γ env n := FinAll.hold_iff H

/-- A binding of a realized environment is realized by some entry. -/
theorem real_mem {σ : Store} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env →
    ∀ {y : String} {b : Bind}, (y, b) ∈ env → ∃ e, EntryReal p C σ e b
  | [], [], _, _, _, h => nomatch h
  | (_, e) :: _, (_, _) :: _, ⟨_, he, hr⟩, _, _, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨e, he⟩
    · exact real_mem hr h
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => absurd h id

/-- The instances a realized environment binds (as `self` or a capability) exist. -/
theorem real_selfs_lt {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) :
    SelfLt env σ.insts.length := fun m j hj => by
  have hb : envAt env m = some (.cap j) ∨ envAt env m = some (.selfInst j) := by
    unfold envInst at hj
    split at hj
    · rename_i hb; cases hj; exact .inl hb
    · rename_i hb; cases hj; exact .inr hb
    · cases hj
  have hmem : ∀ {b : Bind}, envAt env m = some b → ∃ y, (y, b) ∈ env := fun {b} h => by
    unfold envAt at h
    obtain ⟨⟨y, b'⟩, hyb, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨y, List.mem_reverse.mp (List.mem_of_getElem? hyb)⟩
  rcases hb with hb | hb
  · obtain ⟨y, hy⟩ := hmem hb
    obtain ⟨e, he⟩ := real_mem hr hy
    cases e <;> simp only [EntryReal] at he
    all_goals (obtain ⟨inst, h1⟩ := serves_inst he; exact (List.getElem?_eq_some_iff.mp h1).1)
  · obtain ⟨y, hy⟩ := hmem hb
    obtain ⟨e, he⟩ := real_mem hr hy
    cases e <;> simp only [EntryReal] at he
    · obtain ⟨inst, h1, -⟩ := he; exact (List.getElem?_eq_some_iff.mp h1).1
    · obtain ⟨inst, -, -, h1, -⟩ := he; exact (List.getElem?_eq_some_iff.mp h1).1

/-- A `self` that owns fewer fields, each it gives up one that needs no destruction, is realized
where the one above it is. -/
theorem SelfReal.le {σ : Store} {h : String} {a b : Option (List (String × Bool))} {i : Nat}
    (hab : Entry.SelfLe p h a h b) (hr : SelfReal p σ h a i) : SelfReal p σ h b i := by
  obtain ⟨-, hn, ho⟩ := hab
  obtain ⟨inst, hd, caps, h1, h2, h3, h4, h5, h6⟩ := hr
  refine ⟨inst, hd, caps, h1, h2, h3, h4, fun gs hb => ?_, fun hs => h6 ?_⟩
  · cases a with
    | none => subst hb; simp at hn
    | some fs =>
      obtain ⟨c1, c2, c3, c4⟩ := h5 fs rfl
      have hn' : fs.map (·.1) = gs.map (·.1) := by subst hb; simpa using hn
      refine ⟨fun f hf => ?_, fun f hf => c2 f ((ho fs gs rfl hb f).1 hf), fun f v hv => ?_,
        fun q hq hl => c4 q hq ?_⟩
      · have : f.1 ∈ fs.map (·.1) := by rw [hn']; exact List.mem_map_of_mem hf
        obtain ⟨f', hf', he⟩ := List.mem_map.mp this
        obtain ⟨q, hq, hqn⟩ := c1 f' hf'
        exact ⟨q, hq, hqn.trans he⟩
      · rcases c3 f v hv with hl | hq
        · cases hm : fieldMd p h f
          · obtain ⟨q, hq, hqn⟩ := c1 _ (mem_of_lookup hl)
            exact .inr ⟨q, hq, hqn, fieldMd_false h3 hm q hq hqn⟩
          · exact .inl (((ho fs gs rfl hb f).2 hm) ▸ hl)
        · exact .inr hq
      · have := lookup_isSome_of_names hn' q.name
        rw [hl] at this
        cases hf : fs.lookup q.name
        · rfl
        · rw [hf] at this; cases this
  · cases a <;> cases b <;> simp_all

theorem real_le {σ : Store} :
    ∀ {Γ Δ : Ctx} {env : Env}, Ctx.Le p Γ Δ → Real p C σ Γ env → Real p C σ Δ env
  | [], [], [], _, _ => trivial
  | (_, a) :: Γ, (_, b) :: Δ, (_, bd) :: env, ⟨hx, hab, hl⟩, ⟨hy, he, hr⟩ => by
    refine ⟨hx ▸ hy, ?_, real_le hl hr⟩
    cases a <;> cases b <;> simp only [Entry.Le] at hab <;> try contradiction
    case loc.loc =>
      obtain ⟨rfl, h2, h3⟩ := hab
      cases bd <;> simp only [EntryReal] at he ⊢ <;> try contradiction
      obtain ⟨cell, c1, c2, c3, c4, c5⟩ := he
      exact ⟨cell, c1, c2, fun h => c3 (h2 h), c4, fun v hv hm => (h3 hm) ▸ c5 v hv hm⟩
    case ref.ref r r' =>
      obtain ⟨ht, -⟩ := hab
      cases bd <;> simp only [EntryReal] at he ⊢ <;> try contradiction
      rw [← ht]; exact he
    case selfS.selfS =>
      cases bd <;> simp only [EntryReal] at he ⊢ <;> try contradiction
      have h0 := hab.1; subst h0; exact SelfReal.le hab he
    all_goals first | (subst hab; exact he) | exact he
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | _ :: _, _ :: _, [], _, h => absurd h id

theorem real_cells_lt {σ : Store} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → ∀ c ∈ cellsOf env, c < σ.cells.length
  | [], [], _, c, hc => by simp [cellsOf] at hc
  | (_, e) :: Γ, (_, b) :: env, ⟨_, he, hr⟩, c, hc => by
    cases b <;> simp only [cellsOf] at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · cases e <;> simp only [EntryReal] at he <;> try contradiction
        case ref =>
          obtain ⟨-, cell, h1, -⟩ := he
          exact (List.getElem?_eq_some_iff.mp h1).1
        all_goals
          obtain ⟨cell, h1, -⟩ := he
          exact (List.getElem?_eq_some_iff.mp h1).1
      · exact real_cells_lt hr c hc
    all_goals exact real_cells_lt hr c hc
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => absurd h id

theorem real_append {σ : Store} :
    ∀ {Γ1 : Ctx} {e1 : Env} {Γ2 : Ctx} {e2 : Env},
      Real p C σ Γ1 e1 → Real p C σ Γ2 e2 → Real p C σ (Γ1 ++ Γ2) (e1 ++ e2)
  | [], [], _, _, _, h => by simpa using h
  | (_, _) :: _, (_, _) :: _, _, _, ⟨h1, h2, h3⟩, h => by
    exact ⟨h1, h2, real_append h3 h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem real_find_loc {σ : Store} {x : String} {t : Ty} {o : Bool} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some (.loc t o) →
      ∃ c, lookup env x = some (.cell c) ∧ CellReal p σ c t o ∧ c ∈ cellsOf env
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    simp only [Ctx.find] at h
    by_cases hyx : y = x
    · subst hyx
      simp at h; subst h
      cases b <;> simp only [EntryReal] at he <;> try contradiction
      exact ⟨_, by simp [lookup], he, by simp [cellsOf]⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      obtain ⟨c, h1, h2, h3⟩ := real_find_loc hr h
      refine ⟨c, by simp [lookup, hyx] at h1 ⊢; exact h1, h2, ?_⟩
      cases b <;> simp [cellsOf, h3]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- A realized owned `Cont` local (a clause's binder before `resume`/`cancel`) holds a
continuation in a live cell. -/
theorem real_cont {σ : Store} {Γ : Ctx} {env : Env} {k : String} {T : Ty} {kk : Kind}
    (hr : Real p C σ Γ env) (h : Γ.find k = some (.loc (.cont T kk) true)) :
    ∃ b cell c, lookup env k = some (.cell b) ∧ σ.cells[b]? = some cell ∧ cell.live = true ∧
      cell.val = some (.cont c) := by
  obtain ⟨b, hl, ⟨cell, h1, hlive, hsome, hvty, -⟩, -⟩ := real_find_loc hr h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
  have := hvty v hv
  cases v <;> simp [VTyC, VTy] at this
  exact ⟨b, cell, _, hl, h1, hlive, hv⟩

/-- A local a guard holds is in its cell, owned. -/
theorem real_find_held {σ : Store} {x : String} {t : Ty} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some (.held t) →
      ∃ c, lookup env x = some (.cell c) ∧ CellReal p σ c t true ∧ c ∈ cellsOf env
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    simp only [Ctx.find] at h
    by_cases hyx : y = x
    · subst hyx
      simp at h; subst h
      cases b <;> simp only [EntryReal] at he <;> try contradiction
      exact ⟨_, by simp [lookup], he, by simp [cellsOf]⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      obtain ⟨c, h1, h2, h3⟩ := real_find_held hr h
      refine ⟨c, by simp [lookup, hyx] at h1 ⊢; exact h1, h2, ?_⟩
      cases b <;> simp [cellsOf, h3]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem real_find_cap {σ : Store} {x : String} {sg : Sig} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some (.cap sg) →
      ∃ i, lookup env x = some (.cap i) ∧ Serves p C σ sg i
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    simp only [Ctx.find] at h
    by_cases hyx : y = x
    · subst hyx
      simp at h; subst h
      cases b <;> simp only [EntryReal] at he <;> try contradiction
      exact ⟨_, by simp [lookup], he⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      obtain ⟨i, h1, h2⟩ := real_find_cap hr h
      exact ⟨i, by simp [lookup, hyx] at h1 ⊢; exact h1, h2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- An instance variable's capability serves the signature its entry records. -/
theorem real_find_inst {σ : Store} {x : String} {ie : InstE} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some (.inst ie) →
      ∃ i, lookup env x = some (.cap i) ∧ Serves p C σ ie.sig i
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    simp only [Ctx.find] at h
    by_cases hyx : y = x
    · subst hyx
      simp at h; subst h
      cases b <;> simp only [EntryReal] at he <;> try contradiction
      exact ⟨_, by simp [lookup], he⟩
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      obtain ⟨i, h1, h2⟩ := real_find_inst hr h
      exact ⟨i, by simp [lookup, hyx] at h1 ⊢; exact h1, h2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem cellSafe_of_cellReal {σ : Store} {c : Nat} {t : Ty} {o : Bool} (h : CellReal p σ c t o)
    (hf : (o && md p t) = false) : CellSafe p σ c := by
  obtain ⟨cell, h1, -, -, h4, h5⟩ := h
  refine ⟨cell, h1, fun v hv => dropOK_of_vtyC (h4 v hv) ?_⟩
  cases hm : md p t
  · rfl
  · have := h5 v hv hm; simp_all

theorem md_of_isRef {t : Ty} (h : isRefTy t = true) : md p t = false := by
  cases t <;> simp_all [isRefTy, md]

/-- A cell whose binding owes nothing holds nothing that must be destroyed. -/
theorem cellSafe_of_entry {σ : Store} {e : Entry} {c : Nat} (he : EntryReal p C σ e (.cell c))
    (hf : e.free p = true) : CellSafe p σ c := by
  cases e <;> simp only [EntryReal] at he <;> try contradiction
  case loc =>
    simp only [Entry.free, Bool.not_eq_true'] at hf
    exact cellSafe_of_cellReal he hf
  case held =>
    simp only [Entry.free, Bool.not_eq_true'] at hf
    exact cellSafe_of_cellReal he (by simp [hf])
  case ref =>
    obtain ⟨u, hu⟩ := he.1
    exact cellSafe_of_cellReal he.2 (by rw [hu]; exact md_of_isRef (p := p) (t := .ref u) rfl)

theorem cellSafe_of_real {σ : Store} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.mdFree p = true →
      ∀ c ∈ cellsOf env, CellSafe p σ c
  | [], [], _, _, c, hc => by simp [cellsOf] at hc
  | (_, e) :: Γ, (_, b) :: env, ⟨_, he, hr⟩, hf, c, hc => by
    rw [Ctx.mdFree_cons, Bool.and_eq_true] at hf
    cases b <;> simp only [cellsOf] at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact cellSafe_of_entry he hf.1
      · exact cellSafe_of_real hr hf.2 c hc
    all_goals exact cellSafe_of_real hr hf.2 c hc
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => absurd h id

theorem lookup_cell_mem {x : String} {c : Nat} :
    ∀ {env : Env}, lookup env x = some (.cell c) → c ∈ cellsOf env
  | [], h => by simp [lookup] at h
  | (y, b) :: env, h => by
    simp only [lookup, List.find?_cons] at h
    by_cases hyx : y = x
    · subst hyx; simp at h; subst h; simp [cellsOf]
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at h
      have := lookup_cell_mem (env := env) (by simpa [lookup] using h)
      cases b <;> simp [cellsOf, this]

/-- Moving `x` out of its cell: the context no longer owns it. A local a guard holds is never
moved (W-GuardMoved), nor is a borrow (copy). -/
theorem real_disown {σ σ' : Store} {x : String} {c : Nat} {cell : Cell}
    (hc : σ.cells[c]? = some cell) (hc' : σ'.cells[c]? = some { cell with val := none })
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hk : ∀ j, InstKeep p σ σ' j) :
    ∀ {Γ : Ctx} {env : Env}, (cellsOf env).Pairwise (· > ·) → lookup env x = some (.cell c) →
      (∀ t, Γ.find x ≠ some (.held t)) → (∀ r, Γ.find x ≠ some (.ref r)) →
      Real p C σ Γ env → Real p C σ' (Γ.disown x) env
  | [], [], _, h, _, _, _ => by simp [lookup] at h
  | (y, e) :: Γ, (y', b) :: env, hpw, hl, hn, hnr, ⟨hy, he, hr⟩ => by
    subst hy
    have tail_ne : ∀ c', c' ∈ cellsOf env → c' ≠ c → σ'.cells[c']? = σ.cells[c']? :=
      fun c' _ hne => hoth c' hne
    simp only [lookup, List.find?_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp at hl; subst hl
      simp only [Ctx.disown, beq_self_eq_true, ite_true]
      simp only [cellsOf, List.pairwise_cons] at hpw
      cases e <;> simp only [EntryReal] at he <;> try contradiction
      case loc t o =>
        obtain ⟨cell0, h1, h2, -, -, -⟩ := he
        rw [hc] at h1; cases h1
        refine ⟨rfl, ?_, real_mono' ho hi
          (fun c' hc' => tail_ne c' hc' (Nat.ne_of_lt (hpw.1 c' hc'))) (SelfKeep.of_keep hk) hr⟩
        exact ⟨_, hc', h2, by simp, by simp, by simp⟩
      case held t => exact absurd (by simp [Ctx.find]) (hn t)
      case ref r => exact absurd (by simp [Ctx.find]) (hnr r)
    · have hb : (y == x) = false := by simpa using hyx
      simp only [hb] at hl
      have hmem : c ∈ cellsOf env := lookup_cell_mem (env := env) (by simpa [lookup] using hl)
      simp only [Ctx.disown, hb]
      have hpw' : (cellsOf env).Pairwise (· > ·) := by
        cases b <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
      refine ⟨rfl, entryReal_mono ?_ ho hi (fun j _ => hk j) he, real_disown hc hc' hoth ho hi hk hpw'
        (by simpa [lookup] using hl) (fun t h => hn t (by simp [Ctx.find, hb, h]))
        (fun r h => hnr r (by simp [Ctx.find, hb, h])) hr⟩
      rintro c' rfl
      simp only [cellsOf, List.pairwise_cons] at hpw
      exact hoth c' (Nat.ne_of_gt (hpw.1 c hmem))
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => absurd h id

/-! ## What a guard does to a realised context -/

theorem entryReal_hold {σ : Store} {e : Entry} {b : Bind} (h : EntryReal p C σ e b) :
    EntryReal p C σ e.hold b := by
  cases e with
  | loc t o => cases o <;> cases b <;> exact h
  | ref r => cases b <;> exact h
  | _ => exact h

/-- Holding the guard's locals keeps the context realised: a held local is owned. -/
theorem real_hold {σ : Store} (H : List String) :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Real p C σ (Γ.hold H) env
  | [], [], _ => trivial
  | (x, e) :: Γ, (y, b) :: env, ⟨hxy, he, hr⟩ => by
    rw [Ctx.hold_cons]
    refine ⟨hxy, ?_, real_hold H hr⟩
    split
    · exact entryReal_hold he
    · exact he
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- A borrow local's realisation reads only its type. -/
theorem entryReal_ref {σ : Store} {r r' : RefE} {bd : Bind} (ht : r.ty = r'.ty)
    (he : EntryReal p C σ (.ref r) bd) : EntryReal p C σ (.ref r') bd := by
  cases bd <;> simp only [EntryReal] at he ⊢
  rw [← ht]; exact he

/-- A `finally` that owes nothing (`selfOwes = false`) owns only fields of types that need no
destruction. -/
theorem selfOwes_md {h : String} {hd : HandlerDecl} {fs : List (String × Bool)}
    (hh : findHandler p h = some hd) (hs : selfOwes p h fs = false) {q : Param}
    (hq : q ∈ hd.fields) (ho : fs.lookup q.name = some true) : md p q.ty = false := by
  simp only [selfOwes, hh, Option.map_some, Option.getD_some, List.any_eq_false] at hs
  have := hs q hq
  simpa [ho] using this

/-- A field `self` owns, present, is owned or of a type that needs no destruction, once `finally`
owes nothing. -/
theorem selfOwns_or_md {h : String} {hd : HandlerDecl} {fs : List (String × Bool)} {f : String}
    (hh : findHandler p h = some hd) (hs : selfOwes p h fs = false)
    (hf : ∀ f ∈ fs, ∃ q ∈ hd.fields, q.name = f.1) (ho : fs.lookup f = some true) :
    ∃ q ∈ hd.fields, q.name = f ∧ md p q.ty = false := by
  obtain ⟨q, hq, hqn⟩ := hf _ (mem_of_lookup ho)
  exact ⟨q, hq, hqn, selfOwes_md hh hs hq (by rw [hqn]; exact ho)⟩

/-- A field two ownership lists of the same fields do not track, neither does. -/
theorem lookup_eq_none_of_keys {f : String} : ∀ {fs gs : List (String × Bool)},
    fs.map (·.1) = gs.map (·.1) → gs.lookup f = none → fs.lookup f = none
  | [], _, _, _ => rfl
  | (a, x) :: fs, (b, y) :: gs, h, hg => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases hfa : (f == a)
    · simp only [List.lookup, hfa] at hg ⊢; exact lookup_eq_none_of_keys h hg
    · simp [List.lookup, hfa] at hg
  | _ :: _, [], h, _ => by simp at h

/-- `self`'s realisation reads only its handler and the fields it tracks, and of those it owns,
their presence: one owned after is owned before; one owned before and not after is of a type that
needs no destruction (the context before owed nothing). -/
theorem entryReal_self {σ : Store} {h g : String} {a b : Option (List (String × Bool))}
    {bd : Bind} (hh : h = g) (hn : a.map (·.map (·.1)) = b.map (·.map (·.1)))
    (hpres : ∀ gs, b = some gs → ∀ f, gs.lookup f = some true →
      ∃ fs, a = some fs ∧ fs.lookup f = some true)
    (hdrop : ∀ fs gs, a = some fs → b = some gs → ∀ f, fs.lookup f = some true →
      gs.lookup f = some true ∨ selfOwes p h fs = false)
    (he : EntryReal p C σ (.selfS h a) bd) : EntryReal p C σ (.selfS g b) bd := by
  subst hh
  cases bd <;> simp only [EntryReal] at he ⊢
  obtain ⟨inst, hd, caps, h1, h2, h3, ha, h4, h5⟩ := he
  refine ⟨inst, hd, caps, h1, h2, h3, ha, fun gs hb => ⟨fun f hf => ?_, fun f hf => ?_,
    fun f v hv => ?_, fun q hq hqn => ?_⟩, fun hbs => h5 (by cases a <;> cases b <;> simp_all)⟩
  · cases a with
    | none => rw [hb] at hn; cases hn
    | some fs =>
      rw [hb] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      have : f.1 ∈ fs.map (·.1) := by rw [hn]; exact List.mem_map_of_mem hf
      obtain ⟨f', hf', he'⟩ := List.mem_map.mp this
      obtain ⟨q, hq, hqn⟩ := (h4 fs rfl).1 f' hf'
      exact ⟨q, hq, hqn.trans he'⟩
  · obtain ⟨fs, rfl, hfs⟩ := hpres gs hb f hf
    exact (h4 fs rfl).2.1 f hfs
  · cases a with
    | none => rw [hb] at hn; cases hn
    | some fs =>
      rcases (h4 fs rfl).2.2.1 f v hv with ho | hm
      · rcases hdrop fs gs rfl hb f ho with hg | hs
        · exact .inl hg
        · exact .inr (selfOwns_or_md h3 hs (h4 fs rfl).1 ho)
      · exact .inr hm
  · cases a with
    | none => rw [hb] at hn; cases hn
    | some fs =>
      rw [hb] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      exact (h4 fs rfl).2.2.2 q hq (lookup_eq_none_of_keys hn hqn)

/-- The guarded expression completed: giving the guard's locals back keeps the context realised. -/
theorem real_restore {σ : Store} :
    ∀ {Γ Δ : Ctx} {env : Env}, Real p C σ Γ env → Real p C σ (Ctx.restore Γ Δ) env
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | (_, a) :: _, (_, b) :: _, (_, bd) :: _, ⟨hxz, he, hr⟩ => by
    refine ⟨hxz, ?_, real_restore hr⟩
    cases a <;> cases b <;> first | exact he | (cases bd <;> exact he)
  | _ :: _, _ :: _, [], h => absurd h id

/-- `walk` passes a location in a store whose cells, instances and objects agree wherever it goes
(`LocHolds` reads the root's storage only, and an object's type). -/
def RootSame (σ σ' : Store) (l : Loc) : Prop :=
  (∀ c, l.root = .cell c → σ'.cells[c]? = σ.cells[c]?) ∧
  (∀ i f, l.root = .field i f → σ'.insts[i]? = σ.insts[i]?)

theorem locHolds_mono {σ σ' : Store} : ∀ {l : Loc} {v : Value}, RootSame σ σ' l →
    LocHolds σ l v → LocHolds σ' l v
  | .cell c, _, ⟨hc, _⟩, ⟨cell, h1, h2, h3⟩ => ⟨cell, (hc c rfl).trans h1, h2, h3⟩
  | .field i f, _, ⟨_, hi⟩, ⟨inst, h1, h2, h3⟩ => ⟨inst, (hi i f rfl).trans h1, h2, h3⟩
  | .obj _, _, _, h => h
  | .box _, _, _, h => h
  | .payload b _ _, _, ⟨hc, hi⟩, ⟨ty, ps, h1, h2⟩ =>
    ⟨ty, ps, locHolds_mono (l := b) ⟨fun c h => hc c h, fun i f h => hi i f h⟩ h1, h2⟩
  | .member b _, _, ⟨hc, hi⟩, ⟨o, fs, j, h1, h2⟩ =>
    ⟨o, fs, j, locHolds_mono (l := b) ⟨fun c h => hc c h, fun i f h => hi i f h⟩ h1, h2⟩

theorem locOK_mono {σ σ' : Store} (ho : ObjsLe σ σ') {l : Loc} {ep : Access} {u : Ty}
    (hs : RootSame σ σ' l) (h : LocOK p σ l ep u) : LocOK p σ' l ep u := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨fun i f hr => ?_, fun hn => ?_⟩
  · rw [hs.2 i f hr]; exact h0 i f hr
  · obtain ⟨v, h1, h2⟩ := h1 hn
    exact ⟨v, locHolds_mono hs h1, vty_mono ho h2⟩

theorem mem_cellsOf {c : Nat} : ∀ {env : Env} {y : String}, (y, Bind.cell c) ∈ env → c ∈ cellsOf env
  | [], _, h => nomatch h
  | (z, b) :: env, y, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [cellsOf]
    · have := mem_cellsOf h
      cases b <;> simp [cellsOf, this]

theorem envAt_cell_mem {env : Env} {n c : Nat} (h : envAt env n = some (.cell c)) :
    c ∈ cellsOf env := by
  unfold envAt at h
  obtain ⟨yb, hyb, he⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_reverse.mp (List.mem_of_getElem? hyb)
  obtain ⟨y, b⟩ := yb
  simp only at he; subst he
  exact mem_cellsOf hm

theorem nodeRoot_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {w : Nat}
    {o : Node} {l : Loc} (h : NodeRoot σ Γ env w o l) : NodeRoot σ' Γ env w o l := by
  cases o <;> simp only [NodeRoot] at h ⊢ <;> try exact h
  obtain ⟨i, j, f, h1, h2, h3⟩ := h
  exact ⟨i, j, f, h1, h2, h3.imp id fun ⟨a, b⟩ => ⟨a, enters_mono hi b⟩⟩

/-- What realisation with origins reads of the store: the borrow locals' cells, the storage their
roots are in, and the instances' kinds. -/
theorem orgReal_mono {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat} (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hroot : ∀ n r c cell l ep wr, Γ.ent n = some (.ref r) → envAt env n = some (.cell c) →
      σ.cells[c]? = some cell → cell.val = some (.ref l ep wr) → Γ.alive p r.os = true →
      RootSame σ σ' l)
    (h : OrgReal p σ Γ env w) : OrgReal p σ' Γ env w := by
  intro n r c cell v hn hce hcell hv l ep u wr hvl hty hal
  have hmem : c ∈ cellsOf env := envAt_cell_mem hce
  rw [hc c hmem] at hcell
  subst hvl
  obtain ⟨⟨o, ho', hroot'⟩, hok⟩ := h n r c cell _ hn hce hcell hv l ep u rfl hty hal
  exact ⟨⟨o, ho', nodeRoot_mono hi hroot'⟩,
    locOK_mono ho (hroot n r c cell l ep wr hn hce hcell hv hal) hok⟩

/-! ## Realisation with origins (W₄): what the locals-only scaffold makes of it -/

theorem Ctx.ent_mem {Γ : Ctx} {n : Nat} {e : Entry} (h : Γ.ent n = some e) : ∃ y, (y, e) ∈ Γ := by
  unfold Ctx.ent at h
  obtain ⟨ye, hye, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ye.1, List.mem_reverse.mp (List.mem_of_getElem? hye)⟩

theorem Ctx.NoRef.ent {Γ : Ctx} (ho : Ctx.NoRef Γ) {n : Nat} {e : Entry} (h : Γ.ent n = some e) :
    Entry.noRef e = true := by
  obtain ⟨y, hy⟩ := Ctx.ent_mem h
  exact ho _ hy

theorem Ctx.NoRef.ent_ne_ref {Γ : Ctx} (ho : Ctx.NoRef Γ) {n : Nat} {r : RefE} :
    Γ.ent n ≠ some (.ref r) := fun h => by simpa [Entry.noRef] using ho.ent h

theorem orgReal_of_noRef {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (ho : Ctx.NoRef Γ) :
    OrgReal p σ Γ env w :=
  fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref


/-- The abort order keeps each entry's kind and a local's type, so whether it is a borrow. -/
theorem Entry.noRef_gle {a b : Entry} (h : Entry.GLe p a b) : Entry.noRef a = Entry.noRef b := by
  cases a <;> cases b <;> simp_all [Entry.GLe, Entry.noRef]


theorem Ctx.NoRef.tail {y : String} {e : Entry} {Γ : Ctx} (h : Ctx.NoRef ((y, e) :: Γ)) :
    Ctx.NoRef Γ :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Ctx.NoRef.head {y : String} {e : Entry} {Γ : Ctx} (h : Ctx.NoRef ((y, e) :: Γ)) :
    Entry.noRef e = true :=
  h (y, e) List.mem_cons_self

theorem Ctx.NoRef.cons {y : String} {e : Entry} {Γ : Ctx} (he : Entry.noRef e = true)
    (h : Ctx.NoRef Γ) : Ctx.NoRef ((y, e) :: Γ) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem Ctx.NoRef.append {Γ Δ : Ctx} (h1 : Ctx.NoRef Γ) (h2 : Ctx.NoRef Δ) :
    Ctx.NoRef (Γ ++ Δ) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- `chk` keeps `NoRef` either way: `GLe` keeps each entry's kind and a local's type. -/
theorem Ctx.NoRef.gle : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → (Ctx.NoRef Γ ↔ Ctx.NoRef Δ)
  | [], [], _ => ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | (_, a) :: _, (_, b) :: _, ⟨_, h2, h3⟩ => by
    have ih := Ctx.NoRef.gle h3
    refine ⟨fun h => Ctx.NoRef.cons ((Entry.noRef_gle h2).symm.trans h.head) (ih.1 h.tail),
      fun h => Ctx.NoRef.cons ((Entry.noRef_gle h2).trans h.head) (ih.2 h.tail)⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Ctx.NoRef.of_gle {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) (hd : Ctx.NoRef Δ) : Ctx.NoRef Γ :=
  (Ctx.NoRef.gle h).2 hd

theorem Ctx.NoRef.of_gle' {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) (hg : Ctx.NoRef Γ) : Ctx.NoRef Δ :=
  (Ctx.NoRef.gle h).1 hg

theorem Ctx.NoRef.of_le {Γ Δ : Ctx} (h : Ctx.Le p Γ Δ) (hg : Ctx.NoRef Γ) : Ctx.NoRef Δ :=
  Ctx.NoRef.of_gle (Ctx.GLe.of_le h) hg

theorem Ctx.NoRef.hold (H : List String) {Γ : Ctx} (h : Ctx.NoRef Γ) : Ctx.NoRef (Γ.hold H) := by
  intro x hx
  obtain ⟨⟨y, e⟩, hm, rfl⟩ := List.mem_map.mp hx
  have := h _ hm
  dsimp only
  split
  · cases e with
    | loc t o => cases o <;> simp_all [Entry.hold, Entry.noRef]
    | _ => simp_all [Entry.hold, Entry.noRef]
  · exact this

theorem Ctx.NoRef.of_hold (H : List String) {Γ : Ctx} (h : Ctx.NoRef (Γ.hold H)) : Ctx.NoRef Γ := by
  intro ye hye
  obtain ⟨y, e⟩ := ye
  have := h (y, if H.contains y then e.hold else e) (List.mem_map.mpr ⟨(y, e), hye, rfl⟩)
  dsimp only at this ⊢
  split at this
  · cases e with
    | loc t o => cases o <;> simp_all [Entry.hold, Entry.noRef]
    | _ => simp_all [Entry.hold, Entry.noRef]
  · exact this

theorem Ctx.NoRef.disown (x : String) {Γ : Ctx} (h : Ctx.NoRef Γ) : Ctx.NoRef (Γ.disown x) :=
  Ctx.NoRef.of_gle (Ctx.GLe.disown (p := default) x Γ) h

theorem Ctx.NoRef.restore : ∀ {Γ Δ : Ctx}, Ctx.NoRef Γ → Ctx.NoRef (Ctx.restore Γ Δ)
  | [], _, h => h
  | _ :: _, [], h => h
  | (y, a) :: Γ, (_, b) :: Δ, h => by
    refine Ctx.NoRef.cons ?_ (Ctx.NoRef.restore h.tail)
    have := h.head
    cases a <;> cases b <;> simp_all [Entry.restore, Entry.noRef]

theorem Ctx.NoRef.find {Γ : Ctx} (h : Ctx.NoRef Γ) :
    ∀ {x : String} {e : Entry}, Γ.find x = some e → Entry.noRef e = true := by
  induction Γ with
  | nil => intro x e hf; simp [Ctx.find] at hf
  | cons ye Γ ih =>
    obtain ⟨y, e'⟩ := ye
    intro x e hf
    simp only [Ctx.find] at hf
    split at hf
    · cases hf; exact h.head
    · exact ih h.tail hf

theorem Ctx.NoRef.find_ne_ref {Γ : Ctx} (h : Ctx.NoRef Γ) (x : String) (r : RefE) :
    Γ.find x ≠ some (.ref r) := fun hf => by simpa [Entry.noRef] using h.find hf

theorem Ctx.NoRef.find_loc {Γ : Ctx} (h : Ctx.NoRef Γ) {x : String} {t : Ty} {o : Bool}
    (hf : Γ.find x = some (.loc t o)) : isRefTy t = false := by
  simpa [Entry.noRef] using h.find hf

theorem Ctx.NoRef.find_held {Γ : Ctx} (h : Ctx.NoRef Γ) {x : String} {t : Ty}
    (hf : Γ.find x = some (.held t)) : isRefTy t = false := by
  simpa [Entry.noRef] using h.find hf



/-! ## W₄'s borrow rules on contexts without borrow locals

Whatever `Ctx.excl`, `modesOk`, `loanBad` and `reentryOk` say, a use, kill, prune or retire of a
context without borrow locals that succeeds leaves it as it was. -/

theorem Ctx.killIn_noRef {Δ : Ctx} {bad : Node → Bool} :
    ∀ {Γ : Ctx}, Ctx.NoRef Γ → Ctx.killIn Δ bad Γ = some Γ
  | [], _ => rfl
  | (y, e) :: Γ, h => by
    have he := h.head
    have ih := Ctx.killIn_noRef (Δ := Δ) (bad := bad) h.tail
    cases e <;> simp_all [Entry.noRef, Ctx.killIn]

theorem Ctx.kill_noRef {Γ : Ctx} (h : Ctx.NoRef Γ) (bad : Node → Bool) : Γ.kill bad = some Γ :=
  Ctx.killIn_noRef h

theorem Ctx.use_noRef {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} (ho : Ctx.NoRef Γ)
    (h : Γ.use p E hs = some Γ') : Γ' = Γ := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · rw [Ctx.kill_noRef ho] at h; exact (Option.some.inj h).symm

theorem Ctx.prune_noRef {Γ : Ctx} (h : Ctx.NoRef Γ) : Γ.prune = Γ := by
  unfold Ctx.prune
  conv => rhs; rw [← List.map_id Γ]
  refine List.map_congr_left fun ye hye => ?_
  obtain ⟨y, e⟩ := ye
  have := h _ hye
  cases e <;> simp_all [Entry.noRef]

theorem Ctx.retire_noRef {Γ : Ctx} (h : Ctx.NoRef Γ) (n : Nat) (f : Option String) :
    Γ.retire n f = some Γ :=
  Ctx.kill_noRef h _

theorem callUse_noRef {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (ho : Ctx.NoRef Γ) (h : callUse p C Γ f caps hs = some Γ') : Γ' = Γ := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact Ctx.use_noRef ho h

theorem finUse_noRef {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (ho : Ctx.NoRef Γ) (hu : finUse p h caps Γ hs = some Γ') : Γ' = Γ := by
  unfold KW.W2.finUse at hu
  split at hu
  · exact (Option.some.inj hu).symm
  · exact Ctx.use_noRef ho hu

theorem finArrs_noRef {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, (∀ r ∈ rs, Ctx.NoRef r.ctx) → finArrs p h caps rs = some rs' → rs' = rs
  | [], rs', _, hf => by simp only [finArrs, Option.some.injEq] at hf; exact hf.symm
  | r :: rs, rs', ho, hf => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs'' hL hrs
      cases hf
      rw [finUse_noRef (ho r List.mem_cons_self) hL,
        finArrs_noRef (fun r' h' => ho r' (List.mem_cons_of_mem _ h')) hrs]
    · contradiction

theorem guardNames_noRef {Γ : Ctx} (h : Ctx.NoRef Γ) (H : List String) : guardNames Γ H = H := by
  unfold guardNames
  rw [List.flatMap_eq_nil_iff.mpr, List.append_nil]
  intro y _
  split
  · rename_i r hf; exact absurd hf (h.find_ne_ref y r)
  · rfl
theorem real_length {σ : Store} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.length = env.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [real_length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem real_get {σ : Store} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → ∀ (i : Nat) (y : String)
    (e : Entry), Γ[i]? = some (y, e) → ∃ b, env[i]? = some (y, b) ∧ EntryReal p C σ e b
  | [], [], _, _, _, _, h => by simp at h
  | (x, a) :: Γ, (x', b) :: env, ⟨hx, he, hr⟩, i, y, e, h => by
    cases i with
    | zero => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨b, by simp [hx], he⟩
    | succ i => simpa using real_get hr i y e (by simpa using h)
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => absurd h id

/-- The entry at level `n` is realized by the binding at level `n`. -/
theorem real_ent {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {n : Nat} {e : Entry}
    (hn : Γ.ent n = some e) : ∃ b, envAt env n = some b ∧ EntryReal p C σ e b := by
  unfold Ctx.ent at hn
  obtain ⟨⟨y, e'⟩, hye, rfl⟩ := Option.map_eq_some_iff.mp hn
  have hl := real_length hr
  have hlt : n < Γ.length := by
    have := (List.getElem?_eq_some_iff.mp hye).1; simpa using this
  rw [List.getElem?_reverse hlt] at hye
  obtain ⟨b, hb, he⟩ := real_get hr _ y e' hye
  refine ⟨b, ?_, he⟩
  unfold envAt
  rw [List.getElem?_reverse (by omega), ← hl, hb]
  rfl

/-- The binding at level `n` realizes the entry at level `n`. -/
theorem real_envAt {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {n : Nat} {b : Bind}
    (hb : envAt env n = some b) : ∃ e, Γ.ent n = some e ∧ EntryReal p C σ e b := by
  have hl := real_length hr
  have hlt : n < env.length := by
    unfold envAt at hb
    obtain ⟨ye, hye, -⟩ := Option.map_eq_some_iff.mp hb
    have := (List.getElem?_eq_some_iff.mp hye).1
    simpa using this
  obtain ⟨e, he⟩ : ∃ e, Γ.ent n = some e := by
    unfold Ctx.ent
    have : n < Γ.reverse.length := by simp; omega
    exact ⟨(Γ.reverse[n]'this).2, by simp [List.getElem?_eq_getElem this]⟩
  obtain ⟨b', hb', her⟩ := real_ent hr he
  rw [hb] at hb'; cases hb'
  exact ⟨e, he, her⟩

/-- A realized capability's instance exists. -/
theorem real_cap_lt {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {l c : Nat}
    (hl : envAt env l = some (.cap c)) : c < σ.insts.length := by
  obtain ⟨e, -, her⟩ := real_envAt hr hl
  have key : ∀ {s : Sig}, Serves p C σ s c → c < σ.insts.length := fun hs => by
    obtain ⟨inst, hi⟩ := serves_inst hs
    exact (List.getElem?_eq_some_iff.mp hi).1
  cases e <;> simp only [EntryReal] at her
  · exact key her
  · exact key her

/-- A realized borrow local has a borrow type. -/
theorem real_ent_ref {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {n : Nat} {r : RefE}
    (hn : Γ.ent n = some (.ref r)) : ∃ u, r.ty = .ref u := by
  obtain ⟨b, -, he⟩ := real_ent hr hn
  cases b <;> simp only [EntryReal] at he
  exact he.1

theorem Ctx.ent_lt {Γ : Ctx} {n : Nat} {e : Entry} (h : Γ.ent n = some e) : n < Γ.length := by
  unfold Ctx.ent at h
  obtain ⟨ye, hye, -⟩ := Option.map_eq_some_iff.mp h
  have := (List.getElem?_eq_some_iff.mp hye).1
  simpa using this

theorem Ctx.entTy_of_ent {Γ : Ctx} {n : Nat} {e : Entry} (h : Γ.ent n = some e) :
    Ctx.entTy Γ n = Entry.ty? e := by
  simp [Ctx.entTy, h]

theorem Ctx.reachF_self (Γ : Ctx) : ∀ (k : Nat) (os : List Node), os ⊆ Γ.reachF k os
  | 0, _ => fun _ h => h
  | _ + 1, _ => fun _ h => List.mem_append_left _ h

/-- A node alive in `Γ` names a level `Γ` has. -/
theorem nodeOk_lvl_lt {Γ : Ctx} {o : Node} {m : Nat} (h : Γ.nodeOk p o = true)
    (hl : o.lvl = some m) : m < Γ.length := by
  cases o with
  | loc n | state n | field n _ =>
    simp only [Node.lvl, Option.some.injEq] at hl; subst hl
    cases he : Γ.ent n with
    | none => simp [Ctx.nodeOk, he] at h
    | some e => exact Ctx.ent_lt he
  | variant n _ =>
    simp only [Node.lvl, Option.some.injEq] at hl; subst hl
    simpa [Ctx.nodeOk] using h
  | _ => simp [Node.lvl] at hl

/-- Origins alive in `Γ` are live there. -/
theorem osLive_of_alive {Γ : Ctx} {os : List Node} (h : Γ.alive p os = true) :
    OsLive Γ.length os := by
  refine ⟨fun hs => ?_, fun o ho m hm => ?_⟩
  · have := List.all_eq_true.mp h _ (Ctx.reachF_self Γ _ os hs)
    simp [Ctx.nodeOk] at this
  · exact nodeOk_lvl_lt (List.all_eq_true.mp h _ (Ctx.reachF_self Γ _ os ho)) hm

/-- A clause's or `finally`'s `self` is bound to an active instance of its handler. -/
theorem real_self {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {m i : Nat}
    {hn : String} {own : Option (List (String × Bool))} (he : Γ.ent m = some (.selfS hn own))
    (hb : envAt env m = some (.selfInst i)) :
    ∃ inst hd caps, σ.insts[i]? = some inst ∧ inst.kind = .user hd caps ∧ inst.active = true ∧
      findHandler p hn = some hd := by
  obtain ⟨b, hb', her⟩ := real_ent hr he
  rw [hb] at hb'; cases hb'
  obtain ⟨inst, hd, caps, h1, h2, h3, h4, -⟩ := her
  exact ⟨inst, hd, caps, h1, h2, h4, h3⟩

/-- A clause's or `finally`'s `self` of a `shared` handler is bound to an active instance whose
handler is `shared` (5b). -/
theorem real_sharedSelf {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {m i : Nat}
    {hn : String} {own : Option (List (String × Bool))} (he : Γ.ent m = some (.selfS hn own))
    (hb : envAt env m = some (.selfInst i)) (hs : handlerShared p hn = true) :
    ∃ inst hd caps, σ.insts[i]? = some inst ∧ inst.kind = .user hd caps ∧ inst.active = true ∧
      hd.shared = true := by
  obtain ⟨inst, hd, caps, h1, h2, h4, h3⟩ := real_self hr he hb
  refine ⟨inst, hd, caps, h1, h2, h4, ?_⟩
  simp only [handlerShared, h3, Option.any_some] at hs
  exact hs

/-- A chain's first hop (5c-param, 5c-res): a live cell below the watermark, one of the hops `R`,
holding a value of the borrowed type, or (decision 797) a payload of the enum in such a cell,
present, of a payload type. -/
theorem extR_ref {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc} {ep : Access}
    {wr : Bool} (h : ExtR p σ w R (.ref u) (.ref l ep wr)) :
    (∃ c, l = .cell c ∧ c < w ∧ R l u ∧ isCont u = false ∧ isMutRef u = false ∧
      FrozenOK σ (.ref l ep wr) ∧ ep.inst = [] ∧
      ∃ v, LocHolds σ (.cell c) v ∧ VTy p σ v u ∧ ExtR p σ w R u v) ∨
    (∃ c x j, l = .payload (.cell c) x j ∧ c < w ∧ R l u ∧ payloadW2 u = true ∧
      W4.payLast p = true ∧ FrozenOK σ (.ref l ep wr) ∧ ep.inst = [] ∧
      ∃ v, LocHolds σ l v ∧ VTy p σ v u) := by
  cases l with
  | cell c => exact .inl ⟨c, rfl, h⟩
  | payload b x j =>
    cases b with
    | cell c => exact .inr ⟨c, x, j, rfl, h⟩
    | _ => simp [ExtR] at h
  | _ => simp [ExtR] at h

/-- A chain's first hop is a location rooted at a cell below the watermark, one of the hops `R`,
holding a value of the borrowed type. -/
theorem extR_loc {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc} {ep : Access}
    {wr : Bool} (h : ExtR p σ w R (.ref u) (.ref l ep wr)) :
    ∃ c, (l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j) ∧ c < w ∧ R l u ∧
      ∃ v, LocHolds σ l v ∧ VTy p σ v u := by
  rcases extR_ref h with ⟨c, rfl, h1, h2, -, -, -, -, v, h3, h4, -⟩ |
    ⟨c, x, j, rfl, h1, h2, -, -, -, -, h3⟩
  · exact ⟨c, .inl rfl, h1, h2, v, h3, h4⟩
  · exact ⟨c, .inr ⟨x, j, rfl⟩, h1, h2, h3⟩

/-- A value a chain starts at is no writing borrow, and a shared one is calm since its epoch. -/
theorem frozenOK_of_extR {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {v : Value}
    (h : ExtR p σ w R (.ref u) v) : FrozenOK σ v := by
  cases v with
  | ref l ep wr =>
    rcases extR_ref h with ⟨_, _, _, _, _, _, hf, -⟩ | ⟨_, _, _, _, _, _, _, _, hf, -⟩ <;> exact hf
  | _ => exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

/-- A chain's first hop records no instance. -/
theorem extR_inst {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc} {ep : Access}
    {wr : Bool} (h : ExtR p σ w R (.ref u) (.ref l ep wr)) : ep.inst = [] := by
  rcases extR_ref h with ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;> exact h

/-- A chain's first hop's location is rooted at a cell. -/
theorem Loc.root_of_cases {l : Loc} {c : Nat}
    (h : l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j) : l.root = .cell c := by
  rcases h with rfl | ⟨x, j, rfl⟩ <;> rfl

/-- A chain at a type of no payload: its first hop is a cell (5c-param). -/
theorem extOK_ref {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc} {ep : Access}
    {wr : Bool} (hu : payloadW2 u = false) (h : ExtR p σ w R (.ref u) (.ref l ep wr)) :
    ∃ c, l = .cell c ∧ c < w ∧ isCont u = false ∧
      ∃ v, LocHolds σ (.cell c) v ∧ VTy p σ v u ∧ ExtR p σ w R u v := by
  rcases extR_ref h with ⟨c, h1, h2, -, h3, -, -, -, h4⟩ | ⟨-, -, -, -, -, -, hp, -⟩
  · exact ⟨c, h1, h2, h3, h4⟩
  · rw [hu] at hp; cases hp

theorem vty_of_scalar {σ : Store} {v : Value} {t : Ty} (h : ScalarVTy v t) : VTy p σ v t := by
  cases v <;> cases t <;> simp_all [ScalarVTy, VTy]

/-- A payload of a variant's declared types: the scalar at an index of them. -/
theorem payVTy_get : ∀ {pl : List (Option Value)} {ts : List Ty} {j : Nat} {u : Ty}, PayVTy pl ts →
    ts[j]? = some u → ∃ v, pl[j]? = some (some v) ∧ ScalarVTy v u
  | [], [], _, _, _, h => by simp at h
  | some v :: _, _ :: _, 0, _, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    exact ⟨v, rfl, h.1⟩
  | some _ :: pl, _ :: ts, j + 1, _, h, hj => by
    simp only [List.getElem?_cons_succ] at hj ⊢
    exact payVTy_get h.2 hj
  | none :: _, _ :: _, _, _, h, _ => by simp [PayVTy] at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [PayVTy] at h

/-- Step 6a: a cell holding an enum of `en`, in the variant `x` a payload borrow was taken in
(`VarOK`), holds at payload `j` a scalar of the type `x`'s declaration gives it. -/
theorem locHolds_payload {σ : Store} {c : Nat} {x : String} {j : Nat} {u : Ty} {en : String}
    {v : Value} (hh : LocHolds σ (.cell c) v) (hv : VTy p σ v (.enum en))
    (hvar : ∀ cell ty y ps, σ.cells[c]? = some cell → cell.val = some (.enum ty y ps) → y = x)
    (hpay : ∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = x →
      vd.payload[j]? = some u) :
    ∃ v', LocHolds σ (.payload (.cell c) x j) v' ∧ VTy p σ v' u := by
  obtain ⟨cell, h1, h2, h3⟩ := hh
  cases v with
  | enum ty y pl =>
    simp only [VTy] at hv
    obtain ⟨-, -, -, ed, vd, hed, hvd, hvn, hpl⟩ := hv
    have hyx := hvar cell ty y pl h1 h3
    subst hyx
    obtain ⟨v', hj, hs⟩ := payVTy_get hpl (hpay ed vd hed hvd hvn)
    exact ⟨v', ⟨ty, pl, ⟨cell, h1, h2, h3⟩, hj⟩, vty_of_scalar hs⟩
  | _ => simp [VTy] at hv

/-- The cell of an alive local of a type that is no continuation holds a value of that type (an
owned or held local's by realization, a copy one's by `CellRooted.copy`). -/
theorem cell_holds_of_alive {σ : Store} {Γ : Ctx} {env : Env} {m c : Nat} {u : Ty}
    (hr : Real p C σ Γ env) (hc : CellRooted p σ Γ env) (hce : envAt env m = some (.cell c))
    (hty : Ctx.entTy Γ m = some u) (hnc : isCont u = false) (hok : Γ.nodeOk p (.loc m) = true) :
    ∃ v', LocHolds σ (.cell c) v' ∧ VTy p σ v' u := by
  obtain ⟨e, he⟩ : ∃ e, Γ.ent m = some e := by
    simp only [Ctx.entTy] at hty
    cases h' : Γ.ent m with
    | none => rw [h'] at hty; simp at hty
    | some e => exact ⟨e, rfl⟩
  rw [Ctx.entTy_of_ent he] at hty
  obtain ⟨b, hb, her⟩ := real_ent hr he
  rw [hce] at hb; cases hb
  have key : ∀ {t0 : Ty} {o : Bool}, CellReal p σ c t0 o → t0 = u →
      (o = true ∨ ∃ cell, σ.cells[c]? = some cell ∧ cell.val.isSome = true) →
      ∃ v', LocHolds σ (.cell c) v' ∧ VTy p σ v' u := by
    intro t0 o hcr ht0 hown
    subst ht0
    obtain ⟨cell, h1, h2, h3, h4, -⟩ := hcr
    have hsome : cell.val.isSome = true := by
      rcases hown with ho | ⟨cell', h1', h2'⟩
      · exact h3 ho
      · rw [h1] at h1'; cases h1'; exact h2'
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨v', ⟨cell, h1, h2, hv'⟩, vty_of_vtyC (h4 v' hv') hnc⟩
  cases e with
  | loc t0 o =>
    simp only [Entry.ty?, Option.some.injEq] at hty
    refine key her hty ?_
    cases o
    · simp only [Ctx.nodeOk, he, Bool.false_or] at hok
      exact .inr (hc.copy m _ t0 c he rfl hok hce)
    · exact .inl rfl
  | held t0 =>
    simp only [Entry.ty?, Option.some.injEq] at hty
    exact key her hty (.inl rfl)
  | ref r =>
    simp only [Entry.ty?, Option.some.injEq] at hty
    exact key her.2 hty (.inl rfl)
  | _ => simp [Entry.ty?] at hty

/-- A borrow local's value has the epoch facts its strong realization reads; a `match &mut`
binder's, a writing borrow into a payload of a local's cell, has them by `CellRooted.muVar`. -/
theorem CellRooted.base {σ : Store} {Γ : Ctx} {env : Env} (h : CellRooted p σ Γ env)
    {n : Nat} {r : RefE} {c : Nat} {cell : Cell} {v : Value} (hn : Γ.ent n = some (.ref r))
    (hl : OsLive Γ.length r.os) (hce : envAt env n = some (.cell c))
    (hcell : σ.cells[c]? = some cell) (hv : cell.val = some v) : EpochBase σ v := by
  cases hm : r.mu
  · exact (h.epoch n r c cell v hn hm hl hce hcell hv).base
  · have hvo := h.muVar n r c cell v hn hm hl hce hcell hv
    have hir := h.muInst n r c cell v hn hm hce hcell hv
    obtain ⟨m, c', ep, -, -, hv'⟩ := h.mu n r c cell _ hn hm hl hce hcell hv
    rcases hv' with ⟨rfl, -⟩ | ⟨x, j, rfl⟩ <;>
      exact ⟨fun _ _ _ _ h' _ => (by cases h'), hvo, fun _ _ _ _ _ _ h' _ => (by cases h'), hir⟩

/-- Steps 5a–6a (decisions W4g-2, W4i-2, W4k-1, W4o-2, W4w-1, W4z-1, 686): a borrow rooted in a
local's cell, in a field of a `self`, in a field of an instance a level's state stands for, or in a
payload of an enum local's cell, is realized strongly where its origins are alive, the local or
`self` being alive and realized, an exclusive field's borrow taken at the current entry count and a
payload's in the variant the cell holds; a parameter's referent (`ext`) by `ExtOK`. -/
theorem refReal_of_rooted {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hr : Real p C σ Γ env) (hc : CellRooted p σ Γ env)
    (hv : ValExt p σ w Γ env v t os) (hep : OsLive Γ.length os → EpochBase σ v) :
    RefReal p σ Γ env w v t os := by
  intro l ep u wr hvl ht hal
  rcases hv l ep u hvl ht (osLive_of_alive hal) with (⟨m, c, hm, hce, rfl, hty, hnc, -⟩ |
    ⟨m, i, hn, own, f, hm, hce, rfl, he, -, -⟩ | ⟨m, j, f, hm, ⟨i, hi, hji⟩, rfl, hfo, -⟩ |
    ⟨m, c, x, j, en, ⟨hm, -⟩, hce, rfl, hty, hpay, -⟩ |
    ⟨m, i, hn, own, f, x, j, en, ⟨-, hm, -⟩, hce, rfl, he, -⟩) | ⟨hx, hext⟩ |
    ⟨⟨hxo, -, ⟨c, x, j, rfl⟩, -, -⟩, hlt, -, v', hh, hvt⟩
  · have hmr : Node.loc m ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hm
    exact ⟨⟨.loc m, hmr, c, hce, rfl⟩, fun i f h => by simp [Loc.root] at h,
      fun _ => cell_holds_of_alive hr hc hce hty hnc (List.all_eq_true.mp hal _ hmr)⟩
  · have hmr : Node.field m f ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hm.1
    obtain ⟨inst, hd, caps, h1, h2, -, -⟩ := real_self hr he hce
    refine ⟨⟨.field m f, hmr, i, by simp [envInst, hce], rfl⟩, fun i' f' hr' => ?_,
      fun hn' => absurd rfl (hn' i f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    refine ⟨inst, hd, caps, h1, h2, ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst', h1', he'⟩ := (hep (osLive_of_alive hal)).1 _ _ ep hvl
        ⟨inst, hd, caps, h1, h2, hsh⟩
      rw [h1] at h1'; cases h1'
      exact .inr he'
    · exact .inl rfl
  · have hmr : Node.state m ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hm
    obtain ⟨inst, hd, caps, -, h1, h2, -⟩ := hfo
    refine ⟨⟨.state m, hmr, i, j, f, hi, rfl, hji⟩, fun i' f' hr' => ?_,
      fun hn' => absurd rfl (hn' j f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    refine ⟨inst, hd, caps, h1, h2, ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst', h1', he'⟩ := (hep (osLive_of_alive hal)).1 _ _ ep hvl
        ⟨inst, hd, caps, h1, h2, hsh⟩
      rw [h1] at h1'; cases h1'
      exact .inr he'
    · exact .inl rfl
  · have hmr : Node.loc m ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hm
    refine ⟨⟨.loc m, hmr, c, hce, rfl⟩, fun i f h => by simp [Loc.root] at h, fun _ => ?_⟩
    obtain ⟨v', hh, hvt⟩ := cell_holds_of_alive hr hc hce hty rfl (List.all_eq_true.mp hal _ hmr)
    exact locHolds_payload hh hvt (fun cell ty y ps h1 h2 =>
      (hep (osLive_of_alive hal)).2.1 c x j ep hvl cell ty y ps h1 h2) hpay
  · have hmr : Node.state m ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hm
    obtain ⟨inst, hd, caps, h1, h2, -, -⟩ := real_self hr he hce
    refine ⟨⟨.state m, hmr, i, i, f, by simp [envInst, hce], rfl, .inl rfl⟩, fun i' f' hr' => ?_,
      fun hn' => absurd rfl (hn' i f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    refine ⟨inst, hd, caps, h1, h2, ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst', h1', he', -⟩ := (hep (osLive_of_alive hal)).2.2.1 _ _ x j ep hvl
        ⟨inst, hd, caps, h1, h2, hsh⟩
      rw [h1] at h1'; cases h1'
      exact .inr he'
    · exact .inl rfl
  · subst hvl ht
    obtain ⟨c, hl, hcw, -, v', hhold, hvt⟩ := extR_loc hext
    have hroot := Loc.root_of_cases hl
    have hto : ∃ o ∈ Γ.reach os, NodeRoot σ Γ env w o l := by
      rcases hx with hx | hx
      · exact ⟨.ext, Ctx.reachF_self Γ Γ.length os hx, .inl ⟨c, hroot, hcw⟩⟩
      · exact ⟨.frame, Ctx.reachF_self Γ Γ.length os hx, .inl ⟨c, hroot, hcw⟩⟩
    exact ⟨hto, fun i f h => (by rw [hroot] at h; cases h), fun _ => ⟨v', hhold, hvt⟩⟩
  · have hcw := hlt c x j rfl
    have hto : ∃ o ∈ Γ.reach os, NodeRoot σ Γ env w o (.payload (.cell c) x j) := by
      rcases hxo with hx | hx
      · exact ⟨.ext, Ctx.reachF_self Γ Γ.length os hx, .inl ⟨c, rfl, hcw⟩⟩
      · exact ⟨.frame, Ctx.reachF_self Γ Γ.length os hx, .inl ⟨c, rfl, hcw⟩⟩
    exact ⟨hto, fun i f h => by simp [Loc.root] at h, fun _ => ⟨v', hh, hvt⟩⟩

/-- Step 5a: origins follow from rooting (decision W4g-2); 5c-param: a parameter's referent from
`ExtOK`. -/
theorem orgReal_of_rooted {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : Real p C σ Γ env)
    (hc : CellRooted p σ Γ env) (hx : CellsExt p σ w Γ env) : OrgReal p σ Γ env w :=
  fun n r c cell v hn hce hcell hv => refReal_of_rooted hr hc (hx n r c cell v hn hce hcell hv)
    (fun hl => hc.base hn hl hce hcell hv)

theorem RealW.mk' {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : Real p C σ Γ env)
    (hc : CellRooted p σ Γ env) (hx : CellsExt p σ w Γ env) : RealW p C σ Γ env w :=
  ⟨hr, orgReal_of_rooted hr hc hx, hc, hx⟩

/-- What `ValExt` says statically: the borrow is rooted (a parameter's referent is a cell, 6c: or
a payload of one). -/
theorem ValExt.rooted {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (h : ValExt p σ w Γ env v t os) : ValRooted p σ Γ env v t os := by
  intro l ep u wr hv ht hl
  rcases h l ep u hv ht hl with h | ⟨hx, he⟩ | h
  · exact .inl h
  · subst hv ht
    obtain ⟨c, hl, -⟩ := extR_loc he
    exact .inr (.inl ⟨hx, c, hl⟩)
  · exact .inr (.inr h.1)

/-- A borrow rooted by a local or a `self` is `ValExt`. -/
theorem ValExt.of_loc {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node}
    (h : ∀ l ep u, ∀ {wr}, v = .ref l ep wr → t = .ref u → OsLive Γ.length os →
      LocRooted p σ Γ env l u os) :
    ValExt p σ w Γ env v t os := fun l ep u _ hv ht hl => .inl (h l ep u hv ht hl)

theorem OuterIn.mono {os os' : List Node} (hs : os ⊆ os') (h : OuterIn os) : OuterIn os' :=
  h.imp (fun h => hs h) fun h => hs h

theorem OuterIn.reach {Γ : Ctx} {os : List Node} (h : OuterIn os) : OuterIn (Γ.reach os) :=
  h.mono fun _ hx => Ctx.reachF_self Γ Γ.length os hx

/-- Without `ext` or `frame` among the origins, rooting is `ValExt`. -/
theorem ValExt.of_rooted {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (h : ValRooted p σ Γ env v t os) (hx : ¬ OuterIn os) :
    ValExt p σ w Γ env v t os := fun l ep u _ hv ht hl =>
  (h l ep u hv ht hl).elim .inl fun h' => h'.elim (fun h' => absurd h'.1 hx) fun h' => absurd h'.1 hx

theorem ValExt.of_noRef {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (h : isRefTy t = false) : ValExt p σ w Γ env v t os :=
  fun _ _ _ _ _ ht => by subst ht; simp [isRefTy] at h

/-- A payload root survives more origins. -/
theorem PayRoot.mono_os {Γ : Ctx} {env : Env} {l : Loc} {u : Ty} {os os' : List Node}
    (hs : os ⊆ os') (h : PayRoot p Γ env l u os) : PayRoot p Γ env l u os' := by
  obtain ⟨m, c, x, j, en, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨m, c, x, j, en, ⟨hs h1, hs h2⟩, h3⟩

/-- A field payload root survives more origins (6d). -/
theorem FPayRoot.mono_os {Γ : Ctx} {env : Env} {l : Loc} {u : Ty} {os os' : List Node}
    (hs : os ⊆ os') (h : FPayRoot p Γ env l u os) : FPayRoot p Γ env l u os' := by
  obtain ⟨m, i, hn, own, f, x, j, en, ⟨h1, h2, h3⟩, h4⟩ := h
  exact ⟨m, i, hn, own, f, x, j, en, ⟨hs h1, hs h2, hs h3⟩, h4⟩

/-- An outer payload root survives more origins (6c). -/
theorem OutPayS.mono_os {l : Loc} {u : Ty} {os os' : List Node} (hs : os ⊆ os')
    (h : OutPayS p l u os) : OutPayS p l u os' :=
  ⟨h.1.mono hs, hs h.2.1, h.2.2⟩

theorem OutPay.mono_os {σ : Store} {w : Nat} {l : Loc} {u : Ty} {os os' : List Node}
    (hs : os ⊆ os') (h : OutPay p σ w l u os) : OutPay p σ w l u os' :=
  ⟨h.1.mono_os hs, h.2⟩

theorem ValExt.mono_os {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os os' : List Node} (hs : os ⊆ os') (h : ValExt p σ w Γ env v t os) :
    ValExt p σ w Γ env v t os' := by
  intro l ep u wr hv ht hl
  rcases h l ep u hv ht ⟨fun hm => hl.1 (hs hm), fun o ho => hl.2 o (hs ho)⟩ with
    (⟨m, c, hm, h1, h2, h3, h4⟩ | ⟨m, i, hn, own, f, hm, h1, h2, h3, h4, h5⟩ |
      ⟨m, j, f, hm, h1, h2, h3, h4⟩ | hpr) | ⟨hx, he⟩ | hop
  · exact .inl (.inl ⟨m, c, hs hm, h1, h2, h3, h4⟩)
  · exact .inl (.inr (.inl ⟨m, i, hn, own, f, ⟨hs hm.1, hs hm.2⟩, h1, h2, h3, h4, h5⟩))
  · exact .inl (.inr (.inr (.inl ⟨m, j, f, hs hm, h1, h2, h3, h4⟩)))
  · exact .inl (.inr (.inr (.inr (hpr.imp (·.mono_os hs) (·.mono_os hs)))))
  · exact .inr (.inl ⟨hx.mono hs, he⟩)
  · exact .inr (.inr (hop.mono_os hs))

/-- A value of its type, rooted (`ValExt`), taken at its exclusive instance's entry count,
arriving in a realized context. -/
theorem ValW.mk' {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hv : VTy p σ v t) (hroot : ValExt p σ w Γ env v t os)
    (hep : OsLive Γ.length os → EpochOK σ v) (hr : RealW p C σ Γ env w)
    (hm : isMutRef t = false) :
    ValW p σ Γ env w v t os :=
  ⟨hv, refReal_of_rooted hr.real hr.rooted hroot fun hl => (hep hl).base, hroot, fun hl _ => hep hl,
    fun _ hu => by subst hu; simp [isMutRef] at hm⟩

/-- `ValW.mk'` at any type: the epoch facts are asked only off `&mut`, which brings `MutW`. -/
theorem ValW.mkMut {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hv : VTy p σ v t) (hroot : ValExt p σ w Γ env v t os)
    (hep : OsLive Γ.length os → isMutRef t = false → EpochOK σ v) (hr : RealW p C σ Γ env w)
    (hw : ∀ u, t = .refMut u → MutW p σ Γ env w v u os) : ValW p σ Γ env w v t os :=
  ⟨hv, fun l ep u _ hvl ht hal => refReal_of_rooted hr.real hr.rooted hroot
    (fun hl => (hep hl (by rw [ht]; rfl)).base) l ep u hvl ht hal, hroot, hep, hw⟩

/-- A value in flight is rooted. -/
theorem ValW.rooted {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (h : ValW p σ Γ env w v t os) : ValRooted p σ Γ env v t os := h.ext.rooted

/-- No local of a copy type is unowned (a unit's entry context: its parameters are owned). -/
def Ctx.CopyOwned (p : Program) (Γ : Ctx) : Prop :=
  ∀ y t, (y, Entry.loc t false) ∈ Γ → copyTy p t = false

theorem Ctx.CopyOwned.of_owned {Γ : Ctx} (h : ∀ y t, (y, Entry.loc t false) ∉ Γ) :
    Ctx.CopyOwned p Γ := fun y t hm => absurd hm (h y t)

theorem Ctx.CopyOwned.append {Γ Δ : Ctx} (h1 : Ctx.CopyOwned p Γ) (h2 : Ctx.CopyOwned p Δ) :
    Ctx.CopyOwned p (Γ ++ Δ) := fun y t hm => (List.mem_append.mp hm).elim (h1 y t) (h2 y t)

theorem Ctx.CopyOwned.cons {y : String} {e : Entry} {Γ : Ctx} (he : ∀ t, e ≠ .loc t false)
    (h : Ctx.CopyOwned p Γ) : Ctx.CopyOwned p ((y, e) :: Γ) := fun z t hm => by
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm; exact absurd rfl (he t)
  · exact h z t hm

/-- A context none of whose capability instance entries knows its reach has `InstReach`
vacuously (a unit's parameters). -/
theorem InstReach.of_none {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ n ie, Γ.ent n = some (.inst ie) → ie.reach = none) : InstReach σ Γ env :=
  fun n ie ls _ he hr => by rw [h n ie he] at hr; cases hr

/-- A context none of whose capability instance entries knows its reach or op results has
`InstRes` vacuously (a unit's parameters). -/
theorem InstRes.of_none {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ n ie, Γ.ent n = some (.inst ie) → ie.reach = none ∧ ie.res = none) : InstRes σ Γ env :=
  fun n ie _ he _ => by
    obtain ⟨h1, h2⟩ := h n ie he
    exact ⟨by simp [h1, h2], fun rs hr => by rw [h2] at hr; cases hr⟩

/-- A context binding no `self` binds at most one. -/
theorem Ctx.SelfU.of_noSelf {Γ : Ctx} (h : ∀ y ∈ Γ, ∀ hn own, y.2 ≠ .selfS hn own) :
    Ctx.SelfU Γ :=
  fun m _ hn _ own _ hm _ => by obtain ⟨y, hy⟩ := Ctx.ent_mem hm; exact absurd rfl (h _ hy hn own)

theorem cellRooted_of_noRef {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (ho : Ctx.NoRef Γ) (hco : Ctx.CopyOwned p Γ) (hfree : SelfFree σ Γ env)
    (hfin : FinReach p σ Γ env) (hreach : InstReach σ Γ env) (hres : InstRes σ Γ env)
    (hci : CapsInst p Γ env) (hcov : Cover p σ Γ env) (hsu : Ctx.SelfU Γ)
    (hpres : PresEnv p σ Γ env) :
    CellRooted p σ Γ env := by
  refine ⟨fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref, fun n e t hn ht hr' => ?_,
    fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref, fun n e t c hn ht hcp hce => ?_,
    fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref, fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref,
    fun _ _ _ _ _ hn => absurd hn ho.ent_ne_ref,
    hfree, hfin, hreach, hres, hci, hcov, hsu, hpres⟩
  · have := ho.ent hn
    cases e <;> simp_all [Entry.ty?, Entry.noRef]
  · obtain ⟨b, hb, her⟩ := real_ent hr hn
    rw [hce] at hb; cases hb
    have key : ∀ {o : Bool}, CellReal p σ c t o → o = true →
        ∃ cell, σ.cells[c]? = some cell ∧ cell.val.isSome = true := fun hcr hot => by
      obtain ⟨cell, h1, -, h3, -⟩ := hcr; exact ⟨cell, h1, h3 hot⟩
    cases e with
    | loc t0 o =>
      simp only [Entry.ty?, Option.some.injEq] at ht; subst ht
      cases o
      · obtain ⟨y, hy⟩ := Ctx.ent_mem hn
        rw [hco y t0 hy] at hcp; cases hcp
      · exact key her rfl
    | held t0 => simp only [Entry.ty?, Option.some.injEq] at ht; subst ht; exact key her rfl
    | ref r => exact absurd hn ho.ent_ne_ref
    | _ => simp [Entry.ty?] at ht

/-- A context without borrow locals has every borrow local `ValExt` vacuously. -/
theorem CellsExt.of_noRef {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} (hw : Ctx.NoRef Γ) :
    CellsExt p σ w Γ env := fun _ _ _ _ _ hn => absurd hn hw.ent_ne_ref

/-- A context without borrow locals, owning its copy locals, realized binding by binding, whose
capabilities enter no clause `self` of it and reach a borrowing `finally`'s `self` they may enter,
and whose capability instances' reach and results are their instances', is realized with
origins. -/
theorem RealW.of_noRef {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : Real p C σ Γ env)
    (hw : Ctx.NoRef Γ) (hco : Ctx.CopyOwned p Γ) (hfree : SelfFree σ Γ env)
    (hfin : FinReach p σ Γ env) (hreach : InstReach σ Γ env) (hres : InstRes σ Γ env)
    (hci : CapsInst p Γ env) (hcov : Cover p σ Γ env) (hsu : Ctx.SelfU Γ)
    (hpres : PresEnv p σ Γ env) :
    RealW p C σ Γ env w :=
  ⟨hr, orgReal_of_noRef hw, cellRooted_of_noRef hr hw hco hfree hfin hreach hres hci hcov hsu hpres,
    CellsExt.of_noRef hw⟩

/-- A context that binds no borrowing `finally`'s `self` has the entry cover vacuously. -/
theorem FinReach.of_noFin {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ k hn fs, Γ.ent k = some (.selfS hn (some fs)) → handlerShared p hn = false →
      finBorrows p hn = false) : FinReach p σ Γ env :=
  fun k hn fs _ _ _ he hs hb => absurd hb (by rw [h k hn fs he hs]; simp)

theorem FinReach.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envAt env l = some (.cap c) → c < σ.insts.length)
    (h : FinReach p σ Γ env) : FinReach p σ' Γ env := fun k hn fs x l c he hs hb hk hl hen =>
  h k hn fs x l c he hs hb hk hl (enters_back hi (hc l c hl) hen)

/-- A context that binds no clause `self` has no capability entering one. -/
theorem SelfFree.of_none {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ m hn, Γ.ent m ≠ some (.selfS hn none)) : SelfFree σ Γ env :=
  fun m hn _ he => absurd he (h m hn)

theorem InstsLe.lt {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} (h : i < σ.insts.length) :
    i < σ'.insts.length := by
  obtain ⟨inst', h1, -⟩ := hi i (σ.insts[i]'h) (List.getElem?_eq_getElem h)
  exact (List.getElem?_eq_some_iff.mp h1).1

theorem SelfFree.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (h : SelfFree σ Γ env) : SelfFree σ' Γ env := fun m hn i he hb n c hc => by
  obtain ⟨hlt, hne⟩ := h m hn i he hb n c hc
  exact ⟨hi.lt hlt, fun hen => hne (enters_back hi hlt hen)⟩

theorem StRoot.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {m j : Nat}
    (h : StRoot σ Γ env m j) : StRoot σ' Γ env m j := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1, h2.imp id fun ⟨a, b⟩ => ⟨a, enters_mono hi b⟩⟩

/-- Rooting survives a store change that keeps the instances' kinds (5c-op-c: a capability's
instance enters the same ones, which have the same fields). -/
theorem LocRooted.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {l : Loc}
    {u : Ty} {os : List Node} (h : LocRooted p σ Γ env l u os) : LocRooted p σ' Γ env l u os :=
  h.imp id (Or.imp id (Or.imp (fun ⟨m, j, f, h1, h2, h3, h4, h5⟩ =>
    ⟨m, j, f, h1, h2.mono hi, h3, h4.mono hi, h5⟩) id))

theorem ValRooted.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {v : Value}
    {t : Ty} {os : List Node} (h : ValRooted p σ Γ env v t os) : ValRooted p σ' Γ env v t os :=
  fun l ep u _ hv ht hl => (h l ep u hv ht hl).imp (LocRooted.mono hi) id

/-- A live borrow of a field is of a `self` its origins name with its state (`ValRooted`): a
`shared` handler's, a clause's or a borrowing `finally`'s; or (5c-op-c) of an instance a level
whose state they name stands for, a field of it, in a program some of whose ops returns a borrow. -/
theorem valRooted_field {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty} {os : List Node}
    (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    (hvl : v = .ref (.field i f) ep wr) (ht : t = .ref u) (hl : OsLive Γ.length os) :
    (∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ envAt env m = some (.selfInst i) ∧
      Node.state m ∈ os ∧ (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true)) ∨
    (∃ m, Node.state m ∈ os ∧ StRoot σ Γ env m i ∧ FieldOf p σ i f u ∧ W4.opRetRef p = true) := by
  rcases hv _ ep u hvl ht hl with (⟨m, c, -, -, hc, -⟩ |
    ⟨m, i', hn, own, f', hm, h2, hl', h4, hsh, -⟩ | ⟨m, j, f', hm, hst, hl', hfo, hor⟩ | hpr) |
    ⟨-, c, hc | ⟨_, _, hc⟩⟩ | ⟨-, -, ⟨c, x, j, hc⟩, -⟩
  · cases hc
  · simp only [Loc.field.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    exact .inl ⟨m, hn, own, h4, h2, hm.2, hsh⟩
  · simp only [Loc.field.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
    exact .inr ⟨m, hm, hst, hfo, hor.1⟩
  · exact absurd hpr (by
      rintro (⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩) <;> cases h)
  · cases hc
  · cases hc
  · cases hc

/-- An instance's clause-entry count is the same in `σ'`. -/
def EntSame (σ σ' : Store) (i : Nat) : Prop :=
  ∀ inst, σ.insts[i]? = some inst → ∃ inst', σ'.insts[i]? = some inst' ∧ inst'.entries = inst.entries

/-- An instance keeps its clause-entry count, and its field `f` its value or is emptied (`finally`'s
move): what keeps a borrow into the field's payload (step 6d, `FVarOK`). -/
def FldSame (σ σ' : Store) (i : Nat) (f : String) : Prop :=
  ∀ inst, σ.insts[i]? = some inst → ∃ inst', σ'.insts[i]? = some inst' ∧
    inst'.entries = inst.entries ∧ (FieldAt inst' f = FieldAt inst f ∨ FieldAt inst' f = none)

theorem FldSame.ent {σ σ' : Store} {i : Nat} {f : String} (h : FldSame σ σ' i f) : EntSame σ σ' i :=
  fun inst hi => by obtain ⟨inst', h1, h2, -⟩ := h inst hi; exact ⟨inst', h1, h2⟩

/-- Every exclusive instance whose field a live borrow local of `Γ` holds keeps its clause-entry
count in `σ'` (5b-fin): what keeps the borrow's epoch (`checkAccess`); one into whose field's
payload it borrows also keeps that field or empties it (step 6d). -/
def RefEnt (Γ : Ctx) (env : Env) (σ σ' : Store) : Prop :=
  (∀ n r c cell i f ep wr, Γ.ent n = some (.ref r) → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell →
    cell.val = some (.ref (.field i f) ep wr) → Excl σ i → EntSame σ σ' i) ∧
  ∀ n r c cell i f x j ep wr, Γ.ent n = some (.ref r) → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell →
    cell.val = some (.ref (.payload (.field i f) x j) ep wr) → Excl σ i → FldSame σ σ' i f

/-- The same of a value in flight of origins `os`. -/
def ValEnt (σ σ' : Store) (Γ : Ctx) (v : Value) (os : List Node) : Prop :=
  (∀ i f ep wr, v = .ref (.field i f) ep wr → OsLive Γ.length os → Excl σ i → EntSame σ σ' i) ∧
  ∀ i f x j ep wr, v = .ref (.payload (.field i f) x j) ep wr → OsLive Γ.length os → Excl σ i →
    FldSame σ σ' i f

/-- No live borrow local of `Γ` holds field `f` of an exclusive instance `i` with `F i f`, nor a
payload of it: a write of handler state in `F` (`WritesOffE`) meets none of `Γ`'s borrows that
`FrozenOK`'s field clause keeps calm (decision 7842). Below a boundary it is `Avoid` of the footprint
(`liveOff_foot`); in the writer's own context, the kill `Ctx.writtenField` makes. -/
def LiveOff (σ : Store) (Γ : Ctx) (env : Env) (F : Nat → String → Prop) : Prop :=
  ∀ n r c cell i f ep, ∀ {wr}, Γ.ent n = some (.ref r) → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell →
    (cell.val = some (.ref (.field i f) ep wr) ∨
      ∃ x j, cell.val = some (.ref (.payload (.field i f) x j) ep wr)) → Excl σ i → ¬ F i f

/-- The same of a value in flight of origins `os`. -/
def ValOff (σ : Store) (Γ : Ctx) (v : Value) (os : List Node) (F : Nat → String → Prop) : Prop :=
  ∀ i f ep, ∀ {wr}, (v = .ref (.field i f) ep wr ∨ ∃ x j, v = .ref (.payload (.field i f) x j) ep wr) →
    OsLive Γ.length os → Excl σ i → ¬ F i f

theorem LiveOff.none {σ : Store} {Γ : Ctx} {env : Env} : LiveOff σ Γ env (fun _ _ => False) := by
  unfold LiveOff; intros; exact id

/-- `LiveOff` of a smaller footprint. -/
theorem LiveOff.mono {σ : Store} {Γ : Ctx} {env : Env} {F F' : Nat → String → Prop}
    (h : LiveOff σ Γ env F) (hF : ∀ i f, F' i f → F i f) : LiveOff σ Γ env F' :=
  fun n r c cell i f ep {wr} h1 h2 h3 h4 h5 h6 h7 =>
    @h n r c cell i f ep wr h1 h2 h3 h4 h5 h6 (hF i f h7)

/-- `ValOff` of a smaller footprint. -/
theorem ValOff.mono {σ : Store} {Γ : Ctx} {v : Value} {os : List Node}
    {F F' : Nat → String → Prop} (h : ValOff σ Γ v os F) (hF : ∀ i f, F' i f → F i f) :
    ValOff σ Γ v os F' :=
  fun i f ep {wr} h1 h2 h3 h4 => @h i f ep wr h1 h2 h3 (hF i f h4)

theorem ValOff.none {σ : Store} {Γ : Ctx} {v : Value} {os : List Node} :
    ValOff σ Γ v os (fun _ _ => False) := by
  unfold ValOff; intros; exact id

/-- Every instance keeps its clause-entry count: every store change but a clause entry. -/
def EntAll (σ σ' : Store) : Prop := ∀ i, EntSame σ σ' i

/-- Every instance keeps its clause-entry count and every field (or empties it): every store
change but a clause entry and a write of a field. -/
def FldAll (σ σ' : Store) : Prop := ∀ i f, FldSame σ σ' i f

theorem FldAll.ent {σ σ' : Store} (h : FldAll σ σ') : EntAll σ σ' := fun i => (h i "").ent

theorem FldAll.ref {σ σ' : Store} (h : FldAll σ σ') {Γ : Ctx} {env : Env} :
    RefEnt Γ env σ σ' :=
  ⟨fun _ _ _ _ i _ _ _ _ _ _ _ _ _ => h.ent i, fun _ _ _ _ i f _ _ _ _ _ _ _ _ _ _ => h i f⟩

theorem FldAll.val {σ σ' : Store} (h : FldAll σ σ') {Γ : Ctx} {v : Value} {os : List Node} :
    ValEnt σ σ' Γ v os := ⟨fun i _ _ _ _ _ _ => h.ent i, fun i f _ _ _ _ _ _ _ => h i f⟩

theorem FldAll.of_insts {σ σ' : Store} (h : σ'.insts = σ.insts) : FldAll σ σ' :=
  fun _ _ inst hi => ⟨inst, h ▸ hi, rfl, .inl rfl⟩

theorem FldAll.of_agreeE {σ σ' : Store} (h : InstsAgreeE p (fun _ => False) σ σ') :
    FldAll σ σ' := fun i f inst hi => by
  obtain ⟨inst', h1, h3, h2, -⟩ := h.same i inst hi id
  exact ⟨inst', h1, h2, .inl (by simp [FieldAt, h3])⟩

theorem EntAll.of_insts {σ σ' : Store} (h : σ'.insts = σ.insts) : EntAll σ σ' :=
  fun _ inst hi => ⟨inst, h ▸ hi, rfl⟩

theorem EntAll.of_agreeE {σ σ' : Store} (h : InstsAgreeE p (fun _ => False) σ σ') :
    EntAll σ σ' := fun i inst hi => by
  obtain ⟨inst', h1, -, h2, -⟩ := h.same i inst hi id
  exact ⟨inst', h1, h2⟩

/-- A payload borrow's variant survives a store change that keeps the cell it is into (step 6a). -/
theorem VarOK.of_cells {σ σ' : Store} {v : Value}
    (hc : ∀ c x j ep wr, v = .ref (.payload (.cell c) x j) ep wr → σ'.cells[c]? = σ.cells[c]?)
    (h : VarOK σ v) : VarOK σ' v := fun c x j ep wr hv cell ty y ps h1 h2 =>
  h c x j ep hv cell ty y ps (by rw [← hc c x j ep wr hv]; exact h1) h2

/-- A payload borrow's variant survives a store change that keeps each cell's value or empties
it (a move, `takeVar`). -/
theorem VarOK.of_vals {σ σ' : Store} {v : Value}
    (hc : ∀ (c : Nat) (cell' : Cell), σ'.cells[c]? = some cell' → cell'.val = none ∨
      ∃ cell : Cell, σ.cells[c]? = some cell ∧ cell.val = cell'.val)
    (h : VarOK σ v) : VarOK σ' v := fun c x j ep _ hv cell' ty y ps h1 h2 => by
  rcases hc c cell' h1 with h3 | ⟨cell, h3, h4⟩
  · rw [h3] at h2; cases h2
  · exact h c x j ep hv cell ty y ps h3 (h4 ▸ h2)

/-- A payload borrow's variant survives a store change that keeps every cell's value or empties
it (`StoreAgree`): its cell exists (`VTy`). -/
theorem VarOK.of_agree {S : Nat → Prop} {σ σ' : Store} (hσ : StoreAgree S σ σ') {v : Value}
    {t : Ty} (hv : VTy p σ v t) (h : VarOK σ v) : VarOK σ' v := by
  intro c x j ep wr hvl cell' ty y ps h1 h2
  have hc : c < σ.cells.length := by subst hvl; cases t <;> simp_all [VTy, RootIn]
  obtain ⟨cell'', h3, h4⟩ := hσ.vals c _ (List.getElem?_eq_getElem hc)
  rw [h1] at h3; cases h3
  rcases h4 with h4 | h4
  · exact h c x j ep hvl _ ty y ps (List.getElem?_eq_getElem hc) (h4 ▸ h2)
  · rw [h4] at h2; cases h2

/-- A payload holds a value only where its cell holds the enum in that variant (decision 797). -/
theorem variant_of_locHolds {σ : Store} {c j : Nat} {x : String} {v : Value}
    (h : LocHolds σ (.payload (.cell c) x j) v) :
    ∀ cell ty y ps, σ.cells[c]? = some cell → cell.val = some (.enum ty y ps) → y = x := by
  obtain ⟨ty0, ps0, ⟨cell0, h1, -, h3⟩, -⟩ := h
  intro cell ty y ps hc hv
  rw [h1] at hc; cases hc; rw [h3] at hv
  simp only [Option.some.injEq, Value.enum.injEq] at hv
  exact hv.2.1.symm

/-- A borrow of a cell that records no instance has its epoch: it is no field's and no payload's;
it is calm if `FrozenOK` says so. -/
theorem epochOK_cell {σ : Store} {c : Nat} {ep : Access} {wr : Bool} (he : ep.inst = [])
    (hf : FrozenOK σ (.ref (.cell c) ep wr)) : EpochOK σ (.ref (.cell c) ep wr) :=
  ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ _ h => (by cases h), fun _ _ h _ _ hr => (by cases h; cases hr), hf,
    fun _ _ _ h _ _ hm => by cases h; simp [he] at hm,
    fun _ _ _ _ h hr => by cases h; cases hr⟩

/-- A borrow of storage that is no handler state records no instance (`InstsRoot`). -/
theorem InstsRoot.nil {l : Loc} {ep : Access} {wr : Bool} (h : InstsRoot (.ref l ep wr))
    (hf : ∀ i f, l.root ≠ .field i f) : ep.inst = [] := by
  cases hi : ep.inst with
  | nil => rfl
  | cons a _ =>
    obtain ⟨-, f, hr⟩ := h l ep wr rfl a.1 a.2 (by rw [hi]; exact List.mem_cons_self)
    exact (hf _ f hr).elim

/-- A borrow recording no instance has `InstsRoot`. -/
theorem InstsRoot.of_nil {l : Loc} {ep : Access} {wr : Bool} (he : ep.inst = []) :
    InstsRoot (.ref l ep wr) :=
  fun _ _ _ h _ _ hm => by cases h; simp [he] at hm

/-- A value that borrows no payload has its variant (step 6a). -/
theorem VarOK.of_not {σ : Store} {v : Value}
    (h : ∀ c x j ep wr, v ≠ .ref (.payload (.cell c) x j) ep wr) : VarOK σ v :=
  fun c x j ep wr hv => absurd hv (h c x j ep wr)

/-- A value that borrows no field's payload has its variant (step 6d). -/
theorem FVarOK.of_not {σ : Store} {v : Value}
    (h : ∀ i f x j ep wr, v ≠ .ref (.payload (.field i f) x j) ep wr) : FVarOK σ v :=
  fun i f x j ep wr hv => absurd hv (h i f x j ep wr)

/-- A writing borrow's instance stays exclusive where every exclusive instance does. -/
theorem WriteOK.mono {σ σ' : Store} {v : Value} (hw : ∀ i, Excl σ i → Excl σ' i)
    (h : WriteOK σ v) : WriteOK σ' v := fun l ep hv i f hr => hw i (h l ep hv i f hr)

/-- A value that borrows nothing for writing (`&p`, a `match &p` binder). -/
theorem WriteOK.of_not {σ : Store} {v : Value} (h : ∀ l ep, v ≠ .ref l ep true) : WriteOK σ v :=
  fun l ep hv => absurd hv (h l ep)

/-- A field payload borrow's epoch and variant survive a store change that keeps the instance's
entry count and keeps or empties the field (step 6d). -/
theorem FVarOK.mono {σ σ' : Store} {v : Value}
    (hx : ∀ i f x j ep wr, v = .ref (.payload (.field i f) x j) ep wr → Excl σ' i →
      Excl σ i ∧ FldSame σ σ' i f)
    (h : FVarOK σ v) : FVarOK σ' v := by
  intro i f x j ep wr hv hx'
  obtain ⟨hx0, hs⟩ := hx i f x j ep wr hv hx'
  obtain ⟨inst, h1, h2, h3⟩ := h i f x j ep hv hx0
  obtain ⟨inst', h1', h2', h3'⟩ := hs inst h1
  refine ⟨inst', h1', h2'.trans h2, fun ty y ps hf => ?_⟩
  rcases h3' with h3' | h3'
  · exact h3 ty y ps (h3' ▸ hf)
  · rw [h3'] at hf; cases hf

/-- A rooted borrow into a payload is into the cell of a local of the environment (step 6a) or
(6c) into a cell below the watermark. -/
theorem valExt_payload {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValExt p σ w Γ env v t os)
    (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u)
    (hl : OsLive Γ.length os) {c : Nat} {x : String} {j : Nat} {ep : Access} {wr : Bool}
    (hvl : v = .ref (.payload (.cell c) x j) ep wr) : c ∈ cellsOf env ∨ c < w := by
  obtain ⟨u, rfl⟩ := ht _ _ _ hvl
  rcases hv _ ep u hvl rfl hl with (⟨m, c', -, -, hc, -⟩ |
    ⟨m, i', hn, own, f', hm, h2, hl', -⟩ | ⟨m, j', f', hm, hst, hl', -⟩ |
    ⟨m, c', x', j', en, -, hce, hl', -⟩ | ⟨_, _, _, _, _, _, _, _, -, -, hl', -⟩) | ⟨-, hx⟩ |
    ⟨-, hlt, -⟩
  · cases hc
  · cases hl'
  · cases hl'
  · simp only [Loc.payload.injEq, Loc.cell.injEq] at hl'
    obtain ⟨rfl, -, -⟩ := hl'
    exact .inl (envAt_cell_mem hce)
  · cases hl'
  · subst hvl
    obtain ⟨c', hl, hc', -⟩ := extR_loc hx
    rcases hl with h | ⟨x', j', h⟩
    · cases h
    · simp only [Loc.payload.injEq, Loc.cell.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact .inr hc'
  · exact .inr (hlt c x j rfl)

/-- A rooted borrow of storage that is no handler state is rooted in a cell of the environment or
below the watermark (frozen-referent: what keeps it calm). -/
theorem valExt_root {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValExt p σ w Γ env v t os)
    (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u)
    (hl : OsLive Γ.length os) {l : Loc} {ep : Access} {wr : Bool} (hvl : v = .ref l ep wr)
    (hf : ∀ i f, l.root ≠ .field i f) : ∃ c, l.root = .cell c ∧ (c ∈ cellsOf env ∨ c < w) := by
  obtain ⟨u, rfl⟩ := ht _ _ _ hvl
  rcases hv _ ep u hvl rfl hl with (⟨m, c, -, hce, rfl, -⟩ |
    ⟨m, i, -, -, f, -, -, rfl, -⟩ | ⟨m, i, f, -, -, rfl, -⟩ |
    ⟨m, c, x, j, en, -, hce, rfl, -⟩ | ⟨_, i, _, _, f, _, _, _, -, -, rfl, -⟩) | ⟨-, hx⟩ |
    ⟨⟨-, -, ⟨c, x, j, rfl⟩, -⟩, hlt, -⟩
  · exact ⟨c, rfl, .inl (envAt_cell_mem hce)⟩
  · exact (hf i f rfl).elim
  · exact (hf i f rfl).elim
  · exact ⟨c, rfl, .inl (envAt_cell_mem hce)⟩
  · exact (hf i f rfl).elim
  · subst hvl
    obtain ⟨c, hl', hc, -⟩ := extR_loc hx
    exact ⟨c, Loc.root_of_cases hl', .inr hc⟩
  · exact ⟨c, rfl, .inr (hlt c x j rfl)⟩

/-- A live rooted borrow into a field's payload is of a `self` the context binds, an exclusive
handler's, whose state its origins name (step 6d, `FPayRoot`): as a borrow of the field itself
(`valRooted_field`'s first case). -/
theorem valRooted_fpay {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty} {os : List Node}
    (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f x : String} {j : Nat} {ep : Access}
    {wr : Bool}
    (hvl : v = .ref (.payload (.field i f) x j) ep wr) (ht : t = .ref u) (hl : OsLive Γ.length os) :
    ∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ envAt env m = some (.selfInst i) ∧
      Node.state m ∈ os ∧ (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true) := by
  rcases hv _ ep u hvl ht hl with (⟨_, _, -, -, hc, -⟩ | ⟨_, _, _, _, _, -, -, hc, -⟩ |
    ⟨_, _, _, -, -, hc, -⟩ | ⟨_, _, _, _, _, -, -, hc, -⟩ |
    ⟨m, i', hn, own, f', x', j', en, ⟨-, hm, -⟩, h2, hl', h4, -, hown, -⟩) | ⟨-, c, hc | ⟨_, _, hc⟩⟩ |
    ⟨-, -, ⟨c, x, j, hc⟩, -⟩
  · cases hc
  · cases hc
  · cases hc
  · cases hc
  · simp only [Loc.payload.injEq, Loc.field.injEq] at hl'; obtain ⟨⟨rfl, rfl⟩, -, -⟩ := hl'
    exact ⟨m, hn, own, h4, h2, hm, .inr hown⟩
  · cases hc
  · cases hc
  · cases hc

/-- A live rooted borrow of a field or into its payload (`valRooted_field`, `valRooted_fpay`). -/
theorem valRooted_fieldP {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty} {os : List Node}
    (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    (hvl : v = .ref (.field i f) ep wr ∨ ∃ x j, v = .ref (.payload (.field i f) x j) ep wr)
    (ht : t = .ref u) (hl : OsLive Γ.length os) :
    (∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ envAt env m = some (.selfInst i) ∧
      Node.state m ∈ os ∧ (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true)) ∨
    (∃ m, Node.state m ∈ os ∧ StRoot σ Γ env m i ∧ FieldOf p σ i f u ∧ W4.opRetRef p = true) := by
  rcases hvl with hvl | ⟨x, j, hvl⟩
  · exact valRooted_field hv hvl ht hl
  · exact .inl (valRooted_fpay hv hvl ht hl)

/-- The same of a borrow local's cell (`Avoid`'s hypothesis). -/
theorem CellRooted.fieldP {σ : Store} {Γ : Ctx} {env : Env} (hc : CellRooted p σ Γ env)
    {n : Nat} {r : RefE} {c : Nat} {cell : Cell} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    {u : Ty}
    (hn : Γ.ent n = some (.ref r)) (hce : envAt env n = some (.cell c))
    (hcell : σ.cells[c]? = some cell)
    (hv : cell.val = some (.ref (.field i f) ep wr) ∨
      ∃ x j, cell.val = some (.ref (.payload (.field i f) x j) ep wr))
    (hu : r.ty = .ref u) (hl : OsLive Γ.length r.os) :
    (∃ m hn own, Γ.ent m = some (.selfS hn own) ∧ envAt env m = some (.selfInst i) ∧
      Node.state m ∈ r.os ∧ (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true)) ∨
    (∃ m, Node.state m ∈ r.os ∧ StRoot σ Γ env m i ∧ FieldOf p σ i f u ∧
      W4.opRetRef p = true) := by
  rcases hv with hv | ⟨x, j, hv⟩
  · exact valRooted_fieldP (hc.val n r c cell _ hn hce hcell hv) (.inl rfl) hu hl
  · exact valRooted_fieldP (hc.val n r c cell _ hn hce hcell hv) (.inr ⟨x, j, rfl⟩) hu hl

/-- A rooted borrow of handler state is of a field or into a field's payload. -/
theorem valExt_fieldRoot {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValExt p σ w Γ env v t os)
    (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u)
    (hl : OsLive Γ.length os) {l : Loc} {ep : Access} {wr : Bool} (hvl : v = .ref l ep wr)
    {i : Nat} {f : String} (hr : l.root = .field i f) :
    l = .field i f ∨ ∃ x j, l = .payload (.field i f) x j := by
  obtain ⟨u, rfl⟩ := ht _ _ _ hvl
  rcases hv _ ep u hvl rfl hl with (⟨m, c, -, -, rfl, -⟩ |
    ⟨m, i', -, -, f', -, -, rfl, -⟩ | ⟨m, i', f', -, -, rfl, -⟩ |
    ⟨m, c, x, j, en, -, -, rfl, -⟩ | ⟨_, i', _, _, f', x, j, _, -, -, rfl, -⟩) | ⟨-, hx⟩ |
    ⟨⟨-, -, ⟨c, x, j, rfl⟩, -⟩, -, -⟩
  · simp [Loc.root] at hr
  · simp only [Loc.root, Loc.field.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact .inl rfl
  · simp only [Loc.root, Loc.field.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact .inl rfl
  · simp [Loc.root] at hr
  · simp only [Loc.root, Loc.field.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr; exact .inr ⟨x, j, rfl⟩
  · subst hvl
    obtain ⟨c, hl' | ⟨x, j, hl'⟩, -⟩ := extR_loc hx <;> subst hl' <;> simp [Loc.root] at hr
  · simp [Loc.root] at hr

/-- What `StatePast` needs of a store change `σ → σ'` for `v` (decision 8200's mirror): each
shared borrow `v` is of handler state stays `ShCalm`: its instance stays exclusive, or its field
stays one the handler does not declare `mut` and no write the change logs meets it. -/
def ShKeep (σ σ' : Store) (v : Value) : Prop :=
  ∀ l ep i f, v = .ref l ep false → l.root = .field i f → ShCalm σ l ep i → ShCalm σ' l ep i

/-- A store change that keeps each instance's kind keeps `ShCalm` where it keeps every borrow of
a field no handler declares `mut` calm. -/
theorem ShKeep.of_calm {σ σ' : Store} {v : Value}
    (hk : ∀ (i : Nat) (inst : Inst), σ.insts[i]? = some inst →
      ∃ inst' : Inst, σ'.insts[i]? = some inst' ∧ inst'.kind = inst.kind)
    (hc : ∀ (e : Nat) (l : Loc) (i : Nat) (f : String), l.root = .field i f → CellFree σ l i →
      Calm σ.writes e l →
      Calm σ'.writes e l) : ShKeep σ σ' v := by
  intro l ep i f _ hr h
  rcases h with ⟨inst, hd, caps, h1, h2, h3⟩ | ⟨hcf, hcl⟩
  · obtain ⟨inst', h1', hk'⟩ := hk i inst h1
    exact .inl ⟨inst', hd, caps, h1', hk'.trans h2, h3⟩
  · refine .inr ⟨fun g hg => ?_, hc _ l i f hr hcf hcl⟩
    obtain ⟨inst, hd, caps, h1, h2, hnm⟩ := hcf g hg
    obtain ⟨inst', h1', hk'⟩ := hk i inst h1
    exact ⟨inst', hd, caps, h1', hk'.trans h2, hnm⟩

/-- A store change that keeps the instances and logs no write keeps `ShCalm`. -/
theorem ShKeep.of_eq {σ σ' : Store} {v : Value} (hi : σ'.insts = σ.insts)
    (hw : σ'.writes = σ.writes) : ShKeep σ σ' v :=
  .of_calm (fun _ inst h => ⟨inst, by rw [hi]; exact h, rfl⟩) fun _ _ _ _ _ _ h => by
    rw [hw]; exact h

/-- A value borrowing no handler state keeps `ShCalm` vacuously. -/
theorem ShKeep.of_noField {σ σ' : Store} {v : Value}
    (h : ∀ l ep wr, v = .ref l ep wr → ∀ i f, l.root ≠ .field i f) : ShKeep σ σ' v :=
  fun l ep i f hv hr _ => absurd hr (h l ep false hv i f)

/-- Every field write in the footprint `F` is of a field its handler declares `mut` (`MutAt`):
`check₂` writes no other (`fieldMut`). -/
def WritesMut (σ : Store) (F : Nat → String → Prop) : Prop := ∀ i f, F i f → MutAt σ i f

theorem WritesMut.none {σ : Store} : WritesMut σ (fun _ _ => False) := fun _ _ h => h.elim

/-- A store change that keeps the instances' kinds and writes only `mut` fields keeps `ShCalm`
(decision 8234): a borrow of a `shared` instance's state is of a field its handler does not
declare `mut`, which no write meets. -/
theorem ShKeep.of_foot {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store} {v : Value}
    (hi : InstsLe σ σ') (hwr : WritesOffE S F σ σ') (hm : WritesMut σ F) : ShKeep σ σ' v :=
  .of_calm (fun i inst h => let ⟨inst', h1, h2, _⟩ := hi i inst h; ⟨inst', h1, h2⟩)
    fun _ _ i f hr hcf hcl => calm_of_writesOff_field hwr hr (fun hF => by
      obtain ⟨inst, hd, caps, h1, h2, hnm⟩ := hcf f hr
      exact hnm (hm i f hF inst hd caps h1 h2)) hcl

/-- `StatePast` survives a store change that keeps each borrow's `ShCalm` (`ShKeep`). -/
theorem StatePast.mono {σ σ' : Store} {v : Value} (hsh : ShKeep σ σ' v)
    (h : StatePast σ v) : StatePast σ' v :=
  fun l ep i f hv hr => ⟨(h l ep i f hv hr).1, hsh l ep i f hv hr (h l ep i f hv hr).2⟩

/-- An exclusive borrow's epoch survives a store change that keeps its instance's entry count, a
payload borrow's variant one that keeps it (`hvar`, `hfv`), a shared borrow's calm one that
keeps it calm (`hfz`), and a shared borrow of handler state one that keeps it `ShCalm` (`hsh`). -/
theorem epochOK_mono {σ σ' : Store} {v : Value}
    (hx : ∀ i f ep wr, v = .ref (.field i f) ep wr → Excl σ' i → Excl σ i ∧ EntSame σ σ' i)
    (hvar : VarOK σ v → VarOK σ' v) (hfv : FVarOK σ v → FVarOK σ' v)
    (hw : ∀ i, Excl σ i → Excl σ' i) (hfz : FrozenOK σ v → FrozenOK σ' v)
    (hsh : ShKeep σ σ' v)
    (h : EpochOK σ v) : EpochOK σ' v := ⟨fun i f ep wr hv hx' => by
  obtain ⟨hx0, hs⟩ := hx i f ep wr hv hx'
  obtain ⟨inst, h1, h2⟩ := h.1 i f ep hv hx0
  obtain ⟨inst', h1', h2'⟩ := hs inst h1
  exact ⟨inst', h1', h2'.trans h2⟩, hvar h.2.1, hfv h.2.2.1, h.2.2.2.1.mono hw, hfz h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.mono hsh⟩

/-- A value rooted in `Γ` keeps its epoch under a store change that keeps the instances, the
entry count of the exclusive instance whose field it borrows (6d: and the field whose payload it
borrows, or empties it), the environment's cells and (6c, a payload of a parameter's referent)
those below the watermark, and logs no write of the field it borrows (`hF`). -/
theorem epochOK_rooted {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {Γ : Ctx} {env : Env}
    {v : Value} {t : Ty}
    {os : List Node} (hi : InstsLe σ σ') (hr : Real p C σ Γ env)
    (he : ∀ i f ep wr, v = .ref (.field i f) ep wr → Excl σ i → EntSame σ σ' i)
    (hfe : ∀ i f x j ep wr, v = .ref (.payload (.field i f) x j) ep wr → Excl σ i →
      FldSame σ σ' i f)
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?)
    (hwr : WritesOffE (fun c => c ∈ cellsOf env ∨ c < w) F σ σ')
    (hx : ValExt p σ w Γ env v t os) (ht : ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u)
    (hl : OsLive Γ.length os)
    (hF : ∀ i f ep wr, (v = .ref (.field i f) ep wr ∨
      ∃ x j, v = .ref (.payload (.field i f) x j) ep wr) → Excl σ i → ¬ F i f)
    (hsh : ShKeep σ σ' v)
    (h : EpochOK σ v) : EpochOK σ' v := by
  have hv := hx.rooted
  have hkey : ∀ i f ep wr, (v = .ref (.field i f) ep wr ∨
      ∃ x j, v = .ref (.payload (.field i f) x j) ep wr) → Excl σ' i → Excl σ i ∧ EntSame σ σ' i := by
    intro i f ep wr hvl hx'
    rcases hvl with hvl | ⟨x, j, hvl⟩
    · obtain ⟨u, rfl⟩ := ht _ _ _ hvl
      rcases valRooted_field hv hvl rfl hl with ⟨m, hn, own, h4, h2, -, -⟩ | ⟨m, -, -, hfo, -⟩
      · obtain ⟨inst, hd, caps, h1, -⟩ := real_self hr h4 h2
        have hx := excl_back hi ⟨inst, h1⟩ hx'
        exact ⟨hx, he i f ep wr hvl hx⟩
      · obtain ⟨inst, -, -, -, h1, -⟩ := hfo
        have hx := excl_back hi ⟨inst, h1⟩ hx'
        exact ⟨hx, he i f ep wr hvl hx⟩
    · obtain ⟨u, rfl⟩ := ht _ _ _ hvl
      obtain ⟨m, hn, own, h4, h2, -⟩ := valRooted_fpay hv hvl rfl hl
      obtain ⟨inst, hd, caps, h1, -⟩ := real_self hr h4 h2
      have hx := excl_back hi ⟨inst, h1⟩ hx'
      exact ⟨hx, (hfe i f x j ep wr hvl hx).ent⟩
  refine epochOK_mono (fun i f ep wr hvl hx' => hkey i f ep wr (.inl hvl) hx')
    (VarOK.of_cells fun c x j ep wr hvl => (valExt_payload hx ht hl hvl).elim (hc c) (hw c))
    (FVarOK.mono fun i f x j ep wr hvl hx' => ?_) (fun _ => excl_mono hi)
    (frozenOK_mono hwr (fun l ep hvl _ hf => ?_) (fun l ep i f hvl hrt hx' => ?_)
      (fun l ep i f hvl hrt hxi => ?_)) hsh h
  · obtain ⟨u, rfl⟩ := ht _ _ _ hvl
    obtain ⟨m, hn, own, h4, h2, -⟩ := valRooted_fpay hv hvl rfl hl
    obtain ⟨inst, hd, caps, h1, -⟩ := real_self hr h4 h2
    have hx := excl_back hi ⟨inst, h1⟩ hx'
    exact ⟨hx, hfe i f x j ep wr hvl hx⟩
  · obtain ⟨c, hr, hs⟩ := valExt_root hx ht hl hvl hf
    exact ⟨c, hr, hs, hs.elim (hc c) (hw c)⟩
  · rcases valExt_fieldRoot hx ht hl hvl hrt with rfl | ⟨x, j, rfl⟩
    · exact hkey i f ep false (.inl hvl) hx'
    · exact hkey i f ep false (.inr ⟨x, j, hvl⟩) hx'
  · rcases valExt_fieldRoot hx ht hl hvl hrt with rfl | ⟨x, j, rfl⟩
    · exact hF i f ep false (.inl hvl) hxi
    · exact hF i f ep false (.inr ⟨x, j, hvl⟩) hxi

/-- A value of a type is a borrow only at a borrow type. -/
theorem vty_ref_ty {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) (hm : isMutRef t = false) :
    ∀ l ep wr, v = .ref l ep wr → ∃ u, t = .ref u := fun l ep wr hv => by
  subst hv; cases t <;> simp_all [VTy, isMutRef]

/-- A value in flight with live origins that is a borrow of no whole cell is at a shared borrow
type: an `&mut x` value with live origins borrows a whole cell (`MutW`). -/
theorem ValW.ref_ty {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hv : ValW p σ Γ env w v t os) {l : Loc} {ep : Access} {wr : Bool}
    (h : v = .ref l ep wr) (hlv : OsLive Γ.length os) (hl : ∀ c, l ≠ .cell c) :
    ∃ u, t = .ref u := by
  cases hmu : isMutRef t
  · exact vty_ref_ty hv.vty hmu _ _ _ h
  · obtain ⟨u, rfl⟩ : ∃ u, t = .refMut u := by cases t <;> simp_all [isMutRef]
    obtain ⟨m, c, ep', -, -, hc⟩ := (hv.wr u rfl).2.2.2.2.2.1 hlv
    rw [h] at hc; cases hc; exact absurd rfl (hl c)

/-- A rooted borrow whose live origins name no local and no outer variant borrows no payload (step
6a: a payload borrow's origins name its local; 6c: or `variantOut`) but (decision 797) a
parameter's referent's, of a cell below the watermark: it keeps its variant in a store that keeps
those cells. -/
theorem VarOK.of_noLoc {σ σ' : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValExt p σ w Γ env v t os) (hvt : VTy p σ v t) (hmu : isMutRef t = false)
    (hl : OsLive Γ.length os) (hn : ∀ m, Node.loc m ∉ os) (hvo : Node.variantOut ∉ os)
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (h : VarOK σ v) : VarOK σ' v :=
  VarOK.of_cells (fun c x j ep wr hvl => by
    subst hvl
    obtain ⟨u, rfl⟩ := vty_ref_ty hvt hmu _ _ _ rfl
    rcases hv _ ep u rfl rfl hl with (⟨m1, c1, -, -, h1, -⟩ | ⟨m1, i1, hn1, own1, f1, -, -, h1, -⟩ |
      ⟨m1, j1, f1, -, -, h1, -⟩ | ⟨m, c0, x0, j0, en0, ⟨hm, -⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, h1, -⟩) | ⟨-, hx⟩ | ⟨⟨-, ho, -⟩, -⟩
    · cases h1
    · cases h1
    · cases h1
    · exact absurd hm (hn m)
    · cases h1
    · obtain ⟨c', hl', hc', -⟩ := extR_loc hx
      rcases hl' with h1 | ⟨x', j', h1⟩
      · cases h1
      · simp only [Loc.payload.injEq, Loc.cell.injEq] at h1
        obtain ⟨rfl, -, -⟩ := h1
        exact hw _ hc'
    · exact absurd ho hvo) h

/-- A rooted borrow whose live origins name no variant of a field borrows no field's payload (step
6d: such a borrow's origins name the field's variant): it has its variant in any store. -/
theorem FVarOK.of_noVar {σ σ' : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hv : ValExt p σ w Γ env v t os) (hvt : VTy p σ v t) (hmu : isMutRef t = false)
    (hl : OsLive Γ.length os) (hn : ∀ m f, Node.variant m (some f) ∉ os) : FVarOK σ' v :=
  FVarOK.of_not fun i f x j ep wr hvl => by
    subst hvl
    obtain ⟨u, rfl⟩ := vty_ref_ty hvt hmu _ _ _ rfl
    rcases hv _ ep u rfl rfl hl with (⟨m1, c1, -, -, h1, -⟩ | ⟨m1, i1, hn1, own1, f1, -, -, h1, -⟩ |
      ⟨m1, j1, f1, -, -, h1, -⟩ | ⟨_, _, _, _, _, -, -, h1, -⟩ |
      ⟨m, _, _, _, f1, _, _, _, ⟨-, -, hm⟩, -⟩) | ⟨-, hx⟩ | ⟨⟨-, -, ⟨c, x', j', h1⟩, -⟩, -⟩
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · exact hn m f1 hm
    · obtain ⟨c', h | ⟨_, _, h⟩, -⟩ := extR_loc hx <;> cases h
    · cases h1

theorem refReal_of_noRef {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (h : isRefTy t = false) : RefReal p σ Γ env w v t os :=
  fun _ _ _ _ _ ht => by subst ht; simp [isRefTy] at h

theorem valRooted_of_noRef {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (h : isRefTy t = false) : ValRooted p σ Γ env v t os :=
  fun _ _ _ _ _ ht => by subst ht; simp [isRefTy] at h

/-- A value of a type that is not a borrow is no borrow. -/
theorem epochOK_of_vty {σ : Store} {v : Value} {t : Ty} (hv : VTy p σ v t) (h : isRefTy t = false) :
    EpochOK σ v :=
  ⟨fun i f ep _ hvl _ => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
    VarOK.of_not fun c x j ep wr hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
    FVarOK.of_not fun i f x j ep wr hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
    WriteOK.of_not fun l ep hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
    ⟨fun l ep hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
      fun l ep hvl _ _ => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
      fun l ep i f hvl _ _ _ _ => by subst hvl; cases t <;> simp_all [VTy, isRefTy]⟩,
    fun l ep wr hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy],
    fun l ep _ _ hvl => by subst hvl; cases t <;> simp_all [VTy, isRefTy]⟩

/-- A value of its type that is not a borrow arrives realized. -/
theorem ValW.of_vty {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hv : VTy p σ v t) (h : isRefTy t = false) : ValW p σ Γ env w v t os :=
  ⟨hv, refReal_of_noRef h, ValExt.of_noRef h, fun _ _ => epochOK_of_vty hv h,
    fun _ hu => by subst hu; simp [isRefTy] at h⟩

/-- A borrow in flight has origins (it is rooted in a local they name): a value of a borrow type
arriving with none is impossible. -/
theorem ValW.nonRef_of_nil {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (hv : ValW p σ Γ env w v t os) (h : isRefTy t = true → os = []) :
    isRefTy t = false := by
  cases ht : isRefTy t
  · rfl
  · have hos := h ht
    subst hos
    cases t with
    | ref u =>
      have hvt := hv.vty
      cases v with
      | ref l ep wr =>
        rcases hv.rooted l ep u rfl rfl ⟨fun hm => (nomatch hm), fun _ ho => (nomatch ho)⟩ with
          (⟨m, c, hm, -⟩ | ⟨m, i, hn, own, f, hm, -⟩ | ⟨m, j, f, hm, -⟩ |
            ⟨m, c, x, j, en, hm, -⟩ | ⟨m, i, hn, own, f, x, j, en, hm, -⟩) | ⟨hm, -⟩ | ⟨hm, -⟩
        · exact absurd hm (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · exact absurd hm (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · rcases hm with hm | hm <;> exact absurd hm (List.not_mem_nil)
        · rcases hm with hm | hm <;> exact absurd hm (List.not_mem_nil)
      | _ => simp [VTy] at hvt
    | refMut u =>
      obtain ⟨hvt, -, -, hro, -⟩ := hv.wr u rfl
      cases v with
      | ref l ep wr =>
        rcases hro l ep u rfl rfl ⟨fun hm => (nomatch hm), fun _ ho => (nomatch ho)⟩ with
          (⟨m, c, hm, -⟩ | ⟨m, i, hn, own, f, hm, -⟩ | ⟨m, j, f, hm, -⟩ |
            ⟨m, c, x, j, en, hm, -⟩ | ⟨m, i, hn, own, f, x, j, en, hm, -⟩) | ⟨hm, -⟩ | ⟨hm, -⟩
        · exact absurd hm (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · exact absurd hm (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · exact absurd hm.1 (List.not_mem_nil)
        · rcases hm with hm | hm <;> exact absurd hm (List.not_mem_nil)
        · rcases hm with hm | hm <;> exact absurd hm (List.not_mem_nil)
      | _ => simp [VTy] at hvt
    | _ => simp [isRefTy] at ht

/-- The same value, in another context or store, with other origins (it is not a borrow). -/
theorem ValW.move {σ σ' : Store} {Γ Γ' : Ctx} {env env' : Env} {w w' : Nat} {v : Value} {t : Ty}
    {os os' : List Node} (ho : ObjsLe σ σ') (hn : isRefTy t = false) (h : ValW p σ Γ env w v t os) :
    ValW p σ' Γ' env' w' v t os' :=
  ValW.of_vty (vty_mono ho h.vty) hn

theorem mem_envSelfs {i : Nat} : ∀ {env : Env} {y : String}, (y, Bind.selfInst i) ∈ env →
    i ∈ envSelfs env
  | [], _, h => nomatch h
  | (z, b) :: env, y, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [envSelfs]
    · have := mem_envSelfs h
      cases b <;> simp [envSelfs, this]

theorem envAt_cons (x : String) (b : Bind) (env : Env) (n : Nat) :
    envAt ((x, b) :: env) n =
      if n < env.length then envAt env n else if n = env.length then some b else none := by
  unfold envAt
  rw [List.reverse_cons]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]
  · split
    · rename_i h; subst h; rw [List.getElem?_append_right (by simp)]; simp
    · rename_i h1 h2
      rw [List.getElem?_append_right (by simp; omega), List.length_reverse]
      obtain ⟨m, hm⟩ : ∃ m, n - env.length = m + 1 := ⟨n - env.length - 1, by omega⟩
      rw [hm]; simp

theorem envAt_self_mem {env : Env} {n i : Nat} (h : envAt env n = some (.selfInst i)) :
    i ∈ envSelfs env := by
  unfold envAt at h
  obtain ⟨yb, hyb, he⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_reverse.mp (List.mem_of_getElem? hyb)
  obtain ⟨y, b⟩ := yb
  simp only at he; subst he
  exact mem_envSelfs hm

/-- A payload of a cell holds what it held where the cell is the same (decision 797). -/
theorem locHolds_payload_cells {σ σ' : Store} {c j : Nat} {x : String} {v : Value}
    (hc : σ'.cells[c]? = σ.cells[c]?) (h : LocHolds σ (.payload (.cell c) x j) v) :
    LocHolds σ' (.payload (.cell c) x j) v := by
  obtain ⟨ty, ps, ⟨cell, h1, h2, h3⟩, h4⟩ := h
  exact ⟨ty, ps, ⟨cell, by rw [hc]; exact h1, h2, h3⟩, h4⟩

/-- A chain survives a store change that keeps the cells below the watermark and writes none of
them. -/
theorem extR_mono {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {R : Loc → Ty → Prop}
    (ho : ObjsLe σ σ')
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hwr : WritesOffE (· < w) F σ σ') :
    ∀ {t : Ty} {v : Value}, ExtR p σ w R t v → ExtR p σ' w R t v := by
  intro t
  induction t with
  | ref u ih =>
    intro v h
    cases v with
    | ref l ep =>
      rcases extR_ref h with ⟨c, rfl, hc, hR, hnc, hmr, hf, hie, v', ⟨cell, h1, h2, h3⟩, hvt, hx⟩ |
        ⟨c, x, j, rfl, hc, hR, hpu, hpl, hf, hie, v', hh, hvt⟩
      · exact ⟨hc, hR, hnc, hmr, frozenOK_mono_ref hwr rfl hc (hw c hc) hf, hie, v',
          ⟨cell, by rw [hw c hc]; exact h1, h2, h3⟩, vty_mono ho hvt, ih hx⟩
      · exact ⟨hc, hR, hpu, hpl, frozenOK_mono_ref hwr rfl hc (hw c hc) hf, hie, v',
          locHolds_payload_cells (hw c hc) hh, vty_mono ho hvt⟩
    | _ => simp [ExtR]
  | _ => intro v _; cases v <;> simp [ExtR]

/-- A chain through some hops is one through more. -/
theorem extR_sub {σ : Store} {w : Nat} {R R' : Loc → Ty → Prop} (hR : ∀ c u, R c u → R' c u) :
    ∀ {t : Ty} {v : Value}, ExtR p σ w R t v → ExtR p σ w R' t v := by
  intro t
  induction t with
  | ref u ih =>
    intro v h
    cases v with
    | ref l ep =>
      rcases extR_ref h with ⟨c, rfl, hc, hr, hnc, hmr, hf, hie, v', hl, hvt, hx⟩ |
        ⟨c, x, j, rfl, hc, hr, hpu, hpl, hf, hie, hh⟩
      · exact ⟨hc, hR _ u hr, hnc, hmr, hf, hie, v', hl, hvt, ih hx⟩
      · exact ⟨hc, hR _ u hr, hpu, hpl, hf, hie, hh⟩
    | _ => simp [ExtR]
  | _ => intro v _; cases v <;> simp [ExtR]

/-- A parameter's referent survives a store change that keeps the cells below the watermark and
the watermark's hops, and writes none of those cells. -/
theorem extOK_mono {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} (ho : ObjsLe σ σ')
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOffE (· < w) F σ σ')
    {t : Ty} {v : Value} (h : ExtOK p σ w t v) : ExtOK p σ' w t v :=
  extR_sub hh (extR_mono ho hw hwr h)

/-- An outer payload root survives a store change that keeps the cells below the watermark (6c:
the enum's variant is the cell's). -/
theorem OutPay.mono {σ σ' : Store} {w : Nat} {l : Loc} {u : Ty} {os : List Node}
    (ho : ObjsLe σ σ') (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (h : OutPay p σ w l u os) :
    OutPay p σ' w l u os := by
  obtain ⟨hs, hlt, hwl, v, hh, hvt⟩ := h
  obtain ⟨c, x, j, rfl⟩ := hs.2.2.1
  exact ⟨hs, hlt, Nat.lt_of_lt_of_le hwl ho.cells, v,
    locHolds_payload_cells (hw c (hlt c x j rfl)) hh, vty_mono ho hvt⟩

theorem ValExt.mono {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {Γ : Ctx} {env : Env}
    {v : Value} {t : Ty}
    {os : List Node} (ho : ObjsLe σ σ') (hi : InstsLe σ σ')
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOffE (· < w) F σ σ')
    (h : ValExt p σ w Γ env v t os) : ValExt p σ' w Γ env v t os := fun l ep u _ hv ht hl =>
  (h l ep u hv ht hl).imp (LocRooted.mono hi) fun h' => h'.imp
    (fun ⟨hx, he⟩ => ⟨hx, extOK_mono ho hw hh hwr he⟩) (OutPay.mono ho hw)

/-- A chain's first hop is one at another epoch it is calm since, recording no instance. -/
theorem extR_reep {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc}
    {ep ep' : Access}
    {wr wr' : Bool} (h : ExtR p σ w R (.ref u) (.ref l ep wr))
    (hf : FrozenOK σ (.ref l ep' wr')) (hie : ep'.inst = []) :
    ExtR p σ w R (.ref u) (.ref l ep' wr') := by
  rcases extR_ref h with ⟨c, rfl, hc, hR, hnc, hmr, -, -, hh⟩ |
    ⟨c, x, j, rfl, hc, hR, hpu, hpl, -, -, hh⟩
  · exact ⟨hc, hR, hnc, hmr, hf, hie, hh⟩
  · exact ⟨hc, hR, hpu, hpl, hf, hie, hh⟩

/-- A rooted borrow is rooted at another epoch it is calm since: only a parameter's referent's
chain reads the epoch (`FrozenOK`). -/
theorem ValExt.reep {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {u : Ty} {os : List Node}
    {l : Loc} {ep ep' : Access} {wr wr' : Bool}
    (h : ValExt p σ w Γ env (.ref l ep wr) (.ref u) os)
    (hf : FrozenOK σ (.ref l ep' wr')) (hie : ep'.inst = []) :
    ValExt p σ w Γ env (.ref l ep' wr') (.ref u) os :=
  fun _ _ _ _ hv ht hl => by
    cases hv; cases ht
    exact (h l ep u rfl rfl hl).imp_right fun h' => h'.imp_left fun ⟨ho, hx⟩ =>
      ⟨ho, extR_reep hx hf hie⟩

/-- A callee's hops stay rooted in its caller across a store change that keeps the cells below the
callee's watermark and the hops of every watermark up to it (5c-res). -/
theorem CallHops.mono {F : Nat → String → Prop} {σ σ' : Store} {w wc : Nat} {Γc : Ctx}
    {envc : Env} {osc : List Node}
    (ho : ObjsLe σ σ') (hi : InstsLe σ σ') (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?)
    (hs : ∀ c u, σ'.gh.hops w c u → σ.gh.hops w c u) (hg : ∀ c u, σ.hops wc c u → σ'.hops wc c u)
    (hwr : WritesOffE (· < w) F σ σ')
    (hwc : wc ≤ w) (h : CallHops p σ w Γc envc wc osc) : CallHops p σ' w Γc envc wc osc :=
  fun l u _ _ hc hf hie =>
    ((h l u { epoch := 0, past := .handle } (hs l u hc) (frozenOK_atFree (l := l)) rfl).mono ho hi
      (fun c hc => hw c (Nat.lt_of_lt_of_le hc hwc)) hg
      (hwr.weaken fun _ hc => Nat.lt_of_lt_of_le hc hwc)).reep hf hie

/-- The borrow locals' `ValExt` survives a store change that keeps the environment's cells and
those below the watermark. -/
theorem CellsExt.mono {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {Γ : Ctx} {env : Env}
    (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOffE (· < w) F σ σ')
    (h : CellsExt p σ w Γ env) : CellsExt p σ' w Γ env := fun n r c cell v hn hce hcell hv => by
  rw [hc c (envAt_cell_mem hce)] at hcell
  exact (h n r c cell v hn hce hcell hv).mono ho hi hw hh hwr

/-- A pending operand survives a store change that keeps the cells below the watermark and the
watermark's hops and writes none of those cells (5c-res-b): it reads no cell of the activation. -/
theorem DoneW.mono {F : Nat → String → Prop} {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat}
    {v : Value} {t : Ty}
    {os : List Node} (ho : ObjsLe σ σ') (hi : InstsLe σ σ') (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?)
    (hh : ∀ c u, σ.hops w c u → σ'.hops w c u) (hwr : WritesOffE (· < w) F σ σ')
    (hfz : (∀ l ep wr, v = .ref l ep wr → ∀ i f, l.root ≠ .field i f) → FrozenOK σ v →
      FrozenOK σ' v)
    (h : DoneW p σ Γ env w v t os) : DoneW p σ' Γ env w v t os :=
  h.imp (fun ⟨hr, hv⟩ => ⟨hr, hv.move ho hr⟩)
    fun ⟨hr, hv, hx, hc, hf⟩ => ⟨hr, vty_mono ho hv, hx.mono ho hi hw hh hwr, hc, fun hl =>
      hfz (by obtain ⟨c, ep, wr, rfl, -⟩ := hc hl; intro l ep' wr' h i f hr; cases h; cases hr)
        (hf hl)⟩

/-- A pending operand's value is of its type. -/
theorem DoneW.vty {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (h : DoneW p σ Γ env w v t os) : VTy p σ v t :=
  h.elim (fun h => h.2.vty) fun h => h.2.1

/-- A value in flight survives a store change that keeps the environment's cells, those below the
watermark, its `self` instances' activity and the entry count of the exclusive instance whose field
it borrows, and logs no write of that field (`ValOff`): a borrow it is is rooted in one of those
cells or in a field of one of those instances, or is a parameter's referent (`ExtOK`). -/
theorem ValW.mono_cells {F : Nat → String → Prop} {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat}
    {v : Value} {t : Ty}
    {os : List Node} (ho : ObjsLe σ σ') (hi : InstsLe σ σ')
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOffE (fun c => c ∈ cellsOf env ∨ c < w) F σ σ')
    (hk : SelfKeep p env σ σ')
    (hr0 : Real p C σ Γ env) (he : ValEnt σ σ' Γ v os)
    (h : ValW p σ Γ env w v t os) (hF : ValOff σ Γ v os F := by exact ValOff.none)
    (hwm : WritesMut σ F := by exact WritesMut.none) :
    ValW p σ' Γ env w v t os := by
  have hep : OsLive Γ.length os → isMutRef t = false → EpochOK σ' v := fun hl hmu =>
    epochOK_rooted hi hr0 (fun i f ep wr hv hx => he.1 i f ep wr hv hl hx)
      (fun i f x j ep wr hv hx => he.2 i f x j ep wr hv hl hx) hc hw hwr h.ext
      (vty_ref_ty h.vty hmu) hl (fun i f ep _ hv hx => hF i f ep hv hl hx)
      (ShKeep.of_foot hi hwr hwm) (h.epoch hl hmu)
  have hx' := h.ext.mono ho hi hw hh (hwr.weaken fun _ h => .inr h)
  refine ⟨vty_mono ho h.vty, fun l ep u _ hv ht hal => ?_, hx', hep, fun u ht => ?_⟩
  rotate_left
  · obtain ⟨hvt, hrr, hvx, -, hir, hcl, hpay⟩ := h.wr u ht
    have hvx' := hvx.mono ho hi hw hh (hwr.weaken fun _ h => .inr h)
    refine ⟨vty_mono ho hvt, fun l ep' u' _ hv' ht' hal => ?_, hvx', hvx'.rooted, hir, hcl, hpay⟩
    obtain ⟨⟨o, ho', hr⟩, hok⟩ := hrr l ep' u' hv' ht' hal
    refine ⟨⟨o, ho', nodeRoot_mono hi hr⟩, ?_⟩
    obtain ⟨m, c, ep, -, hce, rfl⟩ := hcl (osLive_of_alive hal)
    cases hv'
    exact locOK_mono ho
      ⟨fun c'' h3 => by simp only [Loc.root, Loc.cell.injEq] at h3; subst h3; exact hc _ (envAt_cell_mem hce),
        fun i f h3 => by simp [Loc.root] at h3⟩ hok
  obtain ⟨⟨o, ho', hr⟩, hok⟩ := h.strong l ep u hv ht hal
  refine ⟨⟨o, ho', nodeRoot_mono hi hr⟩, ?_⟩
  rcases hx' l ep u hv ht (osLive_of_alive hal) with (⟨m, c, -, h1, h2, -⟩ |
    ⟨m, i, hn, own, f, -, h2, h3, -⟩ | ⟨m, j, f, -, -, h3, hfo, -⟩ |
    ⟨m, c, x, j, en, -, h1, h2, -⟩ | ⟨m, i, hn, own, f, x, j, en, -, h2, h3, -⟩) | ⟨-, hx⟩ |
    ⟨⟨-, -, ⟨c, x, j, rfl⟩, -⟩, -, -, v', hh', hvt⟩
  · subst h2
    exact locOK_mono ho
      ⟨fun c'' h3 => by simp only [Loc.root, Loc.cell.injEq] at h3; subst h3; exact hc _ (envAt_cell_mem h1),
        fun i f h3 => by simp [Loc.root] at h3⟩ hok
  · subst h3
    refine ⟨fun i' f' hr' => ?_, fun hn' => absurd rfl (hn' i f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    obtain ⟨inst1, hd, caps, h1, h3', -⟩ := hok.1 _ f rfl
    obtain ⟨inst2, h5, -, -⟩ := hk _ (.inl (envAt_self_mem h2)) inst1 h1
    obtain ⟨inst3, h7, e7, -⟩ := hi _ inst1 h1
    rw [h5] at h7; cases h7
    refine ⟨inst2, hd, caps, h5, e7.trans h3', ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst4, h8, h9⟩ := (hep (osLive_of_alive hal) (by rw [ht]; rfl)).1 _ _ ep hv
        ⟨inst2, hd, caps, h5, e7.trans h3', hsh⟩
      rw [h5] at h8; cases h8
      exact .inr h9
    · exact .inl rfl
  · subst h3
    refine ⟨fun i' f' hr' => ?_, fun hn' => absurd rfl (hn' j f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    obtain ⟨inst, hd, caps, -, h1, h2, -⟩ := hfo
    refine ⟨inst, hd, caps, h1, h2, ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst4, h8, h9⟩ := (hep (osLive_of_alive hal) (by rw [ht]; rfl)).1 _ _ ep hv
        ⟨inst, hd, caps, h1, h2, hsh⟩
      rw [h1] at h8; cases h8
      exact .inr h9
    · exact .inl rfl
  · subst h2
    exact locOK_mono ho
      ⟨fun c'' h3 => by simp only [Loc.root, Loc.cell.injEq] at h3; subst h3; exact hc _ (envAt_cell_mem h1),
        fun i f h3 => by simp [Loc.root] at h3⟩ hok
  · subst h3
    refine ⟨fun i' f' hr' => ?_, fun hn' => absurd rfl (hn' i f)⟩
    simp only [Loc.root, Loc.field.injEq] at hr'; obtain ⟨rfl, rfl⟩ := hr'
    obtain ⟨inst1, hd, caps, h1, h3', -⟩ := hok.1 _ f rfl
    obtain ⟨inst2, h5, -, -⟩ := hk _ (.inl (envAt_self_mem h2)) inst1 h1
    obtain ⟨inst3, h7, e7, -⟩ := hi _ inst1 h1
    rw [h5] at h7; cases h7
    refine ⟨inst2, hd, caps, h5, e7.trans h3', ?_⟩
    cases hsh : hd.shared
    · obtain ⟨inst4, h8, h9, -⟩ := (hep (osLive_of_alive hal) (by rw [ht]; rfl)).2.2.1 _ _ x j ep hv
        ⟨inst2, hd, caps, h5, e7.trans h3', hsh⟩
      rw [h5] at h8; cases h8
      exact .inr h9
    · exact .inl rfl
  · subst hv ht
    obtain ⟨c, hl', -, -, v', hh, hvt⟩ := extR_loc hx
    have hroot := Loc.root_of_cases hl'
    exact ⟨fun i f h3 => (by rw [hroot] at h3; cases h3), fun _ => ⟨v', hh, hvt⟩⟩
  · exact ⟨fun i f h3 => by simp [Loc.root] at h3, fun _ => ⟨v', hh', hvt⟩⟩

/-- An instance an environment binds, as a capability or as `self`, exists. -/
theorem real_inst_lt {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {l c : Nat}
    (hl : envInst env l = some c) : c < σ.insts.length := by
  unfold envInst at hl
  cases hb : envAt env l with
  | none => rw [hb] at hl; cases hl
  | some b =>
    rw [hb] at hl
    cases b with
    | cap i => cases hl; exact real_cap_lt hr hb
    | selfInst i =>
      cases hl
      obtain ⟨e, -, her⟩ := real_envAt hr hb
      cases e <;> simp only [EntryReal] at her
      · obtain ⟨inst, hi, -⟩ := her; exact (List.getElem?_eq_some_iff.mp hi).1
      · obtain ⟨inst, -, -, hi, -⟩ := her; exact (List.getElem?_eq_some_iff.mp hi).1
    | _ => cases hl

theorem InstReach.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envInst env l = some c → c < σ.insts.length)
    (h : InstReach σ Γ env) : InstReach σ' Γ env := fun n ie ls i he hr hn j hj =>
  (h n ie ls i he hr hn j (enters_back hi (hc n i hn) hj)).imp_right
    fun ⟨l, hl, hln, hs⟩ => ⟨l, hl, hln, hs.mono hi⟩

theorem InstRes.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envInst env l = some c → c < σ.insts.length)
    (h : InstRes σ Γ env) : InstRes σ' Γ env := fun n ie i he hn => by
  obtain ⟨h1, h2⟩ := h n ie i he hn
  obtain ⟨inst', -, -, hp⟩ := hi i (σ.insts[i]'(hc n i hn)) (List.getElem?_eq_getElem _)
  exact ⟨h1, fun rs hr => by obtain ⟨ce, h3, h4⟩ := h2 rs hr; exact ⟨ce, hp.trans h3, h4⟩⟩

/-- The entry cover survives a store change that keeps the instances' kinds, for an environment
whose instances exist (5c-op-c-excl). -/
theorem Cover.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envInst env l = some c → c < σ.insts.length)
    (h : Cover p σ Γ env) : Cover p σ' Γ env := by
  refine ⟨h.1, fun hor m j l c f u hs hfo hx hl hen => ?_⟩
  have hcl : c < σ.insts.length := hc l c (by simp [envInst, hl])
  have hen' := enters_back hi hcl hen
  have hj := Nat.lt_of_le_of_lt (enters_le hen') hcl
  obtain ⟨i, hi1, hi2⟩ := hs
  have hs' : StRoot σ Γ env m j :=
    ⟨i, hi1, hi2.imp id fun ⟨a, b⟩ => ⟨a, enters_back hi (hc m i hi1) b⟩⟩
  exact h.2 hor m j l c f u hs' (hfo.back hi hj) (excl_back hi ⟨_, List.getElem?_eq_getElem hj⟩ hx)
    hl hen'

/-- What an activation may enter keeps the fields its clauses name over a store change that keeps
every instance it may enter but a `finally`'s own (step 6d). -/
theorem PresEnv.mono_excl {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envInst env l = some c → c < σ.insts.length)
    (hk : ∀ x, ¬ FinSelfOf Γ env x → (∃ n i, envInst env n = some i ∧ Enters σ i x) →
      InstKeep p σ σ' x)
    (h : PresEnv p σ Γ env) : PresEnv p σ' Γ env := by
  intro hg x n i hn hen hnf inst' hd caps hx' hk' q hq hqn
  have hen0 := enters_back hi (hc n i hn) hen
  have hxl : x < σ.insts.length := enters_lt hen0 (hc n i hn)
  obtain ⟨inst, hx⟩ : ∃ inst, σ.insts[x]? = some inst := ⟨_, List.getElem?_eq_getElem hxl⟩
  obtain ⟨inst2, hx2, hkind, -⟩ := hi x inst hx
  rw [hx'] at hx2; cases hx2
  obtain ⟨v, hv⟩ := h hg x n i hn hen0 hnf inst hd caps hx (hkind.symm.trans hk') q hq hqn
  obtain ⟨inst3, hx3, -, hf, -⟩ := hk x hnf ⟨n, i, hn, hen0⟩ inst hx
  rw [hx'] at hx3; cases hx3
  exact hf q.name v hv

/-- What an activation may enter keeps the fields its clauses name over a store change that keeps
those instances (`SelfKeep`, step 6d). -/
theorem PresEnv.mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hc : ∀ l c, envInst env l = some c → c < σ.insts.length) (hk : SelfKeep p env σ σ')
    (h : PresEnv p σ Γ env) : PresEnv p σ' Γ env :=
  h.mono_excl hi hc (fun x _ hx => hk x (.inr hx))

/-- `PresEnv` reads of the context only the `finally` `self`s it binds. -/
theorem PresEnv.ctx {σ : Store} {Γ Δ : Ctx} {env : Env}
    (h : ∀ x, FinSelfOf Γ env x → FinSelfOf Δ env x) (hp : PresEnv p σ Γ env) :
    PresEnv p σ Δ env :=
  fun hg x n i hn hen hnf => hp hg x n i hn hen fun hf => hnf (h x hf)

/-- `cellRooted_mono_cells`, given what the activation may enter keeps its clauses' fields. -/
theorem cellRooted_mono_cells_pres {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {Γ : Ctx}
    {env : Env}
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?) (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?)
    (hwr : WritesOffE (fun c => c ∈ cellsOf env ∨ c < w) F σ σ')
    (hi : InstsLe σ σ') (hr : Real p C σ Γ env) (hx : CellsExt p σ w Γ env)
    (he : RefEnt Γ env σ σ') (hp : PresEnv p σ' Γ env) (h : CellRooted p σ Γ env)
    (hF : LiveOff σ Γ env F := by exact LiveOff.none)
    (hwm : WritesMut σ F := by exact WritesMut.none) :
    CellRooted p σ' Γ env :=
  ⟨fun n r c cell v hn hce hcell hv => by
      rw [hc c (envAt_cell_mem hce)] at hcell; exact (h.val n r c cell v hn hce hcell hv).mono hi,
    h.refTy, fun n r c cell v hn hm hl hce hcell hv => by
      rw [hc c (envAt_cell_mem hce)] at hcell; exact h.mu n r c cell v hn hm hl hce hcell hv,
    fun n e t c hn he ht hce => by rw [hc c (envAt_cell_mem hce)]; exact h.copy n e t c hn he ht hce,
    fun n r c cell v hn hm hl hce hcell hv => by
      rw [hc c (envAt_cell_mem hce)] at hcell
      obtain ⟨u, hu⟩ := real_ent_ref hr hn
      exact epochOK_rooted hi hr (fun i f ep wr hv' hx => he.1 n r c cell i f ep wr hn hl hce hcell
          (by rw [hv, hv']) hx) (fun i f x j ep wr hv' hx => he.2 n r c cell i f x j ep wr hn hl hce
          hcell (by rw [hv, hv']) hx) hc hw hwr (hx n r c cell v hn hce hcell hv)
        (fun _ _ _ _ => ⟨u, hu⟩) hl
        (fun i f ep wr hv' hx => @hF n r c cell i f ep wr hn hl hce hcell (by
          rcases hv' with hv' | ⟨x, j, hv'⟩
          · exact .inl (by rw [hv, hv'])
          · exact .inr ⟨x, j, by rw [hv, hv']⟩) hx)
        (ShKeep.of_foot hi hwr hwm)
        (h.epoch n r c cell v hn hm hl hce hcell hv),
    fun n r c cell v hn hm hl hce hcell hv => by
      rw [hc c (envAt_cell_mem hce)] at hcell
      have hvo := h.muVar n r c cell v hn hm hl hce hcell hv
      obtain ⟨m, c', ep, -, hm', hv'⟩ := h.mu n r c cell _ hn hm hl hce hcell hv
      rcases hv' with ⟨rfl, -⟩ | ⟨x, j, rfl⟩
      · intro c1 x1 j1 ep1 wr1 hv1; cases hv1
      intro c1 x1 j1 ep1 wr1 hv1 cell1 ty y ps hc1 hval
      cases hv1
      rw [hc _ (envAt_cell_mem hm')] at hc1
      exact hvo _ _ _ _ rfl cell1 ty y ps hc1 hval,
    fun n r c cell v hn hm hce hcell hv => by
      rw [hc c (envAt_cell_mem hce)] at hcell; exact h.muInst n r c cell v hn hm hce hcell hv,
    h.free.mono hi, h.fin.mono hi fun _ _ hl => real_cap_lt hr hl,
    h.reach.mono hi fun _ _ hl => real_inst_lt hr hl, h.res.mono hi fun _ _ hl => real_inst_lt hr hl,
    h.capI, h.cover.mono hi fun _ _ hl => real_inst_lt hr hl, h.selfU, hp⟩

theorem cellRooted_mono_cells {F : Nat → String → Prop} {σ σ' : Store} {w : Nat} {Γ : Ctx}
    {env : Env}
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?) (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?)
    (hwr : WritesOffE (fun c => c ∈ cellsOf env ∨ c < w) F σ σ')
    (hi : InstsLe σ σ') (hr : Real p C σ Γ env) (hx : CellsExt p σ w Γ env)
    (he : RefEnt Γ env σ σ') (hk : SelfKeep p env σ σ') (h : CellRooted p σ Γ env)
    (hF : LiveOff σ Γ env F := by exact LiveOff.none)
    (hwm : WritesMut σ F := by exact WritesMut.none) :
    CellRooted p σ' Γ env :=
  cellRooted_mono_cells_pres hc hw hwr hi hr hx he
    (h.pres.mono hi (fun _ _ hl => real_inst_lt hr hl) hk) h hF hwm

/-- A realisation survives a store change that keeps the environment's cells, those below the
watermark, and the entry counts of the exclusive instances its live borrows hold, and writes none
of the fields they hold (`LiveOff`). -/
theorem RealW.mono_cells {F : Nat → String → Prop} {σ σ' : Store} {Γ Γ' : Ctx} {env : Env}
    {w : Nat} (ho : ObjsLe σ σ')
    (hi : InstsLe σ σ') (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hw : ∀ c < w, σ'.cells[c]? = σ.cells[c]?) (hh : ∀ c u, σ.hops w c u → σ'.hops w c u)
    (hwr : WritesOffE (fun c => c ∈ cellsOf env ∨ c < w) F σ σ')
    (he : RefEnt Γ env σ σ') (hk : SelfKeep p env σ σ') (hr : Real p C σ' Γ' env) (heq : Γ' = Γ)
    (h : RealW p C σ Γ env w) (hF : LiveOff σ Γ env F := by exact LiveOff.none)
    (hwm : WritesMut σ F := by exact WritesMut.none) :
    RealW p C σ' Γ' env w := by
  subst heq
  exact RealW.mk' hr (cellRooted_mono_cells hc hw hwr hi h.real h.ext he hk h.rooted hF hwm)
    (h.ext.mono ho hi hc hw hh (hwr.weaken fun _ h => .inr h))

/-- A realisation survives what `real_mono` lets realisation survive, keeping the cells below the
watermark and the entry counts of the exclusive instances its live borrows hold. -/
theorem realW_mono {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (hσ : StoreAgree (fun c => c ∈ cellsOf env ∨ c < w) σ σ')
    (hk : SelfKeep p env σ σ') (he : RefEnt Γ env σ σ')
    (h : RealW p C σ Γ env w) : RealW p C σ' Γ env w :=
  RealW.mono_cells hσ.objs hσ.insts (fun c hc => hσ.cells c (.inl hc))
    (fun c hc => hσ.cells c (.inr hc)) (hσ.hops_grow fun _ hc => .inr hc) hσ.writes he hk
    (real_mono (hσ.weaken fun _ hc => .inl hc) hk h.real) rfl h

/-- The cells an activation's realization reads (its own and those below its watermark) are below
any bound above both. -/
theorem cellsOr_lt {env : Env} {w L : Nat} (h1 : ∀ c ∈ cellsOf env, c < L) (h2 : w ≤ L) :
    ∀ c, c ∈ cellsOf env ∨ c < w → c < L := fun c hc =>
  hc.elim (h1 c) fun h => Nat.lt_of_lt_of_le h h2

/-- Unit-entry contexts (W₂/W₃ entries) own no field of a `self`. -/
theorem FinAll.of_old {P : Nat → Prop} {Γ : Ctx} {env : Env} (h : Ctx.Old Γ) :
    FinAll P Γ env := by
  induction Γ generalizing env with
  | nil => exact FinAll.nil_left
  | cons xe Γ ih =>
    obtain ⟨x, e⟩ := xe
    cases env with
    | nil => exact FinAll.nil_right
    | cons yb env =>
      obtain ⟨y, b⟩ := yb
      rw [FinAll.cons_iff]
      refine ⟨fun h' fs j he _ => ?_, ih h.tail⟩
      have := h.head
      subst he; simp [Entry.old] at this

theorem FinBound.of_old {Γ : Ctx} {env : Env} {n : Nat} (h : Ctx.Old Γ) : FinBound Γ env n :=
  FinAll.of_old h

theorem FinOK.of_old {Γ : Ctx} {env : Env} {n : Nat} {k : List Frame} (h : Ctx.Old Γ) :
    FinOK Γ env n k := ⟨FinAll.of_old h, FinAll.of_old h⟩

theorem Ctx.Old.cons {y : String} {e : Entry} {Γ : Ctx} (he : e.old = true) (h : Ctx.Old Γ) :
    Ctx.Old ((y, e) :: Γ) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem Ctx.Old.append {Γ Δ : Ctx} (h1 : Ctx.Old Γ) (h2 : Ctx.Old Δ) : Ctx.Old (Γ ++ Δ) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-! ## Every context `chk` passes through is below the one it starts in -/

theorem Ctx.GLe.tail {x : String} {e : Entry} :
    ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ ((x, e) :: Δ) → Ctx.GLe p Γ.tail Δ
  | (_, _) :: _, _, ⟨_, _, h⟩ => h
  | [], _, h => absurd h id

/-- The abort points `A` start below `Γ`. -/
def ArrsGLe (p : Program) (A : List Arr) (Γ : Ctx) : Prop := ∀ r ∈ A, Ctx.GLe p r.ctx Γ

theorem ArrsGLe.nil {Γ : Ctx} : ArrsGLe p [] Γ := fun _ h => by cases h

theorem ArrsGLe.single {r : Arr} {Γ : Ctx} (h : Ctx.GLe p r.ctx Γ) : ArrsGLe p [r] Γ :=
  fun _ hr => by rw [List.mem_singleton.mp hr]; exact h

theorem ArrsGLe.append {A B : List Arr} {Γ : Ctx} (ha : ArrsGLe p A Γ) (hb : ArrsGLe p B Γ) :
    ArrsGLe p (A ++ B) Γ :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem ArrsGLe.trans {A : List Arr} {Γ Δ : Ctx} (ha : ArrsGLe p A Γ) (h : Ctx.GLe p Γ Δ) :
    ArrsGLe p A Δ :=
  fun r hr => (ha r hr).trans h

/-- The context a `with` leaves: above every context an abort to it arrives with, and above the
body's exit if the body completes or no abort ends there. -/
theorem joined_spec {T : Ty} {Γb Γa : Ctx} {own : List Ctx}
    (h : (if T = .never then (match own with | [] => some Γb | L :: Ls => joinAll p L Ls)
      else joinAll p Γb own) = some Γa) :
    (∀ L ∈ own, Ctx.Le p L Γa) ∧ (T ≠ .never → Ctx.Le p Γb Γa) ∧ (own = [] → Ctx.Le p Γb Γa) := by
  split at h
  · rename_i hT
    refine ⟨?_, fun h' => absurd hT h', ?_⟩
    · cases own with
      | nil => simp
      | cons L Ls =>
        simp only at h
        obtain ⟨h1, h2⟩ := joinAll_spec h
        intro L' hL'
        rcases List.mem_cons.mp hL' with rfl | hL'
        · exact h1
        · exact h2 L' hL'
    · intro hn; subst hn; simp only [Option.some.injEq] at h; subst h; exact Ctx.Le.refl _
  · obtain ⟨h1, h2⟩ := joinAll_spec h
    exact ⟨h2, fun _ => h1, fun _ => h1⟩

/-! ## `match` arms: binders, joins and the abort points they leave -/

theorem pushBinds_eq : ∀ (bs : List (String × Ty)) (Γ : Ctx),
    pushBinds bs Γ = (bs.reverse.map fun b => (b.1, Entry.loc b.2 true)) ++ Γ
  | [], Γ => by simp [pushBinds]
  | b :: bs, Γ => by
    have ih := pushBinds_eq bs ((b.1, Entry.loc b.2 true) :: Γ)
    simp only [pushBinds, List.foldl_cons] at ih ⊢
    rw [ih]
    simp

/-- Binders come off in reverse, each matching its entry of `pushBinds`. -/
theorem popBinds_gle : ∀ (L : List (String × Ty)) {Γ Δ Γ' : Ctx} {t : Ty},
    popBinds p t L Δ = some Γ' → Ctx.GLe p Δ (pushBinds L.reverse Γ) → Ctx.GLe p Γ' Γ
  | [], Γ, Δ, Γ', t, h, hd => by
    simp only [popBinds, Option.some.injEq] at h
    subst h
    simpa [pushBinds] using hd
  | (y, u) :: L, Γ, Δ, Γ', t, h, hd => by
    have hr : pushBinds ((y, u) :: L).reverse Γ = (y, Entry.loc u true) :: pushBinds L.reverse Γ := by
      simp only [pushBinds_eq, List.reverse_reverse, List.map_cons, List.cons_append]
    rw [hr] at hd
    cases Δ with
    | nil => simp [popBinds] at h
    | cons e Δ' =>
      obtain ⟨z, en⟩ := e
      cases en with
      | loc v own =>
        simp only [popBinds] at h
        split at h
        · obtain ⟨-, -, hd'⟩ := hd
          exact popBinds_gle L h hd'
        · contradiction
      | held _ => simp [popBinds] at h
      | cap _ => simp [popBinds] at h
      | _ => simp [popBinds] at h

theorem Ctx.GLe.drop_app : ∀ (M : Ctx) {Γ A : Ctx}, Ctx.GLe p A (M ++ Γ) →
    Ctx.GLe p (A.drop M.length) Γ
  | [], Γ, A, h => by simpa using h
  | (_, _) :: M, Γ, A, h => by
    cases A with
    | nil => exact absurd h id
    | cons a A =>
      obtain ⟨-, -, h'⟩ := h
      exact Ctx.GLe.drop_app M h'

theorem Ctx.GLe.drop_pushBinds {bs : List (String × Ty)} {Γ A : Ctx}
    (h : Ctx.GLe p A (pushBinds bs Γ)) : Ctx.GLe p (A.drop bs.length) Γ := by
  rw [pushBinds_eq] at h
  simpa using Ctx.GLe.drop_app _ h

theorem joinOut_gle {Γ : Ctx} {ot oe j : Out} (h : joinOut p ot oe = some j)
    (ht : Ctx.GLe p ot.ctx Γ ∧ ArrsGLe p ot.arr Γ) (he : Ctx.GLe p oe.ctx Γ ∧ ArrsGLe p oe.arr Γ) :
    Ctx.GLe p j.ctx Γ ∧ ArrsGLe p j.arr Γ := by
  have ha := ht.2.append he.2
  unfold joinOut at h
  split at h
  · cases h; exact ⟨he.1, ha⟩
  split at h
  · cases h; exact ⟨ht.1, ha⟩
  split at h
  · contradiction
  · cases hj : Ctx.join p ot.ctx oe.ctx with
    | none => simp [hj] at h
    | some J =>
      simp only [hj, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨Ctx.GLe.trans (Ctx.GLe.join hj) ht.1, ha⟩

theorem joinOut_arr {o o' j : Out} (h : joinOut p o o' = some j) : j.arr = o.arr ++ o'.arr := by
  simp only [joinOut] at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · simp at h
  cases hJ : Ctx.join p o.ctx o'.ctx with
  | none => simp [hJ] at h
  | some J => simp [hJ] at h; subst h; rfl

theorem joinOut_spec {o o' j : Out} (h : joinOut p o o' = some j) :
    (o.ty ≠ .never → j.ty = o.ty ∧ Ctx.Le p o.ctx j.ctx ∧ o.os ⊆ j.os) ∧
      (o'.ty ≠ .never → j.ty = o'.ty ∧ Ctx.Le p o'.ctx j.ctx ∧ o'.os ⊆ j.os) := by
  simp only [joinOut] at h
  by_cases h1 : o.ty = .never
  · rw [ite_eq_left h1] at h
    cases h
    exact ⟨fun h2 => absurd h1 h2, fun _ => ⟨rfl, Ctx.Le.refl _, fun _ h => h⟩⟩
  by_cases h2 : o'.ty = .never
  · rw [ite_eq_right h1, ite_eq_left h2] at h
    cases h
    exact ⟨fun _ => ⟨rfl, Ctx.Le.refl _, fun _ h => h⟩, fun h3 => absurd h2 h3⟩
  rw [ite_eq_right h1, ite_eq_right h2] at h
  by_cases h3 : o.ty ≠ o'.ty
  · rw [ite_eq_left h3] at h
    simp at h
  rw [ite_eq_right h3] at h
  cases hJ : Ctx.join p o.ctx o'.ctx with
  | none => simp [hJ] at h
  | some J =>
    simp [hJ] at h
    subst h
    have hl := Ctx.join_le hJ
    exact ⟨fun _ => ⟨rfl, hl.1, fun _ h => List.mem_append_left _ h⟩,
      fun _ => ⟨by simpa using h3, hl.2, fun _ h => List.mem_append_right _ h⟩⟩

theorem joinArms_spec : ∀ (os : List Out) (o j : Out), joinArms p o os = some j →
    ∀ ob ∈ o :: os, ob.ty ≠ .never → j.ty = ob.ty ∧ Ctx.Le p ob.ctx j.ctx ∧ ob.os ⊆ j.os
  | [], o, j, h, ob, hob, hne => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hob with hb | hb
    · rw [hb]; exact ⟨rfl, Ctx.Le.refl _, fun _ h => h⟩
    · cases hb
  | o' :: os, o, j, h, ob, hob, hne => by
    match hm : joinOut p o o' with
    | none => simp [joinArms, hm] at h
    | some j1 =>
      have h' : joinArms p j1 os = some j := by simpa [joinArms, hm] using h
      have ih := joinArms_spec os j1 j h'
      obtain ⟨s1, s2⟩ := joinOut_spec hm
      rcases List.mem_cons.mp hob with hb | hb
      · have hne' : o.ty ≠ .never := by rw [← hb]; exact hne
        obtain ⟨e1, e2, e3⟩ := s1 hne'
        have hj1 : j1.ty ≠ .never := by rw [e1]; exact hne'
        obtain ⟨i1, i2, i3⟩ := ih j1 (by simp) hj1
        rw [hb]; exact ⟨i1.trans e1, Ctx.Le.trans e2 i2, fun _ h => i3 (e3 h)⟩
      · rcases List.mem_cons.mp hb with hb' | hb'
        · have hne' : o'.ty ≠ .never := by rw [← hb']; exact hne
          obtain ⟨e1, e2, e3⟩ := s2 hne'
          have hj1 : j1.ty ≠ .never := by rw [e1]; exact hne'
          obtain ⟨i1, i2, i3⟩ := ih j1 (by simp) hj1
          rw [hb']; exact ⟨i1.trans e1, Ctx.Le.trans e2 i2, fun _ h => i3 (e3 h)⟩
        · exact ih ob (List.mem_cons_of_mem _ hb') hne

theorem joinArms_arr : ∀ (os : List Out) (o j : Out), joinArms p o os = some j →
    ∀ ob ∈ o :: os, ∀ r ∈ ob.arr, r ∈ j.arr
  | [], o, j, h, ob, hob, r, hr => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hob with hb | hb
    · rw [hb] at hr; exact hr
    · cases hb
  | o' :: os, o, j, h, ob, hob, r, hr => by
    match hm : joinOut p o o' with
    | none => simp [joinArms, hm] at h
    | some j1 =>
      have h' : joinArms p j1 os = some j := by simpa [joinArms, hm] using h
      have ih := joinArms_arr os j1 j h'
      have hA := joinOut_arr hm
      rcases List.mem_cons.mp hob with hb | hb
      · rw [hb] at hr
        exact ih j1 (by simp) r (by rw [hA]; exact List.mem_append_left _ hr)
      · rcases List.mem_cons.mp hb with hb' | hb'
        · rw [hb'] at hr
          exact ih j1 (by simp) r (by rw [hA]; exact List.mem_append_right _ hr)
        · exact ih ob (List.mem_cons_of_mem _ hb') r hr

theorem joinArms_gle : ∀ {Γ : Ctx} {o : Out} {os : List Out} {j : Out},
    joinArms p o os = some j → (∀ x ∈ o :: os, Ctx.GLe p x.ctx Γ ∧ ArrsGLe p x.arr Γ) →
    Ctx.GLe p j.ctx Γ ∧ ArrsGLe p j.arr Γ
  | Γ, o, [], j, h, ho => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    exact ho o (by simp)
  | Γ, o, o' :: os, j, h, ho => by
    simp only [joinArms] at h
    cases hm : joinOut p o o' with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.bind_some] at h
      refine joinArms_gle h ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact joinOut_gle hm (ho o (by simp)) (ho o' (by simp))
      · exact ho x (by simp [hx])

/-! ## The W₄ context operations keep names, length and kinds -/

theorem Ctx.GLe.map {f : String × Entry → String × Entry}
    (hf : ∀ y e, (f (y, e)).1 = y ∧ Entry.GLe p (f (y, e)).2 e) : ∀ Γ : Ctx, Ctx.GLe p (Γ.map f) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    show Ctx.GLe p (((f (y, e)).1, (f (y, e)).2) :: Γ.map f) ((y, e) :: Γ)
    exact ⟨(hf y e).1, (hf y e).2, Ctx.GLe.map hf Γ⟩

theorem Ctx.GLe.prune (Γ : Ctx) : Ctx.GLe p Γ.prune Γ := by
  unfold Ctx.prune
  refine Ctx.GLe.map (fun y e => ?_) Γ
  dsimp only
  cases e with
  | ref r =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, Entry.GLe.refl _⟩

theorem Ctx.Le.map {f : String × Entry → String × Entry}
    (hf : ∀ y e, (f (y, e)).1 = y ∧ Entry.Le p e (f (y, e)).2) : ∀ Γ : Ctx, Ctx.Le p Γ (Γ.map f)
  | [] => trivial
  | (y, e) :: Γ => by
    show Ctx.Le p ((y, e) :: Γ) (((f (y, e)).1, (f (y, e)).2) :: Γ.map f)
    exact ⟨(hf y e).1.symm, (hf y e).2, Ctx.Le.map hf Γ⟩

/-- Pruning only kills borrows: a dead borrow asks nothing. -/
theorem Ctx.Le.prune (Γ : Ctx) : Ctx.Le p Γ Γ.prune := by
  unfold Ctx.prune
  refine Ctx.Le.map (fun y e => ?_) Γ
  dsimp only
  cases e with
  | ref r =>
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, .inr (by simp [RefE.kill])⟩
    · exact ⟨rfl, Entry.Le.refl _⟩
  | _ => exact ⟨rfl, Entry.Le.refl _⟩

theorem Entry.old_of_gle {a b : Entry} (h : Entry.GLe p a b) (hb : b.old = true) : a.old = true := by
  cases a <;> cases b <;> simp_all [Entry.GLe, Entry.old]

theorem Ctx.Old.of_gle : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Ctx.Old Δ → Ctx.Old Γ
  | [], [], _, _ => fun _ h => nomatch h
  | (_, a) :: _, (_, _) :: _, ⟨_, h2, h3⟩, hd => fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact Entry.old_of_gle h2 hd.head
    · exact Ctx.Old.of_gle h3 hd.tail e he
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem lookup_setField_false (fs : List (String × Bool)) (f g : String)
    (h : (fs.map fun (x : String × Bool) => if (x.1 == f) = true then (x.1, false) else (x.1, x.2)).lookup g =
      some true) : fs.lookup g = some true := by
  induction fs with
  | nil => simp at h
  | cons x fs ih =>
    obtain ⟨y, o⟩ := x
    simp only [List.map_cons] at h
    by_cases hyf : (y == f) = true
    · rw [ite_eq_left hyf] at h
      cases hgy : (g == y)
      · simp only [List.lookup, hgy] at h ⊢; exact ih h
      · simp [List.lookup, hgy] at h
    · rw [ite_eq_right hyf] at h
      cases hgy : (g == y)
      · simp only [List.lookup, hgy] at h ⊢; exact ih h
      · simp only [List.lookup, hgy] at h ⊢; exact h

/-- `finally` moving field `f` out of `self` (`chk` only gives fields up). -/
theorem Ctx.GLe.setField (Γ : Ctx) (f : String) : Ctx.GLe p (Γ.setField f false) Γ := by
  unfold Ctx.setField
  refine Ctx.GLe.map (fun y e => ?_) Γ
  dsimp only
  cases e with
  | selfS h o =>
    cases o with
    | some fs =>
      refine ⟨rfl, rfl, ?_, fun fs' gs h1 h2 g hg => ?_⟩
      · simp only [Option.map_some, List.map_map, Option.some.injEq]
        apply List.map_congr_left
        intro ⟨g, o⟩ _
        simp only [Function.comp_apply]
        split <;> rfl
      · cases h1; cases h2
        exact lookup_setField_false fs f g hg
    | none => exact ⟨rfl, Entry.GLe.refl _⟩
  | _ => exact ⟨rfl, Entry.GLe.refl _⟩

theorem Ctx.GLe.setOs (x : String) (os : List Node) : ∀ Γ : Ctx, Ctx.GLe p (Γ.setOs x os) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.setOs]
    split
    · refine ⟨rfl, ?_, Ctx.GLe.refl Γ⟩
      cases e <;> first | exact Entry.GLe.refl _ | exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, Entry.GLe.refl e, Ctx.GLe.setOs x os Γ⟩

/-- `setOs` on a local that is not a borrow changes nothing. -/
theorem Ctx.setOs_of_find {x : String} {os : List Node} : ∀ {Γ : Ctx} {e : Entry},
    Γ.find x = some e → (∀ r, e ≠ .ref r) → Γ.setOs x os = Γ
  | [], _, h, _ => by simp [Ctx.find] at h
  | (y, e') :: Γ, e, h, he => by
    simp only [Ctx.find] at h
    simp only [Ctx.setOs]
    by_cases hy : (y == x) = true
    · rw [ite_eq_left hy] at h ⊢; cases h
      cases e' with
      | ref r => exact absurd rfl (he r)
      | _ => rfl
    · rw [ite_eq_right hy] at h ⊢; rw [Ctx.setOs_of_find h he]

/-- A borrow local given fewer origins asks less. -/
theorem Ctx.Le.setOs_sub {x : String} {os os' : List Node} (hs : os ⊆ os') :
    ∀ Γ : Ctx, Ctx.Le p (Γ.setOs x os) (Γ.setOs x os')
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.setOs]
    by_cases hy : (y == x) = true
    · rw [ite_eq_left hy, ite_eq_left hy]
      refine ⟨rfl, ?_, Ctx.Le.refl Γ⟩
      cases e with
      | ref r => exact ⟨rfl, rfl, rfl, .inl fun o ho => hs ho⟩
      | _ => exact Entry.Le.refl _
    · rw [ite_eq_right hy, ite_eq_right hy]
      exact ⟨rfl, Entry.Le.refl e, Ctx.Le.setOs_sub hs Γ⟩

theorem Ctx.Le.assignTo_sub {Γ : Ctx} {q : Place} {os os' : List Node} (hs : os ⊆ os') :
    Ctx.Le p (Ctx.assignTo Γ q os) (Ctx.assignTo Γ q os') := by
  cases q with
  | var x =>
    simp only [Ctx.assignTo]
    split
    · exact Ctx.Le.refl _
    · exact Ctx.Le.refl _
    · exact Ctx.Le.setOs_sub hs _
    · exact Ctx.Le.setOs_sub hs Γ
  | deref q' => cases q' <;> exact Ctx.Le.refl _
  | _ => exact Ctx.Le.refl _

/-- An assignment of a value of no borrow type leaves the context as its origins do not say. -/
theorem Ctx.assignTo_nonRef {Γ : Ctx} {q : Place} {T : Ty} {os : List Node}
    (hq : AssignOK p Γ q T) (hT : isRefTy T = false) : Ctx.assignTo Γ q os = Ctx.assignTo Γ q [] := by
  cases q with
  | var x =>
    rcases hq with ⟨hf, -⟩ | ⟨r, -, -, hr, -⟩ | ⟨hf, -⟩
    · simp only [Ctx.assignTo, hf]
      cases Γ.lvl x with
      | some n => rfl
      | none =>
        simp only
        rw [Ctx.setOs_of_find hf (fun r h => nomatch h), Ctx.setOs_of_find hf (fun r h => nomatch h)]
    · rw [hT] at hr; cases hr
    · simp only [Ctx.assignTo, hf]
      cases Γ.lvl x with
      | some n => rfl
      | none =>
        simp only
        rw [Ctx.setOs_of_find hf (fun r h => nomatch h), Ctx.setOs_of_find hf (fun r h => nomatch h)]
  | deref q' => cases q' <;> rfl
  | _ => rfl

theorem Ctx.GLe.killIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.GLe p Γ' Γ
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, Ctx.GLe.killIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.GLe.refl _, Ctx.GLe.killIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.GLe.refl _, Ctx.GLe.killIn Δ bad hR⟩

theorem Ctx.GLe.kill {Γ Γ' : Ctx} {bad : Node → Bool} (h : Γ.kill bad = some Γ') :
    Ctx.GLe p Γ' Γ :=
  Ctx.GLe.killIn Γ bad h

/-- `killIn` sparing the `match &mut` binders only kills (decision 6510). -/
theorem Ctx.GLe.killSharedIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.GLe p Γ' Γ
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, Ctx.GLe.killSharedIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.GLe.refl _, Ctx.GLe.killSharedIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.GLe.refl _, Ctx.GLe.killSharedIn Δ bad hR⟩

/-- A write through a `match &mut` binder only kills (decision 6511). -/
theorem Ctx.GLe.writtenThrough {Γ Γ' : Ctx} {os : List Node} (h : Γ.writtenThrough os = some Γ') :
    Ctx.GLe p Γ' Γ :=
  Ctx.GLe.killSharedIn Γ _ h

/-- A kill leaves every binding that is no borrow local as it was. -/
theorem killIn_find {Δ : Ctx} {bad : Node → Bool} {x : String} {e : Entry}
    (he : ∀ r, e ≠ .ref r) : ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Γ.find x = some e →
      Γ'.find x = some e
  | [], Γ', h, hf => by simp [Ctx.find] at hf
  | (y, a) :: Γ, Γ', h, hf => by
    simp only [Ctx.find] at hf
    cases a with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at hf
      · cases hf; exact absurd rfl (he r)
      · split at h
        · split at h
          · contradiction
          · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
            simp only [Ctx.find, *, Bool.false_eq_true, ite_false]
            exact killIn_find he hR hf
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [Ctx.find, *, Bool.false_eq_true, ite_false]
          exact killIn_find he hR hf
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Ctx.find]
      split at hf
      · rename_i hyx; simp only [hyx, ite_true]; exact hf
      · rename_i hyx; simp only [hyx, Bool.false_eq_true, ite_false]; exact killIn_find he hR hf

/-- Owning a moved local again is below its context only where `Entry.GLe`'s ownership clause
does not bind it: it needs no destruction (step 8.6). -/
theorem Ctx.GLe.reown (x : String) : ∀ Γ : Ctx,
    (∀ t, Γ.find x = some (.loc t false) → md p t = false) →
    Ctx.GLe p (Γ.reown x) Γ
  | [], _ => trivial
  | (y, e) :: Γ, h => by
    simp only [Ctx.reown]
    split
    · rename_i hy
      refine ⟨rfl, ?_, Ctx.GLe.refl Γ⟩
      cases e with
      | loc t o =>
        cases o with
        | true => exact Entry.GLe.refl _
        | false =>
          have h1 := h t (by simp [Ctx.find, hy])
          exact ⟨rfl, fun hc => by simp [h1] at hc⟩
      | _ => exact Entry.GLe.refl _
    · rename_i hy
      exact ⟨rfl, Entry.GLe.refl e, Ctx.GLe.reown x Γ fun t ht => h t (by simp [Ctx.find, hy, ht])⟩

theorem Ctx.reown_length (x : String) : ∀ Γ : Ctx, (Γ.reown x).length = Γ.length
  | [] => rfl
  | (y, e) :: Γ => by simp only [Ctx.reown]; split <;> simp [Ctx.reown_length x Γ]

/-- The converse: a binding that is no borrow local after a kill was so before. -/
theorem killIn_find_rev {Δ : Ctx} {bad : Node → Bool} {x : String} {e : Entry}
    (he : ∀ r, e ≠ .ref r) : ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Γ'.find x = some e →
      Γ.find x = some e
  | [], Γ', h, hf => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; exact hf
  | (y, a) :: Γ, Γ', h, hf => by
    cases a with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [Ctx.find] at hf ⊢
          split at hf
          · cases hf; exact absurd rfl (he _)
          · rename_i hyx; simp only [hyx, Bool.false_eq_true, ite_false]
            exact killIn_find_rev he hR hf
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Ctx.find] at hf ⊢
        split at hf
        · cases hf; exact absurd rfl (he _)
        · rename_i hyx; simp only [hyx, Bool.false_eq_true, ite_false]
          exact killIn_find_rev he hR hf
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Ctx.find] at hf ⊢
      split at hf
      · rename_i hyx; simp only [hyx, ite_true]; exact hf
      · rename_i hyx; simp only [hyx, Bool.false_eq_true, ite_false]
        exact killIn_find_rev he hR hf

/-- A re-initialisation kills, then owns a moved local that needs no destruction again. -/
theorem Ctx.GLe.reinit {Γ Γ' : Ctx} {x : String} {n : Nat}
    (hx : ∀ t, Γ.find x = some (.loc t false) → md p t = false)
    (h : Γ.reinit x n = some Γ') : Ctx.GLe p Γ' Γ := by
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Ctx.GLe.trans (Ctx.GLe.reown x K fun t ht =>
    hx t (killIn_find_rev (fun r h => by cases h) hK ht)) (Ctx.GLe.kill hK)

/-- An assignment to a local only consumes, but where it re-initialises a moved local that needs
no destruction: a borrow local takes new origins, a `retire` kills. -/
theorem Ctx.GLe.assignTo_var (Γ : Ctx) (x : String) (os : List Node)
    (hx : ∀ t, Γ.find x = some (.loc t false) → md p t = false) :
    Ctx.GLe p (Ctx.assignTo Γ (.var x) os) Γ := by
  have hk : ∀ bad, Ctx.GLe p ((Γ.kill bad).getD Γ) Γ := fun bad => by
    cases h : Γ.kill bad with
    | none => exact Ctx.GLe.refl Γ
    | some Γr => exact Ctx.GLe.kill h
  simp only [Ctx.assignTo]
  split
  · exact hk _
  · next n _ _ =>
    cases h : Γ.reinit x n with
    | none => exact Ctx.GLe.refl Γ
    | some Γr => exact Ctx.GLe.reinit hx h
  · exact Ctx.GLe.trans (Ctx.GLe.setOs x os _) (hk _)
  · exact Ctx.GLe.setOs x os Γ

theorem Ctx.GLe.use {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} (h : Γ.use p E hs = some Γ') :
    Ctx.GLe p Γ' Γ := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · exact Ctx.GLe.kill h

theorem Ctx.GLe.retire {Γ Γ' : Ctx} {n : Nat} {f : Option String} (h : Γ.retire n f = some Γ') :
    Ctx.GLe p Γ' Γ :=
  Ctx.GLe.kill h

theorem Ctx.GLe.callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') : Ctx.GLe p Γ' Γ := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact Ctx.GLe.use h

theorem Ctx.GLe.finUse {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (hu : finUse p h caps Γ hs = some Γ') : Ctx.GLe p Γ' Γ := by
  unfold KW.W2.finUse at hu
  split at hu
  · cases hu; exact Ctx.GLe.refl Γ
  · exact Ctx.GLe.use hu

theorem ArrsGLe.finArrs {h : HandlerDecl} {caps : List String} {Γ : Ctx} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' → ArrsGLe p rs Γ → ArrsGLe p rs' Γ
  | [], rs', hf, _ => by
    simp only [KW.W2.finArrs, Option.some.injEq] at hf; subst hf; exact ArrsGLe.nil
  | r :: rs, rs', hf, ha => by
    simp only [KW.W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Ctx.GLe.trans (Ctx.GLe.finUse hL) (ha r (by simp))
      · exact ArrsGLe.finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · contradiction

theorem pushRefs_eq (mt : Bool) (os : List Node) : ∀ (bs : List (String × Ty)) (Γ : Ctx),
    pushRefs mt os bs Γ =
      (bs.reverse.map fun b => (b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩)) ++ Γ
  | [], Γ => by simp [pushRefs]
  | b :: bs, Γ => by
    have ih := pushRefs_eq mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ)
    simp only [pushRefs, List.foldl_cons] at ih ⊢
    rw [ih]
    simp

theorem popRefs_gle {mt : Bool} {os : List Node} : ∀ (L : List (String × Ty)) {Γ Δ Γ' : Ctx},
    popRefs L Δ = some Γ' → Ctx.GLe p Δ (pushRefs mt os L.reverse Γ) → Ctx.GLe p Γ' Γ
  | [], Γ, Δ, Γ', h, hd => by
    simp only [popRefs, Option.some.injEq] at h
    subst h
    simpa [pushRefs] using hd
  | (y, u) :: L, Γ, Δ, Γ', h, hd => by
    have hr : pushRefs mt os ((y, u) :: L).reverse Γ =
        (y, Entry.ref ⟨.ref u, os, mt, false⟩) :: pushRefs mt os L.reverse Γ := by
      simp only [pushRefs_eq, List.reverse_reverse, List.map_cons, List.cons_append]
    rw [hr] at hd
    cases Δ with
    | nil => simp [popRefs] at h
    | cons e Δ' =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [popRefs] at h
        split at h
        · obtain ⟨-, -, hd'⟩ := hd
          exact popRefs_gle L h hd'
        · contradiction
      | _ => simp [popRefs] at h

theorem Ctx.GLe.drop_pushRefs {mt : Bool} {os : List Node} {bs : List (String × Ty)} {Γ A : Ctx}
    (h : Ctx.GLe p A (pushRefs mt os bs Γ)) : Ctx.GLe p (A.drop bs.length) Γ := by
  rw [pushRefs_eq] at h
  simpa using Ctx.GLe.drop_app _ h

/-- `with o { … }`: an entry that is not held, held and then owned again, is above what the
held one is above. -/
theorem Entry.GLe.unhold {a b : Entry} (hb : ∀ u, b ≠ .held u) (h : Entry.GLe p a b.hold) :
    Entry.GLe p a.unhold b := by
  cases b with
  | held u => exact absurd rfl (hb u)
  | loc t o =>
    cases o with
    | true => cases a <;> simp_all [Entry.hold, Entry.unhold, Entry.GLe]
    | false => cases a <;> simp_all [Entry.hold, Entry.unhold, Entry.GLe]
  | _ => cases a <;> simp_all [Entry.hold, Entry.unhold, Entry.GLe]

theorem Ctx.ent_cons_ne {y : String} {e : Entry} {Γ : Ctx} {n : Nat} (hn : Γ.length ≠ n) :
    Ctx.ent ((y, e) :: Γ) n = Γ.ent n := by
  unfold Ctx.ent
  rw [List.reverse_cons, List.getElem?_append]
  split
  · rfl
  · rename_i hl
    rw [List.length_reverse] at hl
    have : Γ.reverse[n]? = none := List.getElem?_eq_none (by simp; omega)
    rw [this, List.getElem?_singleton]
    simp; omega

theorem Ctx.ent_cons_eq {y : String} {e : Entry} {Γ : Ctx} :
    Ctx.ent ((y, e) :: Γ) Γ.length = some e := by
  unfold Ctx.ent
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

theorem Ctx.ent_ne_held_of_ownedOwner {Γ : Ctx} {n : Nat} (h : Γ.ownedOwner n = true) :
    ∀ u, Γ.ent n ≠ some (.held u) := by
  intro u hu
  simp only [Ctx.ownedOwner, hu] at h
  first | cases h | exact absurd h (by decide) | (simp [BEq.beq] at h) | contradiction

/-- The context after `with o { … }` (the owner at level `n` owned again) is above the one it
started in, given the body's ends below the one with the owner held. -/
theorem Ctx.GLe.unhold_modAt {n : Nat} : ∀ {Γb Γ : Ctx}, (∀ u, Γ.ent n ≠ some (.held u)) →
    Ctx.GLe p Γb (Γ.modAt n Entry.hold) → Ctx.GLe p (Γb.modAt n Entry.unhold) Γ
  | [], [], _, _ => trivial
  | (x, a) :: Γb, (y, b) :: Γ, hn, h => by
    have hl : Γb.length = Γ.length := by
      have := Ctx.GLe.length h; simp [Ctx.length_modAt] at this; exact this
    simp only [Ctx.modAt] at h ⊢
    by_cases hΓ : Γ.length = n
    · rw [ite_eq_left hΓ] at h
      rw [ite_eq_left (hl.trans hΓ)]
      obtain ⟨hxy, hab, hg⟩ := h
      refine ⟨hxy, Entry.GLe.unhold (fun u hu => hn u ?_) hab, hg⟩
      subst hΓ hu; exact Ctx.ent_cons_eq
    · rw [ite_eq_right hΓ] at h
      rw [ite_eq_right (by rw [hl]; exact hΓ)]
      obtain ⟨hxy, hab, hg⟩ := h
      exact ⟨hxy, hab, Ctx.GLe.unhold_modAt (fun u hu => hn u (by rw [Ctx.ent_cons_ne hΓ]; exact hu)) hg⟩
  | [], _ :: _, _, h => by simp only [Ctx.modAt] at h; split at h <;> exact absurd h id
  | _ :: _, [], _, h => by simp only [Ctx.modAt] at h; exact absurd h id

mutual
theorem chk_gle' : ∀ (e : Expr) {Γ : Ctx} {o : Out}, chk p C Γ e = some o →
    Ctx.GLe p o.ctx Γ ∧ ArrsGLe p o.arr Γ
  | .unit _, Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .int .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .bool .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .str .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .coin _, Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .read _ q, Γ, _, h => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · split at h
        · contradiction
        cases h
        refine ⟨?_, ArrsGLe.nil⟩
        split
        · exact Ctx.GLe.refl Γ
        · exact Ctx.GLe.disown x Γ
      · split at h
        · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
        · contradiction
      · split at h
        · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
        · contradiction
      · contradiction
    | field q f =>
      simp only [chk] at h
      cases hf : fieldRead p Γ q f with
      | none => simp [hf] at h
      | some t => simp [hf] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    | _ =>
      simp only [chk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩)
        | (cases h; exact ⟨Ctx.GLe.setField Γ _, ArrsGLe.nil⟩)
  | .borrow _ q, Γ, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · contradiction
  | .borrowMut _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.kill hR, ArrsGLe.nil⟩)
      | simp at h
  | .assign _ q e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i o ho
    have ⟨h1, a1⟩ := chk_gle' e ho
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨h1, a1⟩)
      | (cases h; exact ⟨Ctx.GLe.trans (Ctx.GLe.setOs _ _ _) h1, a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.trans (Ctx.GLe.retire hk) h1, a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.trans (Ctx.GLe.setOs _ _ _) (Ctx.GLe.trans (Ctx.GLe.kill hk) h1), a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.trans (Ctx.GLe.kill hk) h1, a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.trans (Ctx.GLe.writtenThrough hk) h1, a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.GLe.trans (Ctx.GLe.reinit (fun t' ht' => by simp_all) hk) h1, a1⟩)
  | .let_ _ x ann init body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ⟨h1, a1⟩ := chk_gle' init hi
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        have ⟨h2, a2⟩ := chk_gle' body hb
        refine ⟨Ctx.GLe.trans (Ctx.GLe.prune _) (Ctx.GLe.trans h2.2.2 h1),
          a1.append fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact Ctx.GLe.trans (Ctx.GLe.tail (a2 r' hr')) h1
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := chk_gle' a ha
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have ⟨h2, a2⟩ := chk_gle' b hb
      cases h
      exact ⟨Ctx.GLe.trans h2 h1, a1.append (a2.trans h1)⟩
  | .if_ _ c t e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have ⟨h1, a1⟩ := chk_gle' c hc
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have ⟨h2, a2⟩ := chk_gle' e hoe
      have ⟨h3, a3⟩ := chk_gle' t hot
      have ha := (a1.append (a3.trans h1)).append (a2.trans h1)
      split at h
      · cases h; exact ⟨Ctx.GLe.trans h2 h1, ha⟩
      split at h
      · cases h; exact ⟨Ctx.GLe.trans h3 h1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨Ctx.GLe.trans (Ctx.GLe.join hj) (Ctx.GLe.trans h3 h1), ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := chk_gle' a ha
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have ⟨h2, a2⟩ := chk_gle' b hb
    split at h
    · cases h; exact ⟨Ctx.GLe.trans h2 h1, a1.append (a2.trans h1)⟩
    split at h
    · contradiction
    · cases h; exact ⟨Ctx.GLe.trans h2 h1, a1.append (a2.trans h1)⟩
  | .structLit .., Γ, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · contradiction
  | .destroy _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · cases h
          refine ⟨?_, ArrsGLe.nil⟩
          split
          · exact Ctx.GLe.refl Γ
          · exact Ctx.GLe.disown x Γ
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · contradiction
  | .discard _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨Ctx.GLe.disown x Γ, ArrsGLe.nil⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, ArrsGLe.nil⟩
        split
        · exact Ctx.GLe.refl Γ
        · exact Ctx.GLe.disown x Γ
      · contradiction
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    · contradiction
  | .event _ a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have h1 := chk_gle' a ha
    split at h
    · cases h; exact h1
    split at h
    · contradiction
    · cases h; exact h1
  | .call _ f _ caps args, Γ, _, h => by
    simp only [chk] at h
    split at h <;> try contradiction
    split at h
    · split at h
      · contradiction
      rename_i Γ' arr dead aos hargs
      have ⟨h1, a1⟩ := chkArgs_gle' args hargs
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      rename_i Γk hk
      have hk' := Ctx.GLe.trans (Ctx.GLe.callUse hk) h1
      split at h
      · cases h
        exact ⟨hk', a1.append fun r hr => by rw [callArrs_ctx hr]; exact hk'⟩
      · contradiction
    · contradiction
  | .perform _ c op args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          have ⟨h1, a1⟩ := chkArgs_gle' args hargs
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · split at h
            · cases h; exact ⟨h1, a1.append (ArrsGLe.single h1)⟩
            · contradiction
          · cases h; exact ⟨h1, a1⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          have ⟨h1, a1⟩ := chkArgs_gle' args hargs
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk' := Ctx.GLe.trans (Ctx.GLe.use hk) h1
          split at h
          · split at h
            · cases h; exact ⟨hk', a1.append (ArrsGLe.single hk')⟩
            · contradiction
          · cases h; exact ⟨hk', a1⟩
      · contradiction
    · contradiction
  | .with_ _ c hn caps args body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          have ⟨h0, a0⟩ := chkArgs_gle' args hargs
          split at h
          · cases h; exact ⟨h0, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            split at h
            · contradiction
            · rename_i Γj hj
              have ⟨hb1, hb2⟩ := chk_gle' body hb
              have hown : ∀ r ∈ arr, Ctx.GLe p r.ctx.tail Γ0 := fun r hr => Ctx.GLe.tail (hb2 r hr)
              obtain ⟨hj1, -, hj3⟩ := joined_spec hj
              have h2 : Ctx.GLe p Γj Γ0 := by
                cases ho : (arr.filter (·.cap == c)).map (·.ctx.tail) with
                | nil => exact Ctx.GLe.trans (Ctx.GLe.of_le (hj3 ho)) (Ctx.GLe.tail hb1)
                | cons L Ls =>
                  have hL : L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail) := by
                    rw [ho]; exact List.mem_cons_self ..
                  have hLa := hj1 _ hL
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                  exact Ctx.GLe.trans (Ctx.GLe.of_le hLa) (hown r (List.mem_filter.mp hr).1)
              have hpass : ArrsGLe p ((arr.filter (·.cap != c)).map Arr.tail) Γ0 := fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
              have hesc : ∀ hd' ce', ArrsGLe p (withEscs hd' ce' caps c arr) Γ0 := fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := withEscs_mem hr
                rw [escArrs_ctx hr]
                exact hown r' hr'
              split at h
              · rename_i Γa pe hfu hfa
                have ha : Ctx.GLe p Γa Γ :=
                  Ctx.GLe.trans (Ctx.GLe.finUse hfu)
                    (Ctx.GLe.trans (Ctx.GLe.prune _) (Ctx.GLe.trans h2 h0))
                have hpe : ArrsGLe p pe Γ := (ArrsGLe.finArrs hfa (hpass.append (hesc _ _))).trans h0
                have hfin : ∀ (E : Nat → List String), ArrsGLe p (escArrs E caps Γa) Γ :=
                  fun E r hr => by rw [escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, (a0.append hpe).append (hfin _)⟩
                  | exact ⟨ha, (a0.append hpe).append ArrsGLe.nil⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i og hg
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        refine ⟨Ctx.GLe.restore _ (chk_gle' x hx).1, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := guardArrs_mem harr r' hr'
        exact Ctx.GLe.trans (chk_gle' g hog').1 (Ctx.GLe.trans (Ctx.GLe.prune _)
          (Ctx.GLe.restore _ ((chk_gle' x hx).2 r hr)))
  | .abort _ x, Γ, _, h => by
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      have ⟨h1, a1⟩ := chk_gle' x hx
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, a1.append (ArrsGLe.single h1)⟩
      · contradiction
  | .match_ _ none x pats bodies, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have ⟨h1, a1⟩ := chk_gle' x hx
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨h1, a1⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := joinArms_gle hj (armOuts_gle' pats bodies hA)
          exact ⟨Ctx.GLe.trans hj'.1 h1, a1.append (hj'.2.trans h1)⟩
    · contradiction
  | .match_ _ (some mt) x pats bodies, Γ, _, h => by
    cases x with
    | read _ q =>
      simp only [chk] at h
      split at h
      · contradiction
      rename_i n os nu hm
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      split at h
      · contradiction
      generalize hA : armRefs p C Γ en mt os pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
        | cons o os' =>
          simp only at h
          exact joinArms_gle h (armRefs_gle' pats bodies hA)
    | _ => simp [chk] at h
  | .variant _ v bare args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact chkArgs_gle' args hr
  | .resume _ k v, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      have ⟨h1, a1⟩ := chk_gle' v hv
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨Ctx.GLe.trans (Ctx.GLe.disown k _) h1, a1⟩
      · contradiction
    · contradiction
  | .cancel _ k, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨Ctx.GLe.disown k Γ, ArrsGLe.nil⟩
      · contradiction
    · contradiction
  | .queue .., _, _, h | .push .., _, _, h
  | .pop .., _, _, h | .dropEmpty .., _, _, h => by simp [chk] at h
  -- WR stub group S1 (research/s6-kernel-regions.md §5 P1): `check₂`'s WR arms keep the guard order
  | .fieldLit _ _ _ args, _, _, h => by
    obtain ⟨_, _, _, -, hc, -, -⟩ := chk_fieldLit_eq h
    exact chkArgs_gle' args hc
  | .new _ _ lit, _, _, h => by
    obtain ⟨_, ol, -, hl, rfl⟩ := chk_new_eq h
    have hg := chk_gle' lit hl
    exact hg
  | .arena .., Γ, _, h => by
    obtain ⟨-, rfl⟩ := chk_arena_eq h
    exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
  | .activate _ _ body, Γ, _, h => by
    obtain ⟨n, ob, -, hown, hb, ha⟩ := chk_activate_eq h
    have ⟨h1, a1⟩ := chk_gle' body hb
    obtain ⟨y, Γb, hc, rfl⟩ := actOut_eq ha
    have hnh := Ctx.ent_ne_held_of_ownedOwner hown
    refine ⟨Ctx.GLe.unhold_modAt hnh (by rw [hc] at h1; exact Ctx.GLe.tail h1), fun r hr => ?_⟩
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact Ctx.GLe.unhold_modAt hnh (Ctx.GLe.tail (a1 r0 hr0))
  | .allocRef _ _ _ e, _, _, h => by
    obtain ⟨_, ov, -, hv, hr⟩ := chk_allocRef_eq h
    obtain ⟨hc, ha, -⟩ := refOut_eq hr
    rw [hc, ha]
    exact chk_gle' e hv

theorem chkArgs_gle' : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ done ts es = some r →
    Ctx.GLe p r.1 Γ ∧ ArrsGLe p r.2.1 Γ
  | [], Γ, _, ts, _, h => by
    cases ts with
    | nil =>
      simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨Ctx.GLe.refl Γ, ArrsGLe.nil⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, h => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have ⟨h1, a1⟩ := chk_gle' e ho
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          have ⟨h2, a2⟩ := chkArgs_gle' es hr
          split at h
          · cases h
            refine ⟨Ctx.GLe.trans (Ctx.GLe.tail h2) h1, a1.append fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact Ctx.GLe.trans (Ctx.GLe.tail (a2 x' hx')) h1
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have ⟨h2, a2⟩ := chkArgs_gle' es hr
          cases h
          exact ⟨Ctx.GLe.trans h2 h1, a1.append (a2.trans h1)⟩

theorem armOuts_gle' : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, armOuts p C Γ en pats bodies = some os →
    ∀ x ∈ os, Ctx.GLe p x.ctx Γ ∧ ArrsGLe p x.arr Γ
  | [], [], Γ, en, os, h => by
    simp only [armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, h => by
    simp only [armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hb := chk_gle' body hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Ctx.GLe.trans (Ctx.GLe.prune _) (popBinds_gle _ hΓ' (by simpa using hb.1)),
        fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact Ctx.GLe.drop_pushBinds (hb.2 r0 hr0)
    · exact armOuts_gle' pats bodies hos' x hx
  | [], _ :: _, _, _, _, h => by simp [armOuts] at h
  | _ :: _, [], _, _, _, h => by simp [armOuts] at h

theorem armRefs_gle' : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out}, armRefs p C Γ en mt sos pats bodies = some os →
    ∀ x ∈ os, Ctx.GLe p x.ctx Γ ∧ ArrsGLe p x.arr Γ
  | [], [], Γ, en, mt, sos, os, h => by
    simp only [armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, h => by
    simp only [armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hb := chk_gle' body hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Ctx.GLe.trans (Ctx.GLe.prune _) (popRefs_gle _ hΓ' (by simpa using hb.1)),
        fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact Ctx.GLe.drop_pushRefs (hb.2 r0 hr0)
    · exact armRefs_gle' pats bodies hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [armRefs] at h

end

theorem chk_gle (e : Expr) {Γ : Ctx} {o : Out} (h : chk p C Γ e = some o) : Ctx.GLe p o.ctx Γ :=
  (chk_gle' e h).1

theorem chkArgs_gle (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}
    (h : chkArgs p C Γ done ts es = some r) : Ctx.GLe p r.1 Γ :=
  (chkArgs_gle' es h).1

/-- `chk` keeps a context without borrow locals so: what it continues with, and every abort
point's context. -/
theorem Ctx.NoRef.chk {e : Expr} {Γ : Ctx} {o : Out} (h : chk p C Γ e = some o)
    (hn : Ctx.NoRef Γ) : Ctx.NoRef o.ctx ∧ ∀ r ∈ o.arr, Ctx.NoRef r.ctx :=
  ⟨Ctx.NoRef.of_gle (chk_gle' e h).1 hn, fun r hr => Ctx.NoRef.of_gle ((chk_gle' e h).2 r hr) hn⟩

/-- Operands for parameters of no borrow type borrow nothing. -/
theorem chkArgs_os_nil : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ done ts es = some r →
    (∀ t ∈ ts, isRefTy t = false) → r.2.2.2 = []
  | [], Γ, _, ts, _, h, _ => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; rfl
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, h, hts => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · cases h; rfl
      split at h
      · contradiction
      split at h
      · rename_i hr; simp [hts t List.mem_cons_self] at hr
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          cases h
          exact chkArgs_os_nil (r := (Γ', ab, dead, os)) es hr
            (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))

/-! ## Reusing a stack's typing -/

theorem or_mono {ab ab' : Bool} (h : ab' = true → ab = true) (ab2 : Bool) :
    (ab' || ab2) = true → (ab || ab2) = true := by
  cases ab' <;> cases ab2 <;> simp_all

theorem thenTy_mono {σ σ' : Store} (hi : InstsLe σ σ') {t : Then} {ts : List Ty} {R : Ty}
    (h : ThenTy p C σ t ts R) : ThenTy p C σ' t ts R := by
  cases t <;> simp only [ThenTy] at h ⊢
  · obtain ⟨h1, h2, h3, h4, h4', h5⟩ := h
    exact ⟨h1, h2, h3, h4, h4', fun j b i hb hi' => serves_mono hi (h5 j b i hb hi')⟩
  · obtain ⟨sg, k, od, h1, h2⟩ := h
    exact ⟨sg, k, od, serves_mono hi h1, h2⟩
  case variant => exact h
  case with_ => exact h
  case struct => exact h

/-! ### What the W₃ conjuncts need of a store change -/

theorem suspAt_mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (h : SuspAt σ.insts i op) : SuspAt σ'.insts i op := by
  obtain ⟨inst, h, caps, cl, h1, h2, h3, h4⟩ := h
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  exact ⟨inst', h, caps, cl, h1', e'.trans h2, h3, h4⟩

theorem suspAt_back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (he : ∃ inst, σ.insts[i]? = some inst) (h : SuspAt σ'.insts i op) : SuspAt σ.insts i op := by
  obtain ⟨inst, h0⟩ := he
  obtain ⟨inst', h0', e', -⟩ := hi _ _ h0
  obtain ⟨inst2, h, caps, cl, h1, h2, h3, h4⟩ := h
  rw [h0'] at h1; cases h1
  exact ⟨inst, h, caps, cl, h0, e'.symm.trans h2, h3, h4⟩

theorem onceAt_back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (he : ∃ inst, σ.insts[i]? = some inst) (h : OnceAt σ'.insts i op) : OnceAt σ.insts i op := by
  obtain ⟨inst, h0⟩ := he
  obtain ⟨inst', h0', e', -⟩ := hi _ _ h0
  obtain ⟨inst2, h, caps, cl, h1, h2, h3, h4⟩ := h
  rw [h0'] at h1; cases h1
  exact ⟨inst, h, caps, cl, h0, e'.symm.trans h2, h3, h4⟩

theorem resTy_mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String} {T : Ty}
    (h : ResTy p σ.insts i op T) : ResTy p σ'.insts i op T := by
  obtain ⟨inst, h, caps, od, h1, h2, h3, h4⟩ := h
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  exact ⟨inst', h, caps, od, h1', e'.trans h2, h3, h4⟩

theorem dropOK_mono {S : Nat → Prop} {σ σ' : Store} (hσ : StoreAgree S σ σ') {v : Value}
    (h : DropOK p σ v) : DropOK p σ' v := by
  have key : ∀ o : Nat, (∃ ob : Obj, σ.objs[o]? = some ob ∧
      (ob.destroyed = true ∨ ob.leaked = true ∨ md p (.struct ob.ty) = false)) →
      ∃ ob : Obj, σ'.objs[o]? = some ob ∧
        (ob.destroyed = true ∨ ob.leaked = true ∨ md p (.struct ob.ty) = false) := by
    intro o ⟨ob, h1, h2⟩
    obtain ⟨ob', h1', hd, hl⟩ := hσ.flags o ob h1
    obtain ⟨ob'', h1'', ht⟩ := hσ.objs.ty o ob h1
    rw [h1'] at h1''; cases h1''
    refine ⟨ob', h1', ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact .inl (hd h2)
    · exact .inr (.inl (hl h2))
    · exact .inr (.inr (ht ▸ h2))
  refine ⟨?_, h.2⟩
  replace h := h.1
  cases v with
  | obj o => exact key o h
  | fobj o _ => exact key o h
  | _ => exact h

theorem cellSafe_mono {S : Nat → Prop} {σ σ' : Store} (hσ : StoreAgree S σ σ') {c : Nat}
    (h : CellSafe p σ c) : CellSafe p σ' c := by
  obtain ⟨cell, h1, h2⟩ := h
  obtain ⟨cell', h1', hv⟩ := hσ.vals c cell h1
  refine ⟨cell', h1', fun v hv' => ?_⟩
  rcases hv with hv | hv
  · exact dropOK_mono hσ (h2 v (hv ▸ hv'))
  · rw [hv] at hv'; cases hv'

theorem inertCells_mono {S : Nat → Prop} {σ σ' : Store} (hσ : StoreAgree S σ σ') {w : Nat}
    {env : Env} {cs : List Nat} (h : InertCells p σ w env cs) : InertCells p σ' w env cs :=
  fun c hc => ⟨cellSafe_mono hσ (h c hc).1, (h c hc).2⟩

/-- `StoreAgree S`, except that a cell may also be overwritten by a value that needs no
destruction and is no continuation (an assignment, W₄), and handler state in fields `F` may be
written (`WritesOffE`, `self.f = e`). What the stack typing reads of the store survives it as it
survives `StoreAgree` (`uty_monoW`, `kty_monoW`). -/
structure StoreAgreeWF (p : Program) (S : Nat → Prop) (F : Nat → String → Prop) (σ σ' : Store) :
    Prop where
  cells : ∀ c, S c → σ'.cells[c]? = σ.cells[c]?
  objs : ObjsLe σ σ'
  insts : InstsLe σ σ'
  vals : ∀ (c : Nat) (cell : Cell), σ.cells[c]? = some cell →
    ∃ cell' : Cell, σ'.cells[c]? = some cell' ∧ (cell'.val = cell.val ∨ cell'.val = none ∨
      ∃ v, cell'.val = some v ∧ DropOK p σ' v ∧ ∀ k, v ≠ .cont k)
  flags : ∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob → ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧
    (ob.destroyed = true → ob'.destroyed = true) ∧ (ob.leaked = true → ob'.leaked = true)
  conts : σ'.conts = σ.conts
  hops : ∀ x, (∀ c, c < x → S c) → (∀ c u, σ'.gh.hops x c u → σ.gh.hops x c u) ∧
    (x < σ.cells.length → ∀ c u, σ.gh.hops x c u → σ'.gh.hops x c u)
  writes : WritesOffE S F σ σ'

/-- `StoreAgreeWF` writing no handler state. -/
abbrev StoreAgreeW (p : Program) (S : Nat → Prop) (σ σ' : Store) : Prop :=
  StoreAgreeWF p S (fun _ _ => False) σ σ'

theorem StoreAgree.toW {S : Nat → Prop} {σ σ' : Store} (h : StoreAgree S σ σ') :
    StoreAgreeW p S σ σ' :=
  ⟨h.cells, h.objs, h.insts, fun c cell hc => (h.vals c cell hc).imp fun _ ⟨a, b⟩ =>
    ⟨a, b.imp_right .inl⟩, h.flags, h.conts, h.hops, h.writes⟩

theorem StoreAgreeWF.weaken {S S' : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (h : StoreAgreeWF p S F σ σ') (hs : ∀ c, S' c → S c) : StoreAgreeWF p S' F σ σ' :=
  ⟨fun c hc => h.cells c (hs c hc), h.objs, h.insts, h.vals, h.flags, h.conts,
    fun x hx => h.hops x fun c hc => hs c (hx c hc), h.writes.weaken hs⟩

/-- A wider field footprint. -/
theorem StoreAgreeWF.widen {S : Nat → Prop} {F F' : Nat → String → Prop} {σ σ' : Store}
    (h : StoreAgreeWF p S F σ σ') (hf : ∀ i f, F i f → F' i f) : StoreAgreeWF p S F' σ σ' :=
  ⟨h.cells, h.objs, h.insts, h.vals, h.flags, h.conts, h.hops, h.writes.widen hf⟩

theorem StoreAgreeWF.length {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (h : StoreAgreeWF p S F σ σ') : σ.cells.length ≤ σ'.cells.length := by
  cases hl : σ.cells.length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨cell', h', -⟩ := h.vals n (σ.cells[n]'(by omega)) (List.getElem?_eq_getElem _)
    exact (List.getElem?_eq_some_iff.mp h').1

theorem StoreAgreeWF.hops_grow {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (h : StoreAgreeWF p S F σ σ')
    {x : Nat} (hx : ∀ c, c < x → S c) : ∀ c u, σ.hops x c u → σ'.hops x c u := fun c u ⟨hl, hh⟩ =>
  ⟨Nat.lt_of_lt_of_le hl h.length, (h.hops x hx).2 hl c u hh⟩

/-- `PinBelow` over a store change that keeps the instances, adds cells, and leaves no old cell
holding a continuation it did not hold. -/
theorem PinBelow.back {σ σ' : Store} {k : List Frame} {w : Nat} (hi : InstsLe σ σ')
    (hl : σ.cells.length ≤ σ'.cells.length)
    (hh : ∀ b c, b < σ.cells.length → HoldsCont σ'.cells b c → HoldsCont σ.cells b c)
    (h : PinBelow σ k w) : PinBelow σ' k w := by
  refine ⟨fun i op cs ex hm c hc => Nat.lt_of_lt_of_le (h.1 i op cs ex hm c hc) hl, ?_⟩
  intro pre g post r hk hq hca
  refine h.2 pre g post r hk ?_ hca
  cases g with
  | call cs => exact hq
  | clause i op cs ex =>
    simp only [PinQ] at hq ⊢
    obtain ⟨hne, hq⟩ := hq
    refine ⟨hne, hq.imp (fun hn hs => hn (suspAt_mono hi hs)) fun ⟨b, c, hb, hc⟩ =>
      ⟨b, c, hb, hh b c (h.1 i op cs ex (by rw [hk]; simp) b (List.mem_of_getLast? hb)) hc⟩⟩
  | _ => simp [PinQ] at hq

/-- `PinBelow` over a store change `StoreAgreeWF` allows. -/
theorem PinBelow.monoW {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    {k : List Frame} {w : Nat} (hσ : StoreAgreeWF p S F σ σ') (h : PinBelow σ k w) :
    PinBelow σ' k w :=
  h.back hσ.insts hσ.length fun b c hb ⟨cell', h1', h2'⟩ => by
    obtain ⟨cell'', h1'', h2''⟩ := hσ.vals b (σ.cells[b]'hb) (List.getElem?_eq_getElem hb)
    rw [h1'] at h1''; cases h1''
    rcases h2'' with h2'' | h2'' | ⟨v', h2'', -, hnc⟩
    · exact ⟨_, List.getElem?_eq_getElem hb, h2'' ▸ h2'⟩
    · rw [h2''] at h2'; cases h2'
    · rw [h2''] at h2'; cases h2'; exact absurd rfl (hnc c)

theorem dropOK_monoW {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (hσ : StoreAgreeWF p S F σ σ') {v : Value}
    (h : DropOK p σ v) : DropOK p σ' v := by
  have key : ∀ o : Nat, (∃ ob : Obj, σ.objs[o]? = some ob ∧
      (ob.destroyed = true ∨ ob.leaked = true ∨ md p (.struct ob.ty) = false)) →
      ∃ ob : Obj, σ'.objs[o]? = some ob ∧
        (ob.destroyed = true ∨ ob.leaked = true ∨ md p (.struct ob.ty) = false) := by
    intro o ⟨ob, h1, h2⟩
    obtain ⟨ob', h1', hd, hl⟩ := hσ.flags o ob h1
    obtain ⟨ob'', h1'', ht⟩ := hσ.objs.ty o ob h1
    rw [h1'] at h1''; cases h1''
    refine ⟨ob', h1', ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact .inl (hd h2)
    · exact .inr (.inl (hl h2))
    · exact .inr (.inr (ht ▸ h2))
  refine ⟨?_, h.2⟩
  replace h := h.1
  cases v with
  | obj o => exact key o h
  | fobj o _ => exact key o h
  | _ => exact h

theorem StoreAgreeWF.trunc {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (h : StoreAgreeWF p S F σ σ') (c : Nat) :
    StoreAgreeWF p S F (σ.trunc c) (σ'.trunc c) :=
  ⟨h.cells, ⟨h.objs.ty, h.objs.cells, h.objs.insts⟩, h.insts, fun x cell hx =>
    (h.vals x cell hx).imp fun _ ⟨a, b⟩ => ⟨a, b.imp_right (Or.imp_right fun ⟨v, h1, h2, h3⟩ =>
      ⟨v, h1, (h2 : DropOK p (σ'.trunc c) v), h3⟩)⟩,
    h.flags, by simp [Store.trunc, h.conts], h.hops, h.writes⟩

theorem inertCells_monoW {S : Nat → Prop} {F : Nat → String → Prop} {σ σ' : Store}
    (hσ : StoreAgreeWF p S F σ σ') {w : Nat}
    {env : Env} {cs : List Nat} (h : InertCells p σ w env cs) : InertCells p σ' w env cs :=
  fun c hc => ⟨by
    obtain ⟨cell, h1, h2⟩ := (h c hc).1
    obtain ⟨cell', h1', hv⟩ := hσ.vals c cell h1
    refine ⟨cell', h1', fun v hv' => ?_⟩
    rcases hv with hv | hv | ⟨v', hv, hd, -⟩
    · exact dropOK_monoW hσ (h2 v (hv ▸ hv'))
    · rw [hv] at hv'; cases hv'
    · rw [hv] at hv'; cases hv'; exact hd, (h c hc).2⟩

/-- `StoreAgreeW` within footprint `E`: instance state changes and handler-state writes only in
`E`'s instances. -/
structure StoreAgreeWE (p : Program) (S : Nat → Prop) (E : Nat → Prop) (σ σ' : Store) : Prop
    extends StoreAgreeWF p S (fun i f => E i ∧ MutAt σ i f) σ σ' where
  inE : InstsAgreeE p E σ σ'

theorem StoreAgreeE.toW {S E : Nat → Prop} {σ σ' : Store} (h : StoreAgreeE p S E σ σ') :
    StoreAgreeWE p S E σ σ' :=
  ⟨h.toStoreAgree.toW.widen fun _ _ h => h.elim, h.inE⟩

theorem StoreAgreeWE.weaken {S S' E : Nat → Prop} {σ σ' : Store} (h : StoreAgreeWE p S E σ σ')
    (hs : ∀ c, S' c → S c) : StoreAgreeWE p S' E σ σ' :=
  ⟨h.toStoreAgreeWF.weaken hs, h.inE⟩

theorem StoreAgreeWE.trunc {S E : Nat → Prop} {σ σ' : Store} (h : StoreAgreeWE p S E σ σ')
    (c : Nat) : StoreAgreeWE p S E (σ.trunc c) (σ'.trunc c) :=
  ⟨h.toStoreAgreeWF.trunc c, h.inE.trunc c⟩

/-- A realisation survives a store change that leaves the environment's cells and those below
the watermark alone, keeps the entry counts of the exclusive instances its live borrows hold and
writes none of the fields they hold (`LiveOff`). -/
theorem realW_monoW {F : Nat → String → Prop} {σ σ' : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (hσ : StoreAgreeWF p (fun c => c ∈ cellsOf env ∨ c < w) F σ σ') (hk : SelfKeep p env σ σ')
    (he : RefEnt Γ env σ σ') (h : RealW p C σ Γ env w)
    (hF : LiveOff σ Γ env F := by exact LiveOff.none)
    (hwm : WritesMut σ F := by exact WritesMut.none) : RealW p C σ' Γ env w :=
  RealW.mono_cells hσ.objs hσ.insts (fun c hc => hσ.cells c (.inl hc))
    (fun c hc => hσ.cells c (.inr hc)) (hσ.hops_grow fun _ hc => .inr hc) hσ.writes he hk
    (real_mono' hσ.objs hσ.insts (fun c hc => hσ.cells c (.inl hc)) hk h.real) rfl h hF hwm

mutual
theorem inBodyS_mono {σ σ' : Store} (hi : InstsLe σ σ') :
    ∀ {i : Nat} {s : Sig} {k : List Frame}, InBodyS σ i s k → InBodyS σ' i s k
  | _, _, _, .mk ⟨inst, h1⟩ h2 => by
    obtain ⟨inst', h1', -⟩ := hi _ _ h1
    exact .mk ⟨inst', h1'⟩ fun op kd hl hs =>
      delimAt_mono hi (h2 op kd hl (suspAt_back hi ⟨inst, h1⟩ hs))

theorem delimAt_mono {σ σ' : Store} (hi : InstsLe σ σ') :
    ∀ {i : Nat} {k : List Frame}, DelimAt σ i k → DelimAt σ' i k
  | _, _, .mk pre post hpre hpost => .mk pre post hpre (inBodyH_mono hi hpost)

theorem inBodyH_mono {σ σ' : Store} (hi : InstsLe σ σ') :
    ∀ {k : List Frame} {i : Nat}, InBodyH σ k i → InBodyH σ' k i
  | _, _, .mk ⟨inst, hx⟩ h1 h2 => by
    obtain ⟨inst', hx', e', hp⟩ := hi _ _ hx
    refine .mk ⟨inst', hx'⟩ (fun inst2 h caps ce j c s h2' hk hpc hs hc => ?_)
      (fun inst2 h caps c h2' hk hc => ?_)
    · rw [hx'] at h2'; cases h2'
      exact inBodyS_mono hi (h1 inst h caps ce j c s hx (e'.symm.trans hk) (hp ▸ hpc) hs hc)
    · rw [hx'] at h2'; cases h2'
      exact inBodyH_mono hi (h2 inst h caps c hx (e'.symm.trans hk) hc)
end

theorem susOK_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {k : List Frame}
    (h : SusOK σ Γ env k) : SusOK σ' Γ env k :=
  fun x i s hl hf => ⟨inBodyS_mono hi (h x i s hl hf).1, inBodyH_mono hi (h x i s hl hf).2⟩

theorem InBodyH.exists {σ : Store} {k : List Frame} {i : Nat} (h : InBodyH σ k i) :
    ∃ inst, σ.insts[i]? = some inst := by
  cases h with
  | mk hex _ _ => exact hex

/-- Frames inserted into the stack hold no delimiter of an instance that exists. -/
def FreshWB (σ : Store) (X : List Frame) : Prop :=
  ∀ f ∈ X, ∀ j, f = .withBody j → σ.insts[j]? = none

theorem freshWB_of {σ : Store} {X : List Frame} (h : ∀ f ∈ X, ∀ j, f ≠ .withBody j) :
    FreshWB σ X :=
  fun f hf j he => absurd he (h f hf j)

mutual
/-- The delimiters code finds below it stay where they are when frames that hold none of an
existing instance are inserted anywhere below the code: pushed on top of the stack, or, at a
resume, the bridge below the resumed frames. -/
theorem inBodyS_ins {σ : Store} {X : List Frame} (hX : FreshWB σ X) :
    ∀ {i : Nat} {s : Sig} {k : List Frame}, InBodyS σ i s k →
      ∀ A B, k = A ++ B → InBodyS σ i s (A ++ X ++ B)
  | _, _, _, .mk hex h2, A, B, hk => .mk hex fun op kd hl hs => delimAt_ins hX (h2 op kd hl hs) A B hk

theorem delimAt_ins {σ : Store} {X : List Frame} (hX : FreshWB σ X) :
    ∀ {i : Nat} {k : List Frame}, DelimAt σ i k → ∀ A B, k = A ++ B → DelimAt σ i (A ++ X ++ B)
  | i, _, .mk pre post hpre hpost, A, B, hk => by
    obtain ⟨inst, hi⟩ := hpost.exists
    have hXi : ∀ f ∈ X, f ≠ .withBody i := fun f hf he => by
      have := hX f hf i he; rw [hi] at this; cases this
    rcases List.append_eq_append_iff.mp hk.symm with ⟨a', hpa, hB⟩ | ⟨c', hA, hc'⟩
    · -- the delimiter is in `B`
      rw [hB, show A ++ X ++ (a' ++ .withBody i :: post) = (A ++ X ++ a') ++ .withBody i :: post
        by simp]
      refine .mk _ post (fun f hf => ?_) hpost
      simp only [List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · exact hpre f (by rw [hpa]; exact List.mem_append_left _ hf)
      · exact hXi f hf
      · exact hpre f (by rw [hpa]; exact List.mem_append_right _ hf)
    · rw [hA]
      cases c' with
      | nil =>
        simp only [List.nil_append] at hc'
        rw [← hc', show pre ++ [] ++ X ++ .withBody i :: post = (pre ++ X) ++ .withBody i :: post
          by simp]
        refine .mk _ post (fun f hf => ?_) hpost
        rcases List.mem_append.mp hf with hf | hf
        · exact hpre f hf
        · exact hXi f hf
      | cons g c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨hg, hpc⟩ := hc'
        rw [← hg, show pre ++ .withBody i :: c'' ++ X ++ B = pre ++ .withBody i :: (c'' ++ X ++ B)
          by simp]
        exact .mk pre _ hpre (inBodyH_ins hX hpost c'' B hpc)

theorem inBodyH_ins {σ : Store} {X : List Frame} (hX : FreshWB σ X) :
    ∀ {k : List Frame} {i : Nat}, InBodyH σ k i → ∀ A B, k = A ++ B → InBodyH σ (A ++ X ++ B) i
  | _, _, .mk hex h1 h2, A, B, hk =>
    .mk hex (fun inst h caps ce j c s e1 e2 e3 e4 e5 =>
      inBodyS_ins hX (h1 inst h caps ce j c s e1 e2 e3 e4 e5) A B hk)
      (fun inst h caps c e1 e2 e3 => inBodyH_ins hX (h2 inst h caps c e1 e2 e3) A B hk)
end

theorem inBodyS_push {σ : Store} {X : List Frame} (hX : FreshWB σ X) {i : Nat} {s : Sig}
    {k : List Frame} (h : InBodyS σ i s k) : InBodyS σ i s (X ++ k) := by
  simpa using inBodyS_ins hX h [] k rfl

theorem inBodyH_push {σ : Store} {X : List Frame} (hX : FreshWB σ X) {k : List Frame} {i : Nat}
    (h : InBodyH σ k i) : InBodyH σ (X ++ k) i := by
  simpa using inBodyH_ins hX h [] k rfl

theorem susOK_push {σ : Store} {X : List Frame} (hX : FreshWB σ X) {Γ : Ctx} {env : Env}
    {k : List Frame} (h : SusOK σ Γ env k) : SusOK σ Γ env (X ++ k) :=
  fun x i s hl hf => ⟨inBodyS_push hX (h x i s hl hf).1, inBodyH_push hX (h x i s hl hf).2⟩

/-- Code in a context below `Γ` (`chk` only consumes) holds no other capability. -/
theorem susOK_gle {σ : Store} {Γ Γ' : Ctx} {env : Env} {k : List Frame} (hg : Ctx.GLe p Γ' Γ)
    (h : SusOK σ Γ env k) : SusOK σ Γ' env k :=
  fun x i s hl hf => h x i s hl (by rw [← hg.capSig x]; exact hf)

theorem thenSus_ins {σ : Store} {X : List Frame} (hX : FreshWB σ X) {k : List Frame} {th : Then}
    (h : ThenSus p C σ k th) (A B : List Frame) (hk : k = A ++ B) :
    ThenSus p C σ (A ++ X ++ B) th := by
  cases th with
  | fn fd ids =>
    exact fun j b i h1 h2 => ⟨inBodyS_ins hX (h j b i h1 h2).1 A B hk,
      inBodyH_ins hX (h j b i h1 h2).2 A B hk⟩
  | perform i op =>
    exact ⟨fun hs => delimAt_ins hX (h.1 hs) A B hk, inBodyH_ins hX h.2 A B hk⟩
  | _ => trivial

theorem thenSus_mono {σ σ' : Store} (hi : InstsLe σ σ') {k : List Frame} {th : Then}
    (h : ThenSus p C σ k th) : ThenSus p C σ' k th := by
  cases th with
  | fn fd ids =>
    exact fun j b i h1 h2 => ⟨inBodyS_mono hi (h j b i h1 h2).1, inBodyH_mono hi (h j b i h1 h2).2⟩
  | perform i op =>
    exact ⟨fun hs => delimAt_mono hi (h.1 (suspAt_back hi h.2.exists hs)), inBodyH_mono hi h.2⟩
  | _ => trivial

theorem tailK_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {kn : String}
    {canc : Bool} {k : List Frame} (h : TailK p C σ Γ env kn canc k) :
    TailK p C σ' Γ env kn canc k := by
  obtain ⟨CP, i, op, cs, rest, b, inst, h, caps, cl, od, hk, hCP, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12⟩ := h
  obtain ⟨inst', h1', e', -⟩ := hi _ _ h1
  exact ⟨CP, i, op, cs, rest, b, inst', h, caps, cl, od, hk, hCP, h1', e'.trans h2, h3, h4, h5, h6,
    h7, h8, h9, h10, fun hc => withInst_mono hi (fun _ _ x => x) (h11 hc),
    fun m c hm => enters_mono hi (h12 m c hm)⟩

theorem codeOK_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {k : List Frame}
    {e : Expr} (h : CodeOK p C σ Γ env k e) : CodeOK p C σ' Γ env k e :=
  h.imp id fun ⟨kn, h1, hs, ha, h2⟩ => ⟨kn, h1, hs, ha, tailK_mono hi h2⟩

theorem codeLet_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {k : List Frame}
    {x : String} {e : Expr} (h : CodeLet p C σ Γ env k x e) : CodeLet p C σ' Γ env k x e :=
  h.imp id fun ⟨kn, h1, hs, ha, h2, h3⟩ => ⟨kn, h1, hs, ha, h2, tailK_mono hi h3⟩

theorem codeArms_mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env : Env} {k : List Frame}
    {pats : List Pat} {bodies : List Expr} (h : CodeArms p C σ Γ env k pats bodies) :
    CodeArms p C σ' Γ env k pats bodies :=
  fun j pat e h1 h2 => (h j pat e h1 h2).imp id fun ⟨kn, h3, hs, ha, h4, h5⟩ =>
    ⟨kn, h3, hs, ha, h4, tailK_mono hi h5⟩

/-- A `CellsPre` chain binds its cells at the front of the environment. -/
theorem envPre_of_cellsPre {P : Entry → Prop} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → EnvPre L env env0
  | [], _, _, _, _, h => h.1
  | _ :: _, _, _, _, _, ⟨x, _, env', _, h1, _, _, h⟩ => ⟨x, env', h1, envPre_of_cellsPre h⟩

/-- Code that aborts less may run above the same stack. -/
theorem kty_ab :
    ∀ {σ : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab ab' : Bool}
      {w n : Nat}, KTy p C σ Γ env T os ab w n k → (ab' = true → ab = true) →
        KTy p C σ Γ env T os ab' w n k
  | _, [], _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, f :: k, Γ, env, T, os, ab, ab', w, n, h, hm => by
    cases f with
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os', hos', hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      exact ⟨he, os', hos', hc, Γk, T2, os2, ab2, kty_ab hk (or_mono hm ab2), hr⟩
    | seq | if_ | match_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      exact ⟨he, hc, Γk, T2, os2, ab2, kty_ab hk (or_mono hm ab2), hr⟩
    | binR =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, ab2, hk, hr⟩ := h
      exact ⟨he, hc, Γk, T2, ab2, kty_ab hk (or_mono hm ab2), hr⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_ab hk hm⟩
      · exact .inr ⟨hi, kty_ab hk hm⟩
    | binL | event =>
      simp only [KTy] at h ⊢
      obtain ⟨T2, hk, hr⟩ := h
      exact ⟨T2, kty_ab hk hm, hr⟩
    | args =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, hk, hr⟩ := h
      exact ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, fun h => h4 (hm h),
        kty_ab hk (or_mono hm ab2), hr⟩
    | destroyList =>
      simp only [KTy] at h ⊢
      obtain ⟨hab, rest⟩ := h
      refine ⟨?_, rest⟩
      cases ab'
      · rfl
      · exact (hm rfl).symm.trans hab
    | project | glueFields | alloc | allocated | reclaim | release | trapped =>
      simp only [KTy] at h
    | call => simp only [KTy] at h ⊢; exact h
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, hk, hr⟩
    | cleanup | dropBody =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, rest⟩ := h
      refine ⟨?_, rest⟩
      cases ab' <;> simp_all
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, h2, hk⟩ := h
      exact ⟨hb, x, env0, Γ0, h1, hwn, h2, kty_ab hk hm⟩
    | withOuter => simp only [KTy] at h ⊢; exact h
    | «finally» => simp only [KTy] at h ⊢; exact h
    | clause =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx, hi, hk⟩ | h
      · exact .inl ⟨hsa, hx, hi, kty_ab hk hm⟩
      · exact .inr h
    | abort => simp only [KTy] at h ⊢; exact h
    | terminal =>
      simp only [KTy] at h ⊢
      refine ⟨h.1, ?_⟩
      cases ab' <;> simp_all
    | resume => simp only [KTy] at h ⊢; exact h
    | resumeRet => simp only [KTy] at h ⊢; exact kty_ab h hm
    | assign =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      exact ⟨he, Γk, T2, kty_ab hk hm, hr⟩

/-- A stack typed for some value also accepts code that never completes, in any context and with
any origins. -/
theorem kty_never :
    ∀ {σ : Store} {k : List Frame} {Γ Γ' : Ctx} {env : Env} {T : Ty} {os os' : List Node}
      {ab : Bool} {w n : Nat}, KTy p C σ Γ env T os ab w n k → KTy p C σ Γ' env .never os' ab w n k
  | _, [], _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, f :: k, Γ, Γ', env, T, os, os', ab, w, n, h => by
    cases f with
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, -, -, -, Γk, T2, os2, ab2, hk, -⟩ := h
      exact ⟨he, os', fun _ h => h, fun h => absurd rfl h, Γk, T2, os2, ab2, hk,
        fun h => absurd rfl h⟩
    | seq | if_ | match_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, -, Γk, T2, os2, ab2, hk, -⟩ := h
      exact ⟨he, fun h => absurd rfl h, Γk, T2, os2, ab2, hk, fun h => absurd rfl h⟩
    | destroyList =>
      simp only [KTy] at h ⊢
      obtain ⟨hab, -, hex, hvs, Γk, hk, -⟩ := h
      exact ⟨hab, fun h => absurd rfl h, hex, hvs, Γk, hk, fun h => absurd rfl h⟩
    | project | glueFields | alloc | allocated | reclaim | release | trapped =>
      simp only [KTy] at h
    | binR =>
      simp only [KTy] at h ⊢
      obtain ⟨he, -, Γk, T2, ab2, hk, -⟩ := h
      exact ⟨he, fun h => absurd rfl h, Γk, T2, ab2, hk, fun h => absurd rfl h⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, -, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, fun h => absurd rfl h, kty_never hk⟩
      · exact .inr ⟨hi, kty_never hk⟩
    | binL | event =>
      simp only [KTy] at h ⊢
      obtain ⟨T2, hk, -⟩ := h
      exact ⟨.never, kty_never hk, fun h => absurd rfl h⟩
    | args =>
      simp only [KTy] at h ⊢
      obtain ⟨he, -, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, hk, -⟩ := h
      exact ⟨he, fun h => absurd rfl h, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2,
        fun h => absurd rfl h, h4, hk, fun h => absurd rfl h⟩
    | call =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, -, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb, -, -, hk⟩ := h
      exact ⟨h1, hp, fun h => absurd rfl h, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs,
        hnl, hfb, fun h => by simp [isRefTy] at h, fun h => by simp [isRefTy] at h, kty_never hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, -⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_never hk, fun h => absurd rfl h⟩
    | cleanup =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, -, hpw⟩ := h
      exact ⟨h1, h2, fun h => absurd rfl h, hpw⟩
    | dropBody =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, -, rest⟩ := h
      exact ⟨h1, fun h => absurd rfl h, rest⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, -, hk⟩ := h
      exact ⟨hb, x, env0, Γ0, h1, hwn, fun h => absurd rfl h, kty_never hk⟩
    | withOuter =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hb, hni, hsi, hwn, -⟩ := h
      exact ⟨withInst_mono (InstsLe.refl σ) (fun _ _ ⟨Γa, _, _, Γk, abk, _, hk⟩ =>
        ⟨Γa, fun h => absurd rfl h, fun _ h => absurd rfl h, Γk, abk, fun h => absurd rfl h,
          kty_never hk⟩) hw, hb, hni, hsi, hwn, fun h => absurd rfl h⟩
    | «finally» =>
      simp only [KTy] at h ⊢
      obtain ⟨-, hx, hni, -, rest⟩ := h
      exact ⟨fun h => absurd rfl h, hx, hni, fun h => absurd rfl h, rest⟩
    | clause =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨hx, hex, h1, hp, hns, hs⟩
      · exact .inl ⟨hsa, hx0, hi, kty_never hk⟩
      · refine .inr ⟨hx, hex, h1, hp, fun hn => ?_, fun hsp => ⟨trivial, (hs hsp).2⟩⟩
        obtain ⟨-, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb, -, hk⟩ := hns hn
        exact ⟨fun h => absurd rfl h, Γc, envc, wc, nl, abc, osc, h3, hav, h4, h5, h6, hs, hnl, hfb,
          fun h => by simp [isRefTy] at h, kty_never hk⟩
    | abort => simp only [KTy] at h ⊢; exact ⟨fun h => absurd rfl h, h.2⟩
    | terminal =>
      simp only [KTy] at h ⊢
      simp_all
    | resume =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hk, -⟩ := h
      exact ⟨he, hk, fun h => absurd rfl h⟩
    | resumeRet =>
      simp only [KTy] at h ⊢
      exact kty_never h
    | assign =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, -⟩ := h
      exact ⟨he, Γk, T2, hk, fun h => absurd rfl h⟩

theorem tyOs_sub {t : Ty} {os os' : List Node} (h : os ⊆ os') : tyOs t os ⊆ tyOs t os' := by
  unfold tyOs; split
  · exact h
  · exact fun _ h => h

theorem HandOs.sub {L : Nat} {os os' : List Node} (hs : os ⊆ os') (h : HandOs L os') :
    HandOs L os :=
  ⟨⟨fun hm => h.1.1 (hs hm), fun o ho => h.1.2 o (hs ho)⟩, fun m hm => h.2.1 m (hs hm),
    fun hm => h.2.2.1 (hs hm), fun m g hm => h.2.2.2 m g (hs hm)⟩

theorem HandOs.nil (L : Nat) : HandOs L [] :=
  ⟨⟨by simp, fun o ho => by cases ho⟩, fun m hm => (by cases hm), by simp, fun _ _ hm => by cases hm⟩

theorem HandRoot.sub {σ : Store} {i : Nat} {S I : Prop} {Γ : Ctx} {env : Env}
    {os os' : List Node} (hs : os ⊆ os') (h : HandRoot σ i S I Γ env os') : HandRoot σ i S I Γ env os :=
  fun m c hm hc => h m c (hs hm) hc

theorem HandRoot.nil {σ : Store} {i : Nat} {S I : Prop} {Γ : Ctx} {env : Env} :
    HandRoot σ i S I Γ env [] := fun _ _ hm => by cases hm

theorem HandRoot.mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {S I S' I' : Prop} {Γ : Ctx}
    {env : Env} {os : List Node} (hS : S → S') (hI : I → I') (h : HandRoot σ i S I Γ env os) :
    HandRoot σ' i S' I' Γ env os := fun m c hm hc => by
  obtain ⟨h1, h2, h3⟩ := h m c hm hc
  exact ⟨enters_mono hi h1, fun he => ⟨(h2 he).1, hS (h2 he).2⟩, fun he => hI (h3 he)⟩

/-- Whether an instance that exists runs an op by a `raise` clause reads only its kind. -/
theorem raiseAt_iff {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) : RaiseAt σ'.insts i op ↔ RaiseAt σ.insts i op := by
  obtain ⟨inst, h0⟩ := hx
  obtain ⟨inst', h0', e, -⟩ := hi _ _ h0
  constructor
  · rintro ⟨inst2, h, caps, cl, h1, h2, h3, h4⟩
    rw [h0'] at h1; cases h1
    exact ⟨inst, h, caps, cl, h0, e.symm.trans h2, h3, h4⟩
  · rintro ⟨inst2, h, caps, cl, h1, h2, h3, h4⟩
    rw [h0] at h1; cases h1
    exact ⟨inst', h, caps, cl, h0', e.trans h2, h3, h4⟩

theorem OpS.mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : OpS σ i op) : OpS σ' i op := by
  have hr := raiseAt_iff (op := op) hi hx
  obtain ⟨inst, h0⟩ := hx
  obtain ⟨-, -, -, hp⟩ := hi _ _ h0
  obtain ⟨ce, h1, h2, h3⟩ := h
  exact ⟨ce, hp.trans h1, h2, fun h' => h3 (hr.mp h')⟩

theorem OpI.mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : OpI σ i op) : OpI σ' i op := by
  have hr := raiseAt_iff (op := op) hi hx
  obtain ⟨inst, h0⟩ := hx
  obtain ⟨-, -, -, hp⟩ := hi _ _ h0
  obtain ⟨ce, h1, h2, h3⟩ := h
  exact ⟨ce, hp.trans h1, h2, fun h' => h3 (hr.mp h')⟩

theorem OpS.back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : OpS σ' i op) : OpS σ i op := by
  have hr := raiseAt_iff (op := op) hi hx
  obtain ⟨inst, h0⟩ := hx
  obtain ⟨-, -, -, hp⟩ := hi _ _ h0
  obtain ⟨ce, h1, h2, h3⟩ := h
  exact ⟨ce, hp.symm.trans h1, h2, fun h' => h3 (hr.mpr h')⟩

theorem OpI.back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : OpI σ' i op) : OpI σ i op := by
  have hr := raiseAt_iff (op := op) hi hx
  obtain ⟨inst, h0⟩ := hx
  obtain ⟨-, -, -, hp⟩ := hi _ _ h0
  obtain ⟨ce, h1, h2, h3⟩ := h
  exact ⟨ce, hp.symm.trans h1, h2, fun h' => h3 (hr.mpr h')⟩

theorem OpMay.back {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} {op : String}
    (hx : ∃ inst, σ.insts[i]? = some inst) {j : Nat} (h : OpMay σ' i op j) : OpMay σ i op j :=
  h.imp (fun ⟨a, b⟩ => ⟨a, b.back hi hx⟩) fun ⟨a, b⟩ => ⟨a, b.back hi hx⟩

/-- The perform site keeps rooting what a clause may hand back across a store change that keeps
the instances' kinds and pairs. -/
theorem ResRoot.mono {σ σ' : Store} (hi : InstsLe σ σ') {i : Nat} (hx : i < σ.insts.length)
    {M M' : Nat → Prop} (hM : ∀ j, M' j → M j) {Γc : Ctx} {envc : Env} {osc : List Node}
    (h : ResRoot p σ i M Γc envc osc) : ResRoot p σ' i M' Γc envc osc := fun j f u hj hm hf => by
  have hj' := enters_back hi hx hj
  obtain ⟨h1, m, h2, h3⟩ := h j f u hj' (hM j hm) (hf.back hi (enters_lt hj' hx))
  exact ⟨h1, m, h2, h3.mono hi⟩

/-- The call site keeps rooting what a callee's capabilities may hand back across a store change
that keeps the instances' kinds (5c-res-c). -/
theorem CallRes.mono {σ σ' : Store} (hi : InstsLe σ σ') {env : Env}
    (hx : ∀ m c, envInst env m = some c → c < σ.insts.length) {os : List Node} {Γc : Ctx}
    {envc : Env} {osc : List Node} (h : CallRes p σ env os Γc envc osc) :
    CallRes p σ' env os Γc envc osc := fun m c hm hc =>
  (h m c hm hc).mono hi (hx m c hc) fun _ h => h

theorem CallRes.sub {σ : Store} {env : Env} {os os' : List Node} {Γc : Ctx} {envc : Env}
    {osc : List Node} (hs : os ⊆ os') (h : CallRes p σ env os' Γc envc osc) :
    CallRes p σ env os Γc envc osc := fun m c hm hc => h m c (hs hm) hc

/-- A stack that takes a value with some origins takes it with fewer: every frame binds or passes
on at least the origins it is given. -/
theorem kty_os_sub :
    ∀ {σ : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os os' : List Node}
      {ab : Bool} {w n : Nat}, os ⊆ os' → KTy p C σ Γ env T os' ab w n k →
        KTy p C σ Γ env T os ab w n k
  | _, [], _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, f :: k, Γ, env, T, os, os', ab, w, n, hs, h => by
    cases f with
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os2, hos2, rest⟩ := h
      exact ⟨he, os2, fun _ ho => hos2 (hs ho), rest⟩
    | args rest done env' th =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, h5, fun hT => ?_⟩
      obtain ⟨h7, hok, pos, h8, h9⟩ := h6 hT
      exact ⟨h7, hok, pos, fun hr _ ho => h8 hr (hs ho), h9⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_os_sub (tyOs_sub hs) hk⟩
      · exact .inr ⟨hi, kty_os_sub hs hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_os_sub hs hk, hr⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, h2, hk⟩ := h
      exact ⟨hb, x, env0, Γ0, h1, hwn, h2, kty_os_sub hs hk⟩
    | withOuter =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hb⟩ := h
      exact ⟨withInst_mono (InstsLe.refl σ) (fun _ _ ⟨Γa, h1, h2, Γk, abk, h3, hk⟩ =>
        ⟨Γa, fun hT => ⟨(h1 hT).1, (h1 hT).2.os_sub (tyOs_sub hs)⟩, h2, Γk, abk, h3,
          kty_os_sub hs hk⟩) hw, hb⟩
    | clause =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨h1, h2, h3, hp, h4, h5⟩
      · exact .inl ⟨hsa, hx0, hi, kty_os_sub hs hk⟩
      · exact .inr ⟨h1, h2, h3, hp, fun hns => ⟨fun hT => ⟨((h4 hns).1 hT).1,
          fun hr => ⟨(((h4 hns).1 hT).2 hr).1.sub hs, (((h4 hns).1 hT).2 hr).2.sub hs⟩⟩,
          (h4 hns).2⟩, h5⟩
    | call cs =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hk⟩ :=
        h
      exact ⟨h1, hp, fun hT => ⟨(h2 hT).1, fun hr => ⟨⟨fun hm => ((h2 hT).2 hr).1.1 (hs hm),
        fun o ho => ((h2 hT).2 hr).1.2 o (hs ho)⟩, fun o ho => ((h2 hT).2 hr).2 o (hs ho)⟩⟩,
        Γc, envc, wc, nl, abc, osc, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        fun hr => (h12 hr).sub hs, hk⟩
    | abort i =>
      simp only [KTy] at h ⊢
      exact ⟨fun hT => ⟨(h.1 hT).1, (h.1 hT).2.1,
        fun hr => List.subset_nil.mp ((h.1 hT).2.2 hr ▸ hs)⟩, h.2⟩
    | resumeRet i l cn =>
      simp only [KTy] at h ⊢
      cases cn
      · exact kty_os_sub hs h
      · exact h
    | assign q env' =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      exact ⟨he, Γk, T2, hk, fun hT => ⟨(hr hT).1, (hr hT).2.1,
        Ctx.Le.trans (Ctx.Le.assignTo_sub hs) (hr hT).2.2⟩⟩
    | resume kn env' =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hk, hr⟩ := h
      exact ⟨he, hk, fun hT => ⟨(hr hT).1, (hr hT).2.1, (hr hT).2.2.1,
        fun hR => ((hr hT).2.2.2 hR).sub hs⟩⟩
    | _ => simp only [KTy] at h ⊢ <;> exact h

/-- A value whose type is no borrow borrows nothing: the stack takes it with any origins. -/
theorem kty_os_nonRef :
    ∀ {σ : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os os' : List Node}
      {ab : Bool} {w n : Nat}, isRefTy T = false → KTy p C σ Γ env T os' ab w n k →
      KTy p C σ Γ env T os ab w n k
  | _, [], _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, f :: k, Γ, env, T, os, os', ab, w, n, hT, h => by
    cases f with
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os2, -, rest⟩ := h
      simp only [bindE_of_not_ref hT, tyOs, hT, Bool.false_eq_true, ite_false] at rest ⊢
      exact ⟨he, os, fun _ h => h, rest⟩
    | args rest done env' th =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, h5, fun hT' => ?_⟩
      obtain ⟨h7, hok, pos, -, h9⟩ := h6 hT'
      exact ⟨h7, hok, pos, fun hr => absurd hr (by simp [hT]), h9⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_os_nonRef hT hk⟩
      · exact .inr ⟨hi, kty_os_nonRef hT hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_os_nonRef hT hk, hr⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, h2, hk⟩ := h
      exact ⟨hb, x, env0, Γ0, h1, hwn, h2, kty_os_nonRef hT hk⟩
    | withOuter =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hb⟩ := h
      exact ⟨withInst_mono (InstsLe.refl σ) (fun _ _ ⟨Γa, h1, h2, Γk, abk, h3, hk⟩ =>
        ⟨Γa, fun hT' => ⟨(h1 hT').1, (h1 hT').2.os_sub fun _ h => by simp [tyOs, hT] at h⟩, h2,
          Γk, abk, h3, kty_os_nonRef hT hk⟩) hw, hb⟩
    | clause =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨h1, h2, h3, hp, h4, h5⟩
      · exact .inl ⟨hsa, hx0, hi, kty_os_nonRef hT hk⟩
      · exact .inr ⟨h1, h2, h3, hp, fun hns => ⟨fun hT' => ⟨((h4 hns).1 hT').1,
          fun hr => absurd hr (by simp [hT])⟩, (h4 hns).2⟩, h5⟩
    | call cs =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, hk⟩ :=
        h
      exact ⟨h1, hp, fun hT' => ⟨(h2 hT').1, fun hr => absurd hr (by simp [hT])⟩,
        Γc, envc, wc, nl, abc, osc, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        fun hr => absurd hr (by simp [hT]), hk⟩
    | abort i =>
      simp only [KTy] at h ⊢
      exact ⟨fun hT' => ⟨(h.1 hT').1, (h.1 hT').2.1, fun hr => absurd hr (by simp [hT])⟩, h.2⟩
    | resumeRet i l cn =>
      simp only [KTy] at h ⊢
      cases cn
      · exact kty_os_nonRef (by split <;> simp_all [isRefTy]) h
      · exact h
    | assign q env' =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      refine ⟨he, Γk, T2, hk, fun hT' => ⟨(hr hT').1, (hr hT').2.1, ?_⟩⟩
      have := (hr hT').2.2
      rw [Ctx.assignTo_nonRef (os := os') (hr hT').2.1 hT] at this
      rw [Ctx.assignTo_nonRef (os := os) (hr hT').2.1 hT]
      exact this
    | resume kn env' =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hk, hr⟩ := h
      exact ⟨he, hk, fun hT' => ⟨(hr hT').1, (hr hT').2.1, (hr hT').2.2.1,
        fun hR => absurd hR (by simp [hT])⟩⟩
    | _ => simp only [KTy] at h ⊢ <;> exact h

/-- The stack takes a value with the origins its type keeps (`tyOs`): with all of them. -/
theorem kty_of_tyOs {σ : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node}
    {ab : Bool} {w n : Nat} (h : KTy p C σ Γ env T (tyOs T os) ab w n k) :
    KTy p C σ Γ env T os ab w n k := by
  cases hT : isRefTy T
  · exact kty_os_nonRef hT h
  · simpa [tyOs, hT] using h

/-! ### Footprints of a step (5b-excl, decision W4k-1)

A step of the activation running changes clause-entry counts only within its footprint `E`: what
its environment may enter, or instances at least its bound (`hE`). Each boundary frame's `Under`
puts that footprint within the activation below's capabilities' or above its `self`s, so it holds
no clause `self` below (`SelfFree`), the only exclusive state a live borrow there holds. -/

theorem EntersEnv.mono {σ σ' : Store} (hi : InstsLe σ σ') {env : Env} {j : Nat}
    (h : EntersEnv σ env j) : EntersEnv σ' env j := by
  obtain ⟨n, i, h1, h2⟩ := h; exact ⟨n, i, h1, enters_mono hi h2⟩

theorem CapEnters.mono {σ σ' : Store} (hi : InstsLe σ σ') {env : Env} {j : Nat}
    (h : CapEnters σ env j) : CapEnters σ' env j := by
  obtain ⟨n, c, h1, h2⟩ := h; exact ⟨n, c, h1, enters_mono hi h2⟩

theorem CapEnters.entersEnv {σ : Store} {env : Env} {j : Nat} (h : CapEnters σ env j) :
    EntersEnv σ env j := by
  obtain ⟨n, c, h1, h2⟩ := h; exact ⟨n, c, by simp [envInst, h1], h2⟩

/-- `Avoid` against what an environment whose instances exist may enter survives a store change
that keeps the environment's cells and the instances. -/
theorem Avoid.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {env envE : Env}
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hold : ∀ m i, envInst envE m = some i → i < σ.insts.length)
    (h : Avoid σ Γ env (EntersEnv σ envE)) : Avoid σ' Γ env (EntersEnv σ' envE) := by
  intro n r c cell i f ep wr hn hl hce hcell hv hx ⟨m, j, h1, h2⟩
  rw [hc c (envAt_cell_mem hce)] at hcell
  have hj := hold m j h1
  have hen := enters_back hi hj h2
  have hlt : i < σ.insts.length := enters_lt hen hj
  exact h n r c cell i f ep hn hl hce hcell hv
    (excl_back hi ⟨_, List.getElem?_eq_getElem hlt⟩ hx) ⟨m, j, h1, hen⟩

theorem ValAvoid.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γ : Ctx} {v : Value} {os : List Node}
    {envE : Env} (hold : ∀ m i, envInst envE m = some i → i < σ.insts.length)
    (h : ValAvoid σ Γ v os (EntersEnv σ envE)) : ValAvoid σ' Γ v os (EntersEnv σ' envE) := by
  intro i f ep wr hv hl hx ⟨m, j, h1, h2⟩
  have hj := hold m j h1
  have hen := enters_back hi hj h2
  have hlt : i < σ.insts.length := enters_lt hen hj
  exact h i f ep hv hl (excl_back hi ⟨_, List.getElem?_eq_getElem hlt⟩ hx) ⟨m, j, h1, hen⟩

/-- `Avoid` of a smaller set. -/
theorem Avoid.sub {σ : Store} {Γ : Ctx} {env : Env} {E E' : Nat → Prop} (hE : ∀ j, E' j → E j)
    (h : Avoid σ Γ env E) : Avoid σ Γ env E' :=
  fun n r c cell i f ep _ hn hl hce hcell hv hx he => h n r c cell i f ep hn hl hce hcell hv hx (hE i he)

theorem Under.mono {σ σ' : Store} (hi : InstsLe σ σ') {Γc : Ctx} {envc : Env} {nl : Nat}
    {env : Env} (hc : ∀ c ∈ cellsOf envc, σ'.cells[c]? = σ.cells[c]?)
    (h : Under σ Γc envc nl env) : Under σ' Γc envc nl env :=
  ⟨fun j ⟨m, i, h1, h2⟩ =>
    (h.nest j ⟨m, i, h1, enters_back hi (h.old m i h1) h2⟩).imp (CapEnters.mono hi) id,
   fun m i h1 => hi.lt (h.old m i h1), h.avoid.mono hi hc h.old⟩

theorem WithNest.mono {σ σ' : Store} (hi : InstsLe σ σ') {n i : Nat} {env : Env}
    (hx : ∃ inst, σ.insts[i]? = some inst) (h : WithNest σ n i env) : WithNest σ' n i env := by
  obtain ⟨inst, hx⟩ := hx
  have hlt : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hx).1
  exact ⟨h.1, h.2.1, fun j hj => (h.2.2 j (enters_back hi hlt hj)).imp_right (CapEnters.mono hi)⟩

theorem InBodyH.inst {σ : Store} {k : List Frame} {i : Nat} (h : InBodyH σ k i) :
    ∃ inst, σ.insts[i]? = some inst := by
  cases h with | mk h1 _ _ => exact h1

/-- A level pushed on an environment enters what its capability or `self` does. -/
theorem entersEnv_cons {σ : Store} {x : String} {b : Bind} {env : Env} {j : Nat}
    (h : EntersEnv σ ((x, b) :: env) j) :
    EntersEnv σ env j ∨ ∃ i, (b = .cap i ∨ b = .selfInst i) ∧ Enters σ i j := by
  obtain ⟨n, i, h1, h2⟩ := h
  unfold envInst at h1
  rw [envAt_cons] at h1
  by_cases hn : n < env.length
  · rw [ite_eq_left hn] at h1; exact .inl ⟨n, i, h1, h2⟩
  · rw [ite_eq_right hn] at h1
    by_cases hn' : n = env.length
    · rw [ite_eq_left hn'] at h1
      cases b with
      | cap c => simp only [Option.some.injEq] at h1; subst h1; exact .inr ⟨c, .inl rfl, h2⟩
      | selfInst c => simp only [Option.some.injEq] at h1; subst h1; exact .inr ⟨c, .inr rfl, h2⟩
      | _ => simp at h1
    · rw [ite_eq_right hn'] at h1; simp at h1

theorem foot_cons_cell {σ : Store} {E : Nat → Prop} {x : String} {c : Nat} {env : Env} {n : Nat}
    (hE : ∀ j, E j → EntersEnv σ ((x, .cell c) :: env) j ∨ n ≤ j) :
    ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := fun j hj =>
  (hE j hj).imp_left fun h => (entersEnv_cons h).elim id fun ⟨_, hb, _⟩ => by
    rcases hb with hb | hb <;> cases hb

theorem foot_envPre {σ : Store} {E : Nat → Prop} {n : Nat} :
    ∀ {cs : List Nat} {env env0 : Env}, EnvPre cs env env0 →
      (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) → ∀ j, E j → EntersEnv σ env0 j ∨ n ≤ j
  | [], _, _, h, hE => by simp only [EnvPre] at h; subst h; exact hE
  | _ :: _, _, _, ⟨_, _, rfl, h⟩, hE => foot_envPre h (foot_cons_cell hE)

theorem foot_cellsPre {σ : Store} {E : Nat → Prop} {n : Nat} {P : Entry → Prop} :
    ∀ {cs : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P cs env Γ env0 Γ0 → (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) →
        ∀ j, E j → EntersEnv σ env0 j ∨ n ≤ j
  | [], _, _, _, _, h, hE => by simp only [CellsPre] at h; rw [← h.1]; exact hE
  | _ :: _, _, _, _, _, ⟨_, _, _, _, rfl, _, _, h⟩, hE => foot_cellsPre h (foot_cons_cell hE)

/-- Leaving a `with` body: what its capability enters, the `with`'s instance, is new or entered by
the activation's capabilities (`WithNest`). -/
theorem foot_withBody {σ : Store} {E : Nat → Prop} {x : String} {i n : Nat} {env0 : Env}
    (hE : ∀ j, E j → EntersEnv σ ((x, .cap i) :: env0) j ∨ n ≤ j) (hw : WithNest σ n i env0) :
    ∀ j, E j → EntersEnv σ env0 j ∨ n ≤ j := fun j hj =>
  (hE j hj).elim (fun h => (entersEnv_cons h).elim .inl fun ⟨i', hb, he⟩ => by
      rcases hb with hb | hb <;> cases hb
      exact (hw.2.2 j he).elim (fun h => .inr (h ▸ hw.1)) (fun h => .inl h.entersEnv)) .inr

/-- Across a boundary frame (`Under`): the footprint is within the activation below's, or new. -/
theorem foot_under {σ : Store} {E : Nat → Prop} {Γc : Ctx} {env envc : Env} {n nl : Nat}
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j) (hU : Under σ Γc envc nl env) (hnl : nl ≤ n) :
    ∀ j, E j → EntersEnv σ envc j ∨ nl ≤ j := fun j hj =>
  (hE j hj).elim (fun h => (hU.nest j h).elim (fun h => .inl h.entersEnv) (fun h => .inr h.1))
    (fun h => .inr (Nat.le_trans hnl h))

theorem foot_trunc {σ : Store} {E : Nat → Prop} {env : Env} {n : Nat}
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j) (c : Nat) :
    ∀ j, E j → EntersEnv (σ.trunc c) env j ∨ n ≤ j := fun j hj =>
  (hE j hj).imp_left (EntersEnv.mono (σ := σ) (σ' := σ.trunc c) (InstsLe.of_eq rfl rfl))

/-- An instance a level's state stands for is below the bound of the instances the environment
binds (`Enters` only reaches older ones). -/
theorem SelfLt.stRoot {σ : Store} {Γ : Ctx} {env : Env} {n m j : Nat} (hs : SelfLt env n)
    (h : StRoot σ Γ env m j) : j < n := by
  obtain ⟨i, hi, hji⟩ := h
  have := hs m i hi
  rcases hji with rfl | ⟨-, hen⟩
  · exact this
  · exact Nat.lt_of_le_of_lt (enters_le hen) this

/-- A live borrow of a field of an exclusive instance (6d: or into its payload), of a context whose
instances are below `n`, is of one below `n` (its `self`'s or one a level's state stands for). -/
theorem valRooted_field_lt {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty} {os : List Node}
    (hv : ValRooted p σ Γ env v t os) {u : Ty} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    (hvl : v = .ref (.field i f) ep wr ∨ ∃ x j, v = .ref (.payload (.field i f) x j) ep wr)
    (ht : t = .ref u) (hl : OsLive Γ.length os) {n : Nat}
    (hs : SelfLt env n) : i < n := by
  rcases valRooted_fieldP hv hvl ht hl with ⟨m', -, -, -, hb', -, -⟩ | ⟨m', -, hst, -, -⟩
  · exact hs.at hb'
  · exact hs.stRoot hst

/-- A footprint within the activation's above a boundary frame holds no exclusive instance a live
borrow below holds: the borrow is of an instance below the bound, and the activation below avoids
what the one above may enter (`Avoid`). -/
theorem liveOff_foot {σ : Store} {E : Nat → Prop} {Γc : Ctx} {envc env : Env} {n wc : Nat}
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j)
    (ha : Avoid σ Γc envc (EntersEnv σ env)) (hr : RealW p C σ Γc envc wc) (hs : SelfLt envc n) :
    LiveOff σ Γc envc (fun i _ => E i) := by
  intro m r c cell i f ep wr hn hl hce hcell hv hx hEi
  obtain ⟨u, hu⟩ := real_ent_ref hr.real hn
  have hlt : i < n := by
    rcases hv with hv | ⟨x, j, hv⟩
    · exact valRooted_field_lt (hr.rooted.val m r c cell _ hn hce hcell hv) (.inl rfl) hu hl hs
    · exact valRooted_field_lt (hr.rooted.val m r c cell _ hn hce hcell hv) (.inr ⟨x, j, rfl⟩)
        hu hl hs
  rcases hE i hEi with h | h
  · exact ha m r c cell i f ep hn hl hce hcell hv hx h
  · omega

/-- A step whose footprint is within the activation's above a boundary frame keeps the entry
count of every exclusive instance a live borrow below holds (6d: and the fields), which is outside
the footprint (`liveOff_foot`). -/
theorem refEnt_foot {σ σ' : Store} {E : Nat → Prop} {Γc : Ctx} {envc env : Env} {n wc : Nat}
    (hin : InstsAgreeE p E σ σ') (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j)
    (ha : Avoid σ Γc envc (EntersEnv σ env)) (hr : RealW p C σ Γc envc wc) (hs : SelfLt envc n) :
    RefEnt Γc envc σ σ' := by
  have key : ∀ m r c cell i f ep wr, Γc.ent m = some (.ref r) → OsLive Γc.length r.os →
      envAt envc m = some (.cell c) → σ.cells[c]? = some cell →
      (cell.val = some (.ref (.field i f) ep wr) ∨
        ∃ x j, cell.val = some (.ref (.payload (.field i f) x j) ep wr)) →
      Excl σ i → ∀ g, FldSame σ σ' i g := by
    intro m r c cell i f ep wr hn hl hce hcell hv hx g inst h1
    obtain ⟨inst', h1', h3', h2', -⟩ :=
      hin.same i inst h1 (liveOff_foot hE ha hr hs m r c cell i f ep hn hl hce hcell hv hx)
    exact ⟨inst', h1', h2', .inl (by simp [FieldAt, h3'])⟩
  exact ⟨fun m r c cell i f ep wr hn hl hce hcell hv hx =>
      (key m r c cell i f ep wr hn hl hce hcell (.inl hv) hx "").ent,
    fun m r c cell i f x j ep wr hn hl hce hcell hv hx =>
      key m r c cell i f ep wr hn hl hce hcell (.inr ⟨x, j, hv⟩) hx f⟩

/-- `liveOff_foot` of a value in flight below a boundary (the `with`'s value under its
`finally`). -/
theorem valOff_foot {σ : Store} {E : Nat → Prop} {Γc : Ctx} {envc env : Env} {n wc : Nat}
    {v : Value} {t : Ty} {os : List Node}
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j)
    (ha : ValAvoid σ Γc v os (EntersEnv σ env)) (hv : ValW p σ Γc envc wc v t os)
    (hs : SelfLt envc n) : ValOff σ Γc v os (fun i _ => E i) := by
  intro i f ep wr hvl hl hx hEi
  obtain ⟨u, hu⟩ : ∃ u, t = .ref u := by
    rcases hvl with h | ⟨x, j, h⟩ <;> exact hv.ref_ty h hl (by simp)
  have hlt : i < n := valRooted_field_lt hv.rooted hvl hu hl hs
  rcases hE i hEi with h | h
  · exact ha i f ep hvl hl hx h
  · omega

/-- The same of a value in flight below a boundary (the `with`'s value under its `finally`). -/
theorem valEnt_foot {σ σ' : Store} {E : Nat → Prop} {Γc : Ctx} {envc env : Env} {n wc : Nat}
    {v : Value} {t : Ty} {os : List Node}
    (hin : InstsAgreeE p E σ σ') (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j)
    (ha : ValAvoid σ Γc v os (EntersEnv σ env)) (hv : ValW p σ Γc envc wc v t os)
    (hs : SelfLt envc n) : ValEnt σ σ' Γc v os := by
  have key : ∀ i f ep wr, (v = .ref (.field i f) ep wr ∨
      ∃ x j, v = .ref (.payload (.field i f) x j) ep wr) →
      OsLive Γc.length os → Excl σ i → ∀ g, FldSame σ σ' i g := by
    intro i f ep wr hvl hl hx g inst h1
    obtain ⟨inst', h1', h3', h2', -⟩ :=
      hin.same i inst h1 (valOff_foot hE ha hv hs i f ep hvl hl hx)
    exact ⟨inst', h1', h2', .inl (by simp [FieldAt, h3'])⟩
  exact ⟨fun i f ep wr hvl hl hx => (key i f ep wr (.inl hvl) hl hx "").ent,
    fun i f x j ep wr hvl hl hx => key i f ep wr (.inr ⟨x, j, hvl⟩) hl hx f⟩

/-- Frozen-referent (decision 6510): `v` is a pending operand of an `args` frame of `k`, or of the
stack of a continuation `σ` holds (a clause's continuation runs on `F ++ k`). -/
def PendIn (σ : Store) (k : List Frame) (v : Value) : Prop :=
  (∃ rest done env th, Frame.args rest done env th ∈ k ∧ v ∈ done) ∨
    ∃ (c : Nat) (F : List Frame) (i : Nat) (st : ContState) (rest : List Expr) (done : List Value)
      (env : Env) (th : Then), σ.conts[c]? = some (Cont.mk (some F) i st) ∧
      Frame.args rest done env th ∈ F ∧ v ∈ done

/-- A store change keeps calm every pending operand of `k` that was (`DoneW`'s `FrozenOK`; its
referent exists, `VTy`, and is rooted in no handler state: a live pending borrow is of a cell,
`DoneW`): in W₄ the code above a pending borrow is atomic and writes nothing; a writing step proves
it itself. -/
def PendFz (σ σ' : Store) (k : List Frame) : Prop :=
  ∀ v, PendIn σ k v → (∀ l ep wr, v = .ref l ep wr → RootIn σ l ∧ ∀ i f, l.root ≠ .field i f) →
    FrozenOK σ v → FrozenOK σ' v

theorem PendFz.tail {σ σ' : Store} {f : Frame} {k : List Frame} (h : PendFz σ σ' (f :: k)) :
    PendFz σ σ' k := fun v hv => h v (Or.imp_left (fun ⟨r, d, e, t, hm, hd⟩ =>
  ⟨r, d, e, t, List.mem_cons_of_mem _ hm, hd⟩) hv)

/-- A borrow of its type is of a place whose root exists. -/
theorem vty_rootIn {σ : Store} {l : Loc} {ep : Access} {wr : Bool} {t : Ty}
    (h : VTy p σ (.ref l ep wr) t) : RootIn σ l := by
  cases t <;> simp only [VTy] at h <;> exact h

theorem rootIn_trunc {σ : Store} {c : Nat} : ∀ {l : Loc}, RootIn (σ.trunc c) l ↔ RootIn σ l
  | .payload b _ _ => rootIn_trunc (l := b)
  | .member b _ => rootIn_trunc (l := b)
  | .cell _ | .field .. | .obj _ | .box _ => Iff.rfl

theorem locHolds_trunc {σ : Store} {c : Nat} :
    ∀ {l : Loc} {v : Value}, LocHolds (σ.trunc c) l v ↔ LocHolds σ l v
  | .payload b _ _, _ => by simp only [LocHolds, locHolds_trunc (l := b)]
  | .member b _, _ => by simp only [LocHolds, locHolds_trunc (l := b)]
  | .cell _, _ | .field .., _ | .obj _, _ | .box _, _ => Iff.rfl

theorem frozenOK_trunc {σ : Store} {c : Nat} {v : Value} :
    FrozenOK (σ.trunc c) v ↔ FrozenOK σ v := by
  simp only [FrozenOK, CalmAt, locHolds_trunc]
  rfl

/-- The pending operands of a continuation's stack run on are the store's. -/
theorem PendFz.trunc {σ σ' : Store} {k F : List Frame} {c i : Nat} {st : ContState}
    (hF : σ.conts[c]? = some ⟨some F, i, st⟩) (h : PendFz σ σ' k) :
    PendFz (σ.trunc c) (σ'.trunc c) (F ++ k) := fun v hv hr hf => by
  refine frozenOK_trunc.mpr (h v ?_ (fun l ep wr hl => ⟨rootIn_trunc.mp (hr l ep wr hl).1,
    (hr l ep wr hl).2⟩)
    (frozenOK_trunc.mp hf))
  rcases hv with ⟨r, d, e, t, hm, hd⟩ | ⟨c', F', i', st', r, d, e, t, hc', hm, hd⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact Or.inr ⟨c, F, i, st, r, d, e, t, hF, hm, hd⟩
    · exact Or.inl ⟨r, d, e, t, hm, hd⟩
  · refine Or.inr ⟨c', F', i', st', r, d, e, t, ?_, hm, hd⟩
    simp only [Store.trunc] at hc'
    rw [List.getElem?_take] at hc'
    split at hc'
    · exact hc'
    · cases hc'

/-- What an existing place rooted in no handler state holds in a store whose old cells hold only
what they held. -/
theorem locHolds_back_cells {σ σ' : Store}
    (hh : ∀ c u, c < σ.cells.length → LocHolds σ' (.cell c) u → LocHolds σ (.cell c) u) :
    ∀ {l : Loc} {u : Value}, RootIn σ l → (∀ i f, l.root ≠ .field i f) → LocHolds σ' l u →
      LocHolds σ l u
  | .cell _, _, hr, _, h => hh _ _ hr h
  | .field i f, _, _, hf, _ => (hf i f rfl).elim
  | .payload b _ _, _, hr, hf, ⟨ty, ps, h1, h2⟩ =>
    ⟨ty, ps, locHolds_back_cells hh (l := b) hr hf h1, h2⟩
  | .member b _, _, hr, hf, ⟨o, fs, j, h1, h2⟩ =>
    ⟨o, fs, j, locHolds_back_cells hh (l := b) hr hf h1, h2⟩
  | .obj _, _, _, _, h | .box _, _, _, _, h => (h : False).elim

/-- A store change that logs no write and whose old cells hold only what they held keeps a borrow
of an existing place calm. -/
theorem frozenOK_of_cells {σ σ' : Store} {v : Value} (hwr : σ'.writes = σ.writes)
    (hh : ∀ c u, c < σ.cells.length → LocHolds σ' (.cell c) u → LocHolds σ (.cell c) u)
    (hr : ∀ l ep wr, v = .ref l ep wr → RootIn σ l ∧ ∀ i f, l.root ≠ .field i f)
    (h : FrozenOK σ v) : FrozenOK σ' v :=
  ⟨h.1, fun l ep hv he hf => by
    obtain ⟨h1, h2⟩ := h.2.1 l ep hv he hf
    exact ⟨by rw [hwr]; exact h1,
      fun u hu => h2 u (locHolds_back_cells hh (hr l ep _ hv).1 hf hu)⟩,
  fun l ep i f hv hrt _ _ _ => absurd hrt ((hr l ep _ hv).2 i f)⟩

theorem PendFz.of_cells {σ σ' : Store} {k : List Frame} (hwr : σ'.writes = σ.writes)
    (hh : ∀ c u, c < σ.cells.length → LocHolds σ' (.cell c) u → LocHolds σ (.cell c) u) :
    PendFz σ σ' k :=
  fun _ _ hr => frozenOK_of_cells hwr hh hr

/-- A store change that logs no write and only appends cells keeps the pending operands calm. -/
theorem PendFz.of_append {σ σ' : Store} {k : List Frame} {cs : List Cell}
    (hc : σ'.cells = σ.cells ++ cs) (hwr : σ'.writes = σ.writes) : PendFz σ σ' k :=
  PendFz.of_cells hwr fun _ _ hl ⟨cell, h1, h2, h3⟩ =>
    ⟨cell, by rw [hc, List.getElem?_append_left hl] at h1; exact h1, h2, h3⟩

/-- Killing cells leaves every live cell as it was. -/
theorem killCells_live : ∀ (l : List Nat) (cells : List Cell) (c : Nat) (cell : Cell),
    (killCells cells l)[c]? = some cell → cell.live = true → cells[c]? = some cell
  | [], _, _, _, h, _ => h
  | x :: l, cells, c, cell, h, hl => by
    have h1 := killCells_live l (killCell cells x) c cell h hl
    simp only [killCell, getElem?_upd] at h1
    split at h1
    · obtain ⟨cell0, -, rfl⟩ := Option.map_eq_some_iff.mp h1; simp at hl
    · exact h1

/-- A store change that logs no write and only kills cells keeps the pending operands calm. -/
theorem PendFz.of_killCells {σ σ' : Store} {k : List Frame} {cs : List Nat}
    (hc : σ'.cells = killCells σ.cells cs) (hwr : σ'.writes = σ.writes) : PendFz σ σ' k :=
  PendFz.of_cells hwr fun _ _ _ ⟨cell, h1, h2, h3⟩ =>
    ⟨cell, killCells_live cs _ _ _ (hc ▸ h1) h2, h2, h3⟩

/-- A store change that logs no write and keeps the cells keeps the pending operands calm. -/
theorem PendFz.of_same {σ σ' : Store} {k : List Frame} (hc : σ'.cells = σ.cells)
    (hwr : σ'.writes = σ.writes) : PendFz σ σ' k :=
  PendFz.of_cells hwr fun _ _ _ ⟨cell, h1, h2, h3⟩ => ⟨cell, hc ▸ h1, h2, h3⟩

set_option maxHeartbeats 800000 in
mutual

/-- An abort path survives any store change that leaves the callers' cells alone, may overwrite
other cells with values that need no destruction, and changes instance state only within a
footprint `E` (`StoreAgreeWE`, w4-kernel.md §4 item 3) within what the activation may enter or new
(`hE`), and that keeps the activity and present fields of every instance outside `D`, which lie
at or above the activation's bound `n` (`PresKeep`). Each boundary frame's `Under` is carried over
and keeps the footprint off the exclusive state a live borrow below holds (`refEnt_foot`), so the
realization below needs no more than its `self` instances kept, which are below the bound
(`SelfLt`). -/
theorem uty_monoW {E D : Nat → Prop} :
    ∀ {σ σ' : Store} {k : List Frame} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat},
      StoreAgreeWE p (· < w) E σ σ' → PresKeep p D σ σ' → (∀ j, D j → n ≤ j) →
      (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) → PendFz σ σ' k →
      UTy p C σ t Γ env w n k → UTy p C σ' t Γ env w n k
  | σ, σ', [], _, _, _, _, _, hσ, _, _, _, _, h => by
    simp only [UTy] at h ⊢
    obtain ⟨inst, e, h1, h2⟩ := h
    obtain ⟨inst', h1', e', -⟩ := hσ.insts _ _ h1
    exact ⟨inst', e, h1', e'.trans h2⟩
  | σ, σ', f :: k, t, Γ, env, w, n, hσ, hP, hD, hE, hpend, h => by
    have hpt := hpend.tail
    have below : ∀ {Γc : Ctx} {envc : Env} {wc nl : Nat}, wc ≤ w → (∀ c ∈ cellsOf envc, c < w) →
        SelfLt envc n → nl ≤ n → RealW p C σ Γc envc wc → Under σ Γc envc nl env →
        RealW p C σ' Γc envc wc ∧ Under σ' Γc envc nl env ∧ StoreAgreeWE p (· < wc) E σ σ' ∧
          (∀ j, D j → nl ≤ j) ∧ (∀ j, E j → EntersEnv σ envc j ∨ nl ≤ j) :=
      fun h6 h5 hs hnl h3 hU =>
        ⟨realW_monoW (hσ.toStoreAgreeWF.weaken fun c hc => hc.elim (h5 c)
              fun h => Nat.lt_of_lt_of_le h h6) (SelfKeep.of_pres hP hs hD)
            (refEnt_foot hσ.inE hE hU.avoid h3 hs) h3
            ((liveOff_foot hE hU.avoid h3 hs).mono fun _ _ h => h.1) fun _ _ h => h.2,
          hU.mono hσ.insts (fun c hc => hσ.cells c (h5 c hc)),
          hσ.weaken fun c hc => Nat.lt_of_lt_of_le hc h6,
          fun j hj => Nat.le_trans hnl (hD j hj), foot_under hE hU hnl⟩
    cases f with
    | let_ | seq | if_ | binR | binL | event | abort | match_ | resume | resumeRet | assign =>
      simp only [UTy] at h ⊢; exact uty_monoW hσ hP hD hE hpt h
    | cells cs =>
      simp only [UTy] at h ⊢
      rcases h with ⟨env0, Γ0, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, h1, uty_monoW hσ hP hD (foot_cellsPre h1 hE) hpt hk⟩
      · exact .inr ⟨inertCells_monoW hσ.toStoreAgreeWF hi, uty_monoW hσ hP hD hE hpt hk⟩
    | args rest done env' th =>
      simp only [UTy] at h ⊢
      refine ⟨fun v hv => ?_, uty_monoW hσ hP hD hE hpt h.2⟩
      obtain ⟨t', h1, h2⟩ := h.1 v hv
      exact ⟨t', vty_mono hσ.objs h1, h2⟩
    | call cs =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hp, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, h2, hp, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
        uty_monoW hσ' hP hD' hE' hpt hk⟩
    | clause i op cs ex =>
      simp only [UTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ |
        ⟨hns, ⟨inst, hi0⟩, hx, h1, h2, hp, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩
      · exact .inl ⟨suspAt_mono hσ.insts hsa, hx0.mono hσ.insts,
          inertCells_monoW hσ.toStoreAgreeWF hi, uty_monoW hσ hP hD hE hpt hk⟩
      · obtain ⟨inst', hi0', -⟩ := hσ.insts _ _ hi0
        obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
        exact .inr ⟨fun hs => hns (suspAt_back hσ.insts ⟨inst, hi0⟩ hs), ⟨inst', hi0'⟩,
          hx.mono hσ.insts, h1,
          h2, hp, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
          uty_monoW hσ' hP hD' hE' hpt hk⟩
    | guard g env' =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, Γ0, A, og, h2, h3, h4, h5, h6, hw2, hsus, hk, hpb⟩ := h
      exact ⟨h1, Γ0, A, og, h2, h3, h4, h5, h6, hw2, susOK_mono hσ.insts hsus,
        fun hn => ⟨(hk hn).1, uty_monoW hσ hP hD hE hpt (hk hn).2⟩, hpb.monoW hσ.toStoreAgreeWF⟩
    | withBody i =>
      simp only [UTy] at h ⊢
      obtain ⟨⟨inst, hd, caps, h1, h2⟩, hb, x, e, env0, Γ0, h3, h4, hwn, hso, hne, heq⟩ := h
      subst h3
      have hE0 := foot_withBody hE hwn
      obtain ⟨inst', h1', e', -⟩ := hσ.insts _ _ h1
      refine ⟨⟨inst', hd, caps, h1', e'.trans h2⟩, inBodyH_mono hσ.insts hb, x, e, env0, Γ0, rfl, h4,
        hwn.mono hσ.insts ⟨_, h1⟩, hso,
        fun hn => uty_monoW hσ hP hD hE0 hpt (hne hn), fun hti => withInst_mono hσ.insts (fun _ _ hp =>
          ⟨hp.choose, hp.choose_spec.1, kty_monoW hσ hP hD hE0 hpt hp.choose_spec.2.1, fun t' ht' =>
            uty_monoW hσ hP hD hE0 hpt (hp.choose_spec.2.2 t' (escVia_back hσ.insts ⟨_, h1⟩ ht'))⟩)
          (heq hti)⟩
    | withOuter i =>
      simp only [UTy] at h ⊢
      obtain ⟨h1, h2, hni, hsi, hwn, hso, Γa, hle, hfc, hk⟩ := h
      have hx : ∃ inst, σ.insts[i]? = some inst := by
        obtain ⟨inst, _, _, _, h1', _⟩ := h1; exact ⟨inst, h1'⟩
      exact ⟨withInst_mono hσ.insts (fun _ _ x => x) h1, inBodyH_mono hσ.insts h2, hni, hsi,
        hwn.mono hσ.insts hx, hso, Γa, hle, hfc.mono hσ.insts, uty_monoW hσ hP hD hE hpt hk⟩
    | «finally» i v =>
      simp only [UTy] at h ⊢
      obtain ⟨hni, ⟨inst, hx⟩, hfd, Γc, envc, wc, nl, Tw, h1, hU, h2, h3, h4, hs, hnl, hfb, h5, h6,
        hk⟩ := h
      obtain ⟨inst', hx', -⟩ := hσ.insts _ _ hx
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h4 h3 hs hnl h1 hU
      exact ⟨hni, ⟨inst', hx'⟩, FinDone.mono hσ.insts ⟨inst, hx⟩ hfd, Γc, envc, wc, nl, Tw, hr,
        hU', h2, h3, h4, hs, hnl, hfb, vty_mono hσ.objs h5, h6, uty_monoW hσ' hP hD' hE' hpt hk⟩
    | _ => simp only [UTy] at h
termination_by σ _ k => (σ.conts.length, k.length)

/-- The stack's typing survives any store change that leaves the callers' cells alone, may
overwrite other cells with values that need no destruction, changes instance state only within
a footprint `E` (`StoreAgreeWE`) within what the activation may enter or new (`hE`), and keeps
every instance below the bound (`PresKeep`); see `uty_monoW`. -/
theorem kty_monoW {E D : Nat → Prop} :
    ∀ {σ σ' : Store} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
      {w n : Nat}, StoreAgreeWE p (· < w) E σ σ' → PresKeep p D σ σ' → (∀ j, D j → n ≤ j) →
        (∀ j, E j → EntersEnv σ env j ∨ n ≤ j) → PendFz σ σ' k →
        KTy p C σ Γ env T os ab w n k → KTy p C σ' Γ env T os ab w n k
  | _, _, [], _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [KTy]
  | σ, σ', f :: k, Γ, env, T, os, ab, w, n, hσ, hP, hD, hE, hpend, h => by
    have hpt := hpend.tail
    have ab_ok : ∀ {A : List Arr} {Γ' : Ctx},
        AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) A Γ' env →
        AbOKw p C σ' (fun t Γa => UTy p C σ' t Γa env w n k) A Γ' env :=
      fun h => abOKw_mono hσ.insts (fun _ _ x => uty_monoW hσ hP hD hE hpt x) h
    have below : ∀ {Γc : Ctx} {envc : Env} {wc nl : Nat}, wc ≤ w → (∀ c ∈ cellsOf envc, c < w) →
        SelfLt envc n → nl ≤ n → RealW p C σ Γc envc wc → Under σ Γc envc nl env →
        RealW p C σ' Γc envc wc ∧ Under σ' Γc envc nl env ∧ StoreAgreeWE p (· < wc) E σ σ' ∧
          (∀ j, D j → nl ≤ j) ∧ (∀ j, E j → EntersEnv σ envc j ∨ nl ≤ j) :=
      fun h6 h5 hs hnl h3 hU =>
        ⟨realW_monoW (hσ.toStoreAgreeWF.weaken fun c hc => hc.elim (h5 c)
              fun h => Nat.lt_of_lt_of_le h h6) (SelfKeep.of_pres hP hs hD)
            (refEnt_foot hσ.inE hE hU.avoid h3 hs) h3
            ((liveOff_foot hE hU.avoid h3 hs).mono fun _ _ h => h.1) fun _ _ h => h.2,
          hU.mono hσ.insts (fun c hc => hσ.cells c (h5 c hc)),
          hσ.weaken fun c hc => Nat.lt_of_lt_of_le hc h6,
          fun j hj => Nat.le_trans hnl (hD j hj), foot_under hE hU hnl⟩
    cases f with
    | let_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, os', hos', hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, os', hos', fun hT => ⟨codeLet_mono hσ.insts (hc hT).1,
        susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩, Γk, T2, os2, ab2, kty_monoW hσ hP hD hE hpt hk,
        fun hT => ?_⟩
      obtain ⟨ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨ob, h1, h2, h3, ab_ok h4, h5⟩
    | destroyList =>
      simp only [KTy] at h ⊢
      obtain ⟨hab, hT, hex, hvs, Γk, hk, hle⟩ := h
      refine ⟨hab, hT, hex, fun v hv => ?_, Γk, kty_monoW hσ hP hD hE hpt hk, hle⟩
      obtain ⟨t, h1, h2⟩ := hvs v hv
      exact ⟨t, dataVTy_mono hσ.objs h1, h2⟩
    | project | glueFields | alloc | allocated | reclaim | release | trapped =>
      simp only [KTy] at h
    | seq =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_mono hσ.insts (hc hT).1, susOK_mono hσ.insts (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_monoW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4, h5⟩ := hr hT
      exact ⟨h0, ob, h1, h2, h3, ab_ok h4, h5⟩
    | if_ =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, os2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨codeOK_mono hσ.insts (hc hT).1, codeOK_mono hσ.insts (hc hT).2.1,
        susOK_mono hσ.insts (hc hT).2.2.1, (hc hT).2.2.2⟩, Γk, T2, os2, ab2,
        kty_monoW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ot, oe, h1, h2, h3, h4, h5, h6, h7⟩ := hr hT
      exact ⟨h0, ot, oe, h1, h2, h3, h4, ab_ok h5, h6, h7⟩
    | binR =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, Γk, T2, ab2, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩, Γk, T2, ab2,
        kty_monoW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨h0, ob, h1, h2, h3, h4⟩ := hr hT
      exact ⟨h0, ob, h1, h2, ab_ok h3, h4⟩
    | cells =>
      simp only [KTy] at h ⊢
      rcases h with ⟨env0, Γ0, he, h1, hk⟩ | ⟨hi, hk⟩
      · exact .inl ⟨env0, Γ0, he, h1, kty_monoW hσ hP hD (foot_envPre he hE) hpt hk⟩
      · exact .inr ⟨inertCells_monoW hσ.toStoreAgreeWF hi, kty_monoW hσ hP hD hE hpt hk⟩
    | binL | event =>
      simp only [KTy] at h ⊢
      obtain ⟨T2, hk, hr⟩ := h
      exact ⟨T2, kty_monoW hσ hP hD hE hpt hk, hr⟩
    | args rest done env' th =>
      simp only [KTy] at h ⊢
      obtain ⟨he, hc, hts, hte, ts, R, dos, Γk, T2, os2, ab2, h1, h2, h3, h4, hk, hr⟩ := h
      refine ⟨he, fun hT => ⟨(hc hT).1, susOK_mono hσ.insts (hc hT).2.1, (hc hT).2.2⟩,
        thenSus_mono hσ.insts hts, hte,
        ts, R, dos, Γk, T2, os2, ab2, thenTy_mono hσ.insts h1, h2, ?_, h4,
        kty_monoW hσ hP hD hE hpt hk, fun hT => ?_⟩
      · intro hT' j v hj
        obtain ⟨tj, osj, h5, h6, h7⟩ := h3 hT' j v hj
        exact ⟨tj, osj, h5, h6, h7.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
          (hσ.toStoreAgreeWF.hops_grow fun c hc => hc) hσ.writes
          (fun hnf => hpend v (Or.inl ⟨rest, done, env', th, List.mem_cons_self ..,
            List.mem_of_getElem? hj⟩) fun l ep wr hv => ⟨vty_rootIn (hv ▸ h7.vty), hnf l ep wr hv⟩)⟩
      · obtain ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, h8, h9⟩ := hr hT
        exact ⟨h5, hok, pos, hA, hB, hC, Γf, arr, dead, aos, h6, h7, ab_ok h8, fun hd =>
          ⟨(h9 hd).1, ThenK.mono hσ.insts (fun _ _ x => uty_monoW hσ hP hD hE hpt x) h1 (h9 hd).2⟩⟩
    | assign =>
      simp only [KTy] at h ⊢
      obtain ⟨he, Γk, T2, hk, hr⟩ := h
      exact ⟨he, Γk, T2, kty_monoW hσ hP hD hE hpt hk, hr⟩
    | call =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, h3, hU, h4, h5, h6, hs, hnl, hfb, hch, hcr,
        hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, hp, h2, Γc, envc, wc, nl, abc, osc, hr, hU', h4, h5, h6, hs, hnl, hfb,
        fun hT => CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
          (hσ.hops w fun c hc => hc).1
          (hσ.toStoreAgreeWF.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6) hσ.writes h6 (hch hT),
        fun hT => (hcr hT).mono hσ.insts hU.old,
        kty_monoW hσ' hP hD' hE' hpt hk⟩
    | guard =>
      simp only [KTy] at h ⊢
      obtain ⟨Γ0, Γk, ab0, hk, hr⟩ := h
      exact ⟨Γ0, Γk, ab0, kty_monoW hσ hP hD hE hpt hk, hr⟩
    | cleanup =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, h3, hpw⟩ := h
      exact ⟨h1, payOK_mono hσ.insts hσ.objs h2,
        fun hT => ⟨(h3 hT).1, uty_monoW hσ hP hD hE hpt (h3 hT).2⟩,
        hpw.monoW hσ.toStoreAgreeWF⟩
    | dropBody =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, h2, Γc, envc, wc, nl, h3, hU, h4, h5, h6, hs, hnl, hfb, hk⟩ := h
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      exact ⟨h1, h2, Γc, envc, wc, nl, hr, hU', h4, h5, h6, hs, hnl, hfb,
        kty_monoW hσ' hP hD' hE' hpt hk⟩
    | withBody =>
      simp only [KTy] at h ⊢
      obtain ⟨hb, x, env0, Γ0, h1, hwn, h2, hk⟩ := h
      subst h1
      exact ⟨inBodyH_mono hσ.insts hb, x, env0, Γ0, rfl, hwn.mono hσ.insts hb.inst, h2,
        kty_monoW hσ hP hD (foot_withBody hE hwn) hpt hk⟩
    | withOuter i =>
      simp only [KTy] at h ⊢
      obtain ⟨hw, hb, hni, hsi, hwn, hso⟩ := h
      have hx : ∃ inst, σ.insts[i]? = some inst := by
        obtain ⟨inst, _, _, _, h1, _⟩ := hw
        exact ⟨inst, h1⟩
      exact ⟨withInst_mono hσ.insts (fun _ _ ⟨Γa, h1, h2, Γk, abk, h3, hk⟩ =>
        ⟨Γa, fun hT => ⟨(h1 hT).1, (h1 hT).2.mono hσ.insts⟩, fun hf hT =>
          ⟨(h2 hf hT).1, fun t ht =>
            uty_monoW hσ hP hD hE hpt ((h2 hf hT).2 t (escVia_back hσ.insts hx ht))⟩,
          Γk, abk, h3, kty_monoW hσ hP hD hE hpt hk⟩) hw, inBodyH_mono hσ.insts hb, hni,
        hsi, hwn.mono hσ.insts hx, hso⟩
    | «finally» =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, ⟨inst, hi⟩, hni, hfd, Γc, envc, wc, nl, Tw, osw, abw, h3, hU, h4, h5, h6, hs, hnl,
        hfb, h7, hva, hk⟩ := h
      obtain ⟨inst', hi', -⟩ := hσ.insts _ _ hi
      obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hs hnl h3 hU
      have hv' := h7.mono_cells hσ.objs hσ.insts (fun c hc => hσ.cells c (h5 c hc))
        (fun c hc => hσ.cells c (Nat.lt_of_lt_of_le hc h6))
        (hσ.toStoreAgreeWF.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6)
        (hσ.writes.weaken fun c hc => hc.elim (h5 c) fun h => Nat.lt_of_lt_of_le h h6)
        (SelfKeep.of_pres hP hs hD) h3.real (valEnt_foot hσ.inE hE hva h7 hs)
        (valOff_foot hE hva h7 hs |>.mono fun _ _ h => h.1) fun _ _ h => h.2
      exact ⟨h1, ⟨inst', hi'⟩, hni, fun hT => FinDone.mono hσ.insts ⟨inst, hi⟩ (hfd hT), Γc, envc,
        wc, nl, Tw, osw, abw, hr, hU', h4, h5, h6, hs, hnl, hfb, hv', hva.mono hσ.insts hU.old,
        kty_monoW hσ' hP hD' hE' hpt hk⟩
    | clause i op cs ex =>
      simp only [KTy] at h ⊢
      rcases h with ⟨hsa, hx0, hi, hk⟩ | ⟨hx, ⟨inst, hi0⟩, h1, hpin, hns, hs⟩
      · exact .inl ⟨suspAt_mono hσ.insts hsa, hx0.mono hσ.insts,
          inertCells_monoW hσ.toStoreAgreeWF hi, kty_monoW hσ hP hD hE hpt hk⟩
      obtain ⟨inst', hi0', -⟩ := hσ.insts _ _ hi0
      have hil : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hi0).1
      refine .inr ⟨hx.mono hσ.insts, ⟨inst', hi0'⟩, h1, hpin, fun hn => ?_, fun hsp => ?_⟩
      · obtain ⟨h2, Γc, envc, wc, nl, abc, osc, h3, hU, h4, h5, h6, hsl, hnl, hfb, hch, hk⟩ :=
          hns (fun hs => hn (suspAt_mono hσ.insts hs))
        obtain ⟨hr, hU', hσ', hD', hE'⟩ := below h6 h5 hsl hnl h3 hU
        exact ⟨fun hT => ⟨(h2 hT).1, fun hR => ⟨((h2 hT).2 hR).1,
            ((h2 hT).2 hR).2.mono hσ.insts (OpS.mono hσ.insts ⟨inst, hi0⟩)
              (OpI.mono hσ.insts ⟨inst, hi0⟩)⟩⟩,
          Γc, envc, wc, nl, abc, osc, hr, hU', h4, h5, h6, hsl, hnl, hfb,
          fun hT => ⟨CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
            (hσ.hops w fun c hc => hc).1
            (hσ.toStoreAgreeWF.hops_grow fun c hc => Nat.lt_of_lt_of_le hc h6) hσ.writes h6 (hch hT).1,
            (hch hT).2.mono hσ.insts hil fun j hj => hj.back hσ.insts ⟨inst, hi0⟩⟩,
          kty_monoW hσ' hP hD' hE' hpt hk⟩
      · obtain ⟨hT, b, hb, hwb, hbl, hc⟩ := hs (suspAt_back hσ.insts ⟨inst, hi0⟩ hsp)
        refine ⟨hT, b, hb, hwb, Nat.lt_of_lt_of_le hbl hσ.toStoreAgreeWF.length, fun c hh => ?_⟩
        -- the binder held its continuation already
        have hh0 : HoldsCont σ.cells b c := by
          obtain ⟨cell', h1', h2'⟩ := hh
          obtain ⟨cell'', h1'', h2''⟩ := hσ.vals b (σ.cells[b]'hbl) (List.getElem?_eq_getElem hbl)
          rw [h1'] at h1''; cases h1''
          rcases h2'' with h2'' | h2'' | ⟨v', h2'', -, hnc⟩
          · exact ⟨_, List.getElem?_eq_getElem hbl, h2'' ▸ h2'⟩
          · rw [h2''] at h2'; cases h2'
          · rw [h2''] at h2'; cases h2'; exact absurd rfl (hnc c)
        obtain ⟨hcl, F, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, hU, he, hlt, hwt, hsl,
          hnl, hfb, hk, hch, ho⟩ := hc c hh0
        have hD' : ∀ j, D j → nl ≤ j := fun j hj => Nat.le_trans hnl (hD j hj)
        have hE' := foot_trunc (foot_under hE hU hnl) c
        have hlt' : ∀ x, x ∈ cellsOf envt ∨ x < wt → x < w := fun x hx =>
          hx.elim (hlt x) fun h => Nat.lt_of_lt_of_le h hwt
        have hr' := realW_monoW (hσ.toStoreAgreeWF.weaken hlt') (SelfKeep.of_pres hP hsl hD)
          (refEnt_foot hσ.inE hE hU.avoid hr hsl) hr
          ((liveOff_foot hE hU.avoid hr hsl).mono fun _ _ h => h.1) fun _ _ h => h.2
        refine ⟨by rw [hσ.conts]; exact hcl, F, by rw [hσ.conts]; exact hF, hF0, Tc, osc, Γt, envt,
          abt, wt, nl, resTy_mono hσ.insts hres, hr', hU.mono hσ.insts
            (fun x hx => hσ.cells x (hlt x hx)), he, hlt, hwt, hsl, hnl, hfb,
          kty_monoW ((hσ.trunc c).weaken fun x hx => Nat.lt_of_lt_of_le hx hwt) (hP.trunc c) hD'
            hE' (hpt.trunc hF) hk,
          fun hT => ⟨CallHops.mono hσ.objs hσ.insts (fun c hc => hσ.cells c hc)
            (hσ.hops w fun c hc => hc).1
            (hσ.toStoreAgreeWF.hops_grow fun c hc => Nat.lt_of_lt_of_le hc hwt) hσ.writes hwt
            (hch hT).1,
            (hch hT).2.mono hσ.insts hil fun _ h => h⟩,
          fun hon => ?_⟩
        obtain ⟨Γu, hru, hau, hfu, hu⟩ := ho (onceAt_back hσ.insts ⟨inst, hi0⟩ hon)
        exact ⟨Γu, realW_monoW (hσ.toStoreAgreeWF.weaken hlt') (SelfKeep.of_pres hP hsl hD)
          (refEnt_foot hσ.inE hE hau hru hsl) hru
          ((liveOff_foot hE hau hru hsl).mono fun _ _ h => h.1) fun _ _ h => h.2,
          hau.mono hσ.insts (fun x hx => hσ.cells x (hlt x hx)) hU.old, hfu,
          uty_monoW ((hσ.trunc c).weaken fun x hx => Nat.lt_of_lt_of_le hx hwt) (hP.trunc c) hD'
            hE' (hpt.trunc hF) hu⟩
    | terminal =>
      simp only [KTy] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.monoW hσ.toStoreAgreeWF⟩
    | abort =>
      simp only [KTy] at h ⊢
      exact ⟨fun hT => ⟨withInst_mono hσ.insts (fun _ _ x => x) (h.1 hT).1,
        uty_monoW hσ hP hD hE hpt (h.1 hT).2.1, (h.1 hT).2.2⟩, h.2.monoW hσ.toStoreAgreeWF⟩
    | match_ =>
      simp only [KTy] at h ⊢
      obtain ⟨h1, hc, Γk, T2, os2, ab2, hk, hc2⟩ := h
      refine ⟨h1, fun hT => ⟨codeArms_mono hσ.insts (hc hT).1, susOK_mono hσ.insts (hc hT).2.1,
        (hc hT).2.2⟩,
        Γk, T2, os2, ab2, kty_monoW hσ hP hD hE hpt hk, fun hT => ?_⟩
      obtain ⟨en, n', obs, e1, e2, e3, e4, e5, e6⟩ := hc2 hT
      exact ⟨en, n', obs, e1, e2, e3, e4, e5, ab_ok e6⟩
    | resume =>
      simp only [KTy] at h ⊢
      obtain ⟨he, ⟨Γk, ab2, hk⟩, hr⟩ := h
      exact ⟨he, ⟨Γk, ab2, kty_monoW hσ hP hD hE hpt hk⟩,
        fun hT => ⟨(hr hT).1, (hr hT).2.1, tailK_mono hσ.insts (hr hT).2.2.1, (hr hT).2.2.2⟩⟩
    | resumeRet => simp only [KTy] at h ⊢; exact kty_monoW hσ hP hD hE hpt h
termination_by σ _ k => (σ.conts.length, k.length)

end

/-- An abort path survives any store change that leaves the callers' cells alone, changes
instance state only within a footprint `E` (`StoreAgreeE`) within the activation's or new, and
keeps every instance below the bound (`PresKeep`); see `uty_monoW`. The footprint condition is
automatic for an empty footprint. -/
theorem uty_mono {E D : Nat → Prop} {σ σ' : Store} {k : List Frame} {t : Nat} {Γ : Ctx}
    {env : Env} {w n : Nat} (hσ : StoreAgreeE p (· < w) E σ σ') (hk : PresKeep p D σ σ')
    (hD : ∀ j, D j → n ≤ j) (hpend : PendFz σ σ' k) (h : UTy p C σ t Γ env w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    UTy p C σ' t Γ env w n k :=
  uty_monoW hσ.toW hk hD hE hpend h

/-- The stack's typing survives any store change that leaves the callers' cells alone, changes
instance state only within a footprint `E` (`StoreAgreeE`) within the activation's or new, and
keeps every instance below the bound (`PresKeep`); see `kty_monoW`. -/
theorem kty_mono {E D : Nat → Prop} {σ σ' : Store} {k : List Frame} {Γ : Ctx} {env : Env}
    {T : Ty} {os : List Node} {ab : Bool} {w n : Nat} (hσ : StoreAgreeE p (· < w) E σ σ')
    (hk : PresKeep p D σ σ') (hD : ∀ j, D j → n ≤ j) (hpend : PendFz σ σ' k)
    (h : KTy p C σ Γ env T os ab w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    KTy p C σ' Γ env T os ab w n k :=
  kty_monoW hσ.toW hk hD hE hpend h

theorem abOK_mono {E D : Nat → Prop} {σ σ' : Store} {A : List Arr} {Γ : Ctx} {env : Env}
    {w n : Nat} {k : List Frame} (hσ : StoreAgreeE p (· < w) E σ σ') (hk : PresKeep p D σ σ')
    (hD : ∀ j, D j → n ≤ j) (hpend : PendFz σ σ' k) (h : AbOK p C σ A Γ env w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    AbOK p C σ' A Γ env w n k :=
  abOKw_mono hσ.insts (fun _ _ x => uty_mono hσ hk hD hpend x hE) h

/-- A frame an unwind passes without doing anything. -/
theorem abOK_push {σ : Store} {A : List Arr} {Γ : Ctx} {env : Env} {w n : Nat} {k : List Frame}
    {f : Frame} (hf : ∀ t Γa, UTy p C σ t Γa env w n k → UTy p C σ t Γa env w n (f :: k))
    (h : AbOK p C σ A Γ env w n k) : AbOK p C σ A Γ env w n (f :: k) :=
  abOKw_mono (InstsLe.refl σ) hf h

/-- `uty_mono` for a store change that keeps every instance's activity and present fields. -/
theorem uty_mono_keep {E : Nat → Prop} {σ σ' : Store} {k : List Frame} {t : Nat} {Γ : Ctx}
    {env : Env} {w n : Nat} (hσ : StoreAgreeE p (· < w) E σ σ') (hk : ∀ i, InstKeep p σ σ' i)
    (hpend : PendFz σ σ' k) (h : UTy p C σ t Γ env w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    UTy p C σ' t Γ env w n k :=
  uty_mono (D := fun _ => False) hσ (PresKeep.of_keep hk) (fun _ h => h.elim) hpend h hE

/-- `kty_mono` for a store change that keeps every instance's activity and present fields. -/
theorem kty_mono_keep {E : Nat → Prop} {σ σ' : Store} {k : List Frame} {Γ : Ctx} {env : Env}
    {T : Ty} {os : List Node} {ab : Bool} {w n : Nat} (hσ : StoreAgreeE p (· < w) E σ σ')
    (hk : ∀ i, InstKeep p σ σ' i) (hpend : PendFz σ σ' k) (h : KTy p C σ Γ env T os ab w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    KTy p C σ' Γ env T os ab w n k :=
  kty_mono (D := fun _ => False) hσ (PresKeep.of_keep hk) (fun _ h => h.elim) hpend h hE

/-- `abOK_mono` for a store change that keeps every instance's activity and present fields. -/
theorem abOK_mono_keep {E : Nat → Prop} {σ σ' : Store} {A : List Arr} {Γ : Ctx} {env : Env}
    {w n : Nat} {k : List Frame} (hσ : StoreAgreeE p (· < w) E σ σ') (hk : ∀ i, InstKeep p σ σ' i)
    (hpend : PendFz σ σ' k) (h : AbOK p C σ A Γ env w n k)
    (hE : ∀ j, E j → EntersEnv σ env j ∨ n ≤ j := by exact fun _ h => False.elim h) :
    AbOK p C σ' A Γ env w n k :=
  abOK_mono (D := fun _ => False) hσ (PresKeep.of_keep hk) (fun _ h => h.elim) hpend h hE

theorem anyMd_take_false {ts : List Ty} {n j : Nat} {t : Ty} (h : anyMd p (ts.take n) = false)
    (hj : j < n) (ht : ts[j]? = some t) : md p t = false := by
  have hm : t ∈ ts.take n :=
    List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [hj, ht])
  unfold anyMd at h
  rw [List.any_eq_false] at h
  simpa using h t hm

/-! ## Origins (W₄): what keeps a context's borrows realized

`OrgReal` reads a context through its borrow locals: their origins, what those reach, and
whether each node reached is alive. A context with the same borrow locals level by level, whose
origins only grow or die and whose nodes are alive no more often, is realized with origins
wherever the first is (`orgReal_weaken`): what the join order does (`orgReal_le`), what a guard's
hold does (`orgReal_hold`), what a kill does (`orgReal_kill`, so `use` and
`retire`), what a scope end's prune does (`orgReal_prune`), and moving a local out
(`orgReal_disown`). What it reads of the store is the borrow locals' cells, where each root is,
and the instances' kinds (`orgReal_mono`). -/

/-- Two contexts entry by entry. -/
def Ctx.Pw (R : Entry → Entry → Prop) : Ctx → Ctx → Prop
  | [], [] => True
  | (x, a) :: Γ, (y, b) :: Δ => x = y ∧ R a b ∧ Ctx.Pw R Γ Δ
  | _, _ => False

theorem Ctx.Pw.length {R : Entry → Entry → Prop} : ∀ {Γ Δ : Ctx}, Ctx.Pw R Γ Δ → Γ.length = Δ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [Ctx.Pw.length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Ctx.ent_cons (x : String) (a : Entry) (Γ : Ctx) (n : Nat) :
    Ctx.ent ((x, a) :: Γ) n = if n < Γ.length then Γ.ent n else if n = Γ.length then some a else none := by
  unfold Ctx.ent
  rw [List.reverse_cons]
  split
  · rename_i h; rw [List.getElem?_append_left (by simpa using h)]
  · split
    · rename_i h; subst h; rw [List.getElem?_append_right (by simp)]; simp
    · rename_i h1 h2
      rw [List.getElem?_append_right (by simp; omega), List.length_reverse]
      obtain ⟨m, hm⟩ : ∃ m, n - Γ.length = m + 1 := ⟨n - Γ.length - 1, by omega⟩
      rw [hm]; simp

theorem Ctx.Pw.ent {R : Entry → Entry → Prop} : ∀ {Γ Δ : Ctx}, Ctx.Pw R Γ Δ → ∀ {n : Nat},
    (∀ a, Γ.ent n = some a → ∃ b, Δ.ent n = some b ∧ R a b) ∧
      (∀ b, Δ.ent n = some b → ∃ a, Γ.ent n = some a ∧ R a b)
  | [], [], _, n => ⟨fun a h => by simp [Ctx.ent] at h, fun b h => by simp [Ctx.ent] at h⟩
  | (x, a) :: Γ, (y, b) :: Δ, ⟨_, hab, h⟩, n => by
    have hl := Ctx.Pw.length h
    rw [Ctx.ent_cons, Ctx.ent_cons, ← hl]
    split
    · exact Ctx.Pw.ent h
    · split
      · exact ⟨fun a' ha => ⟨b, rfl, by cases ha; exact hab⟩, fun b' hb => ⟨a, rfl, by cases hb; exact hab⟩⟩
      · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem Ctx.GLe.toPw : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Ctx.Pw (Entry.GLe p) Γ Δ
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1, h2, Ctx.GLe.toPw h3⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- `chk` only consumes: an instance entry stays at its level, so what it reaches stays below. -/
theorem Ctx.InstBnd.of_gle {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) (hb : Ctx.InstBnd Δ) : Ctx.InstBnd Γ :=
  fun n i hn => by
    obtain ⟨b, hb', hab⟩ := (h.toPw.ent).1 _ hn
    cases b <;> simp only [Entry.GLe] at hab
    subst hab; exact hb n _ hb'

theorem Ctx.InstBnd.push {Γ : Ctx} {x : String} {e : Entry} (hb : Ctx.InstBnd Γ)
    (he : ∀ i, e = .inst i → ∀ m ∈ i.reach.getD [], m < Γ.length) :
    Ctx.InstBnd ((x, e) :: Γ) := fun n i hn m hm => by
  rw [Ctx.ent_cons] at hn
  split at hn
  · exact hb n i hn m hm
  · split at hn
    · rename_i h; subst h; cases hn; exact he i rfl m hm
    · cases hn

/-- Pushing an entry that is no `self` keeps at most one. -/
theorem Ctx.SelfU.cons {Γ : Ctx} {x : String} {e : Entry} (h : Ctx.SelfU Γ)
    (he : ∀ hn own, e ≠ .selfS hn own) : Ctx.SelfU ((x, e) :: Γ) := by
  intro m m' hn hn' own own' hm hm'
  rw [Ctx.ent_cons] at hm hm'
  by_cases h1 : m < Γ.length
  · rw [ite_eq_left h1] at hm
    by_cases h2 : m' < Γ.length
    · rw [ite_eq_left h2] at hm'; exact h m m' hn hn' own own' hm hm'
    · rw [ite_eq_right h2] at hm'
      split at hm'
      · exact absurd (Option.some.inj hm') (he hn' own')
      · cases hm'
  · rw [ite_eq_right h1] at hm
    split at hm
    · exact absurd (Option.some.inj hm) (he hn own)
    · cases hm

/-- A `self` pushed on a context binding none is its only one. -/
theorem Ctx.SelfU.top {Γ : Ctx} {x : String} {e : Entry}
    (h : ∀ y ∈ Γ, ∀ hn own, y.2 ≠ .selfS hn own) : Ctx.SelfU ((x, e) :: Γ) := by
  intro m m' hn hn' own own' hm hm'
  rw [Ctx.ent_cons] at hm hm'
  by_cases h1 : m < Γ.length
  · rw [ite_eq_left h1] at hm
    obtain ⟨y, hy⟩ := Ctx.ent_mem hm; exact absurd rfl (h _ hy hn own)
  · rw [ite_eq_right h1] at hm
    by_cases h2 : m' < Γ.length
    · rw [ite_eq_left h2] at hm'
      obtain ⟨y, hy⟩ := Ctx.ent_mem hm'; exact absurd rfl (h _ hy hn' own')
    · rw [ite_eq_right h2] at hm'
      by_cases h3 : m = Γ.length
      · by_cases h4 : m' = Γ.length
        · omega
        · rw [ite_eq_right h4] at hm'; cases hm'
      · rw [ite_eq_right h3] at hm; cases hm

/-- Entries that are no `self` pushed on a context binding at most one. -/
theorem Ctx.SelfU.append : ∀ {Γ1 Γ2 : Ctx}, (∀ y ∈ Γ1, ∀ hn own, y.2 ≠ .selfS hn own) →
    Ctx.SelfU Γ2 → Ctx.SelfU (Γ1 ++ Γ2)
  | [], _, _, h2 => h2
  | (x, e) :: _Γ1, _, h1, h2 =>
    Ctx.SelfU.cons (Ctx.SelfU.append (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h2)
      fun hn own => h1 (x, e) (List.mem_cons_self ..) hn own

theorem Ctx.InstBnd.tail {Γ : Ctx} {x : String} {e : Entry} (hb : Ctx.InstBnd ((x, e) :: Γ)) :
    Ctx.InstBnd Γ := fun n i hn m hm => by
  have hlt := Ctx.ent_lt hn
  exact hb n i (by rw [Ctx.ent_cons, ite_eq_left hlt]; exact hn) m hm

theorem Ctx.InstBnd.drop : ∀ (M : Ctx) {Γ : Ctx}, Ctx.InstBnd (M ++ Γ) → Ctx.InstBnd Γ
  | [], _, h => h
  | _ :: M, _, h => Ctx.InstBnd.drop M h.tail

theorem Ctx.Pw.of_le {Γ Δ : Ctx} : Ctx.Le p Γ Δ → Ctx.Pw (Entry.Le p) Γ Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> exact id
  | cons a Γ ih =>
    cases Δ with
    | nil => exact id
    | cons b Δ => exact fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ih h3⟩

theorem Ctx.Pw.of_map {R : Entry → Entry → Prop} {F : String × Entry → String × Entry}
    (hF : ∀ y e, (F (y, e)).1 = y ∧ R e (F (y, e)).2) : ∀ Γ : Ctx, Ctx.Pw R Γ (Γ.map F)
  | [] => trivial
  | (y, e) :: Γ => by
    show Ctx.Pw R ((y, e) :: Γ) (((F (y, e)).1, (F (y, e)).2) :: Γ.map F)
    exact ⟨(hF y e).1.symm, (hF y e).2, Ctx.Pw.of_map hF Γ⟩

/-- Whether node `o` at the level of entry `e` is alive (`Ctx.nodeOk`, entry-wise). -/
def Entry.nodeOk (p : Program) : Entry → Node → Bool
  | .loc t o, .loc _ => o || copyTy p t
  | .held _, .loc _ | .ref _, .loc _ => true
  | .inst _, .state _ | .selfS .., .state _ => true
  | .selfS _ none, .field _ _ => true
  | .selfS _ (some fs), .field _ f => (fs.lookup f).getD true
  | _, _ => false

theorem Ctx.nodeOk_lvl {Γ : Ctx} {o : Node} {n : Nat} (ho : o.lvl = some n)
    (hv : ∀ m f, o ≠ .variant m f) : Γ.nodeOk p o = (Γ.ent n).any (Entry.nodeOk p · o) := by
  cases o with
  | loc m =>
    simp only [Node.lvl, Option.some.injEq] at ho; subst ho
    cases he : Γ.ent m with
    | none => simp [Ctx.nodeOk, he]
    | some e => cases e <;> simp [Ctx.nodeOk, he, Entry.nodeOk]
  | state m =>
    simp only [Node.lvl, Option.some.injEq] at ho; subst ho
    cases he : Γ.ent m with
    | none => simp [Ctx.nodeOk, he]
    | some e => cases e <;> simp [Ctx.nodeOk, he, Entry.nodeOk]
  | field m f =>
    simp only [Node.lvl, Option.some.injEq] at ho; subst ho
    cases he : Γ.ent m with
    | none => simp [Ctx.nodeOk, he]
    | some e =>
      cases e with
      | selfS h own => cases own <;> simp [Ctx.nodeOk, he, Entry.nodeOk]
      | _ => simp [Ctx.nodeOk, he, Entry.nodeOk]
  | variant m f => exact absurd rfl (hv m f)
  | _ => simp [Node.lvl] at ho

/-- A context whose entries are alive no more often, level by level, has no more alive nodes. -/
theorem Ctx.Pw.nodeOk {R : Entry → Entry → Prop} {Γ Δ : Ctx} (h : Ctx.Pw R Γ Δ)
    (hR : ∀ a b, R a b → ∀ o, Entry.nodeOk p b o = true → Entry.nodeOk p a o = true)
    (o : Node) (hd : Δ.nodeOk p o = true) : Γ.nodeOk p o = true := by
  cases hlv : o.lvl with
  | none =>
    cases o <;> simp_all [Node.lvl, Ctx.nodeOk]
  | some n =>
    by_cases hvar : ∃ m f, o = .variant m f
    · obtain ⟨m, f, rfl⟩ := hvar
      simp only [Ctx.nodeOk, decide_eq_true_eq] at hd ⊢
      rw [h.length]; exact hd
    · have hv : ∀ m f, o ≠ .variant m f := fun m f he => hvar ⟨m, f, he⟩
      rw [Ctx.nodeOk_lvl hlv hv] at hd ⊢
      cases hb : Δ.ent n with
      | none => rw [hb] at hd; simp at hd
      | some b =>
        rw [hb] at hd
        obtain ⟨a, ha, hab⟩ := (h.ent).2 b hb
        rw [ha]
        simpa using hR a b hab o (by simpa using hd)

theorem Ctx.Pw.param {R : Entry → Entry → Prop} {Γ Δ : Ctx} (h : Ctx.Pw R Γ Δ)
    (hR : ∀ a b, R a b → ∀ i, (a = .inst i ↔ b = .inst i)) (n : Nat) : Δ.param n = Γ.param n := by
  unfold Ctx.param
  cases hb : Δ.ent n with
  | none =>
    cases ha : Γ.ent n with
    | none => rfl
    | some a =>
      obtain ⟨b, hb', -⟩ := (h.ent).1 a ha
      rw [hb] at hb'; cases hb'
  | some b =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 b hb
    rw [ha]
    cases b with
    | inst i => rw [(hR a _ hab i).mpr rfl]
    | _ =>
      cases a with
      | inst i => exact absurd ((hR _ _ hab i).mp rfl) (by simp)
      | _ => rfl

/-! ### The entry cover's context facts (5c-op-c-excl, decision W4z-1)

`Ctx.excl`, `Ctx.param`, `Ctx.keeps`, `Ctx.entered` and `Ctx.mayEnter` read of a level only its
capability instance entry, or which handler its `self` is (`Entry.key`). -/

/-- What the use rules read of an entry: a capability instance, or which handler's `self`. -/
def Entry.key : Entry → Option (InstE ⊕ String)
  | .inst ie => some (.inl ie)
  | .selfS hn _ => some (.inr hn)
  | _ => none

/-- The key of the entry at level `n`. -/
def _root_.KW.W2.Ctx.keyAt (Γ : Ctx) (n : Nat) : Option (InstE ⊕ String) := (Γ.ent n).bind Entry.key

theorem Ctx.keyAt_inst {Γ : Ctx} {n : Nat} {ie : InstE} :
    Γ.keyAt n = some (.inl ie) ↔ Γ.ent n = some (.inst ie) := by
  unfold Ctx.keyAt
  cases Γ.ent n with
  | none => simp
  | some e => cases e <;> simp [Entry.key]

theorem Ctx.excl_of_key {Γ Δ : Ctx} {m : Nat} (hm : Δ.keyAt m = Γ.keyAt m) :
    Δ.excl p m = Γ.excl p m := by
  unfold Ctx.keyAt at hm
  unfold Ctx.excl
  cases ha : Γ.ent m with
  | none =>
    rw [ha] at hm
    cases hb : Δ.ent m with
    | none => rfl
    | some b => rw [hb] at hm; cases b <;> simp_all [Entry.key]
  | some a =>
    rw [ha] at hm
    cases hb : Δ.ent m with
    | none => rw [hb] at hm; cases a <;> simp_all [Entry.key]
    | some b => rw [hb] at hm; cases a <;> cases b <;> simp_all [Entry.key]

theorem Ctx.param_of_key {Γ Δ : Ctx} {m : Nat} (hm : Δ.keyAt m = Γ.keyAt m) :
    Δ.param m = Γ.param m := by
  unfold Ctx.keyAt at hm
  unfold Ctx.param
  cases ha : Γ.ent m with
  | none =>
    rw [ha] at hm
    cases hb : Δ.ent m with
    | none => rfl
    | some b => rw [hb] at hm; cases b <;> simp_all [Entry.key]
  | some a =>
    rw [ha] at hm
    cases hb : Δ.ent m with
    | none => rw [hb] at hm; cases a <;> simp_all [Entry.key]
    | some b => rw [hb] at hm; cases a <;> cases b <;> simp_all [Entry.key]

theorem Ctx.keeps_of_key {Γ Δ : Ctx} {a : Nat} (ha : Δ.keyAt a = Γ.keyAt a) (m : Nat) :
    Δ.keeps a m = Γ.keeps a m := by
  unfold Ctx.keyAt at ha
  unfold Ctx.keeps
  cases hx : Γ.ent a with
  | none =>
    rw [hx] at ha
    cases hy : Δ.ent a with
    | none => rfl
    | some y => rw [hy] at ha; cases y <;> simp_all [Entry.key]
  | some x =>
    rw [hx] at ha
    cases hy : Δ.ent a with
    | none => rw [hy] at ha; cases x <;> simp_all [Entry.key]
    | some y => rw [hy] at ha; cases x <;> cases y <;> simp_all [Entry.key]

/-- What a level adds to `Ctx.entered`, read off its key. -/
theorem Ctx.entered_of_key {Γ Δ : Ctx} : ∀ {ls : List Nat}, (∀ n ∈ ls, Δ.keyAt n = Γ.keyAt n) →
    Δ.entered ls = Γ.entered ls
  | [], _ => rfl
  | l :: ls, h => by
    have ih := Ctx.entered_of_key (Γ := Γ) (Δ := Δ) (ls := ls) fun n hn => h n (by simp [hn])
    have hl := h l (by simp)
    unfold Ctx.entered at ih ⊢
    simp only [List.cons_append, List.flatMap_cons, List.cons.injEq, true_and] at ih ⊢
    have ih' := List.append_cancel_left ih
    rw [ih']
    congr 1
    unfold Ctx.keyAt at hl
    cases ha : Γ.ent l with
    | none =>
      rw [ha] at hl
      cases hb : Δ.ent l with
      | none => rfl
      | some b => rw [hb] at hl; cases b <;> simp_all [Entry.key]
    | some a =>
      rw [ha] at hl
      cases hb : Δ.ent l with
      | none => rw [hb] at hl; cases a <;> simp_all [Entry.key]
      | some b => rw [hb] at hl; cases a <;> cases b <;> simp_all [Entry.key]

theorem Ctx.mayEnter_of_key {Γ Δ : Ctx} {E : List Nat} {m : Nat} (hm : Δ.keyAt m = Γ.keyAt m)
    (h : ∀ n ∈ E, Δ.keyAt n = Γ.keyAt n) : Δ.mayEnter E m = Γ.mayEnter E m := by
  unfold Ctx.mayEnter
  rw [Ctx.param_of_key hm]
  congr 2
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.any_cons]
    rw [Ctx.param_of_key (h a (by simp)), Ctx.keeps_of_key (h a (by simp)),
      ih fun n hn => h n (by simp [hn])]

/-- What a use enters is below the capability's level (`Ctx.InstBnd`). -/
theorem Ctx.entered_le {Γ : Ctx} (hb : Ctx.InstBnd Γ) {l a : Nat} (ha : a ∈ Γ.entered [l]) :
    a ≤ l := by
  simp only [Ctx.entered, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.singleton_append, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact Nat.le_refl _
  · revert ha
    cases he : Γ.ent l with
    | none => simp
    | some e =>
      cases e with
      | inst ie => exact fun ha => Nat.le_of_lt (hb l ie he a ha)
      | _ => simp

/-- `Ctx.mayEnter` only grows with what the use enters. -/
theorem Ctx.mayEnter_mono {Γ : Ctx} {E E' : List Nat} {m : Nat} (hs : ∀ a ∈ E, a ∈ E')
    (h : Γ.mayEnter E m = true) : Γ.mayEnter E' m = true := by
  unfold Ctx.mayEnter at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true] at h ⊢
  rcases h with h | ⟨h1, a, ha, h2⟩
  · exact .inl (hs _ h)
  · exact .inr ⟨h1, a, hs a ha, h2⟩

theorem Ctx.Pw.keyAt {R : Entry → Entry → Prop} {Γ Δ : Ctx} (h : Ctx.Pw R Γ Δ)
    (hR : ∀ a b, R a b → Entry.key a = Entry.key b) (n : Nat) : Δ.keyAt n = Γ.keyAt n := by
  unfold Ctx.keyAt
  cases hb : Δ.ent n with
  | none =>
    cases ha : Γ.ent n with
    | none => rfl
    | some a =>
      obtain ⟨b, hb', -⟩ := (h.ent).1 a ha
      rw [hb] at hb'; cases hb'
  | some b =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 b hb
    rw [ha]; simp [hR a b hab]

/-- A context of the same keys has the same entry cover. -/
theorem Cover.of_key {σ : Store} {Γ Δ : Ctx} {env : Env} (h : ∀ n, Δ.keyAt n = Γ.keyAt n)
    (hc : Cover p σ Γ env) : Cover p σ Δ env := by
  refine ⟨fun n i he m hm => hc.1 n i (Ctx.keyAt_inst.mp ((h n).symm.trans (Ctx.keyAt_inst.mpr he)))
    m hm, fun hor m j l c f u hs hfo hx hl hen => ?_⟩
  have hs' : StRoot σ Γ env m j := by
    obtain ⟨i, h1, h2⟩ := hs
    exact ⟨i, h1, by rwa [Ctx.param_of_key (h m)] at h2⟩
  obtain ⟨h1, h2⟩ := hc.2 hor m j l c f u hs' hfo hx hl hen
  rw [Ctx.excl_of_key (h m), Ctx.entered_of_key fun n _ => h n,
    Ctx.mayEnter_of_key (h m) fun n _ => h n]
  exact ⟨h1, h2⟩

theorem Ctx.ent_ge {Γ : Ctx} {n : Nat} (h : Γ.length ≤ n) : Γ.ent n = none := by
  cases he : Γ.ent n with
  | none => rfl
  | some e => exact absurd (Ctx.ent_lt he) (Nat.not_lt.mpr h)

theorem Ctx.keyAt_cons_lt {x : String} {e : Entry} {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    Ctx.keyAt ((x, e) :: Γ) n = Γ.keyAt n := by
  unfold Ctx.keyAt; rw [Ctx.ent_cons, ite_eq_left h]

/-- Pushing an entry the use rules do not read keeps every key. -/
theorem Ctx.keyAt_cons_none {x : String} {e : Entry} {Γ : Ctx} (he : Entry.key e = none)
    (n : Nat) : Ctx.keyAt ((x, e) :: Γ) n = Γ.keyAt n := by
  by_cases h : n < Γ.length
  · exact Ctx.keyAt_cons_lt h
  · unfold Ctx.keyAt
    rw [Ctx.ent_cons, ite_eq_right h, Ctx.ent_ge (Nat.not_lt.mp h)]
    split <;> simp [he]

theorem envInst_cons_lt' {y : String} {b : Bind} {env : Env} {n : Nat} (h : n < env.length) :
    envInst ((y, b) :: env) n = envInst env n := by
  unfold envInst; rw [envAt_cons, ite_eq_left h]

theorem envAt_lt {env : Env} {n : Nat} {b : Bind} (h : envAt env n = some b) : n < env.length := by
  unfold envAt at h
  obtain ⟨yb, hyb, -⟩ := Option.map_eq_some_iff.mp h
  simpa using (List.getElem?_eq_some_iff.mp hyb).1

theorem envInst_lt {env : Env} {n i : Nat} (h : envInst env n = some i) : n < env.length := by
  unfold envInst at h
  cases hb : envAt env n with
  | none => rw [hb] at h; cases h
  | some b => exact envAt_lt hb

/-- A `finally` `self` bound below stays bound once a binding is pushed. -/
theorem FinSelfOf.cons {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind} {i : Nat}
    (hl : Γ.length = env.length) (h : FinSelfOf Γ env i) :
    FinSelfOf ((x, e) :: Γ) ((y, b) :: env) i := by
  obtain ⟨k, hn, fs, he, hk⟩ := h
  have hlt := Ctx.ent_lt he
  exact ⟨k, hn, fs, by rw [Ctx.ent_cons, ite_eq_left hlt]; exact he,
    by rw [envAt_cons, ite_eq_left (hl ▸ hlt)]; exact hk⟩

/-- A `finally` `self` bound below a binding that is no `self` was bound there. -/
theorem FinSelfOf.uncons {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind} {i : Nat}
    (hl : Γ.length = env.length) (hb : ∀ j, b ≠ .selfInst j)
    (h : FinSelfOf ((x, e) :: Γ) ((y, b) :: env) i) : FinSelfOf Γ env i := by
  obtain ⟨k, hn, fs, he, hk⟩ := h
  rw [Ctx.ent_cons] at he
  rw [envAt_cons] at hk
  by_cases hlt : k < Γ.length
  · rw [ite_eq_left hlt] at he; rw [ite_eq_left (hl ▸ hlt)] at hk; exact ⟨k, hn, fs, he, hk⟩
  · rw [ite_eq_right (hl ▸ hlt)] at hk
    split at hk
    · cases hk; exact absurd rfl (hb i)
    · cases hk

/-- Popping a binding that is no `self` keeps `PresEnv` (step 6d). -/
theorem PresEnv.uncons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind}
    (hl : Γ.length = env.length) (hb : ∀ j, b ≠ .selfInst j)
    (h : PresEnv p σ ((x, e) :: Γ) ((y, b) :: env)) : PresEnv p σ Γ env :=
  fun hg x' n i hn hen hnf => h hg x' n i (by rw [envInst_cons_lt' (envInst_lt hn)]; exact hn) hen
    fun hf => hnf (FinSelfOf.uncons hl hb hf)

/-- Pushing a binding keeps `PresEnv` given it for what the pushed instance may enter (step 6d). -/
theorem PresEnv.cons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind}
    (hl : Γ.length = env.length)
    (hnew : ∀ i, (b = .cap i ∨ b = .selfInst i) → FinGuard p → ∀ x', Enters σ i x' →
      ¬ FinSelfOf ((x, e) :: Γ) ((y, b) :: env) x' → ClausePres p σ x')
    (h : PresEnv p σ Γ env) : PresEnv p σ ((x, e) :: Γ) ((y, b) :: env) := by
  intro hg x' n i hn hen hnf
  unfold envInst at hn
  rw [envAt_cons] at hn
  by_cases hlt : n < env.length
  · rw [ite_eq_left hlt] at hn
    exact h hg x' n i hn hen fun hf => hnf (FinSelfOf.cons hl hf)
  · rw [ite_eq_right hlt] at hn
    by_cases heq : n = env.length
    · rw [ite_eq_left heq] at hn
      refine hnew i ?_ hg x' hen hnf
      cases b with
      | cap c => simp at hn; exact .inl (by rw [hn])
      | selfInst c => simp at hn; exact .inr (by rw [hn])
      | _ => simp at hn
    · rw [ite_eq_right heq] at hn; simp at hn

/-- A use that passed `Ctx.reentryOk` over `E` finds every `finally` `self` at a level of `E`
owning the fields its clauses name (step 6d). -/
theorem finOwned_of_reentryOk : ∀ {Γ : Ctx} {E : List Nat}, Ctx.reentryOk p Γ E = true →
    FinOwned p Γ E
  | [], _, _ => fun k hn fs he => by simp [Ctx.ent] at he
  | (y, e) :: Γ, E, h => by
    intro k hn fs he hkE hd hf cl hcl f hfc
    rw [Ctx.ent_cons] at he
    by_cases hlt : k < Γ.length
    · rw [ite_eq_left hlt] at he
      have h' : Ctx.reentryOk p Γ E = true := by
        cases e with
        | selfS hn' own =>
          cases own with
          | none => simpa [Ctx.reentryOk] using h
          | some fs' => simp only [Ctx.reentryOk, Bool.and_eq_true] at h; exact h.2
        | _ => simpa [Ctx.reentryOk] using h
      exact finOwned_of_reentryOk h' k hn fs he hkE hd hf cl hcl f hfc
    · rw [ite_eq_right hlt] at he
      split at he
      · rename_i hk
        subst hk
        cases he
        simp only [Ctx.reentryOk, Bool.and_eq_true] at h
        have h1 := h.1
        simp only [hf, Option.map_some, Option.getD_some, Bool.or_eq_true, Bool.not_eq_true',
          List.all_eq_true] at h1
        rcases h1 with h0 | h0
        · simp [hkE] at h0
        · simpa using h0 f (List.mem_flatMap.mpr ⟨cl, hcl, hfc⟩)
      · cases he

/-- A `finally` `self`'s instance owning the fields its clauses name has them present: an owned
one by `SelfReal`, an untracked one, a copy one, as every active instance does (`FieldInv`). -/
theorem clausePres_of_owned {σ : Store} {x : Nat} {hn : String} {fs : List (String × Bool)}
    (hs : SelfReal p σ hn (some fs) x)
    (hcopy : ∀ inst hd caps, σ.insts[x]? = some inst → inst.kind = .user hd caps →
      inst.active = true → ∀ q ∈ hd.fields, copyTy p q.ty = true → ∃ v, FieldAt inst q.name = some v)
    (ho : ∀ hd, findHandler p hn = some hd → ∀ cl ∈ hd.clauses, ∀ f ∈ Check.selfFieldsOf cl.body,
      fs.lookup f ≠ some false) : ClausePres p σ x := by
  intro inst hd caps hi hk q hq hqn
  obtain ⟨inst0, hd0, caps0, hi0, hk0, hf0, ha0, hown, -⟩ := hs
  rw [hi] at hi0; cases hi0
  rw [hk] at hk0; cases hk0
  obtain ⟨-, h2, -, h4⟩ := hown fs rfl
  obtain ⟨cl, hcl, hfc⟩ := List.mem_flatMap.mp hqn
  have hne := ho hd hf0 cl hcl q.name hfc
  cases hl : fs.lookup q.name with
  | none => exact hcopy inst hd caps hi hk ha0 q hq (h4 q hq hl)
  | some b =>
    cases b with
    | true => exact h2 q.name hl
    | false => exact absurd hl hne

/-- Pushing a local (no capability instance, no `self`) keeps the entry cover. -/
theorem Cover.cons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind}
    (_hl : Γ.length = env.length) (he : Entry.key e = none)
    (hb : ∀ c, b ≠ .cap c ∧ b ≠ .selfInst c) (h : Cover p σ Γ env) :
    Cover p σ ((x, e) :: Γ) ((y, b) :: env) := by
  have hk := Ctx.keyAt_cons_none (x := x) (Γ := Γ) he
  refine ⟨fun n i hn m hm => h.1 n i (Ctx.keyAt_inst.mp ((hk n).symm.trans
    (Ctx.keyAt_inst.mpr hn))) m hm, fun hor m j l c f u hs hfo hx hlc hen => ?_⟩
  have hlt : ∀ {n : Nat} {i : Nat}, envInst ((y, b) :: env) n = some i → n < env.length :=
    fun {n i} hn => by
      by_cases hge : n < env.length
      · exact hge
      exfalso
      unfold envInst at hn
      rw [envAt_cons, ite_eq_right hge] at hn
      by_cases heq : n = env.length
      · rw [ite_eq_left heq] at hn
        cases b with
        | cap c => exact (hb c).1 rfl
        | selfInst c => exact (hb c).2 rfl
        | _ => simp at hn
      · rw [ite_eq_right heq] at hn; simp at hn
  have hl' : l < env.length := hlt (i := c) (by simp [envInst, hlc])
  rw [envAt_cons, ite_eq_left hl'] at hlc
  obtain ⟨i, h1, h2⟩ := hs
  have hm' := hlt h1
  rw [envInst_cons_lt' hm'] at h1
  rw [Ctx.param_of_key (hk m)] at h2
  obtain ⟨h3, h4⟩ := h.2 hor m j l c f u ⟨i, h1, h2⟩ hfo hx hlc hen
  rw [Ctx.excl_of_key (hk m), Ctx.entered_of_key fun n _ => hk n,
    Ctx.mayEnter_of_key (hk m) fun n _ => hk n]
  exact ⟨h3, h4⟩

/-- Popping a binding keeps the entry cover of the context below. -/
theorem Cover.uncons {σ : Store} {Γ : Ctx} {env : Env} {x y : String} {e : Entry} {b : Bind}
    (hl : Γ.length = env.length) (h : Cover p σ ((x, e) :: Γ) ((y, b) :: env)) :
    Cover p σ Γ env := by
  have hent : ∀ {n : Nat}, n < Γ.length → Ctx.ent ((x, e) :: Γ) n = Γ.ent n := fun hn => by
    rw [Ctx.ent_cons, ite_eq_left hn]
  refine ⟨fun n i hn m hm => h.1 n i (by rw [hent (Ctx.ent_lt hn)]; exact hn) m hm,
    fun hor m j l c f u hs hfo hx hlc hen => ?_⟩
  have hlL : l < Γ.length := by rw [hl]; exact envAt_lt hlc
  obtain ⟨i, h1, h2⟩ := hs
  have hmL : m < Γ.length := by
    rw [hl]; unfold envInst at h1
    split at h1 <;> first | (rename_i hb'; exact envAt_lt hb') | cases h1
  have hk : ∀ n, n < Γ.length → Ctx.keyAt ((x, e) :: Γ) n = Γ.keyAt n := fun n hn =>
    Ctx.keyAt_cons_lt hn
  have hs' : StRoot σ ((x, e) :: Γ) ((y, b) :: env) m j :=
    ⟨i, by rw [envInst_cons_lt' (hl ▸ hmL)]; exact h1, by rwa [Ctx.param_of_key (hk m hmL)]⟩
  obtain ⟨h3, h4⟩ := h.2 hor m j l c f u hs' hfo hx
    (by rw [envAt_cons, ite_eq_left (hl ▸ hlL)]; exact hlc) hen
  have hE : ∀ a ∈ Ctx.entered ((x, e) :: Γ) [l], a < Γ.length := fun a ha =>
    Nat.lt_of_le_of_lt (Ctx.entered_le h.1 ha) hlL
  have hE' : Ctx.entered ((x, e) :: Γ) [l] = Γ.entered [l] :=
    Ctx.entered_of_key fun n hn => hk n (by simp at hn; omega)
  have hEl : ∀ a ∈ Γ.entered [l], a < Γ.length := fun a ha => hE a (hE' ▸ ha)
  rw [hE', Ctx.mayEnter_of_key (hk m hmL) fun n hn => hk n (hEl n hn)] at h4
  exact ⟨(Ctx.excl_of_key (hk m hmL)).symm.trans h3, h4⟩

/-- What a use of levels below `Γ.length` enters is below it (`Ctx.InstBnd`). -/
theorem Ctx.entered_lt_len {Γ : Ctx} (hb : Ctx.InstBnd Γ) {ls : List Nat}
    (hls : ∀ a ∈ ls, a < Γ.length) : ∀ a ∈ Γ.entered ls, a < Γ.length := by
  intro a ha
  simp only [Ctx.entered, List.mem_append, List.mem_flatMap] at ha
  rcases ha with ha | ⟨l, hl, ha⟩
  · exact hls a ha
  · revert ha
    cases he : Γ.ent l with
    | none => simp
    | some e =>
      cases e with
      | inst ie => exact fun ha => Nat.lt_trans (hb l ie he a ha) (hls l hl)
      | _ => simp

/-- A `with` push keeps the entry cover: its instance `i` is newer than every instance below, its
entry reaches what its supplied levels enter (`ls`, below it), its mode is its handler's, and what
`i` enters other than itself, a supplied capability enters (5c-op-c-excl). -/
theorem Cover.withPush {σ : Store} {Γ : Ctx} {env : Env} {x : String} {ie : InstE} {i : Nat}
    {ls : List Nat} (hl : Γ.length = env.length) (h : Cover p σ Γ env)
    (hreach : ie.reach = some (Γ.entered ls)) (hls : ∀ a ∈ ls, a < Γ.length)
    (hsh : ∀ inst hd caps, σ.insts[i]? = some inst → inst.kind = .user hd caps →
      ie.shared = hd.shared)
    (hold : ∀ m k, envInst env m = some k → k < i)
    (hen : ∀ j, Enters σ i j → j = i ∨ ∃ a ∈ ls, ∃ c, envAt env a = some (.cap c) ∧ Enters σ c j) :
    Cover p σ ((x, .inst ie) :: Γ) ((x, .cap i) :: env) := by
  have hEls := Ctx.entered_lt_len h.1 hls
  have hk : ∀ n, n < Γ.length → Ctx.keyAt ((x, .inst ie) :: Γ) n = Γ.keyAt n := fun n hn =>
    Ctx.keyAt_cons_lt hn
  have hentL : Ctx.ent ((x, .inst ie) :: Γ) Γ.length = some (.inst ie) := by
    rw [Ctx.ent_cons, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  -- what the new level enters: itself and what the supplied levels enter
  have hsub : ∀ a ∈ Γ.entered ls, a ∈ Ctx.entered ((x, .inst ie) :: Γ) [Γ.length] := fun a ha => by
    simp only [Ctx.entered, List.flatMap_cons, List.flatMap_nil, List.append_nil, hentL, hreach,
      Option.getD_some, List.mem_append, List.mem_singleton]
    exact .inr (by simpa [Ctx.entered] using ha)
  -- a level below: the old context's entered and mayEnter
  have hEq : ∀ l, l < Γ.length → Ctx.entered ((x, .inst ie) :: Γ) [l] = Γ.entered [l] := fun l hl =>
    Ctx.entered_of_key fun n hn => hk n (by simp at hn; omega)
  have hME : ∀ m l, m < Γ.length → l < Γ.length →
      Ctx.mayEnter ((x, .inst ie) :: Γ) (Γ.entered [l]) m = Γ.mayEnter (Γ.entered [l]) m :=
    fun m l hm hl' => Ctx.mayEnter_of_key (hk m hm) fun n hn =>
      hk n (Ctx.entered_lt_len h.1 (fun a ha => by simp at ha; omega) n hn)
  refine ⟨fun n ie' hn a ha => ?_, fun hor m j l c f u hs hfo hx hlc hen' => ?_⟩
  · rw [Ctx.ent_cons] at hn
    split at hn
    · exact h.1 n ie' hn a ha
    · split at hn
      · rename_i h2; subst h2; cases hn
        rw [hreach] at ha
        exact hEls a ha
      · cases hn
  -- the new instance is entered by nothing below, and is no parameter
  have hstr : ∀ {m j : Nat}, StRoot σ ((x, .inst ie) :: Γ) ((x, .cap i) :: env) m j →
      (m = Γ.length ∧ j = i) ∨ (m < Γ.length ∧ StRoot σ Γ env m j ∧ j < i) := fun {m j} hs => by
    obtain ⟨k, h1, h2⟩ := hs
    by_cases hm : m < env.length
    · have hmL : m < Γ.length := hl ▸ hm
      have h1' : envInst env m = some k := by rw [envInst_cons_lt' hm] at h1; exact h1
      rw [Ctx.param_of_key (hk m hmL)] at h2
      have hkI := hold m k h1'
      refine .inr ⟨hmL, ⟨k, h1', h2⟩, ?_⟩
      rcases h2 with rfl | ⟨-, h2⟩
      · exact hkI
      · exact Nat.lt_of_le_of_lt (enters_le h2) hkI
    · unfold envInst at h1
      rw [envAt_cons, ite_eq_right hm] at h1
      by_cases heq : m = env.length
      · rw [ite_eq_left heq] at h1
        simp only [Option.some.injEq] at h1; subst h1
        have hm' : m = Γ.length := by omega
        subst hm'
        refine .inl ⟨rfl, ?_⟩
        rcases h2 with rfl | ⟨hp, -⟩
        · rfl
        · unfold Ctx.param at hp; rw [hentL] at hp; simp [hreach] at hp
      · rw [ite_eq_right heq] at h1; simp at h1
  have hexL : Excl σ i → Ctx.excl p ((x, .inst ie) :: Γ) Γ.length = true := fun hx' => by
    obtain ⟨inst, hd, caps, h1, h2, h3⟩ := hx'
    simp [Ctx.excl, hentL, hsh inst hd caps h1 h2, h3]
  by_cases hl0 : l < env.length
  · -- a capability below
    rw [envAt_cons, ite_eq_left hl0] at hlc
    have hlL : l < Γ.length := hl ▸ hl0
    have hci : c < i := hold l c (by simp [envInst, hlc])
    rcases hstr hs with ⟨rfl, rfl⟩ | ⟨hmL, hs', -⟩
    · exact absurd (enters_le hen') (Nat.not_le.mpr hci)
    · obtain ⟨h3, h4⟩ := h.2 hor m j l c f u hs' hfo hx hlc hen'
      rw [hEq l hlL, hME m l hmL hlL]
      exact ⟨(Ctx.excl_of_key (hk m hmL)).trans h3, h4⟩
  · rw [envAt_cons, ite_eq_right hl0] at hlc
    by_cases heq : l = env.length
    · -- the new capability
      rw [ite_eq_left heq] at hlc
      cases hlc
      have hlL : l = Γ.length := by omega
      subst hlL
      rcases hstr hs with ⟨rfl, rfl⟩ | ⟨hmL, hs', hji⟩
      · exact ⟨hexL hx, by simp [Ctx.mayEnter, Ctx.entered]⟩
      · rcases hen j hen' with rfl | ⟨a, ha, c', hac, hc'j⟩
        · exact absurd hji (Nat.lt_irrefl _)
        · have haL := hls a ha
          obtain ⟨h5, h6⟩ := h.2 hor m j a c' f u hs' hfo hx hac hc'j
          refine ⟨(Ctx.excl_of_key (hk m hmL)).trans h5, Ctx.mayEnter_mono (E := Γ.entered [a])
            (fun b hb => hsub b ?_) ((hME m a hmL haL).trans h6)⟩
          simp only [Ctx.entered, List.mem_append, List.mem_flatMap, List.mem_singleton] at hb ⊢
          rcases hb with rfl | ⟨l', rfl, hb⟩
          · exact .inl ha
          · exact .inr ⟨_, ha, hb⟩
    · rw [ite_eq_right heq] at hlc; cases hlc

/-- `finally[c]`'s own capability pushed on its handler's context keeps the entry cover (decision 684): it
is bound to the instance `i` itself, whose entry reaches every level below (`self` and Δ_inst) and
has its handler's mode; the instances below are `i` (bound only at levels that are no parameter
and exclusive where `i` is) and older ones, and what `i` enters other than itself a capability
below enters. -/
theorem Cover.finPush {σ : Store} {Γ : Ctx} {env : Env} {x : String} {ie : InstE} {i : Nat}
    {R : List Nat} (hl : Γ.length = env.length) (h : Cover p σ Γ env)
    (hreach : ie.reach = some R) (hR : ∀ a, a ∈ R ↔ a < Γ.length)
    (hsh : ∀ inst hd caps, σ.insts[i]? = some inst → inst.kind = .user hd caps →
      ie.shared = hd.shared)
    (hold : ∀ m k, envInst env m = some k → k ≤ i)
    (hcapl : ∀ a c, envAt env a = some (.cap c) → c < i)
    (hself : ∀ m f u, envInst env m = some i → Γ.param m = false ∧
      (FieldOf p σ i f u → Excl σ i → Γ.excl p m = true))
    (hen : ∀ j, Enters σ i j → j = i ∨ ∃ a c, envAt env a = some (.cap c) ∧ Enters σ c j) :
    Cover p σ ((x, .inst ie) :: Γ) ((x, .cap i) :: env) := by
  have hk : ∀ n, n < Γ.length → Ctx.keyAt ((x, .inst ie) :: Γ) n = Γ.keyAt n := fun n hn =>
    Ctx.keyAt_cons_lt hn
  have hentL : Ctx.ent ((x, .inst ie) :: Γ) Γ.length = some (.inst ie) := by
    rw [Ctx.ent_cons, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  have hEq : ∀ l, l < Γ.length → Ctx.entered ((x, .inst ie) :: Γ) [l] = Γ.entered [l] := fun l hl =>
    Ctx.entered_of_key fun n hn => hk n (by simp at hn; omega)
  have hME : ∀ m l, m < Γ.length → l < Γ.length →
      Ctx.mayEnter ((x, .inst ie) :: Γ) (Γ.entered [l]) m = Γ.mayEnter (Γ.entered [l]) m :=
    fun m l hm hl' => Ctx.mayEnter_of_key (hk m hm) fun n hn =>
      hk n (Ctx.entered_lt_len h.1 (fun a ha => by simp at ha; omega) n hn)
  refine ⟨fun n ie' hn a ha => ?_, fun hor m j l c f u hs hfo hx hlc hen' => ?_⟩
  · rw [Ctx.ent_cons] at hn
    split at hn
    · exact h.1 n ie' hn a ha
    · split at hn
      · rename_i h2; subst h2; cases hn
        rw [hreach] at ha
        exact (hR a).mp ha
      · cases hn
  -- a root below the new level is an instance at most `i`
  have hstr : ∀ {m j : Nat}, StRoot σ ((x, .inst ie) :: Γ) ((x, .cap i) :: env) m j →
      (m = Γ.length ∧ j = i) ∨ (m < Γ.length ∧ StRoot σ Γ env m j) := fun {m j} hs => by
    obtain ⟨k, h1, h2⟩ := hs
    by_cases hm : m < env.length
    · have hmL : m < Γ.length := hl ▸ hm
      have h1' : envInst env m = some k := by rw [envInst_cons_lt' hm] at h1; exact h1
      rw [Ctx.param_of_key (hk m hmL)] at h2
      exact .inr ⟨hmL, ⟨k, h1', h2⟩⟩
    · unfold envInst at h1
      rw [envAt_cons, ite_eq_right hm] at h1
      by_cases heq : m = env.length
      · rw [ite_eq_left heq] at h1
        simp only [Option.some.injEq] at h1; subst h1
        have hm' : m = Γ.length := by omega
        subst hm'
        refine .inl ⟨rfl, ?_⟩
        rcases h2 with rfl | ⟨hp, -⟩
        · rfl
        · unfold Ctx.param at hp; rw [hentL] at hp; simp [hreach] at hp
      · rw [ite_eq_right heq] at h1; simp at h1
  have hexL : Excl σ i → Ctx.excl p ((x, .inst ie) :: Γ) Γ.length = true := fun hx' => by
    obtain ⟨inst, hd, caps, h1, h2, h3⟩ := hx'
    simp [Ctx.excl, hentL, hsh inst hd caps h1 h2, h3]
  have hRm : ∀ m, m < Γ.length → m ∈ Ctx.entered ((x, .inst ie) :: Γ) [Γ.length] := fun m hm => by
    simp only [Ctx.entered, List.flatMap_cons, List.flatMap_nil, List.append_nil, hentL, hreach,
      Option.getD_some, List.mem_append, List.mem_singleton]
    exact .inr ((hR m).mpr hm)
  by_cases hl0 : l < env.length
  · -- a capability below: older than `i`
    rw [envAt_cons, ite_eq_left hl0] at hlc
    have hlL : l < Γ.length := hl ▸ hl0
    rcases hstr hs with ⟨rfl, rfl⟩ | ⟨hmL, hs'⟩
    · exact absurd (enters_le hen') (Nat.not_le.mpr (hcapl l c hlc))
    · obtain ⟨h3, h4⟩ := h.2 hor m j l c f u hs' hfo hx hlc hen'
      rw [hEq l hlL, hME m l hmL hlL]
      exact ⟨(Ctx.excl_of_key (hk m hmL)).trans h3, h4⟩
  · rw [envAt_cons, ite_eq_right hl0] at hlc
    by_cases heq : l = env.length
    · -- the own capability: its entry enters every level below
      rw [ite_eq_left heq] at hlc
      cases hlc
      have hlL : l = Γ.length := by omega
      subst hlL
      rcases hstr hs with ⟨rfl, rfl⟩ | ⟨hmL, hs'⟩
      · exact ⟨hexL hx, by simp [Ctx.mayEnter, Ctx.entered]⟩
      · refine ⟨?_, by simp [Ctx.mayEnter, hRm m hmL]⟩
        rw [Ctx.excl_of_key (hk m hmL)]
        rcases hen j hen' with hji | ⟨a, c', hac, hc'j⟩
        · obtain ⟨k, h1, h2⟩ := hs'
          have hki := hold m k h1
          have hkj : k = i := by
            rcases h2 with h2 | ⟨-, h2⟩
            · exact h2.symm.trans hji
            · exact Nat.le_antisymm hki (by rw [← hji]; exact enters_le h2)
          rw [hkj] at h1
          exact (hself m f u h1).2 (hji ▸ hfo) (hji ▸ hx)
        · exact (h.2 hor m j a c' f u hs' hfo hx hac hc'j).1
    · rw [ite_eq_right heq] at hlc; cases hlc

/-- A field of a handler instance makes its program stateful. -/
theorem fieldOf_stateful {σ : Store} {j : Nat} {f : String} {u : Ty} (h : FieldOf p σ j f u) :
    stateful p = true := by
  obtain ⟨-, hd, -, q, -, -, h3, h4, -⟩ := h
  exact List.any_eq_true.mpr ⟨hd, List.mem_of_find?_eq_some h3,
    by simp [List.ne_nil_of_mem h4]⟩

/-- An exclusive instance with a field a level's state may stand for exists, in a program some of
whose ops returns a borrow, only when no handler has a `raise` clause (5c-op-c-excl, decision 684). -/
theorem frag_exclRoot {σ : Store} (hf : Frag p) (hor : W4.opRetRef p = true) {j : Nat}
    {f : String} {u : Ty} (hfo : FieldOf p σ j f u) (hx : Excl σ j) : W4.hasRaise p = false := by
  obtain ⟨inst, hd, caps, q, h1, h2, h3, h4, -⟩ := hfo
  obtain ⟨inst', hd', caps', h1', h2', h3'⟩ := hx
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  exact frag_noRaise hf hor (List.mem_of_find?_eq_some h3) (List.ne_nil_of_mem h4) h3'

/-- In a program with a `raise` clause, the entry cover is only `Ctx.InstBnd`. -/
theorem Cover.of_raise {σ : Store} {Γ : Ctx} {env : Env} (hf : Frag p) (hb : Ctx.InstBnd Γ)
    (hx : W4.hasRaise p = true) : Cover p σ Γ env :=
  ⟨hb, fun hor _ _ _ _ _ _ _ hfo hxj _ _ => by rw [frag_exclRoot hf hor hfo hxj] at hx; cases hx⟩

/-- In a program with a `raise` clause, an instance's modes hold of capabilities that exist. -/
theorem InstModes.of_raise {σ : Store} {caps : List Nat} {ce : HCert} (hf : Frag p)
    (hx : W4.hasRaise p = true) (hc : ∀ c ∈ caps, c < σ.insts.length) : InstModes p σ caps ce :=
  ⟨hc, fun hor _ _ _ _ _ _ _ _ hfo hxj => by rw [frag_exclRoot hf hor hfo hxj] at hx; cases hx⟩

/-- In a program with a `raise` clause, an instance's loans hold. -/
theorem InstLoans.of_raise {σ : Store} {caps : List Nat} {ce : HCert} (hf : Frag p)
    (hx : W4.hasRaise p = true) : InstLoans p σ caps ce :=
  fun hor _ _ _ _ _ _ _ _ _ _ _ _ hfo hxj => by rw [frag_exclRoot hf hor hfo hxj] at hx; cases hx

/-- A capability parameter's entry, as `capsCtxW` binds parameter `a` under loan pairs `L` and
modes `M`. -/
def capWE (L : List (Nat × Nat)) (M : List Bool) (s : Sig) (a : Nat) : Entry :=
  .inst ⟨s, M.getD a false, none, none, (L.filter (·.2 == a)).map (·.1)⟩

/-- A unit entry's cover: its capabilities are capability parameters at their own levels (`caps`,
entries of loan pairs `L` and modes `M`), every other instance it binds is no parameter and newer
than them; the modes and loan pairs hold of `caps` (`InstModes`/`InstLoans` of a handler's
instance, `callUse`'s checks of a callee's) and give what a parameter level's state stands for
(5c-op-c-excl, 5c-op-d). -/
theorem Cover.of_capsW {σ : Store} {Γ : Ctx} {env : Env} {caps : List Nat}
    {L : List (Nat × Nat)} {M : List Bool} (hb : Ctx.InstBnd Γ)
    (hcap : ∀ l c, envAt env l = some (.cap c) →
      caps[l]? = some c ∧ ∃ s, Γ.ent l = some (capWE L M s l))
    (hinst : ∀ m i, envInst env m = some i →
      (caps[m]? = some i ∧ ∃ s, Γ.ent m = some (capWE L M s m)) ∨
      (Γ.param m = false ∧ ∀ c ∈ caps, c < i))
    (hmo : W4.opRetRef p = true → ∀ (a c j : Nat) f u, M[a]? = some true → caps[a]? = some c →
      Enters σ c j → FieldOf p σ j f u → ¬ Excl σ j)
    (hlo : W4.opRetRef p = true → ∀ (a b ca cb j : Nat) f u, (a, b) ∈ L → caps[a]? = some ca →
      caps[b]? = some cb → Enters σ ca j → Enters σ cb j → FieldOf p σ j f u → ¬ Excl σ j) :
    Cover p σ Γ env := by
  refine ⟨hb, fun hor m j l c f u hs hfo hx hlc hen => ?_⟩
  obtain ⟨hcl, s, hel⟩ := hcap l c hlc
  obtain ⟨i, hi, hj⟩ := hs
  rcases hinst m i hi with ⟨hcm, s', hem⟩ | ⟨hp, hlt⟩
  · have hEj : Enters σ i j := by
      rcases hj with rfl | ⟨-, h⟩
      · exact .refl _
      · exact h
    refine ⟨?_, ?_⟩
    · simp only [Ctx.excl, hem, capWE, Bool.not_eq_true']
      cases hmd : M.getD m false
      · rfl
      · exfalso
        have hmm : M[m]? = some true := by
          rw [List.getD_eq_getElem?_getD] at hmd
          cases h' : M[m]? <;> simp_all
        exact hmo hor m i j f u hmm hcm hEj hfo hx
    · have hent : Γ.entered [l] = [l] := by simp [Ctx.entered, hel, capWE]
      rw [hent]
      by_cases hml : l = m
      · subst hml; simp [Ctx.mayEnter]
      · have hpm : Γ.param m = true := by simp [Ctx.param, hem, capWE]
        have hpl : Γ.param l = true := by simp [Ctx.param, hel, capWE]
        have hkp : Γ.keeps l m = false := by
          cases hk : Γ.keeps l m
          · rfl
          · exfalso
            simp only [Ctx.keeps, hel, capWE, List.contains_iff_mem, List.mem_map, List.mem_filter,
              beq_iff_eq] at hk
            obtain ⟨⟨a, b⟩, ⟨hab, hb2⟩, ha⟩ := hk
            simp only at hb2 ha
            subst hb2 ha
            exact hlo hor _ _ i c j f u hab hcm hcl hEj hen hfo hx
        simp [Ctx.mayEnter, hpm, hpl, hkp, hml, Ne.symm hml]
  · rcases hj with rfl | ⟨hp', -⟩
    · exact absurd (enters_le hen) (Nat.not_le.mpr (hlt c (List.mem_of_getElem? hcl)))
    · rw [hp] at hp'; cases hp'

/-- An entry's order keeps its key. -/
theorem Entry.Le.key {a b : Entry} (h : Entry.Le p a b) : Entry.key a = Entry.key b := by
  cases a <;> cases b <;> simp_all [Entry.Le, Entry.key, Entry.SelfLe]

/-- Contexts of the same keys check modes alike. -/
theorem Ctx.modesOk_of_keys {Γ Δ : Ctx} (h : ∀ n, Δ.keyAt n = Γ.keyAt n) (M : List Bool)
    (ls : List Nat) : Δ.modesOk p M ls = Γ.modesOk p M ls := by
  have he : ∀ ls, Δ.entered ls = Γ.entered ls := fun _ => Ctx.entered_of_key fun n _ => h n
  have hx : ∀ m, Δ.excl p m = Γ.excl p m := fun m => Ctx.excl_of_key (h m)
  simp only [Ctx.modesOk, he, hx]

/-- Contexts of the same keys check loan pairs alike. -/
theorem Ctx.loanBad_of_keys {Γ Δ : Ctx} (h : ∀ n, Δ.keyAt n = Γ.keyAt n) (own : Option Nat)
    (ls : List Nat) (ab : Nat × Nat) : Δ.loanBad p own ls ab = Γ.loanBad p own ls ab := by
  have he : ∀ ls, Δ.entered ls = Γ.entered ls := fun _ => Ctx.entered_of_key fun n _ => h n
  have hx : ∀ m, Δ.excl p m = Γ.excl p m := fun m => Ctx.excl_of_key (h m)
  have hm : ∀ E m, Δ.mayEnter E m = Γ.mayEnter E m := fun _ m =>
    Ctx.mayEnter_of_key (h m) fun n _ => h n
  have hh : ∀ E o, Δ.hit p E o = Γ.hit p E o := fun E o => by
    cases o <;> simp only [Ctx.hit, hm, hx]
  simp only [Ctx.loanBad, Ctx.lent, he, hh]

/-- An environment that binds no capability has the entry cover where `Ctx.InstBnd` holds. -/
theorem Cover.of_noCap {σ : Store} {Γ : Ctx} {env : Env} (hb : Ctx.InstBnd Γ)
    (h : ∀ l c, envAt env l ≠ some (.cap c)) : Cover p σ Γ env :=
  ⟨hb, fun _ _ _ l c _ _ _ _ _ hl _ => absurd hl (h l c)⟩

/-- A program without handler state has the entry cover where `Ctx.InstBnd` holds. -/
theorem Cover.of_stateless {σ : Store} {Γ : Ctx} {env : Env} (hb : Ctx.InstBnd Γ)
    (hs : stateful p = false) : Cover p σ Γ env :=
  ⟨hb, fun _ _ _ _ _ _ _ _ hfo _ _ _ => by rw [fieldOf_stateful hfo] at hs; cases hs⟩

/-- What origins reach only grows with them and with the origins of the borrow locals they reach,
unless something dead is reached. -/
theorem Ctx.reachF_sub {Γ Δ : Ctx}
    (hR : ∀ n r, Γ.ent n = some (.ref r) → ∃ r', Δ.ent n = some (.ref r') ∧ OsLe r.os r'.os) :
    ∀ (k : Nat) (os os' : List Node), os ⊆ os' → Node.stale ∉ Δ.reachF k os' →
      Γ.reachF k os ⊆ Δ.reachF k os'
  | 0, _, _, h, _ => h
  | k + 1, os, os', h, hs => by
    intro o ho
    simp only [Ctx.reachF, List.mem_append, List.mem_flatMap] at ho ⊢
    rcases ho with ho | ⟨o0, ho0, ho⟩
    · exact .inl (h ho)
    · right
      refine ⟨o0, h ho0, ?_⟩
      cases o0 with
      | loc n =>
        simp only at ho ⊢
        cases hn : Γ.ent n with
        | none => rw [hn] at ho; simp at ho
        | some e =>
          rw [hn] at ho
          cases e with
          | ref r =>
            simp only at ho
            obtain ⟨r', hr', hle⟩ := hR n r hn
            rw [hr']
            have hs' : Node.stale ∉ Δ.reachF k r'.os := fun hm => hs (by
              simp only [Ctx.reachF, List.mem_append, List.mem_flatMap]
              exact .inr ⟨.loc n, h ho0, by simp only [hr']; exact hm⟩)
            have hsub : r.os ⊆ r'.os := by
              rcases hle with hle | hle
              · exact fun _ hx => hle _ hx
              · exact absurd (Ctx.reachF_self Δ k r'.os hle) hs'
            exact Ctx.reachF_sub hR k r.os r'.os hsub hs' ho
          | _ => simp at ho
      | _ => simp at ho

theorem nodeRoot_ctx {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat}
    (hP : ∀ n, Δ.param n = Γ.param n) {o : Node} {l : Loc} (h : NodeRoot σ Γ env w o l) :
    NodeRoot σ Δ env w o l := by
  cases o <;> simp only [NodeRoot] at h ⊢ <;> try exact h
  obtain ⟨i, j, f, h1, h2, h3⟩ := h
  exact ⟨i, j, f, h1, h2, by rw [hP]; exact h3⟩

theorem stale_not_alive {Γ : Ctx} {os : List Node} (h : Γ.alive p os = true) :
    Node.stale ∉ Γ.reach os := fun hm => by
  have := List.all_eq_true.mp h _ hm
  simp [Ctx.nodeOk] at this

/-- The context `Δ` keeps `Γ`'s borrow locals (types, origins that only grow or die), its nodes
are alive no more often than `Γ`'s, and its capability parameters are `Γ`'s: where `Γ`'s borrows
are realized, `Δ`'s are. -/
theorem orgReal_weaken {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat}
    (hl : Γ.length = Δ.length)
    (hR : ∀ n r, Γ.ent n = some (.ref r) → ∃ r', Δ.ent n = some (.ref r') ∧ OsLe r.os r'.os)
    (hR' : ∀ n r', Δ.ent n = some (.ref r') → ∃ r, Γ.ent n = some (.ref r) ∧ r.ty = r'.ty)
    (hN : ∀ o, Δ.nodeOk p o = true → Γ.nodeOk p o = true)
    (hP : ∀ n, Δ.param n = Γ.param n)
    (h : OrgReal p σ Γ env w) : OrgReal p σ Δ env w := by
  intro n r' c cell v hn hc hcell hv l ep u wr hvl hty hal
  obtain ⟨r, hr, hrt⟩ := hR' n r' hn
  obtain ⟨r'', hr'', hle⟩ := hR n r hr
  rw [hn] at hr''; cases hr''
  have hs := stale_not_alive hal
  have hsub : r.os ⊆ r'.os := by
    rcases hle with hle | hle
    · exact fun _ hx => hle _ hx
    · exact absurd (Ctx.reachF_self Δ _ r'.os hle) hs
  have hreach : Γ.reach r.os ⊆ Δ.reach r'.os := by
    unfold Ctx.reach; rw [hl]; exact Ctx.reachF_sub hR _ _ _ hsub hs
  have halΓ : Γ.alive p r.os = true :=
    List.all_eq_true.mpr fun o ho => hN o (List.all_eq_true.mp hal o (hreach ho))
  obtain ⟨⟨o, ho, hroot⟩, hok⟩ := h n r c cell v hr hc hcell hv l ep u hvl (hrt.trans hty) halΓ
  exact ⟨⟨o, hreach ho, nodeRoot_ctx hP hroot⟩, hok⟩

/-- Which handler's `self` an entry is, and whether a clause's (5b-excl: no field owned). -/
def Entry.selfOf : Entry → Option (String × Bool)
  | .selfS hn own => some (hn, own.isNone)
  | _ => none

theorem Entry.selfOf_eq {a b : Entry} (h : Entry.selfOf a = Entry.selfOf b) {hn : String}
    {own : Option (List (String × Bool))} (ha : a = .selfS hn own) :
    ∃ own', b = .selfS hn own' ∧ own.isNone = own'.isNone := by
  subst ha
  cases b with
  | selfS g own' =>
    simp only [Entry.selfOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact ⟨own', rfl, h2⟩
  | _ => simp [Entry.selfOf] at h

/-- A context of the same `self`s level by level binds at most one where the other does. -/
theorem Ctx.SelfU.pw {R : Entry → Entry → Prop} {Γ Δ : Ctx}
    (hR : ∀ a b, R a b → Entry.selfOf a = Entry.selfOf b) (h : Ctx.Pw R Γ Δ)
    (hs : Ctx.SelfU Γ) : Ctx.SelfU Δ := by
  intro m m' hn hn' own own' hm hm'
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hm
  obtain ⟨a', ha', hab'⟩ := (h.ent).2 _ hm'
  obtain ⟨o1, rfl, -⟩ := Entry.selfOf_eq (hR a _ hab).symm rfl
  obtain ⟨o2, rfl, -⟩ := Entry.selfOf_eq (hR a' _ hab').symm rfl
  exact hs m m' hn hn' o1 o2 ha ha'

/-- The entry cover survives a context of the same `self`s and capability instances, level by
level. -/
theorem FinReach.pw {σ : Store} {R : Entry → Entry → Prop} {Γ Δ : Ctx} {env : Env}
    (hR : ∀ a b, R a b → Entry.selfOf a = Entry.selfOf b ∧ ∀ ie, a = .inst ie ↔ b = .inst ie)
    (h : Ctx.Pw R Γ Δ) (hf : FinReach p σ Γ env) : FinReach p σ Δ env := by
  intro k hn fs x l c he hs hb hk hl hen
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
  obtain ⟨own', rfl, hno⟩ := Entry.selfOf_eq (hR a _ hab).1.symm rfl
  cases own' with
  | none => simp at hno
  | some fs' =>
    obtain ⟨ie, hie, hk'⟩ := hf k hn fs' x l c ha hs hb hk hl hen
    obtain ⟨b, hb', hab'⟩ := (h.ent).1 _ hie
    exact ⟨ie, by rw [hb', ((hR _ _ hab').2 ie).mp rfl], hk'⟩

/-- A `finally` `self` stays one level by level. -/
theorem FinSelfOf.pw {R : Entry → Entry → Prop} {Γ Δ : Ctx} {env : Env}
    (hR : ∀ a b, R a b → Entry.selfOf a = Entry.selfOf b) (h : Ctx.Pw R Γ Δ) {x : Nat}
    (hf : FinSelfOf Γ env x) : FinSelfOf Δ env x := by
  obtain ⟨k, hn, fs, he, hk⟩ := hf
  obtain ⟨b, hb, hab⟩ := (h.ent).1 _ he
  obtain ⟨own', rfl, hno⟩ := Entry.selfOf_eq (hR _ _ hab) rfl
  cases own' with
  | none => simp at hno
  | some fs' => exact ⟨k, hn, fs', hb, hk⟩

/-- `orgReal_weaken` level by level: borrow locals stay borrow locals of the same type and mode
whose origins only grow or die, nothing else becomes one, alive nodes only die, capability
instances stay, every local keeps its type, and a `self` stays the same handler's, a clause's or
a `finally`'s (5b: a field borrow names it). -/
def Entry.Weaker (p : Program) (a b : Entry) : Prop :=
  (∀ r, a = .ref r → ∃ r', b = .ref r' ∧ r.ty = r'.ty ∧ OsLe r.os r'.os ∧ r.mu = r'.mu) ∧
  (∀ r', b = .ref r' → ∃ r, a = .ref r) ∧
  (∀ o, Entry.nodeOk p b o = true → Entry.nodeOk p a o = true) ∧
  (∀ i, a = .inst i ↔ b = .inst i) ∧
  Entry.ty? a = Entry.ty? b ∧
  Entry.selfOf a = Entry.selfOf b

theorem orgReal_pw {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat} (h : Ctx.Pw (Entry.Weaker p) Γ Δ)
    (ho : OrgReal p σ Γ env w) : OrgReal p σ Δ env w := by
  refine orgReal_weaken h.length (fun n r hn => ?_) (fun n r' hn => ?_)
    (h.nodeOk fun a b hab => hab.2.2.1) (h.param fun a b hab => hab.2.2.2.1) ho
  · obtain ⟨b, hb, hab⟩ := (h.ent).1 _ hn
    obtain ⟨r', rfl, -, hle, -⟩ := hab.1 r rfl
    exact ⟨r', hb, hle⟩
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, ht, -, -⟩ := hab.1 r rfl
    cases he
    exact ⟨r, ha, ht⟩

theorem Entry.Weaker.refl (e : Entry) : Entry.Weaker p e e :=
  ⟨fun r h => ⟨r, h, rfl, OsLe.refl _, rfl⟩, fun r' h => ⟨r', h⟩, fun _ h => h, fun _ => Iff.rfl, rfl,
    rfl⟩

theorem Entry.Weaker.kill (r : RefE) : Entry.Weaker p (.ref r) (.ref r.kill) :=
  ⟨(fun r0 h => by cases h; exact ⟨r.kill, rfl, rfl, .inr (by simp [RefE.kill]), rfl⟩),
    (fun _ _ => ⟨r, rfl⟩), (fun o h => by cases o <;> simp_all [Entry.nodeOk]),
    (fun i => by simp), rfl, rfl⟩

theorem Entry.Weaker.of_le {a b : Entry} (h : Entry.Le p a b) : Entry.Weaker p a b := by
  cases a <;> cases b <;> simp only [Entry.Le] at h <;> try exact absurd h id
  case loc.loc t o u o' =>
    obtain ⟨rfl, h2, -⟩ := h
    refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun o0 ho => ?_), (fun _ => by simp),
      rfl, rfl⟩
    cases o0 <;> simp_all [Entry.nodeOk]
    cases o' <;> simp_all
  case ref.ref a b =>
    exact ⟨(fun r hr => by cases hr; exact ⟨b, rfl, h.1, h.2.2.2, h.2.1⟩), (fun _ _ => ⟨a, rfl⟩),
      (fun o0 ho => by cases o0 <;> simp_all [Entry.nodeOk]), (fun _ => by simp),
      by simp [Entry.ty?, h.1], rfl⟩
  case selfS.selfS hn a g b =>
    obtain ⟨rfl, hnm, ho⟩ := h
    cases a <;> cases b <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hnm
    · exact Entry.Weaker.refl _
    · rename_i fs gs
      refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun o0 ho0 => ?_), (fun _ => by simp),
        rfl, rfl⟩
      cases o0 <;> simp only [Entry.nodeOk] at ho0 ⊢ <;> try exact ho0
      rename_i f
      have hs := lookup_isSome_of_names hnm f
      obtain ⟨h1, -⟩ := ho fs gs rfl rfl f
      cases hg : gs.lookup f with
      | none => cases hf : fs.lookup f <;> simp_all
      | some v =>
        cases v
        · simp [hg] at ho0
        · simp [h1 hg]
  all_goals first | (subst h; exact Entry.Weaker.refl _) | exact Entry.Weaker.refl _

/-- The join order (`Ctx.Le`): what a frame continues with asks no more of the borrows. -/
theorem orgReal_le {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat} (h : Ctx.Le p Γ Δ)
    (ho : OrgReal p σ Γ env w) : OrgReal p σ Δ env w := by
  refine orgReal_pw ?_ ho
  have := Ctx.Pw.of_le h
  clear ho
  induction Γ generalizing Δ with
  | nil => cases Δ <;> exact this
  | cons a Γ ih =>
    cases Δ with
    | nil => exact this
    | cons b Δ => exact ⟨this.1, Entry.Weaker.of_le this.2.1, ih h.2.2 this.2.2⟩

theorem Entry.Weaker.hold (e : Entry) : Entry.Weaker p e e.hold := by
  cases e with
  | loc t o =>
    cases o
    · exact Entry.Weaker.refl _
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun o0 ho => by cases o0 <;> simp_all [Entry.hold, Entry.nodeOk]),
        (fun _ => by simp [Entry.hold]), rfl, rfl⟩
  | ref r =>
    exact ⟨(fun r0 h => by cases h; exact ⟨_, rfl, rfl, OsLe.refl _, rfl⟩), (fun _ _ => ⟨r, rfl⟩),
      (fun o0 ho => by cases o0 <;> simp_all [Entry.hold, Entry.nodeOk]),
      (fun _ => by simp [Entry.hold]), rfl, rfl⟩
  | _ => exact Entry.Weaker.refl _

/-- A guard holding its locals keeps the borrows realized (holding changes no aliveness). -/
theorem orgReal_hold {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (H : List String)
    (ho : OrgReal p σ Γ env w) : OrgReal p σ (Γ.hold H) env w :=
  orgReal_pw (Ctx.Pw.of_map (fun y e => ⟨rfl, by
    dsimp only; split
    · exact Entry.Weaker.hold e
    · exact Entry.Weaker.refl e⟩) Γ) ho

theorem lookup_disown_getD (f : String) : ∀ fs : List (String × Bool),
    ((fs.map fun (g, _) => (g, false)).lookup f).getD true = true → fs.lookup f = none
  | [] => fun _ => rfl
  | (g, b) :: fs => by
    simp only [List.map_cons, List.lookup]
    cases hfg : (f == g)
    · exact lookup_disown_getD f fs
    · simp

theorem Entry.Weaker.disown (e : Entry) : Entry.Weaker p e e.disown := by
  cases e with
  | loc t o =>
    refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun o0 ho => ?_),
      (fun _ => by simp [Entry.disown]), rfl, rfl⟩
    cases o0 <;> simp_all [Entry.disown, Entry.nodeOk]
  | ref r =>
    simp only [Entry.disown]
    split
    · exact Entry.Weaker.refl _
    · exact Entry.Weaker.kill r
  | selfS h own =>
    cases own with
    | none => exact Entry.Weaker.refl _
    | some fs =>
      refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun o0 ho => ?_),
        (fun _ => by simp [Entry.disown]), rfl, rfl⟩
      cases o0 with
      | field n f =>
        simp only [Entry.disown, Entry.nodeOk] at ho ⊢
        rw [lookup_disown_getD f fs ho]; rfl
      | _ => simp_all [Entry.disown, Entry.nodeOk]
  | _ => exact Entry.Weaker.refl _

/-- Killing the borrow locals that reach a bad node keeps the rest realized (`use`, `retire`). -/
theorem Ctx.Pw.killIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.Pw (Entry.Weaker p) Γ Γ'
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, Entry.Weaker.kill r, Ctx.Pw.killIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.Weaker.refl _, Ctx.Pw.killIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.Weaker.refl _, Ctx.Pw.killIn Δ bad hR⟩

theorem orgReal_kill {σ : Store} {Γ Γ' : Ctx} {env : Env} {w : Nat} {bad : Node → Bool}
    (hk : Γ.kill bad = some Γ') (ho : OrgReal p σ Γ env w) : OrgReal p σ Γ' env w :=
  orgReal_pw (Ctx.Pw.killIn Γ bad hk) ho

/-- After scopes ended, pruning the borrows that reach what ended keeps the rest realized. -/
theorem orgReal_prune {σ : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (ho : OrgReal p σ Γ env w) : OrgReal p σ Γ.prune env w := by
  unfold Ctx.prune
  refine orgReal_pw (Ctx.Pw.of_map (fun y e => ?_) Γ) ho
  cases e with
  | ref r =>
    dsimp only
    split
    · exact ⟨rfl, Entry.Weaker.kill r⟩
    · exact ⟨rfl, Entry.Weaker.refl _⟩
  | _ => exact ⟨rfl, Entry.Weaker.refl _⟩

theorem Ctx.Pw.refl {R : Entry → Entry → Prop} (hR : ∀ e, R e e) : ∀ Γ : Ctx, Ctx.Pw R Γ Γ
  | [] => trivial
  | (_, e) :: Γ => ⟨rfl, hR e, Ctx.Pw.refl hR Γ⟩

theorem Ctx.Pw.disown (x : String) : ∀ Γ : Ctx, Ctx.Pw (Entry.Weaker p) Γ (Γ.disown x)
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.disown]
    split
    · exact ⟨rfl, Entry.Weaker.disown e, Ctx.Pw.refl Entry.Weaker.refl Γ⟩
    · exact ⟨rfl, Entry.Weaker.refl e, Ctx.Pw.disown x Γ⟩

/-- No longer owning a local keeps the borrows realized in the same store (those of a moved
non-copy local are no longer alive). -/
theorem orgReal_disown {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (x : String)
    (ho : OrgReal p σ Γ env w) : OrgReal p σ (Γ.disown x) env w :=
  orgReal_pw (Ctx.Pw.disown x Γ) ho

theorem entTy_pw {Γ Δ : Ctx} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (n : Nat) :
    Ctx.entTy Δ n = Ctx.entTy Γ n := by
  unfold Ctx.entTy
  cases hb : Δ.ent n with
  | none =>
    cases ha : Γ.ent n with
    | none => rfl
    | some a => obtain ⟨b, hb', -⟩ := (h.ent).1 a ha; rw [hb] at hb'; cases hb'
  | some b =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 b hb
    simp only [ha, Option.bind_some]; exact hab.2.2.2.2.1.symm

/-- A capability's reach survives a weaker context: capability instance entries and parameters
are the same (5c-op-c). -/
theorem instReach_pw {R : Entry → Entry → Prop} {σ : Store} {Γ Δ : Ctx} {env : Env}
    (h : Ctx.Pw R Γ Δ) (hR : ∀ a b, R a b → ∀ i, (a = .inst i ↔ b = .inst i))
    (hr : InstReach σ Γ env) : InstReach σ Δ env := by
  intro n ie ls i hn hrs he j hj
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
  rw [(hR a _ hab ie).mpr rfl] at ha
  refine (hr n ie ls i ha hrs he j hj).imp_right fun ⟨l, hl, hln, c, hc, hcj⟩ =>
    ⟨l, hl, hln, c, hc, ?_⟩
  rw [h.param hR l]; exact hcj

theorem instRes_pw {R : Entry → Entry → Prop} {σ : Store} {Γ Δ : Ctx} {env : Env}
    (h : Ctx.Pw R Γ Δ) (hR : ∀ a b, R a b → ∀ i, (a = .inst i ↔ b = .inst i))
    (hr : InstRes σ Γ env) : InstRes σ Δ env := by
  intro n ie i hn
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
  rw [(hR a _ hab ie).mpr rfl] at ha
  exact hr n ie i ha

theorem capsInst_pw {R : Entry → Entry → Prop} {Γ Δ : Ctx} {env : Env}
    (h : Ctx.Pw R Γ Δ) (hR : ∀ a b, R a b → ∀ i, (a = .inst i ↔ b = .inst i))
    (hr : CapsInst p Γ env) : CapsInst p Δ env := by
  intro hs n c hc
  obtain ⟨ie, hie⟩ := hr hs n c hc
  obtain ⟨b, hb, hab⟩ := (h.ent).1 _ hie
  exact ⟨ie, by rw [hb, (hR _ b hab ie).mp rfl]⟩

/-- Rooting by a local, a `self` or a capability survives a weaker context and more origins. -/
theorem locRooted_pw {σ : Store} {Γ Δ : Ctx} {env : Env} (h : Ctx.Pw (Entry.Weaker p) Γ Δ)
    {l : Loc} {u : Ty} {os os' : List Node} (hsub : os ⊆ os') (hr : LocRooted p σ Γ env l u os) :
    LocRooted p σ Δ env l u os' := by
  rcases hr with ⟨m, c', hm, h1, h2, h3, h4, h5⟩ | ⟨m, i, hn', own, f, hm, h1, h2, h3, h4, h5⟩ |
    ⟨m, j, f, hm, ⟨i, h1, h2⟩, h3, h4, h5⟩ | ⟨m, c', x, j, en, ⟨hm, hv⟩, h1, h2, h3, h4⟩ |
    ⟨m, i, hn', own, f, x, j, en, hm, h1, h2, h3, h4, h5, h6⟩
  · refine .inl ⟨m, c', hsub hm, h1, h2, by rw [entTy_pw h]; exact h3, h4, fun r' hr' => ?_⟩
    obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hr'
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, -, -, hmu⟩ := hab.1 r rfl
    cases he
    rw [← hmu]; exact h5 r ha
  · obtain ⟨b, hb, hab'⟩ := (h.ent).1 _ h3
    obtain ⟨own', rfl, hno⟩ := Entry.selfOf_eq hab'.2.2.2.2.2 rfl
    refine .inr (.inl ⟨m, i, hn', own', f, ⟨hsub hm.1, hsub hm.2⟩, h1, h2, hb,
      h4.imp_right (Or.imp_left fun ho => ?_), h5⟩)
    subst ho; exact Option.isNone_iff_eq_none.mp hno.symm
  · refine .inr (.inr (.inl ⟨m, j, f, hsub hm, ⟨i, h1, ?_⟩, h3, h4, h5⟩))
    rw [h.param (fun a b hab => hab.2.2.2.1) m]; exact h2
  · exact .inr (.inr (.inr (.inl ⟨m, c', x, j, en, ⟨hsub hm, hsub hv⟩, h1, h2,
      by rw [entTy_pw h]; exact h3, h4⟩)))
  · obtain ⟨b, hb, hab'⟩ := (h.ent).1 _ h3
    obtain ⟨own', rfl, hno⟩ := Entry.selfOf_eq hab'.2.2.2.2.2 rfl
    refine .inr (.inr (.inr (.inr ⟨m, i, hn', own', f, x, j, en,
      ⟨hsub hm.1, hsub hm.2.1, hsub hm.2.2⟩, h1, h2, hb, h4, h5.imp_left fun ho => ?_, h6⟩)))
    subst ho; exact Option.isNone_iff_eq_none.mp hno.symm

/-- A weaker borrow local's live origins are live in the stronger one, a subset of them. -/
theorem pw_ref {Γ Δ : Ctx} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) {n : Nat} {r' : RefE}
    (hn : Δ.ent n = some (.ref r')) :
    ∃ r, Γ.ent n = some (.ref r) ∧ r.ty = r'.ty ∧ (OsLive Δ.length r'.os → r.os ⊆ r'.os ∧
      OsLive Γ.length r.os) := by
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
  obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
  obtain ⟨r'', he, hrt, hle, -⟩ := hab.1 r rfl
  cases he
  refine ⟨r, ha, hrt, fun hlive => ?_⟩
  have hsub : r.os ⊆ r'.os := by
    rcases hle with hle | hle
    · exact fun _ hx => hle _ hx
    · exact absurd hle hlive.1
  exact ⟨hsub, fun hs => hlive.1 (hsub hs),
    fun o ho' m hm => by rw [h.length]; exact hlive.2 o (hsub ho') m hm⟩

/-- An entry relation that keeps `self`s and capability instances keeps keys. -/
theorem Entry.key_eq {a b : Entry} (hs : Entry.selfOf a = Entry.selfOf b)
    (hi : ∀ ie, a = .inst ie ↔ b = .inst ie) : Entry.key a = Entry.key b := by
  cases a with
  | inst ie => rw [(hi ie).mp rfl]
  | selfS hn own =>
    cases b with
    | selfS g own' =>
      simp only [Entry.selfOf, Option.some.injEq, Prod.mk.injEq] at hs
      simp [Entry.key, hs.1]
    | _ => simp [Entry.selfOf] at hs
  | _ =>
    cases b with
    | inst ie => exact absurd ((hi ie).mpr rfl) (by simp)
    | selfS g own' => simp [Entry.selfOf] at hs
    | _ => rfl

/-- The locals-only scaffold level by level: a weaker borrow local's live origins are live in the
stronger one, which names the root; types, modes and kinds stay. -/
theorem cellRooted_pw {σ : Store} {Γ Δ : Ctx} {env : Env} (h : Ctx.Pw (Entry.Weaker p) Γ Δ)
    (ho : CellRooted p σ Γ env) : CellRooted p σ Δ env := by
  refine ⟨fun n r' c cell v hn hce hcell hv => ?_, fun n e t hn he ht => ?_,
    fun n r' c cell v hn hm hl hce hcell hv => ?_, fun n e t c hn he ht hce => ?_,
    fun n r' c cell v hn hmu' hl hce hcell hv => ?_, fun n r' c cell v hn hmu' hl hce hcell hv => ?_,
    fun n r' c cell v hn hm hce hcell hv => ?_,
    fun m hn i he hb => ?_, fun k hn fs x l c he hs hb hk hl hen => ?_,
    instReach_pw h (fun a b hab => hab.2.2.2.1) ho.reach,
    instRes_pw h (fun a b hab => hab.2.2.2.1) ho.res,
    capsInst_pw h (fun a b hab => hab.2.2.2.1) ho.capI,
    Cover.of_key (Ctx.Pw.keyAt h fun a b hab => Entry.key_eq hab.2.2.2.2.2 hab.2.2.2.1) ho.cover,
    Ctx.SelfU.pw (fun a b hab => hab.2.2.2.2.2) h ho.selfU,
    PresEnv.ctx (fun _ hf => FinSelfOf.pw (fun a b hab => hab.2.2.2.2.2) h hf) ho.pres⟩
  · obtain ⟨r, ha, hrt, hlv⟩ := pw_ref h hn
    intro l ep u wr hvl ht hlive
    obtain ⟨hsub, hlive'⟩ := hlv hlive
    rcases ho.val n r c cell v ha hce hcell hv l ep u hvl (hrt.trans ht) hlive' with
      h' | ⟨hx, c', hc'⟩ | h'
    · exact .inl (locRooted_pw h hsub h')
    · exact .inr (.inl ⟨hx.mono hsub, c', hc'⟩)
    · exact .inr (.inr (h'.mono_os hsub))
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := ho.refTy n a t ha (hab.2.2.2.2.1.trans he) ht
    obtain ⟨r', hr', -⟩ := hab.1 r rfl
    exact ⟨r', hr'⟩
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, hrt, hle, hmu⟩ := hab.1 r rfl
    cases he
    have hsub : r.os ⊆ r'.os := by
      rcases hle with hle | hle
      · exact fun _ hx => hle _ hx
      · exact absurd hle hl.1
    obtain ⟨m, c', ep, hmn, hce', hv'⟩ := ho.mu n r c cell v ha (hmu.trans hm)
      ⟨fun hs => hl.1 (hsub hs), fun o ho' m hm => by rw [h.length]; exact hl.2 o (hsub ho') m hm⟩
      hce hcell hv
    exact ⟨m, c', ep, hmn, hce', hv'.imp_left fun ⟨h1, u, hu, hp⟩ => ⟨h1, u, hrt ▸ hu, hp⟩⟩
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    exact ho.copy n a t c ha (hab.2.2.2.2.1.trans he) ht hce
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, -, hle, hmu⟩ := hab.1 r rfl
    cases he
    have hsub : r.os ⊆ r'.os := by
      rcases hle with hle | hle
      · exact fun _ hx => hle _ hx
      · exact absurd hle hl.1
    exact ho.epoch n r c cell v ha (hmu.trans hmu')
      ⟨fun hs => hl.1 (hsub hs), fun o ho' m hm => by rw [h.length]; exact hl.2 o (hsub ho') m hm⟩
      hce hcell hv
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, -, hle, hmu⟩ := hab.1 r rfl
    cases he
    have hsub : r.os ⊆ r'.os := by
      rcases hle with hle | hle
      · exact fun _ hx => hle _ hx
      · exact absurd hle hl.1
    exact ho.muVar n r c cell v ha (hmu.trans hmu')
      ⟨fun hs => hl.1 (hsub hs), fun o ho' m hm => by rw [h.length]; exact hl.2 o (hsub ho') m hm⟩
      hce hcell hv
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ hn
    obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
    obtain ⟨r'', he, -, -, hmu⟩ := hab.1 r rfl
    cases he
    exact ho.muInst n r c cell v ha (hmu.trans hm) hce hcell hv
  · obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
    cases a with
    | selfS g own =>
      have h6 := hab.2.2.2.2.2
      simp only [Entry.selfOf, Option.some.injEq, Prod.mk.injEq, Option.isNone_none] at h6
      obtain ⟨rfl, h7⟩ := h6
      rw [Option.isNone_iff_eq_none.mp h7] at ha
      exact ho.free m g i ha hb
    | _ => have h6 := hab.2.2.2.2.2; simp [Entry.selfOf] at h6
  · exact FinReach.pw (fun a b hab => ⟨hab.2.2.2.2.2, hab.2.2.2.1⟩) h ho.fin k hn fs x l c he hs hb
      hk hl hen

theorem Ctx.Pw.weaker_of_le {Γ Δ : Ctx} (h : Ctx.Le p Γ Δ) : Ctx.Pw (Entry.Weaker p) Γ Δ := by
  have := Ctx.Pw.of_le h
  induction Γ generalizing Δ with
  | nil => cases Δ <;> exact this
  | cons a Γ ih =>
    cases Δ with
    | nil => exact this
    | cons b Δ => exact ⟨this.1, Entry.Weaker.of_le this.2.1, ih h.2.2 this.2.2⟩

theorem Ctx.Pw.weaker_hold (H : List String) (Γ : Ctx) : Ctx.Pw (Entry.Weaker p) Γ (Γ.hold H) :=
  Ctx.Pw.of_map (fun y e => ⟨rfl, by
    dsimp only; split
    · exact Entry.Weaker.hold e
    · exact Entry.Weaker.refl e⟩) Γ

theorem Ctx.Pw.weaker_prune (Γ : Ctx) : Ctx.Pw (Entry.Weaker p) Γ Γ.prune := by
  unfold Ctx.prune
  refine Ctx.Pw.of_map (fun y e => ?_) Γ
  cases e with
  | ref r =>
    dsimp only
    split
    · exact ⟨rfl, Entry.Weaker.kill r⟩
    · exact ⟨rfl, Entry.Weaker.refl _⟩
  | _ => exact ⟨rfl, Entry.Weaker.refl _⟩

/-- `ValExt` survives a weaker context and more origins. -/
theorem ValExt.pw {σ : Store} {w : Nat} {Γ Δ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os os' : List Node} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hsub : OsLive Δ.length os' →
      os ⊆ os' ∧ OsLive Γ.length os) (hv : ValExt p σ w Γ env v t os) :
    ValExt p σ w Δ env v t os' := fun l ep u _ hvl ht hlive => by
  obtain ⟨hs, hl⟩ := hsub hlive
  rcases hv l ep u hvl ht hl with h' | ⟨hx, he⟩ | h'
  · exact .inl (locRooted_pw h hs h')
  · exact .inr (.inl ⟨hx.mono hs, he⟩)
  · exact .inr (.inr (h'.mono_os hs))

/-- A pending operand survives a weaker context (5c-res-b: an atomic operand after it disowns a
local at most). -/
theorem DoneW.pw {σ : Store} {w : Nat} {Γ Δ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hv : DoneW p σ Γ env w v t os) :
    DoneW p σ Δ env w v t os :=
  hv.imp (fun ⟨hr, hv⟩ => ⟨hr, hv.move (ObjsLe.refl σ) hr⟩)
    fun ⟨hr, hv, hx, hc, hf⟩ => ⟨hr, hv, hx.pw h fun hl => ⟨fun _ h => h, by rw [h.length]; exact hl⟩,
      fun hl => hc (by rw [h.length]; exact hl), fun hl => hf (by rw [h.length]; exact hl)⟩

/-- A pending operand arrives as a value in flight where its context is realized. -/
theorem DoneW.valW {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hr : RealW p C σ Γ env w) (hv : DoneW p σ Γ env w v t os)
    (hm : isMutRef t = false) : ValW p σ Γ env w v t os :=
  hv.elim (fun h => h.2) fun ⟨_, hv, hx, hc, hf⟩ => ValW.mk' hv hx (fun hl => by
    obtain ⟨c, ep', wr, rfl, he⟩ := hc hl
    exact epochOK_cell he (hf hl)) hr hm

/-- A payload root's type is a payload type, in a program whose parameters hold a payload borrow
only last (6a, decision 797). -/
theorem PayRoot.payload {Γ : Ctx} {env : Env} {l : Loc} {u : Ty} {os : List Node}
    (henum : ∀ e ∈ p.enums, ∀ vd ∈ e.variants, ∀ t ∈ vd.payload, payloadW2 t = true)
    (h : PayRoot p Γ env l u os) : payloadW2 u = true ∧ W4.payLast p = true := by
  obtain ⟨m, c, x, j, en, -, -, -, -, -, ⟨ed, vd, hed, hvd, -, hj⟩, hpp⟩ := h
  have hedm : ed ∈ p.enums := by unfold Check.enumDecl at hed; exact List.mem_of_find?_eq_some hed
  exact ⟨henum ed hedm vd hvd u (List.mem_of_getElem? hj), hpp⟩

/-- A field payload root's type is a payload type, in a program none of whose parameters may hold
a payload borrow (6d). -/
theorem FPayRoot.payload {Γ : Ctx} {env : Env} {l : Loc} {u : Ty} {os : List Node}
    (henum : ∀ e ∈ p.enums, ∀ vd ∈ e.variants, ∀ t ∈ vd.payload, payloadW2 t = true)
    (h : FPayRoot p Γ env l u os) : payloadW2 u = true ∧ W4.payParam p = false := by
  obtain ⟨m, i, hn, own, f, x, j, en, -, -, -, -, -, -, -, -, ⟨ed, vd, hed, hvd, -, hj⟩, hpp, -⟩ := h
  have hedm : ed ∈ p.enums := by unfold Check.enumDecl at hed; exact List.mem_of_find?_eq_some hed
  exact ⟨henum ed hedm vd hvd u (List.mem_of_getElem? hj), hpp⟩

/-- A borrow in flight of a type whose referents a parameter may borrow (no field `&self.f` may be
taken of, `W4.fieldB`), of a type that may hold no payload borrow where a parameter that may hold
one is last (decision 797: the operand is not the last), is pending as itself (5c-res-b, decisions
794, 795). -/
theorem DoneW.of_valW {σ : Store} {w : Nat} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os : List Node} (hnf : ∀ u, W4.refTo u t = true → W4.paramRefTo p u = true)
    (henum : ∀ e ∈ p.enums, ∀ vd ∈ e.variants, ∀ t ∈ vd.payload, payloadW2 t = true)
    (hpt : W4.payLast p = true → W4.payRefTy t = false)
    (hv : ValW p σ Γ env w v t os) (hm : isMutRef t = false) :
    DoneW p σ Γ env w v t os := by
  cases hr : isRefTy t
  · exact .inl ⟨hr, hv⟩
  · refine .inr ⟨hr, hv.vty, hv.ext, fun hl => ?_, fun hl => (hv.epoch hl hm).2.2.2.2.1⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = .ref u := by cases t <;> simp_all [isRefTy, isMutRef]
    obtain ⟨l, ep, wr, rfl⟩ : ∃ l ep wr, v = .ref l ep wr := by
      have := hv.vty; cases v <;> simp_all [VTy]
    rcases hv.ext l ep u rfl rfl hl with (⟨m, c, -, -, rfl, -⟩ |
      ⟨m, i, hn, own, f, -, -, -, -, -, hft, hfb⟩ |
      ⟨m, j, f, -, -, -, ⟨inst, hd, caps, q, -, -, hfh, hq, hqn, hqt⟩, -, hfb⟩ |
      hpr) | ⟨-, hx⟩ | ⟨⟨-, -, -, hpu, hpp⟩, -⟩
    · exact ⟨c, ep, wr, rfl, (hv.epoch hl hm).2.2.2.2.2.1.nil fun _ _ h => by simp [Loc.root] at h⟩
    · unfold fieldTy at hft
      obtain ⟨hd, hfh, hq⟩ := Option.bind_eq_some_iff.mp hft
      obtain ⟨q, hq', hqt⟩ := Option.map_eq_some_iff.mp hq
      have hmem : hd ∈ p.handlers := by
        unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
      have hqn : q.name = f := by simpa using List.find?_some hq'
      have := W4.paramRefTo_of_fieldB hfb hmem (List.mem_of_find?_eq_some hq') hqn
      rw [hqt, hnf u (W4.refTo_self u)] at this; cases this
    · have hmem : hd ∈ p.handlers := by
        unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
      have := W4.paramRefTo_of_fieldB hfb hmem hq hqn
      rw [hqt, hnf u (W4.refTo_self u)] at this; cases this
    · have hpu : payloadW2 u = true ∧ W4.payLast p = true :=
        hpr.elim (·.payload henum) fun h => (h.payload henum).imp_right W4.payLast_of_payParam
      exact absurd (payRefTy_of_payload hpu.1) (by simp [hpt hpu.2])
    · rcases extR_ref hx with ⟨c, rfl, -⟩ | ⟨-, -, -, -, -, -, hpu, hpl, -⟩
      · exact ⟨c, ep, wr, rfl, (hv.epoch hl hm).2.2.2.2.2.1.nil fun _ _ h => by simp [Loc.root] at h⟩
      · exact absurd (payRefTy_of_payload hpu) (by simp [hpt hpl])
    · exact absurd (payRefTy_of_payload hpu) (by simp [hpt hpp])

theorem CellsExt.pw {σ : Store} {w : Nat} {Γ Δ : Ctx} {env : Env}
    (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (hx : CellsExt p σ w Γ env) : CellsExt p σ w Δ env :=
  fun n r' c cell v hn hce hcell hv => by
    obtain ⟨r, ha, hrt, hlv⟩ := pw_ref h hn
    rw [← hrt]; exact (hx n r c cell v ha hce hcell hv).pw h hlv

/-- Giving a guard's locals back changes no `self`. -/
theorem finAll_restore {P : Nat → Prop} :
    ∀ {Γ Δ : Ctx} {env : Env}, FinAll P Γ env → FinAll P (Ctx.restore Γ Δ) env
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | _ :: _, _ :: _, [], _ => FinAll.nil_right
  | (y, a) :: Γ, (_, b) :: Δ, (x, bd) :: env, h => by
    show FinAll P ((y, a.restore b) :: Ctx.restore Γ Δ) ((x, bd) :: env)
    rw [FinAll.cons_iff] at h ⊢
    refine ⟨fun hn fs j he hb => h.1 hn fs j ?_ hb, finAll_restore h.2⟩
    cases a <;> cases b <;> simp_all [Entry.restore]

theorem finOK_restore {Γ Δ : Ctx} {env : Env} {n : Nat} {k : List Frame} (h : FinOK Γ env n k) :
    FinOK (Ctx.restore Γ Δ) env n k := ⟨finAll_restore h.1, finAll_restore h.2⟩

/-- Giving held locals back only changes holds. -/
theorem Entry.Weaker.restore (a b : Entry) : Entry.Weaker p a (a.restore b) := by
  cases a with
  | held t =>
    cases b with
    | loc u o =>
      unfold Entry.Weaker
      refine ⟨fun r h => (by cases h), fun r h => (by cases h), fun o ho => ?_, fun i => ?_, rfl,
        by simp [Entry.selfOf, Entry.restore]⟩
      · cases o <;> simp_all [Entry.nodeOk, Entry.restore]
      · simp [Entry.restore]
    | _ => exact Entry.Weaker.refl _
  | _ => exact Entry.Weaker.refl _

theorem Ctx.Pw.weaker_restore : ∀ (Γ Δ : Ctx), Ctx.Pw (Entry.Weaker p) Γ (Ctx.restore Γ Δ)
  | (_, a) :: Γ, (_, b) :: Δ => ⟨rfl, Entry.Weaker.restore a b, Ctx.Pw.weaker_restore Γ Δ⟩
  | [], _ => Ctx.Pw.refl Entry.Weaker.refl []
  | _ :: _, [] => Ctx.Pw.refl Entry.Weaker.refl _

/-- A context weaker level by level (`Entry.Weaker`) and realized binding by binding is realized
with origins where the stronger one is. -/
theorem RealW.pw {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat} (h : Ctx.Pw (Entry.Weaker p) Γ Δ)
    (hr : Real p C σ Δ env) (h0 : RealW p C σ Γ env w) : RealW p C σ Δ env w :=
  ⟨hr, orgReal_pw h h0.org, cellRooted_pw h h0.rooted, h0.ext.pw h⟩

theorem paramLoans_mono {σ σ' : Store} {Γ : Ctx} {env : Env} (hi : InstsLe σ σ')
    (hex : ∀ n i, envInst env n = some i → i < σ.insts.length) (h : ParamLoans σ Γ env) :
    ParamLoans σ' Γ env := by
  intro a ie m ia im ha hm hea hem j hj1 hj2 hx
  have h1 := enters_back hi (hex m im hem) hj1
  have hjl : j < σ.insts.length := enters_lt h1 (hex m im hem)
  exact h a ie m ia im ha hm hea hem j h1 (enters_back hi (hex a ia hea) hj2)
    (excl_back hi ⟨_, List.getElem?_eq_getElem hjl⟩ hx)

theorem Ctx.Pw.mono {R S : Entry → Entry → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {Γ Δ : Ctx}, Ctx.Pw R Γ Δ → Ctx.Pw S Γ Δ
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1, hRS _ _ h2, Ctx.Pw.mono hRS h3⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem paramLoans_pw {σ : Store} {Γ Δ : Ctx} {env : Env} (h : Ctx.Pw (Entry.Weaker p) Γ Δ)
    (hr : ParamLoans σ Γ env) : ParamLoans σ Δ env := by
  intro a ie m ia im ha
  obtain ⟨e, he, hab⟩ := (h.ent).2 _ ha
  rw [(hab.2.2.2.1 ie).mpr rfl] at he
  exact hr a ie m ia im he

theorem real_pw {σ : Store} {R : Entry → Entry → Prop}
    (hR : ∀ a b bd, R a b → EntryReal p C σ a bd → EntryReal p C σ b bd) :
    ∀ {Γ Δ : Ctx} {env : Env}, Ctx.Pw R Γ Δ → Real p C σ Γ env → Real p C σ Δ env
  | [], [], [], _, _ => trivial
  | (_, a) :: _, (_, b) :: _, (_, bd) :: _, ⟨h1, h2, h3⟩, ⟨hy, he, hr⟩ =>
    ⟨h1 ▸ hy, hR a b bd h2 he, real_pw hR h3 hr⟩
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | _ :: _, _ :: _, [], _, h => absurd h id

/-- A kill or a prune turns borrow locals dead, nothing else. -/
def Entry.KillLe (a b : Entry) : Prop := b = a ∨ ∃ r, a = .ref r ∧ b = .ref r.kill

theorem Entry.KillLe.weaker {a b : Entry} (h : Entry.KillLe a b) : Entry.Weaker p a b := by
  rcases h with rfl | ⟨r, rfl, rfl⟩
  · exact Entry.Weaker.refl _
  · exact Entry.Weaker.kill r

theorem Entry.KillLe.real {σ : Store} {a b : Entry} {bd : Bind} (h : Entry.KillLe a b)
    (he : EntryReal p C σ a bd) : EntryReal p C σ b bd := by
  rcases h with rfl | ⟨r, rfl, rfl⟩
  · exact he
  · exact entryReal_ref (r := r) (r' := r.kill) rfl he

theorem Entry.KillLe.noRef {a b : Entry} (h : Entry.KillLe a b) (ha : Entry.noRef a = true) :
    Entry.noRef b = true := by
  rcases h with rfl | ⟨r, rfl, rfl⟩
  · exact ha
  · simp [Entry.noRef] at ha

theorem Ctx.Pw.killLe (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.Pw Entry.KillLe Γ Γ'
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, .inr ⟨r, rfl, rfl⟩, Ctx.Pw.killLe Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, .inl rfl, Ctx.Pw.killLe Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, .inl rfl, Ctx.Pw.killLe Δ bad hR⟩

theorem Ctx.Pw.pruneLe (Γ : Ctx) : Ctx.Pw Entry.KillLe Γ Γ.prune := by
  unfold Ctx.prune
  refine Ctx.Pw.of_map (fun y e => ?_) Γ
  cases e with
  | ref r =>
    dsimp only
    split
    · exact ⟨rfl, .inr ⟨r, rfl, rfl⟩⟩
    · exact ⟨rfl, .inl rfl⟩
  | _ => exact ⟨rfl, .inl rfl⟩

theorem Ctx.NoRef.pw {R : Entry → Entry → Prop}
    (hR : ∀ a b, R a b → Entry.noRef a = true → Entry.noRef b = true) :
    ∀ {Γ Δ : Ctx}, Ctx.Pw R Γ Δ → Ctx.NoRef Γ → Ctx.NoRef Δ
  | [], [], _, _ => fun _ h => nomatch h
  | (_, a) :: _, (_, b) :: _, ⟨h1, h2, h3⟩, hw => by
    subst h1
    exact Ctx.NoRef.cons (hR a b h2 hw.head) (Ctx.NoRef.pw hR h3 hw.tail)
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- The join order on a realization with origins (`real_le`, `orgReal_le`): what a frame
continues with asks no more. -/
theorem realW_le {σ : Store} {Γ Δ : Ctx} {env : Env} {w : Nat} (h : Ctx.Le p Γ Δ)
    (hr : RealW p C σ Γ env w) : RealW p C σ Δ env w :=
  RealW.pw (Ctx.Pw.weaker_of_le h) (real_le h hr.real) hr

/-- A guard holding its locals (`real_hold`, `orgReal_hold`). -/
theorem realW_hold {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (H : List String)
    (hr : RealW p C σ Γ env w) : RealW p C σ (Γ.hold H) env w :=
  RealW.pw (Ctx.Pw.weaker_hold H Γ) (real_hold H hr.real) hr

/-- A kill (a use's invalidation, a variant write's `retire`): the killed borrows are dead, the
rest stay realized. -/
theorem realW_kill {σ : Store} {Γ Γ' : Ctx} {env : Env} {w : Nat} {bad : Node → Bool}
    (hk : Γ.kill bad = some Γ') (hr : RealW p C σ Γ env w) : RealW p C σ Γ' env w := by
  have hpk := Ctx.Pw.killLe Γ bad hk
  exact RealW.pw (Ctx.Pw.killIn Γ bad hk) (real_pw (fun _ _ _ h he => h.real he) hpk hr.real) hr

/-- A scope end's prune: the borrows that reach what ended are dead, the rest stay realized. -/
theorem realW_prune {σ : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (hr : RealW p C σ Γ env w) : RealW p C σ Γ.prune env w := by
  have hpk := Ctx.Pw.pruneLe Γ
  exact RealW.pw (Ctx.Pw.weaker_prune Γ) (real_pw (fun _ _ _ h he => h.real he) hpk hr.real) hr

/-! ## Capability instances as capabilities (W₄ unit entry)

A capability instance's entry records its signature and what step 5's borrow rules read of it.
The realization (`EntryReal`), `Ctx.capSig`, and so `TgtOf` and `SusOK`, read only the signature:
for them a context means what it means with each instance replaced by the capability at its
signature (`Ctx.asCap`), as a program without handler state binds it. -/

/-- A capability instance as the capability at its signature. -/
def Entry.asCap : Entry → Entry
  | .inst ie => .cap ie.sig
  | e => e

/-- Every capability instance of `Γ` as its capability. -/
def Ctx.asCap (Γ : Ctx) : Ctx := Γ.map fun ye => (ye.1, Entry.asCap ye.2)

@[simp] theorem Ctx.asCap_nil : Ctx.asCap [] = [] := rfl

@[simp] theorem Ctx.asCap_cons (y : String) (e : Entry) (Γ : Ctx) :
    Ctx.asCap ((y, e) :: Γ) = (y, Entry.asCap e) :: Ctx.asCap Γ := rfl

theorem Ctx.asCap_append (Γ Δ : Ctx) : Ctx.asCap (Γ ++ Δ) = Ctx.asCap Γ ++ Ctx.asCap Δ :=
  List.map_append ..

theorem entryReal_asCap {σ : Store} (e : Entry) (b : Bind) :
    EntryReal p C σ (Entry.asCap e) b ↔ EntryReal p C σ e b := by
  cases e <;> cases b <;> exact Iff.rfl

theorem real_asCap {σ : Store} : ∀ {Γ : Ctx} {env : Env},
    Real p C σ (Ctx.asCap Γ) env ↔ Real p C σ Γ env
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | (x, e) :: Γ, (y, b) :: env => by
    rw [Ctx.asCap_cons]
    simp only [Real]
    rw [entryReal_asCap, real_asCap]

theorem Ctx.find_asCap : ∀ (Γ : Ctx) (x : String),
    (Ctx.asCap Γ).find x = (Γ.find x).map Entry.asCap
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    rw [Ctx.asCap_cons]
    by_cases hy : (y == x) = true
    · simp [Ctx.find, hy]
    · simp only [Ctx.find, hy, Bool.false_eq_true, ite_false]
      exact Ctx.find_asCap Γ x

theorem Ctx.capSig_asCap (Γ : Ctx) (x : String) :
    Ctx.capSig (Ctx.asCap Γ) x = Ctx.capSig Γ x := by
  unfold Ctx.capSig
  rw [Ctx.find_asCap]
  cases hf : Γ.find x with
  | none => rfl
  | some e => cases e <;> rfl

theorem Ctx.NoRef.asCap_iff {Γ : Ctx} : Ctx.NoRef (Ctx.asCap Γ) ↔ Ctx.NoRef Γ := by
  constructor
  · intro h ye hm
    obtain ⟨y, e⟩ := ye
    have := h (y, Entry.asCap e) (List.mem_map.mpr ⟨_, hm, rfl⟩)
    revert this; cases e <;> simp [Entry.asCap, Entry.noRef]
  · intro h ye hm
    obtain ⟨⟨y, e⟩, hm', rfl⟩ := List.mem_map.mp hm
    have := h _ hm'
    revert this; cases e <;> simp [Entry.asCap, Entry.noRef]

theorem FinAll.asCap_iff {P : Nat → Prop} : ∀ {Γ : Ctx} {env : Env},
    FinAll P (Ctx.asCap Γ) env ↔ FinAll P Γ env
  | [], _ => ⟨fun _ => FinAll.nil_left, fun _ => FinAll.nil_left⟩
  | _ :: _, [] => ⟨fun _ => FinAll.nil_right, fun _ => FinAll.nil_right⟩
  | (x, e) :: Γ, (y, b) :: env => by
    rw [Ctx.asCap_cons, FinAll.cons_iff, FinAll.cons_iff, FinAll.asCap_iff]
    have : ∀ h fs, Entry.asCap e = .selfS h (some fs) ↔ e = .selfS h (some fs) := by
      intro h fs; cases e <;> simp [Entry.asCap]
    simp only [this]

theorem FinBound.asCap_iff {n : Nat} {Γ : Ctx} {env : Env} :
    FinBound (Ctx.asCap Γ) env n ↔ FinBound Γ env n := FinAll.asCap_iff

theorem FinOK.asCap_iff {n : Nat} {k : List Frame} {Γ : Ctx} {env : Env} :
    FinOK (Ctx.asCap Γ) env n k ↔ FinOK Γ env n k :=
  ⟨fun h => ⟨FinAll.asCap_iff.mp h.1, FinAll.asCap_iff.mp h.2⟩,
    fun h => ⟨FinAll.asCap_iff.mpr h.1, FinAll.asCap_iff.mpr h.2⟩⟩

theorem Entry.GLe.asCap {a b : Entry} (h : Entry.GLe p a b) :
    Entry.GLe p (Entry.asCap a) (Entry.asCap b) := by
  cases a <;> cases b <;> simp_all [Entry.GLe, Entry.asCap]

theorem Ctx.GLe.asCap : ∀ {Γ Δ : Ctx}, Ctx.GLe p Γ Δ → Ctx.GLe p (Ctx.asCap Γ) (Ctx.asCap Δ)
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1, h2.asCap, Ctx.GLe.asCap h3⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem Entry.free_asCap (e : Entry) : (Entry.asCap e).free p = e.free p := by cases e <;> rfl

theorem Entry.guarded_asCap (e : Entry) : (Entry.asCap e).guarded p = e.guarded p := by
  cases e <;> rfl

theorem Ctx.mdFree_asCap : ∀ Γ : Ctx, (Ctx.asCap Γ).mdFree p = Γ.mdFree p
  | [] => rfl
  | (y, e) :: Γ => by
    have ih := Ctx.mdFree_asCap Γ
    simp only [Ctx.mdFree] at ih
    simp only [Ctx.asCap_cons, Ctx.mdFree, List.all_cons, Entry.free_asCap, ih]

theorem Ctx.abortFree_asCap : ∀ Γ : Ctx, (Ctx.asCap Γ).abortFree p = Γ.abortFree p
  | [] => rfl
  | (y, e) :: Γ => by
    have ih := Ctx.abortFree_asCap Γ
    simp only [Ctx.abortFree] at ih
    simp only [Ctx.asCap_cons, Ctx.abortFree, List.all_cons, Entry.guarded_asCap, ih]

theorem Ctx.abortFreeTo_asCap (n : String) :
    ∀ Γ : Ctx, (Ctx.asCap Γ).abortFreeTo p n = Γ.abortFreeTo p n
  | [] => rfl
  | (y, e) :: Γ => by
    simp only [Ctx.asCap_cons, Ctx.abortFreeTo, Entry.guarded_asCap, Ctx.abortFreeTo_asCap n Γ]

theorem susOK_asCap {σ : Store} {Γ : Ctx} {env : Env} {k : List Frame} :
    SusOK σ (Ctx.asCap Γ) env k ↔ SusOK σ Γ env k := by
  unfold SusOK; simp only [Ctx.capSig_asCap]

theorem tgtOf_asCap {σ : Store} {Γ : Ctx} {env : Env} {n : String} {O : List String} {t : Nat} :
    TgtOf σ (Ctx.asCap Γ) env n O t ↔ TgtOf σ Γ env n O t := by
  unfold TgtOf; simp only [Ctx.capSig_asCap]

theorem Ctx.ent_asCap (Γ : Ctx) (n : Nat) : (Ctx.asCap Γ).ent n = (Γ.ent n).map Entry.asCap := by
  unfold Ctx.ent Ctx.asCap
  rw [← List.map_reverse, List.getElem?_map]
  cases Γ.reverse[n]? <;> rfl

/-- A unit's entry context, realized as its capabilities (`Ctx.asCap`), without borrow locals and
owning its copy locals, whose capabilities enter no clause `self` of it, is realized with origins
where its capability instances reach a borrowing `finally`'s `self` they may enter (`FinReach`,
of the context itself: `Ctx.asCap` has no capability instance), and their reach and results are
their instances' (`InstReach`, `InstRes`). -/
theorem RealW.of_noRefAsCap {σ : Store} {Γ : Ctx} {env : Env} {w : Nat}
    (hr : Real p C σ (Ctx.asCap Γ) env) (hw : Ctx.NoRef (Ctx.asCap Γ))
    (hco : Ctx.CopyOwned p (Ctx.asCap Γ)) (hfree : SelfFree σ (Ctx.asCap Γ) env)
    (hfin : FinReach p σ Γ env) (hreach : InstReach σ Γ env) (hres : InstRes σ Γ env)
    (hci : CapsInst p Γ env) (hcov : Cover p σ Γ env) (hsu : Ctx.SelfU Γ)
    (hpres : PresEnv p σ Γ env) : RealW p C σ Γ env w :=
  RealW.of_noRef (real_asCap.mp hr) (Ctx.NoRef.asCap_iff.mp hw)
    (fun y t hm => hco y t (by
      simpa [Ctx.asCap, Entry.asCap] using
        List.mem_map_of_mem (f := fun ye : String × Entry => (ye.1, Entry.asCap ye.2)) hm))
    (fun m hn i he hb => hfree m hn i (by rw [Ctx.ent_asCap, he]; rfl) hb) hfin hreach hres hci hcov
    hsu hpres

/-- Capability parameters as `check₂` binds them are the capabilities at their signatures. -/
theorem capsCtxW_asCap (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs : List Sig) : Ctx.asCap (capsCtxW p L M cps sigs) = capsCtx cps sigs := by
  unfold capsCtxW capsCtx Ctx.asCap
  split
  · rw [List.map_reverse, List.map_map, List.map_reverse]
    congr 1
    refine Eq.trans ?_ (congrArg (List.map _) (List.zipIdx_map_fst 0 (cps.zip sigs)))
    rw [List.map_map]
    rfl
  · rw [List.map_map]
    rfl

theorem fnCtxW_asCap {fd : FnDecl} (hp : ∀ q ∈ fd.params, isRefTy q.ty = false) :
    Ctx.asCap (fnCtxW p C fd) = fnCtx p C fd := by
  unfold fnCtxW fnCtx
  rw [Ctx.asCap_append, capsCtxW_asCap, paramsCtx_eq hp]
  congr 1
  unfold Ctx.asCap
  rw [List.map_map]
  rfl

theorem clauseCtxW_asCap {h : HandlerDecl} {sigs : List Sig} {cl : Clause} (hf : h.fields = [])
    (hp : ∀ q ∈ cl.params, isRefTy q.ty = false) :
    Ctx.asCap (clauseCtxW p C h sigs cl) = clauseCtx p h sigs cl := by
  have hb : Ctx.asCap (paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
      ("self", selfE p h false) ::
        capsCtxW p (((findCert C h.name sigs).map (·.loans)).getD [])
          (((findCert C h.name sigs).map (·.modes)).getD []) h.caps sigs) =
      cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
        ("self", Entry.other) :: capsCtx h.caps sigs := by
    rw [Ctx.asCap_append, Ctx.asCap_cons, capsCtxW_asCap, paramsCtx_eq hp, selfE_eq hf]
    congr 1
    unfold Ctx.asCap
    rw [List.map_map]
    rfl
  unfold clauseCtxW clauseCtx
  simp only
  cases cl.cont with
  | none => exact hb
  | some k =>
    cases findOp p h.effect cl.op with
    | none => exact hb
    | some od =>
      simp only
      split
      · rw [Ctx.asCap_cons, hb]; rfl
      · exact hb

theorem finCtxW_asCap {h : HandlerDecl} {sigs : List Sig} (hf : h.fields = []) :
    Ctx.asCap (finCtxW p C h sigs) = finCtx p h sigs := by
  unfold finCtxW finCtx
  simp only
  rw [Ctx.asCap_append, Ctx.asCap_cons, capsCtxW_asCap, selfE_eq hf]
  congr 1
  cases h.finallyCap with
  | none => rfl
  | some c => split <;> rfl

/-! ### The kill at a use and the entry cover (5b-fin, decision W4m-1)

A use that may enter the instance of a borrowing exclusive `finally`'s `self` kills the borrows
of its state (`Ctx.use`, `KillAt`); `FinReach` says every capability that may enter that instance
reaches the `self`'s level, so the activation the use starts avoids the borrows left alive
(`avoid_of_kill`). -/

/-- What a kill (`Ctx.killIn Δ bad`) does to an entry: a borrow local it leaves alive reaches no
bad node through `Δ`, and every other entry stays. -/
def Entry.KillRel (Δ : Ctx) (bad : Node → Bool) (a b : Entry) : Prop :=
  (∀ r, b = .ref r → Node.stale ∉ r.os → a = .ref r ∧ (Δ.reach r.os).any bad = false) ∧
  (∀ e, (∀ r, b ≠ .ref r) → b = e → a = e)

theorem Ctx.Pw.killRel (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.Pw (Entry.KillRel Δ bad) Γ Γ'
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨rfl, ⟨fun r' hr' hs => ?_, fun e hb _ => absurd rfl (hb r.kill)⟩,
            Ctx.Pw.killRel Δ bad hR⟩
          cases hr'; exact absurd (by simp [RefE.kill]) hs
      · next hc =>
        obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨rfl, ⟨fun r' hr' _ => ?_, fun e hb _ => absurd rfl (hb r)⟩, Ctx.Pw.killRel Δ bad hR⟩
        cases hr'; exact ⟨rfl, by simpa using hc⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, ⟨fun r' hr' => (nomatch hr'), fun _ _ he => he⟩, Ctx.Pw.killRel Δ bad hR⟩

theorem Ctx.Pw.killRel_entered {Δ Γ Γ' : Ctx} {bad : Node → Bool}
    (h : Ctx.Pw (Entry.KillRel Δ bad) Γ Γ') {ls : List Nat} {m : Nat} (hm : m ∈ Γ'.entered ls) :
    m ∈ Γ.entered ls := by
  simp only [Ctx.entered, List.mem_append, List.mem_flatMap] at hm ⊢
  rcases hm with hm | ⟨l, hl, hm⟩
  · exact .inl hm
  · refine .inr ⟨l, hl, ?_⟩
    split at hm
    · next ie he =>
      obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
      rw [hab.2 _ (fun r hr => by cases hr) rfl] at ha
      simp only [ha]; exact hm
    · simp at hm

theorem Ctx.Pw.killRel_excl {Δ Γ Γ' : Ctx} {bad : Node → Bool}
    (h : Ctx.Pw (Entry.KillRel Δ bad) Γ Γ') {m : Nat} (hx : Γ'.excl p m = true) :
    Γ.excl p m = true := by
  unfold Ctx.excl at hx ⊢
  split at hx
  · next ie he =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
    rw [hab.2 _ (fun r hr => by cases hr) rfl] at ha
    simp only [ha]; exact hx
  · next hn own he =>
    obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
    rw [hab.2 _ (fun r hr => by cases hr) rfl] at ha
    simp only [ha]; exact hx
  · simp at hx

theorem Ctx.Pw.killRel_inst {Δ Γ Γ' : Ctx} {bad : Node → Bool}
    (h : Ctx.Pw (Entry.KillRel Δ bad) Γ Γ') {n : Nat} {ie : InstE}
    (he : Γ'.ent n = some (.inst ie)) : Γ.ent n = some (.inst ie) := by
  obtain ⟨a, ha, hab⟩ := (h.ent).2 _ he
  rw [hab.2 _ (fun r hr => by cases hr) rfl] at ha
  exact ha

/-- A kill leaves no level a use may enter that it might not enter before. -/
theorem Ctx.Pw.killRel_mayEnter {Δ Γ Γ' : Ctx} {bad : Node → Bool}
    (h : Ctx.Pw (Entry.KillRel Δ bad) Γ Γ') {ls : List Nat} {m : Nat}
    (hm : Γ'.mayEnter (Γ'.entered ls) m = true) : Γ.mayEnter (Γ.entered ls) m = true := by
  have hp : ∀ x, Γ'.param x = true → Γ.param x = true := fun x hx => by
    unfold Ctx.param at hx ⊢
    split at hx
    · next ie he => rw [h.killRel_inst he]; exact hx
    · cases hx
  have hk : ∀ x y, Γ'.param x = true → Γ'.keeps x y = Γ.keeps x y := fun x y hx => by
    unfold Ctx.param at hx
    unfold Ctx.keeps
    split at hx
    · next ie he => rw [h.killRel_inst he]
    · cases hx
  unfold Ctx.mayEnter at hm ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at hm ⊢
  rcases hm with hm | ⟨h1, a, ha, ⟨h2, h3⟩, h4⟩
  · exact .inl (h.killRel_entered hm)
  · exact .inr ⟨hp m h1, a, h.killRel_entered ha, ⟨h2, hp a h3⟩, by rw [← hk a m h3]; exact h4⟩

/-- A use entering the capabilities at levels `ls` kills, in the context it leaves, every borrow
of an exclusive level's state they reach (`Ctx.use`). -/
theorem killAt_use {Γ Γu : Ctx} {ls : List Nat} {hs : List Node}
    (h : Γ.use p (Γ.entered ls) hs = some Γu) : KillAt p Γu ls := by
  unfold Ctx.use at h
  split at h
  · contradiction
  have hpw := Ctx.Pw.killRel Γ _ h
  intro n r m hn hs' hm hx
  obtain ⟨a, -, hab⟩ := (hpw.ent).2 _ hn
  obtain ⟨-, hbad⟩ := hab.1 r rfl hs'
  have hx' := hpw.killRel_excl hx
  cases hE : Γu.mayEnter (Γu.entered ls) m
  · rfl
  have hE' := hpw.killRel_mayEnter hE
  have hhit : Γ.hit p (Γ.entered ls) (.state m) = true := by
    simp [Ctx.hit, hx', hE']
  rw [List.any_eq_false] at hbad
  exact absurd hhit (by simpa using hbad _ (Ctx.reachF_self Γ Γ.length r.os hm))

/-- A use passed `Ctx.reentryOk`: in the context it leaves, each `finally` `self` at a level it
enters owns the fields its handler's clauses name (step 6d). -/
theorem finOwned_use {Γ Γu : Ctx} {ls : List Nat} {hs : List Node}
    (h : Γ.use p (Γ.entered ls) hs = some Γu) (hle : Ctx.Le p Γ Γu) :
    FinOwned p Γu (Γu.entered ls) := by
  have hr : Ctx.reentryOk p Γ (Γ.entered ls) = true := by
    cases hre : Ctx.reentryOk p Γ (Γ.entered ls)
    · simp [Ctx.use, hre] at h
    · rfl
  have hk : ∀ n, Γu.keyAt n = Γ.keyAt n :=
    Ctx.Pw.keyAt (Ctx.Pw.of_le hle) (fun _ _ h => Entry.Le.key h)
  rw [Ctx.entered_of_key (fun n _ => hk n)]
  intro k hn fs he hkE hd hf cl hcl f hfc
  have hpw : Ctx.Pw (Entry.KillRel Γ (Γ.hit p (Γ.entered ls))) Γ Γu := by
    unfold Ctx.use at h
    split at h
    · contradiction
    exact Ctx.Pw.killRel Γ _ h
  obtain ⟨a, ha, hab⟩ := (hpw.ent).2 _ he
  obtain rfl := hab.2 _ (fun r hr => by cases hr) rfl
  exact finOwned_of_reentryOk hr k _ fs ha hkE hd hf cl hcl f hfc

/-- A use entering only a capability that is no instance entry enters no `finally` `self`. -/
theorem finOwned_cap {Γ : Ctx} {l : Nat} {s : Sig} (he : Γ.ent l = some (.cap s)) :
    FinOwned p Γ (Γ.entered [l]) := by
  intro k hn fs hk hkE
  simp [Ctx.entered, he] at hkE
  subst hkE
  rw [he] at hk; cases hk

/-- `KillAt` of more levels kills what fewer reach. -/
theorem KillAt.sub {Γ : Ctx} {ls ls' : List Nat} (h : KillAt p Γ ls) (hs : ls' ⊆ ls) :
    KillAt p Γ ls' := fun n r m hn hst hm hx => by
  cases hE : Γ.mayEnter (Γ.entered ls') m
  · rfl
  have := Ctx.mayEnter_mono (E' := Γ.entered ls) (fun a ha => by
    simp only [Ctx.entered, List.mem_append, List.mem_flatMap] at ha ⊢
    exact ha.imp (fun h => hs h) fun ⟨l, hl, h⟩ => ⟨l, hs hl, h⟩) hE
  rw [h n r m hn hst hm hx] at this; cases this

/-- `Avoid` survives a weaker context (`Entry.Weaker`: a borrow local stays one, and is live only
if it was). -/
theorem Avoid.pw {σ : Store} {Γ Δ : Ctx} {env : Env} {E : Nat → Prop}
    (h : Ctx.Pw (Entry.Weaker p) Γ Δ) (ha : Avoid σ Γ env E) : Avoid σ Δ env E := by
  intro n r' c cell i f ep wr hn hl hce hcell hv hx hE
  obtain ⟨a, ha', hab⟩ := (h.ent).2 _ hn
  obtain ⟨r, rfl⟩ := hab.2.1 r' rfl
  obtain ⟨r'', he, -, hle, -⟩ := hab.1 r rfl
  cases he
  have hsub : r.os ⊆ r'.os := by
    rcases hle with hle | hle
    · exact fun _ hx => hle _ hx
    · exact absurd hle hl.1
  exact ha n r c cell i f ep ha'
    ⟨fun hs => hl.1 (hsub hs), fun o ho' m hm => by rw [h.length]; exact hl.2 o (hsub ho') m hm⟩
    hce hcell hv hx hE

/-- `Avoid` in another store that keeps the environment's cells, of a set within the old one. -/
theorem Avoid.store {σ σ' : Store} {Γ : Ctx} {env : Env} {E E' : Nat → Prop}
    (hc : ∀ c ∈ cellsOf env, σ'.cells[c]? = σ.cells[c]?)
    (hE : ∀ i, Excl σ' i → E' i → Excl σ i ∧ E i) (h : Avoid σ Γ env E) : Avoid σ' Γ env E' :=
  fun n r c cell i f ep _ hn hl hce hcell hv hx he => by
    rw [hc c (envAt_cell_mem hce)] at hcell
    obtain ⟨hx0, he0⟩ := hE i hx he
    exact h n r c cell i f ep hn hl hce hcell hv hx0 he0

/-- A `self` bound to an exclusive instance is an exclusive handler's. -/
theorem real_self_excl {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {m i : Nat}
    {hn : String} {own : Option (List (String × Bool))} (he : Γ.ent m = some (.selfS hn own))
    (hb : envAt env m = some (.selfInst i)) (hx : Excl σ i) : handlerShared p hn = false := by
  obtain ⟨inst, hd, caps, h1, h2, -, h3⟩ := real_self hr he hb
  obtain ⟨inst', hd', caps', h1', h2', h3'⟩ := hx
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  simp [handlerShared, h3, h3']

/-- The entry cover (5b-fin, 5c-op-c-excl): no live borrow local of `Γ` holds exclusive state
that the capability at level `l`, instance `c`, may enter, once a use of it killed what it reaches
(`KillAt`). A clause's `self` no capability enters (`SelfFree`); a non-borrowing exclusive
`finally`'s state is never borrowed (`ValRooted`); a borrowing one's own instance is entered only
through a capability instance reaching its level (`FinReach`), whose state the borrow names; and
an instance a level's state stands for is invalidated by the use (`Cover`). -/
theorem avoid_of_kill {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    {l c : Nat} (hl : envAt env l = some (.cap c)) (hk : KillAt p Γ [l]) :
    Avoid σ Γ env (Enters σ c) := by
  intro n r cc cell i f ep wr hn hlive hce hcell hv hx hen
  obtain ⟨u, hu⟩ := real_ent_ref hr.real hn
  rcases hr.rooted.fieldP hn hce hcell hv hu hlive with
    ⟨m, hn', own, he, hb, hst, hcase⟩ | ⟨m, hst, hsr, hfo, hor⟩
  rotate_left
  · obtain ⟨hex, hmay⟩ := hr.rooted.cover.2 hor m i l c f u hsr hfo hx hl hen
    rw [hk n r m hn hlive.1 hst hex] at hmay; cases hmay
  have hsh := real_self_excl hr.real he hb hx
  cases own with
  | none => exact (hr.rooted.free m hn' i he hb l c hl).2 hen
  | some fs =>
    have hfb : finBorrows p hn' = true := by
      rcases hcase with h | h | h
      · rw [hsh] at h; cases h
      · cases h
      · exact h
    obtain ⟨ie, hie, hk'⟩ := hr.rooted.fin m hn' fs i l c he hsh hfb hb hl hen
    have hmE : m ∈ Γ.entered [l] := by simp [Ctx.entered, hie, hk']
    have hex : Γ.excl p m = true := by simp [Ctx.excl, he, hsh]
    have := hk n r m hn hlive.1 hst hex
    simp [Ctx.mayEnter, hmE] at this

/-- Where no borrowing `finally`'s `self` is bound (`SelfOK p Γc (! ·)`), the activation below a
boundary avoids what the one above may enter once that is within what its capabilities may enter
or newer than its instances (`nest`), and no live borrow local below holds exclusive state the one
above may enter through a level's state (`hroot`, the op-result roots): its other exclusive borrowed
state is a clause's `self`'s. -/
theorem avoid_core {σ : Store} {Γc : Ctx} {envc : Env} {wc nl : Nat} {E : Nat → Prop}
    (hr : RealW p C σ Γc envc wc) (hso : SelfOK p Γc (! ·))
    (hroot : ∀ n r m j f u, Γc.ent n = some (.ref r) → Node.stale ∉ r.os → Node.state m ∈ r.os →
      StRoot σ Γc envc m j → FieldOf p σ j f u → Excl σ j → E j → W4.opRetRef p = true → False)
    (hn : ∀ j, E j → CapEnters σ envc j ∨ (nl ≤ j ∧ SelfLt envc j)) : Avoid σ Γc envc E := by
  intro n r cc cell i f ep wr hn' hlive hce hcell hv hx hE
  obtain ⟨u, hu⟩ := real_ent_ref hr.real hn'
  rcases hr.rooted.fieldP hn' hce hcell hv hu hlive with
    ⟨m, hm, own, he, hb, -, hcase⟩ | ⟨m, hst, hsr, hfo, hor⟩
  rotate_left
  · exact hroot n r m i f u hn' hlive.1 hst hsr hfo hx hE hor
  have hsh := real_self_excl hr.real he hb hx
  cases own with
  | none =>
    rcases hn i hE with ⟨l, c, h1, h2⟩ | ⟨-, h2⟩
    · exact (hr.rooted.free m hm i he hb l c h1).2 h2
    · exact absurd (h2.at hb) (Nat.lt_irrefl _)
  | some fs =>
    obtain ⟨y, hy⟩ := Ctx.ent_mem he
    have := hso y hm fs hy hsh
    rcases hcase with h | h | h
    · rw [hsh] at h; cases h
    · cases h
    · rw [h] at this; cases this

/-- The same of a value in flight of origins `os`. -/
theorem valAvoid_core {σ : Store} {Γc : Ctx} {envc : Env} {wc nl : Nat} {E : Nat → Prop}
    {v : Value} {t : Ty} {os : List Node} (hr : RealW p C σ Γc envc wc)
    (hv : ValW p σ Γc envc wc v t os) (hso : SelfOK p Γc (! ·))
    (hroot : ∀ m j f u, Node.state m ∈ os → StRoot σ Γc envc m j → FieldOf p σ j f u →
      Excl σ j → E j → W4.opRetRef p = true → False)
    (hn : ∀ j, E j → CapEnters σ envc j ∨ (nl ≤ j ∧ SelfLt envc j)) : ValAvoid σ Γc v os E := by
  intro i f ep wr hvl hlive hx hE
  obtain ⟨u, hu⟩ : ∃ u, t = .ref u := by
    rcases hvl with h | ⟨x, j, h⟩ <;> exact hv.ref_ty h hlive (by simp)
  rcases valRooted_fieldP hv.rooted hvl hu hlive with ⟨m, hm, own, he, hb, -, hcase⟩ |
    ⟨m, hst, hsr, hfo, hor⟩
  rotate_left
  · exact hroot m i f u hst hsr hfo hx hE hor
  have hsh := real_self_excl hr.real he hb hx
  cases own with
  | none =>
    rcases hn i hE with ⟨l, c, h1, h2⟩ | ⟨-, h2⟩
    · exact (hr.rooted.free m hm i he hb l c h1).2 h2
    · exact absurd (h2.at hb) (Nat.lt_irrefl _)
  | some fs =>
    obtain ⟨y, hy⟩ := Ctx.ent_mem he
    have := hso y hm fs hy hsh
    rcases hcase with h | h | h
    · rw [hsh] at h; cases h
    · cases h
    · rw [h] at this; cases this

/-- In a program with a `raise` clause no op result borrows exclusive handler state
(`frag_exclRoot`): at a `raise` clause's boundary the activation below avoids what the one above
may enter by `nest` alone. -/
theorem avoid_of_nest {σ : Store} {Γc : Ctx} {envc : Env} {wc nl : Nat} {E : Nat → Prop}
    (hr : RealW p C σ Γc envc wc) (hso : SelfOK p Γc (! ·)) (hf : Frag p)
    (hxk : W4.hasRaise p = true)
    (hn : ∀ j, E j → CapEnters σ envc j ∨ (nl ≤ j ∧ SelfLt envc j)) : Avoid σ Γc envc E :=
  avoid_core hr hso (fun _ _ _ _ _ _ _ _ _ _ hfo hx _ hor => by
    rw [frag_exclRoot hf hor hfo hx] at hxk; cases hxk) hn

/-- An exclusive state a level's state stands for that `finally` of instance `i` may enter is one a
capability `i` was installed with enters (`i` itself is newer than every instance below). -/
private theorem fin_root {σ : Store} {Γc : Ctx} {envc : Env} {nl i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hwn : WithNest σ nl i envc) {m j : Nat}
    (hs : StRoot σ Γc envc m j) (hE : Enters σ i j) : ∃ c ∈ caps, Enters σ c j := by
  cases hE with
  | refl =>
    exfalso
    obtain ⟨x, h1, h2⟩ := hs
    have hxi := hwn.2.1 m x h1
    rcases h2 with rfl | ⟨-, h2⟩
    · exact Nat.lt_irrefl _ hxi
    · exact absurd (enters_le h2) (Nat.not_le.mpr hxi)
  | cap h1 h2 h3 _ h5 =>
    rw [hi] at h1; cases h1
    rw [hk] at h2; simp only [InstKind.user.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    exact ⟨_, h3, h5⟩

/-- Above what `check₂` left after `finally`'s use (`FinCover`), the activation below the `finally`
of the `with`'s instance `i` avoids what `finally` may enter: a live borrow of exclusive state a
capability of `i` enters is one that use killed (`KillAt`, `Cover`), and `i` is newer than every
instance below (decision 684). -/
theorem avoid_of_fin {σ : Store} {Γc : Ctx} {envc : Env} {wc nl i : Nat} {os : List Node}
    {E : Nat → Prop} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    (hr : RealW p C σ Γc envc wc) (hso : SelfOK p Γc (! ·)) (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hfb : h.finBody.isSome = true)
    (hfc : FinCover p σ i Γc envc os) (hwn : WithNest σ nl i envc) (hE : ∀ j, E j → Enters σ i j) :
    Avoid σ Γc envc E := by
  obtain ⟨inst', h', caps', ce, h1, h2, -, -, -, hkill⟩ := hfc
  rw [hi] at h1; cases h1
  rw [hk] at h2; simp only [InstKind.user.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  refine avoid_core hr hso (fun n r m j f u hn hst hm hs hfo hx hj hor => ?_) fun j hj =>
    (hwn.2.2 j (hE j hj)).elim (fun h => by subst h; exact .inr ⟨hwn.1, hwn.2.1⟩) .inl
  obtain ⟨c, hc, hcj⟩ := fin_root hi hk hwn hs (hE j hj)
  obtain ⟨l, hl, hkl, -⟩ := hkill hfb c hc
  obtain ⟨hex, hmay⟩ := hr.rooted.cover.2 hor m j l c f u hs hfo hx hl hcj
  rw [hkl n r m hn hst hm hex] at hmay; cases hmay

/-- The same of the `with`'s value, of origins `os`, which `finally`'s use was handed. -/
theorem valAvoid_of_fin {σ : Store} {Γc : Ctx} {envc : Env} {wc nl i : Nat} {os : List Node}
    {E : Nat → Prop} {inst : Inst} {h : HandlerDecl} {caps : List Nat} {v : Value} {t : Ty}
    (hr : RealW p C σ Γc envc wc) (hv : ValW p σ Γc envc wc v t os) (hso : SelfOK p Γc (! ·))
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hfb : h.finBody.isSome = true) (hfc : FinCover p σ i Γc envc os) (hwn : WithNest σ nl i envc)
    (hE : ∀ j, E j → Enters σ i j) : ValAvoid σ Γc v os E := by
  obtain ⟨inst', h', caps', ce, h1, h2, -, -, -, hkill⟩ := hfc
  rw [hi] at h1; cases h1
  rw [hk] at h2; simp only [InstKind.user.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  refine valAvoid_core hr hv hso (fun m j f u hm hs hfo hx hj hor => ?_) fun j hj =>
    (hwn.2.2 j (hE j hj)).elim (fun h => by subst h; exact .inr ⟨hwn.1, hwn.2.1⟩) .inl
  obtain ⟨c, hc, hcj⟩ := fin_root hi hk hwn hs (hE j hj)
  obtain ⟨l, hl, -, hos⟩ := hkill hfb c hc
  obtain ⟨hex, hmay⟩ := hr.rooted.cover.2 hor m j l c f u hs hfo hx hl hcj
  rw [hos m hm hex] at hmay; cases hmay

/-- Field `f` of the instance bound to `self` at level `m`, which `match &self.f` names (step 6d), is
present: a `finally`'s, which still owns it (`SelfReal`) or tracks it not, a copy one (`FieldInv`);
a clause's, whose handler has no `finally` (`FieldInv`) or a clause of which names `f`
(`matchOk`'s `W4.finG`, `PresEnv`; decision 792). -/
theorem field_present {σ : Store} {Γ : Ctx} {env : Env} {m i : Nat} {hn f : String}
    {own : Option (List (String × Bool))} {inst : Inst} {hd : HandlerDecl} {caps : List Nat}
    {q : Param} (hc : CellRooted p σ Γ env) (hent : Γ.ent m = some (.selfS hn own))
    (hce : envAt env m = some (.selfInst i)) (hs : SelfReal p σ hn own i)
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user hd caps)
    (hfh : findHandler p hn = some hd) (hq : q ∈ hd.fields) (hqn : q.name = f)
    (hcopy : inst.active = true → ∀ q ∈ hd.fields, copyTy p q.ty = true →
      ∃ v, FieldAt inst q.name = some v)
    (hnf : inst.active = true → hd.finBody = none → ∀ q ∈ hd.fields,
      ∃ v, FieldAt inst q.name = some v)
    (howned : fieldOwned own f = true) (hok : matchOk p false (.selfField f) = true) :
    ∃ v, FieldAt inst f = some v := by
  obtain ⟨inst0, hd0, caps0, hi0, hk0, hf0, ha, hown, -⟩ := hs
  rw [hi] at hi0; cases hi0
  rw [hk] at hk0; cases hk0
  subst hqn
  cases own with
  | some fs =>
    obtain ⟨-, h2, -, h4⟩ := hown fs rfl
    simp only [fieldOwned, Option.bind_some] at howned
    cases hl : fs.lookup q.name with
    | none => exact hcopy ha q hq (h4 q hq hl)
    | some b =>
      cases b with
      | true => exact h2 q.name hl
      | false => rw [hl] at howned; cases howned
  | none =>
    have hmem : hd ∈ p.handlers := by
      unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
    rcases matchOk_spec hok with hC | ⟨f', hf', -, -, hfin⟩
    · simp [W4.mtL] at hC
    · cases hf'
      rcases hfin hd hmem with h0 | h0 | ⟨-, -, -, hcl⟩
      · rw [h0] at hq; cases hq
      · exact hnf ha h0 q hq
      · have hg : FinGuard p := fun hd' hm' =>
          (hfin hd' hm').imp id fun h => h.imp id fun h => ⟨h.2.1, h.2.2.1⟩
        exact hc.pres hg i m i (by simp [envInst, hce]) (.refl i)
          (fun ⟨k, hn', fs, hk', _⟩ => by
            obtain rfl := hc.selfU k m hn' hn (some fs) none hk' hent
            rw [hent] at hk'; cases hk')
          inst hd caps hi hk q hq (hcl (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- The fields a clause names of instance `x` stay present over a store change keeping `x`. -/
theorem ClausePres.mono {σ σ' : Store} (hi : InstsLe σ σ') {x : Nat} (hk : InstKeep p σ σ' x)
    (hx : x < σ.insts.length) (h : ClausePres p σ x) : ClausePres p σ' x := by
  intro inst' hd caps hx' hk' q hq hqn
  obtain ⟨inst, hi0⟩ : ∃ inst, σ.insts[x]? = some inst := ⟨_, List.getElem?_eq_getElem hx⟩
  obtain ⟨inst2, h2, hkind, -⟩ := hi x inst hi0
  rw [hx'] at h2; cases h2
  obtain ⟨v, hv⟩ := h inst hd caps hi0 (hkind.symm.trans hk') q hq hqn
  obtain ⟨inst3, h3, -, hf, -⟩ := hk inst hi0
  rw [hx'] at h3; cases h3
  exact hf q.name v hv

/-- What a capability at level `l` may enter has the fields its clauses name, after a use over
levels `ls` (with `l`) that passed `Ctx.reentryOk` (`FinOwned`): a `finally`'s own instance by its
ownership (`FinReach`: the use entered its level), any other by `PresEnv` (step 6d). -/
theorem clausePres_of_use {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    (hcopy : ∀ (x : Nat) inst hd caps, σ.insts[x]? = some inst → inst.kind = .user hd caps →
      inst.active = true → ∀ q ∈ hd.fields, copyTy p q.ty = true → ∃ v, FieldAt inst q.name = some v)
    (hg : FinGuard p) {ls : List Nat} {l c x : Nat} (hl : envAt env l = some (.cap c))
    (hls : l ∈ ls) (hown : FinOwned p Γ (Γ.entered ls)) (hen : Enters σ c x) :
    ClausePres p σ x := by
  by_cases hfs : FinSelfOf Γ env x
  · obtain ⟨k, hn, fs, hk, hkx⟩ := hfs
    obtain ⟨b, hb, her⟩ := real_ent hr.real hk
    rw [hkx] at hb; cases hb
    have hSR := her
    obtain ⟨inst, hd, caps, hi, hkd, hfh, ha, -, hlink⟩ := her
    have hmem : hd ∈ p.handlers := by
      unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
    rcases hg hd hmem with h0 | h0 | ⟨hsF, hbm⟩
    · intro inst' hd' caps' hi' hk' q hq _
      rw [hi] at hi'; cases hi'; rw [hkd] at hk'; cases hk'; rw [h0] at hq; cases hq
    · have := hlink rfl; rw [h0] at this; cases this
    · have hsh : handlerShared p hn = false := by simp [handlerShared, hfh, hsF]
      obtain ⟨ie, hie, hkr⟩ :=
        hr.rooted.fin k hn fs x l c hk hsh (finBorrows_of_finBm hfh hbm) hkx hl hen
      have hkE : k ∈ Γ.entered ls := by
        simp only [Ctx.entered, List.mem_append, List.mem_flatMap]
        exact .inr ⟨l, hls, by simp only [hie]; exact hkr⟩
      exact clausePres_of_owned hSR (fun inst hd caps hi hk ha => hcopy x inst hd caps hi hk ha)
        (hown k hn fs hk hkE)
  · exact hr.rooted.pres hg x l c (by simp [envInst, hl]) hen hfs

/-- What a capability of a `with` site may enter has the fields its clauses name: the site binds
no borrowing `finally`'s `self` (`SelfOK p Γ (! ·)`), so none of a handler with fields and a
`finally` (`FinGuard`), and `PresEnv` holds (step 6d). -/
theorem clausePres_withSite {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    (hso : SelfOK p Γ (! ·)) (hg : FinGuard p) {l c x : Nat} (hl : envAt env l = some (.cap c))
    (hen : Enters σ c x) : ClausePres p σ x := by
  by_cases hfs : FinSelfOf Γ env x
  · obtain ⟨k, hn, fs, hk, hkx⟩ := hfs
    obtain ⟨b, hb, her⟩ := real_ent hr.real hk
    rw [hkx] at hb; cases hb
    obtain ⟨inst, hd, caps, hi, hkd, hfh, ha, -, hlink⟩ := her
    have hmem : hd ∈ p.handlers := by
      unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
    rcases hg hd hmem with h0 | h0 | ⟨hsF, hbm⟩
    · intro inst' hd' caps' hi' hk' q hq _
      rw [hi] at hi'; cases hi'; rw [hkd] at hk'; cases hk'; rw [h0] at hq; cases hq
    · have := hlink rfl; rw [h0] at this; cases this
    · have hsh : handlerShared p hn = false := by simp [handlerShared, hfh, hsF]
      obtain ⟨y, hy⟩ := Ctx.ent_mem hk
      have := hso y hn fs hy hsh
      rw [finBorrows_of_finBm hfh hbm] at this; cases this
  · exact hr.rooted.pres hg x l c (by simp [envInst, hl]) hen hfs

theorem findCert_spec {hn : String} {sigs : List Sig} {ce : HCert}
    (h : findCert C hn sigs = some ce) : ce ∈ C.handlers ∧ ce.handler = hn ∧ ce.sigs = sigs := by
  unfold findCert at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  exact ⟨h1, h2.1, h2.2⟩

end KW.Soundness
