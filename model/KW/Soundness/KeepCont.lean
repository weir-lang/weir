/-
Lemma A of W₃'s soundness: `chk` never lets step 4's W₄ code (`W4.exprInW4b`), or a tail of a
suspending clause body (`W4.tailInW4b`), consume an owned local of continuation type. Every abort
record it produces, and (for non-tail code) its output context, still holds that local owned at
the same position, counted from the bottom of the context. At a `linear`/`once` clause's entry,
an abort out of its body would then owe the continuation.
-/
module

public import KW.Soundness.Static

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-- `Γ` holds, `n` entries above its bottom, the owned local `x` of type `t`. -/
def OwnsAt (Γ : Ctx) (n : Nat) (x : String) (t : Ty) : Prop :=
  ∃ A B, Γ = A ++ (x, Entry.loc t true) :: B ∧ B.length = n

/-! ## Entries at a position from the bottom -/

/-- `Γ` holds, `n` entries above its bottom, the entry `e` named `y`. -/
def EntAt (Γ : Ctx) (n : Nat) (y : String) (e : Entry) : Prop :=
  ∃ A B, Γ = A ++ (y, e) :: B ∧ B.length = n

theorem EntAt.lt {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e) :
    n < Γ.length := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp; omega

theorem EntAt.cons {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (a : String × Entry)
    (h : EntAt Γ n y e) : EntAt (a :: Γ) n y e := by
  obtain ⟨A, B, rfl, hB⟩ := h
  exact ⟨a :: A, B, rfl, hB⟩

theorem EntAt.append {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (M : Ctx)
    (h : EntAt Γ n y e) : EntAt (M ++ Γ) n y e := by
  obtain ⟨A, B, rfl, hB⟩ := h
  exact ⟨M ++ A, B, by simp, hB⟩

theorem EntAt.drop {Γ : Ctx} {n k : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e)
    (hk : n + k < Γ.length) : EntAt (Γ.drop k) n y e := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  simp only [List.length_append, List.length_cons] at hk
  exact ⟨A.drop k, B, List.drop_append_of_le_length (by omega), rfl⟩

theorem EntAt.tail {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e)
    (hk : n + 1 < Γ.length) : EntAt Γ.tail n y e := by
  rw [← List.drop_one]; exact h.drop hk

theorem EntAt.of_cons {a : String × Entry} {Γ : Ctx} {n : Nat} {y : String} {e : Entry}
    (h : EntAt (a :: Γ) n y e) (hn : n < Γ.length) : EntAt Γ n y e := by
  simpa using h.drop (k := 1) (by simp; omega)

theorem EntAt.unique {Γ : Ctx} {n : Nat} {y y' : String} {e e' : Entry} (h : EntAt Γ n y e)
    (h' : EntAt Γ n y' e') : y = y' ∧ e = e' := by
  obtain ⟨A, B, rfl, hB⟩ := h
  obtain ⟨A', B', he, hB'⟩ := h'
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hl
  obtain ⟨-, h2⟩ := List.append_inj he (by omega)
  simp only [List.cons.injEq, Prod.mk.injEq] at h2
  exact h2.1

theorem Ctx.Le.length : ∀ {Γ Δ : Ctx}, Ctx.Le p Γ Δ → Γ.length = Δ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [Ctx.Le.length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- A context below one holding an entry holds one below it at the same position. -/
theorem EntAt.gle {Δ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Δ n y e) :
    ∀ {Γ : Ctx}, Ctx.GLe p Γ Δ → ∃ e', EntAt Γ n y e' ∧ Entry.GLe p e' e := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A with
  | nil =>
    intro Γ hg
    match Γ, hg with
    | (z, a) :: Γ', ⟨hz, ha, hg'⟩ =>
      subst hz
      exact ⟨a, ⟨[], Γ', rfl, Ctx.GLe.length hg'⟩, ha⟩
  | cons d A ih =>
    intro Γ hg
    match Γ, hg with
    | g :: Γ', ⟨_, _, hg'⟩ =>
      obtain ⟨e', h1, h2⟩ := ih hg'
      exact ⟨e', h1.cons g, h2⟩

theorem Entry.GLe.held {e : Entry} {t : Ty} (h : Entry.GLe p e (.held t)) : e = .held t := by
  cases e <;> simp_all [Entry.GLe]

/-- Joining two contexts that hold entries at a position holds their join there. -/
theorem EntAt.join {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e) :
    ∀ {Δ J : Ctx} {e' e'' : Entry}, Ctx.join p Γ Δ = some J → EntAt Δ n y e' →
      Entry.join p e e' = some e'' → EntAt J n y e'' := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A with
  | nil =>
    intro Δ J e' e'' hj hd he
    have hl := Ctx.join_le hj
    match Δ, hj, hd with
    | (z, b) :: Δ', hj, hd =>
      have h1 := Ctx.Le.length hl.1
      have h2 := Ctx.Le.length hl.2
      simp only [List.nil_append, List.length_cons] at h1 h2
      have h0 : EntAt ((z, b) :: Δ') B.length z b := ⟨[], Δ', rfl, by omega⟩
      have hzb := EntAt.unique h0 hd
      obtain ⟨rfl, rfl⟩ := hzb
      simp only [List.nil_append, Ctx.join, beq_self_eq_true, ↓reduceIte, he] at hj
      cases hr : Ctx.join p B Δ' with
      | none => simp [hr] at hj
      | some r =>
        simp only [hr, Option.some.injEq] at hj
        subst hj
        exact ⟨[], r, rfl, (Ctx.Le.length (Ctx.join_le hr).1).symm⟩
  | cons d A ih =>
    intro Δ J e' e'' hj hd he
    have hl := Ctx.join_le hj
    match Δ, hj, hd with
    | b :: Δ', hj, hd =>
      obtain ⟨d1, d2⟩ := d
      obtain ⟨b1, b2⟩ := b
      simp only [List.cons_append, Ctx.join] at hj
      split at hj
      · split at hj
        · rename_i e2 r _ hr
          cases hj
          have hlt : B.length < Δ'.length := by
            have h1 := Ctx.Le.length (Ctx.join_le hr).1
            have h2 := Ctx.Le.length (Ctx.join_le hr).2
            simp only [List.length_append, List.length_cons] at h1
            omega
          exact (ih hr (hd.of_cons hlt) he).cons _
        · contradiction
      · contradiction

theorem EntAt.joinAll {n : Nat} {y : String} {e : Entry} (he : Entry.join p e e = some e) :
    ∀ {Γ J : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J → EntAt Γ n y e →
      (∀ L ∈ Ls, EntAt L n y e) → EntAt J n y e
  | Γ, J, [], h, hΓ, _ => by
    simp only [KW.W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, J, L :: Ls, h, hΓ, hL => by
    simp only [KW.W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact EntAt.joinAll he h (hΓ.join hJ' (hL L (by simp)) he)
        (fun L' hL' => hL L' (by simp [hL']))
    · contradiction

theorem Ctx.disown_length : ∀ (Γ : Ctx) (z : String), (Γ.disown z).length = Γ.length
  | [], _ => rfl
  | (y, e) :: Γ, z => by
    simp only [Ctx.disown]; split <;> simp [Ctx.disown_length Γ z]

/-- Disowning a name keeps an entry that is not what the name finds. -/
theorem EntAt.disown {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e)
    (z : String) (hf : Γ.find z ≠ some e) : EntAt (Γ.disown z) n y e := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A with
  | nil =>
    simp only [List.nil_append, Ctx.find, Ctx.disown] at hf ⊢
    by_cases hyz : (y == z) = true
    · simp [hyz] at hf
    · rw [ite_eq_right hyz]; exact ⟨[], _, rfl, Ctx.disown_length B z⟩
  | cons d A ih =>
    obtain ⟨d1, d2⟩ := d
    simp only [List.cons_append, Ctx.find, Ctx.disown] at hf ⊢
    split
    · exact ⟨(d1, d2.disown) :: A, B, rfl, rfl⟩
    · rename_i hne
      rw [ite_eq_right hne] at hf
      exact (ih hf).cons _

theorem Ctx.restore_length : ∀ (Γ Δ : Ctx), (Ctx.restore Γ Δ).length = Γ.length
  | [], Δ => by cases Δ <;> rfl
  | _ :: _, [] => rfl
  | (_, _) :: Γ, (_, _) :: Δ => by simp [Ctx.restore, Ctx.restore_length Γ Δ]

theorem EntAt.restore {Γ : Ctx} {n : Nat} {y : String} {a : Entry} (h : EntAt Γ n y a) :
    ∀ {Δ : Ctx} {z : String} {b : Entry}, EntAt Δ n z b → Γ.length = Δ.length →
      EntAt (Ctx.restore Γ Δ) n y (a.restore b) := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A with
  | nil =>
    intro Δ z b hd hl
    match Δ, hd, hl with
    | (z', b') :: Δ', hd, hl =>
      simp only [List.nil_append, List.length_cons, Nat.add_right_cancel_iff] at hl
      have h0 : EntAt ((z', b') :: Δ') B.length z' b' := ⟨[], Δ', rfl, hl.symm⟩
      obtain ⟨-, rfl⟩ := EntAt.unique h0 hd
      show EntAt ((y, a.restore b') :: Ctx.restore B Δ') _ _ _
      exact ⟨[], _, rfl, Ctx.restore_length _ _⟩
  | cons d A ih =>
    intro Δ z b hd hl
    match Δ, hd, hl with
    | (z', b') :: Δ', hd, hl =>
      obtain ⟨d1, d2⟩ := d
      simp only [List.cons_append, List.length_cons, Nat.add_right_cancel_iff] at hl
      have hlt : B.length < Δ'.length := by
        rw [← hl]; simp only [List.length_append, List.length_cons]; omega
      rw [List.cons_append]
      show EntAt ((d1, d2.restore b') :: Ctx.restore (A ++ (y, a) :: B) Δ') _ _ _
      exact (ih (hd.of_cons hlt) hl).cons _

theorem popBinds_drop : ∀ (L : List (String × Ty)) {Δ Γ' : Ctx} {t : Ty},
    popBinds p t L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', t, h => by simp only [popBinds, Option.some.injEq] at h; simp [h]
  | (y, u) :: L, Δ, Γ', t, h => by
    match Δ with
    | [] => simp [popBinds] at h
    | (z, .loc v own) :: Δ =>
      simp only [popBinds] at h
      split at h
      · simpa using popBinds_drop L h
      · contradiction
    | (_, .held _) :: _ => simp [popBinds] at h
    | (_, .cap _) :: _ => simp [popBinds] at h
    | (_, .other) :: _ => simp [popBinds] at h

theorem popRefs_drop : ∀ (L : List (String × Ty)) {Δ Γ' : Ctx},
    popRefs L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', h => by simp only [popRefs, Option.some.injEq] at h; simp [h]
  | (y, u) :: L, Δ, Γ', h => by
    match Δ with
    | [] => simp [popRefs] at h
    | (z, e) :: Δ =>
      cases e with
      | ref r =>
        simp only [popRefs] at h
        split at h
        · simpa using popRefs_drop L h
        · contradiction
      | _ => simp [popRefs] at h

/-! ## Continuation types -/

theorem destrTy_cont {t : Ty} (ht : isCont t = true) : destrTy p t = .linear := by
  cases t <;> simp_all [isCont, destrTy]

theorem md_cont {t : Ty} (ht : isCont t = true) : md p t = true := by
  cases t <;> simp_all [isCont, md]

theorem OwnsAt.entAt {Γ : Ctx} {n : Nat} {x : String} {t : Ty} (h : OwnsAt Γ n x t) :
    EntAt Γ n x (.loc t true) := h

theorem join_loc_self (t : Ty) : Entry.join p (.loc t true) (.loc t true) = some (.loc t true) := by
  simp [Entry.join]

theorem EntAt.hold {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e)
    (H : List String) : EntAt (Γ.hold H) n y (if H.contains y then e.hold else e) := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  exact ⟨Ctx.hold A H, Ctx.hold B H, by simp [Ctx.hold], by simp [Ctx.hold]⟩

/-! ## The local, owned, through contexts -/

section
variable {n : Nat} {x : String} {t : Ty}

theorem OwnsAt.lt {Γ : Ctx} (h : OwnsAt Γ n x t) : n < Γ.length := EntAt.lt h

theorem OwnsAt.cons {Γ : Ctx} (a : String × Entry) (h : OwnsAt Γ n x t) :
    OwnsAt (a :: Γ) n x t := EntAt.cons a h

theorem OwnsAt.append {Γ : Ctx} (M : Ctx) (h : OwnsAt Γ n x t) : OwnsAt (M ++ Γ) n x t :=
  EntAt.append M h

theorem OwnsAt.drop {Γ : Ctx} {k : Nat} (h : OwnsAt Γ n x t) (hk : n + k < Γ.length) :
    OwnsAt (Γ.drop k) n x t := EntAt.drop h hk

theorem OwnsAt.tail {Γ : Ctx} (h : OwnsAt Γ n x t) (hk : n + 1 < Γ.length) :
    OwnsAt Γ.tail n x t := EntAt.tail h hk

theorem OwnsAt.of_cons {a : String × Entry} {Γ : Ctx} (h : OwnsAt (a :: Γ) n x t)
    (hn : n < Γ.length) : OwnsAt Γ n x t := EntAt.of_cons h hn

theorem OwnsAt.join {Γ Δ J : Ctx} (hj : Ctx.join p Γ Δ = some J) (h1 : OwnsAt Γ n x t)
    (h2 : OwnsAt Δ n x t) : OwnsAt J n x t :=
  EntAt.join h1 hj h2 (join_loc_self t)

theorem OwnsAt.disown {Γ : Ctx} (h : OwnsAt Γ n x t) (z : String)
    (hf : Γ.find z ≠ some (.loc t true)) : OwnsAt (Γ.disown z) n x t := EntAt.disown h z hf

theorem owns_append {A B : List Arr} (ha : ∀ r ∈ A, OwnsAt r.ctx n x t)
    (hb : ∀ r ∈ B, OwnsAt r.ctx n x t) : ∀ r ∈ A ++ B, OwnsAt r.ctx n x t :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem owns_single {c : String} {Γ : Ctx} {v : Ty} {O : List String} (h : OwnsAt Γ n x t) :
    ∀ r ∈ [(⟨c, Γ, v, O⟩ : Arr)], OwnsAt r.ctx n x t := fun r hr => by
  rw [List.mem_singleton] at hr; subst hr; exact h

/-- A `with`'s context after it holds what its body's exit and its aborts' contexts all hold. -/
theorem joined_owns {T : Ty} {Γb Γa : Ctx} {own : List Ctx}
    (h : (if T = .never then (match own with | [] => some Γb | L :: Ls => joinAll p L Ls)
      else joinAll p Γb own) = some Γa) (hb : OwnsAt Γb n x t) (ho : ∀ L ∈ own, OwnsAt L n x t) :
    OwnsAt Γa n x t := by
  split at h
  · cases own with
    | nil => simp only [Option.some.injEq] at h; subst h; exact hb
    | cons L Ls =>
      exact EntAt.joinAll (join_loc_self t) h (ho L (by simp)) (fun L' h' => ho L' (by simp [h']))
  · exact EntAt.joinAll (join_loc_self t) h hb ho

theorem joinOut_owns {ot oe j : Out} (h : joinOut p ot oe = some j) (h1 : OwnsAt ot.ctx n x t)
    (h2 : OwnsAt oe.ctx n x t) : OwnsAt j.ctx n x t := by
  unfold joinOut at h
  split at h
  · cases h; exact h2
  split at h
  · cases h; exact h1
  split at h
  · contradiction
  · cases hj : Ctx.join p ot.ctx oe.ctx with
    | none => simp [hj] at h
    | some J =>
      simp only [hj, Option.map_some, Option.some.injEq] at h
      subst h
      exact OwnsAt.join hj h1 h2

theorem joinArms_owns : ∀ {o : Out} {os : List Out} {j : Out}, joinArms p o os = some j →
    (∀ ob ∈ o :: os, OwnsAt ob.ctx n x t) → OwnsAt j.ctx n x t
  | o, [], j, h, ho => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    exact ho o (by simp)
  | o, o' :: os, j, h, ho => by
    simp only [joinArms] at h
    cases hm : joinOut p o o' with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.bind_some] at h
      refine joinArms_owns h ?_
      intro ob hob
      rcases List.mem_cons.mp hob with rfl | hob
      · exact joinOut_owns hm (ho o (by simp)) (ho o' (by simp))
      · exact ho ob (by simp [hob])

theorem joinArms_arrs : ∀ {o : Out} {os : List Out} {j : Out}, joinArms p o os = some j →
    (∀ ob ∈ o :: os, ∀ r ∈ ob.arr, OwnsAt r.ctx n x t) → ∀ r ∈ j.arr, OwnsAt r.ctx n x t
  | o, [], j, h, ho => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    exact ho o (by simp)
  | o, o' :: os, j, h, ho => by
    simp only [joinArms] at h
    cases hm : joinOut p o o' with
    | none => simp [hm] at h
    | some m =>
      simp only [hm, Option.bind_some] at h
      refine joinArms_arrs h ?_
      intro ob hob
      rcases List.mem_cons.mp hob with rfl | hob
      · rw [joinOut_arr hm]; exact owns_append (ho o (by simp)) (ho o' (by simp))
      · exact ho ob (by simp [hob])

end

/-! ## W₄ context operations keep every local entry in place -/

/-- `Γ` is `Δ` with every owned local in place: only non-local entries (borrows, `self`'s fields)
changed, or a moved local owned again (a re-initialisation, step 8.6). -/
def Ctx.LocKeep : Ctx → Ctx → Prop
  | [], [] => True
  | (x, a) :: Γ, (y, b) :: Δ => x = y ∧ (∀ t, b = .loc t true → a = .loc t true) ∧ Ctx.LocKeep Γ Δ
  | _, _ => False

theorem Ctx.LocKeep.refl : ∀ Γ : Ctx, Ctx.LocKeep Γ Γ
  | [] => trivial
  | (_, _) :: Γ => ⟨rfl, fun _ h => h, Ctx.LocKeep.refl Γ⟩

theorem Ctx.LocKeep.trans : ∀ {Γ Δ Θ : Ctx}, Ctx.LocKeep Γ Δ → Ctx.LocKeep Δ Θ → Ctx.LocKeep Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩ =>
    ⟨h1.trans h4, fun t h => h2 t (h5 t h), Ctx.LocKeep.trans h3 h6⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => absurd h id

theorem Ctx.LocKeep.length : ∀ {Γ Δ : Ctx}, Ctx.LocKeep Γ Δ → Γ.length = Δ.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [Ctx.LocKeep.length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem OwnsAt.locKeep {n : Nat} {x : String} {t : Ty} {Γ Δ : Ctx} (hk : Ctx.LocKeep Γ Δ)
    (h : OwnsAt Δ n x t) : OwnsAt Γ n x t := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A generalizing Γ with
  | nil =>
    match Γ, hk with
    | (z, a) :: Γ', ⟨hz, ha, hg'⟩ =>
      subst hz
      rw [ha t rfl]
      exact ⟨[], Γ', rfl, Ctx.LocKeep.length hg'⟩
  | cons d A ih =>
    match Γ, hk with
    | g :: Γ', ⟨_, _, hg'⟩ => exact (ih hg').cons g

theorem Ctx.LocKeep.map {f : String × Entry → String × Entry}
    (hf : ∀ ye : String × Entry, (f ye).1 = ye.1 ∧ ∀ t, ye.2 = .loc t true → (f ye).2 = .loc t true) :
    ∀ Γ : Ctx, Ctx.LocKeep (Γ.map f) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    show Ctx.LocKeep (((f (y, e)).1, (f (y, e)).2) :: Γ.map f) ((y, e) :: Γ)
    exact ⟨(hf (y, e)).1, (hf (y, e)).2, Ctx.LocKeep.map hf Γ⟩

theorem Ctx.LocKeep.prune (Γ : Ctx) : Ctx.LocKeep Γ.prune Γ := by
  unfold Ctx.prune
  refine Ctx.LocKeep.map (fun ye => ?_) Γ
  obtain ⟨y, e⟩ := ye
  dsimp only
  cases e with
  | ref r =>
    dsimp only
    split <;> exact ⟨rfl, fun _ h => Entry.noConfusion h⟩
  | _ => exact ⟨rfl, fun _ h => h⟩

theorem Ctx.LocKeep.killIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.LocKeep Γ' Γ
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, fun _ h => Entry.noConfusion h, Ctx.LocKeep.killIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, fun _ h => h, Ctx.LocKeep.killIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, fun _ h => h, Ctx.LocKeep.killIn Δ bad hR⟩

/-- `killSharedIn` (a write through a `match &mut` binder) keeps every owned local. -/
theorem Ctx.LocKeep.killSharedIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.LocKeep Γ' Γ
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, fun _ h => Entry.noConfusion h, Ctx.LocKeep.killSharedIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, fun _ h => h, Ctx.LocKeep.killSharedIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, fun _ h => h, Ctx.LocKeep.killSharedIn Δ bad hR⟩

theorem Ctx.LocKeep.use {Γ Γ' : Ctx} {E : List Nat} {hs : List Node}
    (h : Γ.use p E hs = some Γ') : Ctx.LocKeep Γ' Γ := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · exact Ctx.LocKeep.killIn Γ _ h

theorem Ctx.LocKeep.callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') : Ctx.LocKeep Γ' Γ := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact Ctx.LocKeep.use h

theorem Ctx.LocKeep.finUse {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (hu : finUse p h caps Γ hs = some Γ') : Ctx.LocKeep Γ' Γ := by
  unfold KW.W2.finUse at hu
  split at hu
  · cases hu; exact Ctx.LocKeep.refl Γ
  · exact Ctx.LocKeep.use hu

theorem Ctx.LocKeep.retire {Γ Γ' : Ctx} {n : Nat} {f : Option String}
    (h : Γ.retire n f = some Γ') : Ctx.LocKeep Γ' Γ :=
  Ctx.LocKeep.killIn Γ _ h

theorem Ctx.LocKeep.reown (x : String) : ∀ Γ : Ctx, Ctx.LocKeep (Γ.reown x) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, fun t h => ?_, Ctx.LocKeep.refl Γ⟩
      subst h; rfl
    · exact ⟨rfl, fun _ h => h, Ctx.LocKeep.reown x Γ⟩

theorem Ctx.LocKeep.reinit {Γ Γ' : Ctx} {x : String} {n : Nat}
    (h : Γ.reinit x n = some Γ') : Ctx.LocKeep Γ' Γ := by
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Ctx.LocKeep.reown x K).trans (Ctx.LocKeep.killIn Γ _ hK)

theorem Ctx.LocKeep.setOs (x : String) (os : List Node) :
    ∀ Γ : Ctx, Ctx.LocKeep (Γ.setOs x os) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.setOs]
    split
    · refine ⟨rfl, fun t h => ?_, Ctx.LocKeep.refl Γ⟩
      subst h; rfl
    · exact ⟨rfl, fun _ h => h, Ctx.LocKeep.setOs x os Γ⟩

theorem Ctx.LocKeep.setField (Γ : Ctx) (f : String) (b : Bool) :
    Ctx.LocKeep (Γ.setField f b) Γ := by
  unfold Ctx.setField
  refine Ctx.LocKeep.map (fun ye => ?_) Γ
  obtain ⟨y, e⟩ := ye
  cases e with
  | selfS h own => cases own <;> exact ⟨rfl, fun _ h => Entry.noConfusion h⟩
  | _ => exact ⟨rfl, fun _ h => h⟩

theorem owns_finArrs {n : Nat} {x : String} {t : Ty} {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' →
      (∀ r ∈ rs, OwnsAt r.ctx n x t) → ∀ r ∈ rs', OwnsAt r.ctx n x t
  | [], rs', hf, _ => by
    simp only [KW.W2.finArrs, Option.some.injEq] at hf; subst hf; simp
  | r :: rs, rs', hf, ha => by
    simp only [KW.W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (ha r (by simp)).locKeep (Ctx.LocKeep.finUse hL)
      · exact owns_finArrs hr (fun y hy => ha y (List.mem_cons_of_mem _ hy)) y hy
    · contradiction

/-! ## Lemma A -/

set_option maxHeartbeats 1000000 in
mutual
theorem keep_cont_w4 {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (e : Expr) {Γ : Ctx} {o : Out}, W4.exprInW4m (matchOk p) e = true → chk p C Γ e = some o →
      OwnsAt Γ n x t → OwnsAt o.ctx n x t ∧ ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | .unit _, Γ, _, _, h, hO => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
  | .int .., Γ, _, _, h, hO => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
  | .bool .., Γ, _, _, h, hO => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
  | .str .., Γ, _, _, h, hO => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
  | .coin _, Γ, _, _, h, hO => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
  | .read _ q, Γ, _, hw, h, hO => by
    cases q with
    | var y =>
      simp only [chk] at h
      split at h
      · rename_i t' hf
        split at h
        · contradiction
        rename_i hc
        cases h
        refine ⟨?_, by simp⟩
        split
        · exact hO
        · refine hO.disown y ?_
          rw [hf]; intro he; simp only [Option.some.injEq, Entry.loc.injEq, and_true] at he
          subst he; exact hc ht
      · split at h
        · cases h; exact ⟨hO, by simp⟩
        · contradiction
      · split at h
        · cases h; exact ⟨hO, by simp⟩
        · contradiction
      · contradiction
    | selfField f =>
      simp only [chk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨hO, by simp⟩)
        | (cases h; exact ⟨hO.locKeep (Ctx.LocKeep.setField _ _ _), by simp⟩)
    | deref q' =>
      simp only [chk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨hO, by simp⟩)
    | field q f =>
      simp only [chk] at h
      cases hf : fieldRead p Γ q f <;> simp [hf] at h
      subst h; exact ⟨hO, by simp⟩
    | gen _ _ => simp [chk] at h
  | .let_ _ y ann init body, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ⟨h1, a1⟩ := keep_cont_w4 ht init hw.1.2 hi hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i t' z e rest arr bos hb
      split at h
      · cases h
        have hl := chk_gle' body hb
        have hl1 := Ctx.GLe.length hl.1
        have hn := h1.lt
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1
        have ⟨h2, a2⟩ := keep_cont_w4 ht body hw.2 hb (h1.cons _)
        refine ⟨(h2.of_cons (by omega)).locKeep (Ctx.LocKeep.prune _),
          owns_append a1 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (a2 r' hr').tail (by rw [Ctx.GLe.length (hl.2 r' hr')]; simp; omega)
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw.1 ha hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have ⟨h2, a2⟩ := keep_cont_w4 ht b hw.2 hb h1
      cases h
      exact ⟨h2, owns_append a1 a2⟩
  | .if_ _ c a b, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have ⟨h1, a1⟩ := keep_cont_w4 ht c hw.1.1 hc hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have ⟨h2, a2⟩ := keep_cont_w4 ht a hw.1.2 hot h1
      have ⟨h3, a3⟩ := keep_cont_w4 ht b hw.2 hoe h1
      have ha := owns_append (owns_append a1 a2) a3
      split at h
      · cases h; exact ⟨h3, ha⟩
      split at h
      · cases h; exact ⟨h2, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨OwnsAt.join hj h2 h3, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw.1 ha hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have ⟨h2, a2⟩ := keep_cont_w4 ht b hw.2 hb h1
    split at h
    · cases h; exact ⟨h2, owns_append a1 a2⟩
    split at h
    · contradiction
    · cases h; exact ⟨h2, owns_append a1 a2⟩
  | .structLit .., Γ, _, _, h, hO => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hO, by simp⟩
    · contradiction
  | .destroy _ y, Γ, _, _, h, hO => by
    simp only [chk] at h
    split at h
    · rename_i t' hf
      split at h
      · contradiction
      · rename_i hd
        split at h
        · contradiction
        cases h
        refine ⟨?_, by simp⟩
        split
        · exact hO
        · refine hO.disown y ?_
          rw [hf]; intro he; simp only [Option.some.injEq, Entry.loc.injEq, and_true] at he
          subst he; exact hd (destrTy_cont ht)
    · cases h; exact ⟨hO, by simp⟩
    · contradiction
  | .discard _ y, Γ, _, _, h, hO => by
    simp only [chk] at h
    split at h
    · rename_i m hf
      split at h
      · cases h
        refine ⟨hO.disown y ?_, by simp⟩
        rw [hf]; intro he; simp only [Option.some.injEq, Entry.loc.injEq, and_true] at he
        subst he; simp [isCont] at ht
      · contradiction
    · contradiction
  | .forget _ y, Γ, _, _, h, hO => by
    simp only [chk] at h
    split at h
    · rename_i t' hf
      split at h
      · rename_i hd
        cases h
        refine ⟨?_, by simp⟩
        split
        · exact hO
        · refine hO.disown y ?_
          rw [hf]; intro he; simp only [Option.some.injEq, Entry.loc.injEq, and_true] at he
          subst he; rw [destrTy_cont ht] at hd; cases hd
      · contradiction
    · cases h; exact ⟨hO, by simp⟩
    · cases h; exact ⟨hO, by simp⟩
    · cases h; exact ⟨hO, by simp⟩
    · contradiction
  | .event _ a, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have h1 := keep_cont_w4 ht a hw ha hO
    split at h
    · cases h; exact h1
    split at h
    · contradiction
    · cases h; exact h1
  | .assign _ q a, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw ha hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨h1, a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨h1.locKeep ((Ctx.LocKeep.setOs _ _ _).trans (Ctx.LocKeep.killIn _ _ hk)), a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨h1.locKeep (Ctx.LocKeep.killIn _ _ hk), a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨h1.locKeep (Ctx.LocKeep.reinit hk), a1⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨h1.locKeep (Ctx.LocKeep.killSharedIn _ _ hk), a1⟩)
  | .call _ f _ caps args, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h <;> try contradiction
    split at h
    · split at h
      · contradiction
      rename_i Γ' arr dead aos hargs
      have ⟨h1, a1⟩ := keep_cont_args ht args hw hargs hO
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      rename_i Γk hk
      have hk' := h1.locKeep (Ctx.LocKeep.callUse hk)
      split at h
      · cases h
        exact ⟨hk', owns_append a1 fun r hr => by rw [callArrs_ctx hr]; exact hk'⟩
      · contradiction
    · contradiction
  | .perform _ c op args, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          have ⟨h1, a1⟩ := keep_cont_args ht args hw hargs hO
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · split at h
            · cases h; exact ⟨h1, owns_append a1 (owns_single h1)⟩
            · contradiction
          · cases h; exact ⟨h1, a1⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          have ⟨h1, a1⟩ := keep_cont_args ht args hw hargs hO
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk' := h1.locKeep (Ctx.LocKeep.use hk)
          split at h
          · split at h
            · cases h; exact ⟨hk', owns_append a1 (owns_single hk')⟩
            · contradiction
          · cases h; exact ⟨hk', a1⟩
      · contradiction
    · contradiction
  | .with_ _ c hn caps args body, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    have hargsW : W4.exprsInW4m (matchOk p) args = true := hw.1
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          have ⟨hO0, a0⟩ := keep_cont_args ht args hargsW hargs hO
          split at h
          · cases h; exact ⟨hO0, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            split at h
            · contradiction
            · rename_i Γj hj
              have hl := chk_gle' body hb
              have hlen : Γb.length = Γ0.length := by
                have := Ctx.GLe.length hl.1; simpa using this
              have hn : n < Γ0.length := hO0.lt
              have ⟨hb1, hb2⟩ := keep_cont_w4 ht body hw.2 hb (hO0.cons _)
              have hown : ∀ r ∈ arr, OwnsAt r.ctx.tail n x t := fun r hr =>
                (hb2 r hr).tail (by rw [Ctx.GLe.length (hl.2 r hr)]; simp; omega)
              have hΓb : OwnsAt Γb n x t := by
                have h' : OwnsAt (hd :: Γb) n x t := hb1
                exact h'.of_cons (by omega)
              have hownL : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), OwnsAt L n x t :=
                fun L hL => by
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                  exact hown r (List.mem_filter.mp hr).1
              have hJ : OwnsAt Γj n x t := joined_owns hj hΓb hownL
              have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, OwnsAt r.ctx n x t :=
                fun r hr => by
                  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                  exact hown r' (List.mem_filter.mp hr').1
              have hesc : ∀ hd' ce', ∀ r ∈ withEscs hd' ce' caps c arr, OwnsAt r.ctx n x t :=
                fun _ _ r hr => by
                  obtain ⟨r', hr', -, hr⟩ := withEscs_mem hr
                  rw [escArrs_ctx hr]; exact hown r' hr'
              split at h
              · rename_i Γa pe hfu hfa
                have h2 : OwnsAt Γa n x t :=
                  (hJ.locKeep (Ctx.LocKeep.prune _)).locKeep (Ctx.LocKeep.finUse hfu)
                have hpe := owns_finArrs hfa (owns_append hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ escArrs E caps Γa, OwnsAt r.ctx n x t :=
                  fun E r hr => by rw [escArrs_ctx hr]; exact h2
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨h2, owns_append (owns_append a0 hpe) (hfin _)⟩
                  | exact ⟨h2, owns_append (owns_append a0 hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ a g, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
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
        generalize hHd : fv g = H at hx
        -- each record goes on as the guard, run on it with the guard's locals owned again,
        -- leaves it (decision 333)
        by_cases hH : H.contains x = true
        · -- the guard names the local: `a` runs with it held, the guard with it owned
          have hh := hO.entAt.hold H
          rw [ite_eq_left hH] at hh
          have hre : ∀ A, Ctx.GLe p A (Γ.hold H) → OwnsAt (Ctx.restore A Γ) n x t := fun A hA => by
            obtain ⟨e', he', hge⟩ := hh.gle hA
            rw [Entry.GLe.held hge] at he'
            exact he'.restore hO.entAt (by rw [Ctx.GLe.length hA]; simp [Ctx.hold])
          refine ⟨hre _ (chk_gle' a hx).1, fun r' hr' => ?_⟩
          obtain ⟨r, hr, og', hog', -, rfl⟩ := guardArrs_mem harr r' hr'
          exact (keep_cont_w4 ht g hw.2 hog'
            ((hre _ ((chk_gle' a hx).2 r hr)).locKeep (Ctx.LocKeep.prune _))).1
        · -- it does not: `a` keeps it owned, and so does each record
          have hh : OwnsAt (Γ.hold H) n x t := by
            have := hO.entAt.hold H; rw [ite_eq_right hH] at this; exact this
          have hxk := keep_cont_w4 ht a hw.1 hx hh
          have hre : ∀ A, Ctx.GLe p A (Γ.hold H) → OwnsAt A n x t → OwnsAt (Ctx.restore A Γ) n x t :=
            fun A hA h => h.entAt.restore hO.entAt (by rw [Ctx.GLe.length hA]; simp [Ctx.hold])
          refine ⟨hre _ (chk_gle' a hx).1 hxk.1, fun r' hr' => ?_⟩
          obtain ⟨r, hr, og', hog', -, rfl⟩ := guardArrs_mem harr r' hr'
          exact (keep_cont_w4 ht g hw.2 hog'
            ((hre _ ((chk_gle' a hx).2 r hr) (hxk.2 r hr)).locKeep (Ctx.LocKeep.prune _))).1
  | .abort _ a, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      have ⟨h1, a1⟩ := keep_cont_w4 ht a hw hx hO
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, owns_append a1 (owns_single h1)⟩
      · contradiction
  | .match_ _ none a pats bodies, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw.1.2 hx hO
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · rename_i m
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
          have harms := keep_cont_arms ht pats bodies hw.2 hA h1
          have hc := joinArms_owns hj fun ob hob => (harms ob hob).1
          have ha := joinArms_arrs hj fun ob hob => (harms ob hob).2
          exact ⟨hc, owns_append a1 ha⟩
    · contradiction
  | .variant _ v bare args, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m] at hw
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact keep_cont_args ht args hw hr hO
  | .borrow _ q, Γ, _, _, h, hO => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hO, by simp⟩
    · contradiction
  | .borrowMut _ q, Γ, _, _, h, hO => by
    simp only [chk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨hO.locKeep (Ctx.LocKeep.killIn _ _ hR), by simp⟩)
      | simp at h
  | .match_ _ (some mt) a pats bodies, Γ, _, hw, h, hO => by
    obtain ⟨l, q, rfl, -, -, hb⟩ := W4.exprInW4m_some hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en sos nu hmp
    split at h
    · contradiction
    rename_i ed hed
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : armRefs p C Γ ed mt sos pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only [Option.some.injEq] at h; cases h; exact ⟨hO, by simp⟩
      | cons o os =>
        simp only at h
        have harms := keep_cont_refs ht pats bodies hb hA hO
        exact ⟨joinArms_owns h fun ob hob => (harms ob hob).1,
          joinArms_arrs h fun ob hob => (harms ob hob).2⟩
  | .fieldLit _ _ _ args, Γ, _, hw, h, hO => by
    simp only [W4.exprInW4m, Bool.and_eq_true] at hw
    obtain ⟨_, _, _, -, hc, -, -⟩ := chk_fieldLit_eq h
    exact keep_cont_args ht args hw.2 hc hO
  | .resume .., _, _, hw, _, _ | .cancel .., _, _, hw, _, _ | .destroyCaps .., _, _, hw, _, _
  | .queue .., _, _, hw, _, _
  | .push .., _, _, hw, _, _ | .pop .., _, _, hw, _, _ | .dropEmpty .., _, _, hw, _, _ => by
    simp [W4.exprInW4m] at hw

theorem keep_cont_args {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      W4.exprsInW4m (matchOk p) es = true → chkArgs p C Γ done ts es = some r → OwnsAt Γ n x t →
      OwnsAt r.1 n x t ∧ ∀ a ∈ r.2.1, OwnsAt a.ctx n x t
  | [], Γ, _, ts, _, _, h, hO => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hO, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, hw, h, hO => by
    simp only [W4.exprsInW4m, Bool.and_eq_true] at hw
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t' ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have ⟨h1, a1⟩ := keep_cont_w4 ht e hw.1 ho hO
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          have hl := chkArgs_gle' es hr
          have hl1 := Ctx.GLe.length hl.1
          have hn := h1.lt
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1
          have ⟨h2, a2⟩ := keep_cont_args ht es hw.2 hr (h1.cons _)
          split at h
          · cases h
            refine ⟨h2.of_cons (by omega), owns_append a1 fun r hr => ?_⟩
            obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
            exact (a2 r' hr').tail (by rw [Ctx.GLe.length (hl.2 r' hr')]; simp; omega)
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have ⟨h2, a2⟩ := keep_cont_args ht es hw.2 hr h1
          cases h
          exact ⟨h2, owns_append a1 a2⟩

theorem keep_cont_arms {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {os : List Out},
      W4.exprsInW4m (matchOk p) bodies = true → armOuts p C Γ en pats bodies = some os → OwnsAt Γ n x t →
      ∀ o ∈ os, OwnsAt o.ctx n x t ∧ ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | [], [], Γ, en, os, _, h, _ => by
    simp only [armOuts, Option.some.injEq] at h; subst h; intro o ho; simp at ho
  | pat :: pats, body :: bodies, Γ, en, os, hw, h, hO => by
    simp only [W4.exprsInW4m, Bool.and_eq_true] at hw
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
    have hl := chk_gle' body hob
    have hlen : ob.ctx.length = bs.length + Γ.length := by
      rw [Ctx.GLe.length hl.1, pushBinds_length]
    have hpush : OwnsAt (pushBinds bs Γ) n x t := by rw [pushBinds_eq]; exact hO.append _
    have ⟨h1, a1⟩ := keep_cont_w4 ht body hw.1 hob hpush
    have hn := hO.lt
    have hd := popBinds_drop _ hΓ'
    rw [List.length_reverse] at hd
    subst hd
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · refine ⟨(h1.drop (by omega)).locKeep (Ctx.LocKeep.prune _), fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (a1 r0 hr0).drop (by rw [Ctx.GLe.length (hl.2 r0 hr0), pushBinds_length]; omega)
    · exact keep_cont_arms ht pats bodies hw.2 hos' hO o ho
  | [], _ :: _, _, _, _, _, h, _ => by simp [armOuts] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [armOuts] at h

theorem keep_cont_refs {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {mt : Bool}
      {sos : List Node} {os : List Out},
      W4.exprsInW4m (matchOk p) bodies = true → armRefs p C Γ en mt sos pats bodies = some os →
      OwnsAt Γ n x t → ∀ o ∈ os, OwnsAt o.ctx n x t ∧ ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | [], [], Γ, en, mt, sos, os, _, h, _ => by
    simp only [armRefs, Option.some.injEq] at h; subst h; intro o ho; simp at ho
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, hw, h, hO => by
    simp only [W4.exprsInW4m, Bool.and_eq_true] at hw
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
    have hl := chk_gle' body hob
    have hplen : (pushRefs mt sos bs Γ).length = bs.length + Γ.length := by
      rw [pushRefs_eq]; simp
    have hpush : OwnsAt (pushRefs mt sos bs Γ) n x t := by rw [pushRefs_eq]; exact hO.append _
    have ⟨h1, a1⟩ := keep_cont_w4 ht body hw.1 hob hpush
    have hn := hO.lt
    have hd := popRefs_drop _ hΓ'
    rw [List.length_reverse] at hd
    subst hd
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · refine ⟨(h1.drop (by rw [Ctx.GLe.length hl.1, hplen]; omega)).locKeep (Ctx.LocKeep.prune _),
        fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (a1 r0 hr0).drop (by rw [Ctx.GLe.length (hl.2 r0 hr0), hplen]; omega)
    · exact keep_cont_refs ht pats bodies hw.2 hos' hO o ho
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, h, _ => by simp [armRefs] at h
end

/-! ## Tails of a suspending clause -/

mutual
theorem keep_cont_tail {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (e : Expr) {Γ : Ctx} {o : Out}, W4.tailInW4m (matchOk p) x e = true → chk p C Γ e = some o →
      OwnsAt Γ n x t → ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | .resume _ k v, Γ, _, hw, h, hO => by
    simp only [W4.tailInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      have a1 := (keep_cont_w4 ht v hw.2 hv hO).2
      split at h
      · cases h; exact a1
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · cases h; exact a1
      · contradiction
    · contradiction
  | .cancel _ k, Γ, _, _, h, _ => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; simp
      · contradiction
    · contradiction
  | .let_ _ y ann init body, Γ, _, hw, h, hO => by
    simp only [W4.tailInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ⟨h1, a1⟩ := keep_cont_w4 ht init hw.1.2 hi hO
    split at h
    · cases h; exact a1
    split at h
    · contradiction
    split at h
    · rename_i t' z e rest arr bos hb
      split at h
      · cases h
        have hl := chk_gle' body hb
        have hn := h1.lt
        have a2 := keep_cont_tail ht body hw.2 hb (h1.cons _)
        refine owns_append a1 fun r hr => ?_
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (a2 r' hr').tail (by rw [Ctx.GLe.length (hl.2 r' hr')]; simp; omega)
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw, h, hO => by
    simp only [W4.tailInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw.1 ha hO
    split at h
    · cases h; exact a1
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have a2 := keep_cont_tail ht b hw.2 hb h1
      cases h
      exact owns_append a1 a2
  | .if_ _ c a b, Γ, _, hw, h, hO => by
    simp only [W4.tailInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have ⟨h1, a1⟩ := keep_cont_w4 ht c hw.1.1 hc hO
    split at h
    · cases h; exact a1
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have a2 := keep_cont_tail ht a hw.1.2 hot h1
      have a3 := keep_cont_tail ht b hw.2 hoe h1
      have ha := owns_append (owns_append a1 a2) a3
      split at h
      · cases h; exact ha
      split at h
      · cases h; exact ha
      split at h
      · contradiction
      split at h
      · cases h; exact ha
      · contradiction
    · contradiction
  | .match_ _ none a pats bodies, Γ, _, hw, h, hO => by
    simp only [W4.tailInW4m, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have ⟨h1, a1⟩ := keep_cont_w4 ht a hw.1.1.2 hx hO
    split at h
    · cases h; exact a1
    split at h
    · rename_i m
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
        | nil => simp only at h; cases h; exact a1
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have ha := joinArms_arrs hj (keep_cont_tail_arms ht pats bodies hw.2 hA h1)
          exact owns_append a1 ha
    · contradiction
  | .unit .., _, _, hw, h, hO | .int .., _, _, hw, h, hO | .bool .., _, _, hw, h, hO
  | .str .., _, _, hw, h, hO | .read .., _, _, hw, h, hO | .bin .., _, _, hw, h, hO
  | .structLit .., _, _, hw, h, hO | .destroy .., _, _, hw, h, hO
  | .destroyCaps .., _, _, hw, h, hO | .discard .., _, _, hw, h, hO
  | .forget .., _, _, hw, h, hO | .borrow .., _, _, hw, h, hO | .borrowMut .., _, _, hw, h, hO
  | .assign .., _, _, hw, h, hO
  | .call .., _, _, hw, h, hO | .perform .., _, _, hw, h, hO | .with_ .., _, _, hw, h, hO
  | .onAbort .., _, _, hw, h, hO | .abort .., _, _, hw, h, hO | .coin .., _, _, hw, h, hO
  | .event .., _, _, hw, h, hO | .queue .., _, _, hw, h, hO | .push .., _, _, hw, h, hO
  | .pop .., _, _, hw, h, hO | .dropEmpty .., _, _, hw, h, hO | .variant .., _, _, hw, h, hO
  | .fieldLit .., _, _, hw, h, hO =>
    (keep_cont_w4 ht _ (by simpa [W4.tailInW4m] using hw) h hO).2
  | .match_ _ (some mt) a pats bodies, Γ, _, hw, h, hO => by
    obtain ⟨l, q, rfl, -, -, -, hb⟩ := W4.tailInW4m_some hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en sos nu hmp
    split at h
    · contradiction
    rename_i ed hed
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : armRefs p C Γ ed mt sos pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only [Option.some.injEq] at h; cases h; simp
      | cons o os =>
        simp only at h
        exact joinArms_arrs h (keep_cont_tail_refs ht pats bodies hb hA hO)

theorem keep_cont_tail_arms {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {os : List Out},
      W4.tailsInW4m (matchOk p) x bodies = true → armOuts p C Γ en pats bodies = some os →
      OwnsAt Γ n x t → ∀ o ∈ os, ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | [], [], Γ, en, os, _, h, _ => by
    simp only [armOuts, Option.some.injEq] at h; subst h; intro o ho; simp at ho
  | pat :: pats, body :: bodies, Γ, en, os, hw, h, hO => by
    simp only [W4.tailsInW4m, Bool.and_eq_true] at hw
    simp only [armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hl := chk_gle' body hob
    have hpush : OwnsAt (pushBinds bs Γ) n x t := by rw [pushBinds_eq]; exact hO.append _
    have a1 := keep_cont_tail ht body hw.1 hob hpush
    have hn := hO.lt
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (a1 r0 hr0).drop (by rw [Ctx.GLe.length (hl.2 r0 hr0), pushBinds_length]; omega)
    · exact keep_cont_tail_arms ht pats bodies hw.2 hos' hO o ho
  | [], _ :: _, _, _, _, _, h, _ => by simp [armOuts] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [armOuts] at h

theorem keep_cont_tail_refs {n : Nat} {x : String} {t : Ty} (ht : isCont t = true) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {mt : Bool}
      {sos : List Node} {os : List Out},
      W4.tailsInW4m (matchOk p) x bodies = true → armRefs p C Γ en mt sos pats bodies = some os →
      OwnsAt Γ n x t → ∀ o ∈ os, ∀ r ∈ o.arr, OwnsAt r.ctx n x t
  | [], [], Γ, en, mt, sos, os, _, h, _ => by
    simp only [armRefs, Option.some.injEq] at h; subst h; intro o ho; simp at ho
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, hw, h, hO => by
    simp only [W4.tailsInW4m, Bool.and_eq_true] at hw
    simp only [armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hl := chk_gle' body hob
    have hplen : (pushRefs mt sos bs Γ).length = bs.length + Γ.length := by
      rw [pushRefs_eq]; simp
    have hpush : OwnsAt (pushRefs mt sos bs Γ) n x t := by rw [pushRefs_eq]; exact hO.append _
    have a1 := keep_cont_tail ht body hw.1 hob hpush
    have hn := hO.lt
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (a1 r0 hr0).drop (by rw [Ctx.GLe.length (hl.2 r0 hr0), hplen]; omega)
    · exact keep_cont_tail_refs ht pats bodies hw.2 hos' hO o ho
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, h, _ => by simp [armRefs] at h
end

end KW.Soundness
