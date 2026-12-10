/-
Held borrow locals (step 5a′, decision 682; since decision 799 only pending operands hold borrows):
`chk` keeps every held borrow local held, with no origin it did not have (`chk_held`). No use may
kill one (`kill` fails on it), no assignment may name one, and a scope end leaves it (`prune`). So
a context below another in the guard order that keeps its held borrows is bounded where the other
is (`Ctx.Bnd.prune_of`, what a crossed guard runs on).
-/
module

public import KW.Soundness.Reach
public import KW.Soundness.KeepCont

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-- A held borrow local (`b`) is still one (`a`), with no origin it did not have. -/
def Entry.HeldLe (a b : Entry) : Prop :=
  ∀ r, b = .ref r → r.held = true → ∃ r', a = .ref r' ∧ r'.held = true ∧ ∀ o ∈ r'.os, o ∈ r.os

theorem Entry.HeldLe.refl (e : Entry) : Entry.HeldLe e e :=
  fun r h hh => ⟨r, h, hh, fun _ h => h⟩

theorem Entry.HeldLe.trans {a b c : Entry} (h1 : Entry.HeldLe a b) (h2 : Entry.HeldLe b c) :
    Entry.HeldLe a c := by
  intro r hc hr
  obtain ⟨r1, rfl, hr1, hs1⟩ := h2 r hc hr
  obtain ⟨r2, rfl, hr2, hs2⟩ := h1 r1 rfl hr1
  exact ⟨r2, rfl, hr2, fun o ho => hs1 o (hs2 o ho)⟩

/-- Level by level, `Γ'` keeps `Γ`'s held borrow locals (`Entry.HeldLe`). -/
abbrev Ctx.HeldLe (Γ' Γ : Ctx) : Prop := Ctx.Pw Entry.HeldLe Γ' Γ

theorem Ctx.HeldLe.refl (Γ : Ctx) : Ctx.HeldLe Γ Γ := Ctx.Pw.refl Entry.HeldLe.refl Γ

theorem Ctx.HeldLe.trans : ∀ {A B D : Ctx}, Ctx.HeldLe A B → Ctx.HeldLe B D → Ctx.HeldLe A D
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, h1, h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, Ctx.HeldLe.trans h1.2.2 h2.2.2⟩
  | [], _ :: _, _, h1, _ => absurd h1 id
  | _ :: _, [], _, h1, _ => absurd h1 id
  | [], [], _ :: _, _, h2 => absurd h2 id
  | _ :: _, _ :: _, [], _, h2 => absurd h2 id

theorem Ctx.HeldLe.tail {x y : String} {a b : Entry} {A B : Ctx}
    (h : Ctx.HeldLe ((x, a) :: A) ((y, b) :: B)) : Ctx.HeldLe A B := h.2.2

theorem Ctx.HeldLe.tail' {A B : Ctx} {y : String} {b : Entry} (h : Ctx.HeldLe A ((y, b) :: B)) :
    Ctx.HeldLe A.tail B := by
  cases A with
  | nil => exact absurd h id
  | cons a A => exact h.2.2

theorem Ctx.HeldLe.drop_app : ∀ (M : Ctx) {Γ A : Ctx}, Ctx.HeldLe A (M ++ Γ) →
    Ctx.HeldLe (A.drop M.length) Γ
  | [], Γ, A, h => by simpa using h
  | (_, _) :: M, Γ, A, h => by
    cases A with
    | nil => exact absurd h id
    | cons a A => simpa using Ctx.HeldLe.drop_app M h.2.2

theorem Ctx.HeldLe.of_map {F : String × Entry → String × Entry}
    (hF : ∀ y e, (F (y, e)).1 = y ∧ Entry.HeldLe (F (y, e)).2 e) :
    ∀ Γ : Ctx, Ctx.HeldLe (Γ.map F) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    show Ctx.Pw Entry.HeldLe (((F (y, e)).1, (F (y, e)).2) :: Γ.map F) ((y, e) :: Γ)
    exact ⟨(hF y e).1, (hF y e).2, Ctx.HeldLe.of_map hF Γ⟩

/-! ## What `chk` does to a context keeps its held borrows -/

theorem Entry.HeldLe.disown (e : Entry) : Entry.HeldLe e.disown e := by
  intro r he hr
  subst he
  simp only [Entry.disown, hr, ite_true]
  exact ⟨r, rfl, hr, fun _ h => h⟩

theorem Ctx.HeldLe.disown (x : String) : ∀ Γ : Ctx, Ctx.HeldLe (Γ.disown x) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.disown]
    split
    · exact ⟨rfl, Entry.HeldLe.disown e, Ctx.HeldLe.refl Γ⟩
    · exact ⟨rfl, Entry.HeldLe.refl e, Ctx.HeldLe.disown x Γ⟩

/-- An assignment to a borrow local no guard holds. -/
theorem Ctx.HeldLe.setOs (x : String) (os : List Node) : ∀ {Γ : Ctx},
    (∀ r, Γ.find x = some (.ref r) → r.held = false) → Ctx.HeldLe (Γ.setOs x os) Γ
  | [], _ => trivial
  | (y, e) :: Γ, hx => by
    simp only [Ctx.setOs]
    split
    · rename_i hy
      refine ⟨rfl, ?_, Ctx.HeldLe.refl Γ⟩
      intro r he hr
      subst he
      have := hx r (by simp [Ctx.find, hy])
      rw [hr] at this
      cases this
    · rename_i hy
      exact ⟨rfl, Entry.HeldLe.refl e,
        Ctx.HeldLe.setOs x os (fun r hr => hx r (by simp [Ctx.find, hy, hr]))⟩

theorem Ctx.HeldLe.setField (Γ : Ctx) (f : String) (b : Bool) :
    Ctx.HeldLe (Γ.setField f b) Γ := by
  unfold Ctx.setField
  refine Ctx.HeldLe.of_map (fun y e => ?_) Γ
  cases e with
  | selfS h own => cases own <;> exact ⟨rfl, fun r he => by cases he⟩
  | _ => exact ⟨rfl, Entry.HeldLe.refl _⟩

/-- A scope end never kills a held borrow local. -/
theorem Ctx.HeldLe.prune (Γ : Ctx) : Ctx.HeldLe Γ.prune Γ := by
  unfold Ctx.prune
  refine Ctx.HeldLe.of_map (fun y e => ?_) Γ
  cases e with
  | ref r =>
    refine ⟨by dsimp only; split <;> rfl, ?_⟩
    intro r0 he hr
    cases he
    dsimp only
    split
    · rename_i hc
      simp [hr] at hc
    · exact ⟨_, rfl, hr, fun _ h => h⟩
  | _ => exact ⟨rfl, Entry.HeldLe.refl _⟩

/-- A guarded expression's context with the guard's locals given back. -/
theorem Ctx.HeldLe.restore (H : List String) :
    ∀ {A Γ : Ctx}, Ctx.HeldLe A (Γ.hold H) → Ctx.HeldLe (Ctx.restore A Γ) Γ
  | [], [], _ => trivial
  | (y, a) :: A, (x, b) :: Γ, h => by
    rw [Ctx.hold_cons] at h
    obtain ⟨hxy, hab, h⟩ := h
    simp only [Ctx.restore]
    refine ⟨hxy, ?_, Ctx.HeldLe.restore H h⟩
    intro r hb hr
    subst hb
    have hh : (if H.contains x then (Entry.ref r).hold else Entry.ref r) = .ref r := by
      split <;> rfl
    rw [hh] at hab
    obtain ⟨r', rfl, h1, hs⟩ := hab r rfl hr
    exact ⟨r', rfl, h1, hs⟩
  | [], _ :: _, h => by rw [Ctx.hold_cons] at h; exact absurd h id
  | _ :: _, [], h => absurd h id

/-- A kill that succeeds kills no held borrow local. -/
theorem Ctx.HeldLe.killIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.HeldLe Γ' Γ
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · rename_i hh
          obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨rfl, fun r0 he hr => ?_, Ctx.HeldLe.killIn Δ bad hR⟩
          cases he
          simp [hr] at hh
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.HeldLe.refl _, Ctx.HeldLe.killIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.HeldLe.refl _, Ctx.HeldLe.killIn Δ bad hR⟩

theorem Ctx.HeldLe.kill {Γ Γ' : Ctx} {bad : Node → Bool} (h : Γ.kill bad = some Γ') :
    Ctx.HeldLe Γ' Γ := Ctx.HeldLe.killIn Γ bad h

theorem Ctx.HeldLe.use {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} (h : Γ.use p E hs = some Γ') :
    Ctx.HeldLe Γ' Γ := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · exact Ctx.HeldLe.kill h

theorem Ctx.HeldLe.retire {Γ Γ' : Ctx} {n : Nat} {f : Option String} (h : Γ.retire n f = some Γ') :
    Ctx.HeldLe Γ' Γ := Ctx.HeldLe.kill h

/-- `killIn` sparing the binders: a kill that succeeds kills no held borrow local. -/
theorem Ctx.HeldLe.killSharedIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Ctx.HeldLe Γ' Γ
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · rename_i hh
          obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨rfl, fun r0 he hr => ?_, Ctx.HeldLe.killSharedIn Δ bad hR⟩
          cases he
          simp [hr] at hh
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.HeldLe.refl _, Ctx.HeldLe.killSharedIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.HeldLe.refl _, Ctx.HeldLe.killSharedIn Δ bad hR⟩

/-- An assignment to a borrow local no guard holds, after a kill that kept the held ones. -/
theorem Ctx.HeldLe.setOs_of {x : String} {os : List Node} :
    ∀ {Γk Γ : Ctx}, Ctx.HeldLe Γk Γ → (∀ r, Γ.find x = some (.ref r) → r.held = false) →
      Ctx.HeldLe (Γk.setOs x os) Γ
  | [], [], _, _ => trivial
  | (y, a) :: Γk, (z, b) :: Γ, ⟨hyz, hab, h⟩, hx => by
    subst hyz
    simp only [Ctx.setOs]
    split
    · rename_i hy
      refine ⟨rfl, fun r he hr => ?_, h⟩
      subst he
      have := hx r (by simp [Ctx.find, hy])
      rw [hr] at this
      cases this
    · rename_i hy
      exact ⟨rfl, hab, Ctx.HeldLe.setOs_of h fun r hr => hx r (by simp [Ctx.find, hy, hr])⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem Ctx.HeldLe.reown (x : String) : ∀ Γ : Ctx, Ctx.HeldLe (Γ.reown x) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, fun r he hr => ?_, Ctx.HeldLe.refl Γ⟩
      subst he
      exact ⟨r, rfl, hr, fun _ h => h⟩
    · exact ⟨rfl, Entry.HeldLe.refl e, Ctx.HeldLe.reown x Γ⟩

theorem Ctx.HeldLe.reinit {Γ Γ' : Ctx} {x : String} {n : Nat} (h : Γ.reinit x n = some Γ') :
    Ctx.HeldLe Γ' Γ := by
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Ctx.HeldLe.reown x K).trans (Ctx.HeldLe.kill hK)

theorem Ctx.HeldLe.callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') : Ctx.HeldLe Γ' Γ := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact Ctx.HeldLe.use h

theorem Ctx.HeldLe.finUse {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (hu : finUse p h caps Γ hs = some Γ') : Ctx.HeldLe Γ' Γ := by
  unfold KW.W2.finUse at hu
  split at hu
  · cases hu; exact Ctx.HeldLe.refl Γ
  · exact Ctx.HeldLe.use hu

theorem Entry.HeldLe.join {a b e c : Entry} (h : a.join p b = some e) (ha : Entry.HeldLe a c)
    (hb : Entry.HeldLe b c) : Entry.HeldLe e c := by
  intro r hc hr
  obtain ⟨ra, rfl, hra, hsa⟩ := ha r hc hr
  obtain ⟨rb, rfl, -, hsb⟩ := hb r hc hr
  simp only [Entry.join] at h
  split at h
  · cases h
    refine ⟨_, rfl, hra, fun o ho => ?_⟩
    rcases List.mem_append.mp (List.mem_eraseDups.mp ho) with ho | ho
    · exact hsa o ho
    · exact hsb o ho
  · contradiction

theorem Ctx.HeldLe.join {Γ Δ J X : Ctx} (h : Ctx.join p Γ Δ = some J) (hΓ : Ctx.HeldLe Γ X)
    (hΔ : Ctx.HeldLe Δ X) : Ctx.HeldLe J X := by
  induction X generalizing Γ Δ J with
  | nil =>
    cases Γ with
    | cons => exact absurd hΓ id
    | nil =>
      cases Δ with
      | cons => exact absurd hΔ id
      | nil => simp only [Ctx.join, Option.some.injEq] at h; subst h; trivial
  | cons zc X ih =>
    cases Γ with
    | nil => exact absurd hΓ id
    | cons xa Γ =>
      cases Δ with
      | nil => exact absurd hΔ id
      | cons yb Δ =>
        obtain ⟨x, a⟩ := xa
        obtain ⟨y, b⟩ := yb
        simp only [Ctx.join] at h
        split at h
        · split at h
          · rename_i e r he hr
            cases h
            exact ⟨hΓ.1, Entry.HeldLe.join he hΓ.2.1 hΔ.2.1, ih hr hΓ.2.2 hΔ.2.2⟩
          · contradiction
        · contradiction

theorem Ctx.HeldLe.joinAll : ∀ {Γ J X : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J →
    Ctx.HeldLe Γ X → (∀ L ∈ Ls, Ctx.HeldLe L X) → Ctx.HeldLe J X
  | Γ, J, X, [], h, hs, _ => by
    simp only [KW.W2.joinAll, Option.some.injEq] at h; subst h; exact hs
  | Γ, J, X, L :: Ls, h, hs, hL => by
    simp only [KW.W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact Ctx.HeldLe.joinAll h (Ctx.HeldLe.join hJ' hs (hL L (by simp)))
        (fun L' hL' => hL L' (List.mem_cons_of_mem _ hL'))
    · contradiction

/-! ## `chk` keeps held borrows -/

/-- Every abort point's context keeps `Γ`'s held borrows. -/
abbrev ArrsHeld (A : List Arr) (Γ : Ctx) : Prop := ∀ a ∈ A, Ctx.HeldLe a.ctx Γ

theorem ArrsHeld.nil {Γ : Ctx} : ArrsHeld [] Γ := fun _ h => by cases h

theorem ArrsHeld.append {a b : List Arr} {Γ : Ctx} (ha : ArrsHeld a Γ) (hb : ArrsHeld b Γ) :
    ArrsHeld (a ++ b) Γ := fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem ArrsHeld.trans {A : List Arr} {Γ Δ : Ctx} (h : ArrsHeld A Γ) (h' : Ctx.HeldLe Γ Δ) :
    ArrsHeld A Δ := fun r hr => (h r hr).trans h'

theorem ArrsHeld.single {r : Arr} {Γ : Ctx} (h : Ctx.HeldLe r.ctx Γ) : ArrsHeld [r] Γ :=
  fun r' hr => by simp at hr; subst hr; exact h

private theorem joinOut_held {Γ : Ctx} {ot oe j : Out} (h : joinOut p ot oe = some j)
    (ht : Ctx.HeldLe ot.ctx Γ ∧ ArrsHeld ot.arr Γ) (he : Ctx.HeldLe oe.ctx Γ ∧ ArrsHeld oe.arr Γ) :
    Ctx.HeldLe j.ctx Γ ∧ ArrsHeld j.arr Γ := by
  have ha := ht.2.append he.2
  unfold joinOut at h
  split at h
  · cases h; exact ⟨he.1, ha⟩
  split at h
  · cases h; exact ⟨ht.1, ha⟩
  split at h
  · contradiction
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨Ctx.HeldLe.join hJ ht.1 he.1, ha⟩

private theorem joinArms_held {Γ : Ctx} : ∀ {o : Out} {os : List Out} {j : Out},
    joinArms p o os = some j → (∀ x ∈ o :: os, Ctx.HeldLe x.ctx Γ ∧ ArrsHeld x.arr Γ) →
    Ctx.HeldLe j.ctx Γ ∧ ArrsHeld j.arr Γ
  | o, [], j, h, ho => by
    simp only [joinArms, Option.some.injEq] at h; subst h; exact ho o (by simp)
  | o, o' :: os, j, h, ho => by
    simp only [joinArms, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hj⟩ := h
    refine joinArms_held hj fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_held hm (ho o (by simp)) (ho o' (by simp))
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem ArrsHeld.finArrs {h : HandlerDecl} {caps : List String} {Γ : Ctx} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' → ArrsHeld rs Γ → ArrsHeld rs' Γ
  | [], rs', hf, _ => by
    simp only [KW.W2.finArrs, Option.some.injEq] at hf; subst hf; exact ArrsHeld.nil
  | r :: rs, rs', hf, ha => by
    simp only [KW.W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Ctx.HeldLe.finUse hL).trans (ha r (by simp))
      · exact ArrsHeld.finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · contradiction

theorem Entry.HeldLe.hold (e : Entry) : Entry.HeldLe e.hold e := by
  intro r he hr
  subst he
  exact ⟨r, rfl, hr, fun _ h => h⟩

theorem Entry.HeldLe.unhold (e : Entry) : Entry.HeldLe e.unhold e := by
  intro r he hr
  subst he
  exact ⟨r, rfl, hr, fun _ h => h⟩

/-- Rewriting one level by an entry map that keeps held borrows (`hold`, `unhold`). -/
theorem Ctx.HeldLe.modAt {f : Entry → Entry} (hf : ∀ e, Entry.HeldLe (f e) e) :
    ∀ (Γ : Ctx) (n : Nat), Ctx.HeldLe (Γ.modAt n f) Γ
  | [], _ => trivial
  | (y, e) :: Γ, n => by
    simp only [Ctx.modAt]
    split
    · exact ⟨rfl, hf e, Ctx.HeldLe.refl Γ⟩
    · exact ⟨rfl, Entry.HeldLe.refl e, Ctx.HeldLe.modAt hf Γ n⟩

set_option maxHeartbeats 2000000

mutual
/-- `chk` keeps every borrow local a guard holds as it was held, with no new origin: in what it
continues with and at every abort point (decision 682). -/
theorem chk_held : ∀ (e : Expr) {Γ : Ctx} {o : Out}, chk p C Γ e = some o →
    Ctx.HeldLe o.ctx Γ ∧ ArrsHeld o.arr Γ
  | .unit _, Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .int .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .bool .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .str .., Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .coin _, Γ, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .read _ q, Γ, _, h => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · split at h
        · contradiction
        cases h
        refine ⟨?_, ArrsHeld.nil⟩
        split
        · exact Ctx.HeldLe.refl Γ
        · exact Ctx.HeldLe.disown x Γ
      · split at h
        · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
        · contradiction
      · split at h
        · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
        · contradiction
      · contradiction
    | field q f =>
      simp only [chk] at h
      cases hf : fieldRead p Γ q f <;> simp [hf] at h
      subst h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    | _ =>
      simp only [chk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩)
        | (cases h; exact ⟨Ctx.HeldLe.setField Γ _ _, ArrsHeld.nil⟩)
  | .borrow _ q, Γ, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · contradiction
  | .borrowMut _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨Ctx.HeldLe.kill hR, ArrsHeld.nil⟩)
      | simp at h
  | .assign _ q e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i o ho
    have ⟨h1, a1⟩ := chk_held e ho
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · split at h
      · rename_i n r hl hf
        split at h
        · contradiction
        · rename_i hc
          obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨(Ctx.HeldLe.setOs_of (Ctx.HeldLe.kill hk) fun r' hr' => ?_).trans h1, a1⟩
          rw [hf] at hr'
          cases hr'
          simp only [Bool.or_eq_true, not_or] at hc
          simpa using hc.1.2
      · split at h
        · contradiction
        · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨(Ctx.HeldLe.kill hk).trans h1, a1⟩
      · split at h
        · contradiction
        · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨(Ctx.HeldLe.reinit hk).trans h1, a1⟩
      · contradiction
    · repeat' split at h
      all_goals first
        | contradiction
        | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
           first
             | exact ⟨(Ctx.HeldLe.retire hk).trans h1, a1⟩
             | exact ⟨(Ctx.HeldLe.kill hk).trans h1, a1⟩)
    · split at h
      · split at h
        · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨(Ctx.HeldLe.killSharedIn _ _ hk).trans h1, a1⟩
        · contradiction
      · contradiction
    · contradiction
  | .let_ _ x ann init body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ⟨h1, a1⟩ := chk_held init hi
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        have ⟨h2, a2⟩ := chk_held body hb
        refine ⟨(Ctx.HeldLe.prune _).trans (h2.tail.trans h1), a1.append fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (Ctx.HeldLe.tail' (a2 r' hr')).trans h1
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := chk_held a ha
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have ⟨h2, a2⟩ := chk_held b hb
      cases h
      exact ⟨h2.trans h1, a1.append (a2.trans h1)⟩
  | .if_ _ c t e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have ⟨h1, a1⟩ := chk_held c hc
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have ⟨h2, a2⟩ := chk_held e hoe
      have ⟨h3, a3⟩ := chk_held t hot
      have ha := (a1.append (a3.trans h1)).append (a2.trans h1)
      split at h
      · cases h; exact ⟨h2.trans h1, ha⟩
      split at h
      · cases h; exact ⟨h3.trans h1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨Ctx.HeldLe.join hj (h3.trans h1) (h2.trans h1), ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have ⟨h1, a1⟩ := chk_held a ha
    split at h
    · cases h; exact ⟨h1, a1⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have ⟨h2, a2⟩ := chk_held b hb
    split at h
    · cases h; exact ⟨h2.trans h1, a1.append (a2.trans h1)⟩
    split at h
    · contradiction
    · cases h; exact ⟨h2.trans h1, a1.append (a2.trans h1)⟩
  | .structLit .., Γ, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · contradiction
  | .destroy _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · cases h
          refine ⟨?_, ArrsHeld.nil⟩
          split
          · exact Ctx.HeldLe.refl Γ
          · exact Ctx.HeldLe.disown x Γ
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · contradiction
  | .discard _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨Ctx.HeldLe.disown x Γ, ArrsHeld.nil⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, ArrsHeld.nil⟩
        split
        · exact Ctx.HeldLe.refl Γ
        · exact Ctx.HeldLe.disown x Γ
      · contradiction
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    · contradiction
  | .event _ a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have h1 := chk_held a ha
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
      have ⟨h1, a1⟩ := chkArgs_held args hargs
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      rename_i Γk hk
      have hk' := (Ctx.HeldLe.callUse hk).trans h1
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
          have ⟨h1, a1⟩ := chkArgs_held args hargs
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · split at h
            · cases h; exact ⟨h1, a1.append (ArrsHeld.single h1)⟩
            · contradiction
          · cases h; exact ⟨h1, a1⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          have ⟨h1, a1⟩ := chkArgs_held args hargs
          split at h
          · cases h; exact ⟨h1, a1⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk' := (Ctx.HeldLe.use hk).trans h1
          split at h
          · split at h
            · cases h; exact ⟨hk', a1.append (ArrsHeld.single hk')⟩
            · contradiction
          · cases h; exact ⟨hk', a1⟩
      · contradiction
    · contradiction
  | .with_ _ c hn' caps args body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          have ⟨h0, a0⟩ := chkArgs_held args hargs
          split at h
          · cases h; exact ⟨h0, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            have ⟨hb1, hb2⟩ := chk_held body hb
            have hΓb : Ctx.HeldLe Γb Γ0 := hb1.tail
            have hown : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), Ctx.HeldLe L Γ0 :=
              fun L hL => by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact (hb2 r (List.mem_filter.mp hr).1).tail'
            split at h
            · contradiction
            · rename_i Γj hj
              have h2 : Ctx.HeldLe Γj Γ0 := by
                split at hj
                · split at hj
                  · cases hj; exact hΓb
                  · rename_i L Ls hLs
                    exact Ctx.HeldLe.joinAll hj (hown L (by rw [hLs]; simp))
                      (fun L' hL' => hown L' (by rw [hLs]; exact List.mem_cons_of_mem _ hL'))
                · exact Ctx.HeldLe.joinAll hj hΓb hown
              have hpass : ArrsHeld ((arr.filter (·.cap != c)).map Arr.tail) Γ0 := fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact (hb2 r' (List.mem_filter.mp hr').1).tail'
              have hesc : ∀ hd' ce', ArrsHeld (withEscs hd' ce' caps c arr) Γ0 := fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := withEscs_mem hr
                rw [escArrs_ctx hr]; exact (hb2 r' hr').tail'
              split at h
              · rename_i Γa pe hfu hfa
                have ha : Ctx.HeldLe Γa Γ :=
                  ((Ctx.HeldLe.finUse hfu).trans ((Ctx.HeldLe.prune _).trans h2)).trans h0
                have hpe : ArrsHeld pe Γ := (ArrsHeld.finArrs hfa (hpass.append (hesc _ _))).trans h0
                have hfin : ∀ (E : Nat → List String), ArrsHeld (escArrs E caps Γa) Γ :=
                  fun E r hr => by rw [escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, (a0.append hpe).append (hfin _)⟩
                  | exact ⟨ha, (a0.append hpe).append ArrsHeld.nil⟩)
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
        refine ⟨Ctx.HeldLe.restore _ (chk_held x hx).1, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := guardArrs_mem harr r' hr'
        exact (chk_held g hog').1.trans ((Ctx.HeldLe.prune _).trans
          (Ctx.HeldLe.restore _ ((chk_held x hx).2 r hr)))
  | .abort _ x, Γ, _, h => by
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      have ⟨h1, a1⟩ := chk_held x hx
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, a1.append (ArrsHeld.single h1)⟩
      · contradiction
  | .match_ _ none x pats bodies, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have ⟨h1, a1⟩ := chk_held x hx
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
          have hj' := joinArms_held hj (armOuts_held pats bodies hA)
          exact ⟨hj'.1.trans h1, a1.append (hj'.2.trans h1)⟩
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
        | nil => simp only at h; cases h; exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
        | cons o os' =>
          simp only at h
          exact joinArms_held h (armRefs_held pats bodies hA)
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
    exact chkArgs_held args hr
  | .resume _ k v, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      have ⟨h1, a1⟩ := chk_held v hv
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨(Ctx.HeldLe.disown k _).trans h1, a1⟩
      · contradiction
    · contradiction
  | .cancel _ k, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨Ctx.HeldLe.disown k Γ, ArrsHeld.nil⟩
      · contradiction
    · contradiction
  | .queue .., _, _, h | .push .., _, _, h
  | .pop .., _, _, h | .dropEmpty .., _, _, h => by simp [chk] at h
  -- WR stub group S1: `check₂`'s WR arms hold no fewer locals
  | .fieldLit _ _ _ args, _, _, h => by
    obtain ⟨_, _, _, -, hc, -, -⟩ := chk_fieldLit_eq h
    exact chkArgs_held args hc
  | .new _ _ lit, _, _, h => by
    obtain ⟨_, ol, -, hl, rfl⟩ := chk_new_eq h
    exact chk_held (o := ol) lit hl
  | .arena .., Γ, _, h => by
    obtain ⟨-, rfl⟩ := chk_arena_eq h
    exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
  | .activate _ _ body, Γ, _, h => by
    obtain ⟨n, ob, -, -, hb, ha⟩ := chk_activate_eq h
    obtain ⟨y, Γb, hc, rfl⟩ := actOut_eq ha
    have ⟨h1, a1⟩ := chk_held body hb
    have hm : Ctx.HeldLe (Γ.modAt n Entry.hold) Γ := Ctx.HeldLe.modAt Entry.HeldLe.hold Γ n
    rw [hc] at h1
    refine ⟨(Ctx.HeldLe.modAt Entry.HeldLe.unhold Γb n).trans (h1.tail.trans hm), fun r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact (Ctx.HeldLe.modAt Entry.HeldLe.unhold _ n).trans ((a1 r' hr').tail'.trans hm)
  | .allocRef _ _ _ e, _, _, h => by
    obtain ⟨_, ov, -, hv, hr⟩ := chk_allocRef_eq h
    obtain ⟨hc, ha, -⟩ := refOut_eq hr
    rw [hc, ha]
    exact chk_held e hv

theorem chkArgs_held : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ done ts es = some r →
    Ctx.HeldLe r.1 Γ ∧ ArrsHeld r.2.1 Γ
  | [], Γ, _, ts, _, h => by
    cases ts with
    | nil =>
      simp only [chkArgs, Option.some.injEq] at h; subst h
      exact ⟨Ctx.HeldLe.refl Γ, ArrsHeld.nil⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, h => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have ⟨h1, a1⟩ := chk_held e ho
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, a1⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          have ⟨h2, a2⟩ := chkArgs_held es hr
          split at h
          · cases h
            refine ⟨h2.tail.trans h1, a1.append fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact (Ctx.HeldLe.tail' (a2 x' hx')).trans h1
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have ⟨h2, a2⟩ := chkArgs_held es hr
          cases h
          exact ⟨h2.trans h1, a1.append (a2.trans h1)⟩

theorem armOuts_held : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, armOuts p C Γ en pats bodies = some os →
    ∀ x ∈ os, Ctx.HeldLe x.ctx Γ ∧ ArrsHeld x.arr Γ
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
    have hb := chk_held body hob
    have hlen : (bs.reverse.map fun b => (b.1, Entry.loc b.2 true)).length = bs.length := by simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨(Ctx.HeldLe.prune _).trans ?_, fun r hr => ?_⟩
      · rw [popBinds_drop _ hΓ', List.length_reverse, ← hlen]
        exact Ctx.HeldLe.drop_app _ (by rw [← pushBinds_eq]; exact hb.1)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        rw [← hlen]
        exact Ctx.HeldLe.drop_app _ (by rw [← pushBinds_eq]; exact hb.2 r0 hr0)
    · exact armOuts_held pats bodies hos' x hx
  | [], _ :: _, _, _, _, h => by simp [armOuts] at h
  | _ :: _, [], _, _, _, h => by simp [armOuts] at h

theorem armRefs_held : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out}, armRefs p C Γ en mt sos pats bodies = some os →
    ∀ x ∈ os, Ctx.HeldLe x.ctx Γ ∧ ArrsHeld x.arr Γ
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
    have hb := chk_held body hob
    have hlen : (bs.reverse.map fun b => (b.1, Entry.ref ⟨.ref b.2, sos, mt, false⟩)).length =
        bs.length := by simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨(Ctx.HeldLe.prune _).trans ?_, fun r hr => ?_⟩
      · rw [popRefs_drop _ hΓ', List.length_reverse, ← hlen]
        exact Ctx.HeldLe.drop_app _ (by rw [← pushRefs_eq]; exact hb.1)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        rw [← hlen]
        exact Ctx.HeldLe.drop_app _ (by rw [← pushRefs_eq]; exact hb.2 r0 hr0)
    · exact armRefs_held pats bodies hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [armRefs] at h

end

set_option maxHeartbeats 200000

/-- An arm's context once its binders come off keeps the held borrows of the context it started
in. -/
theorem popBinds_held {Γ Γ' : Ctx} {bs : List (String × Ty)} {body : Expr} {ob : Out} {t : Ty}
    (hb : chk p C (pushBinds bs Γ) body = some ob) (hp : popBinds p t bs.reverse ob.ctx = some Γ') :
    Ctx.HeldLe Γ' Γ := by
  have hlen : (bs.reverse.map fun b => (b.1, Entry.loc b.2 true)).length = bs.length := by simp
  rw [popBinds_drop _ hp, List.length_reverse, ← hlen]
  exact Ctx.HeldLe.drop_app _ (by rw [← pushBinds_eq]; exact (chk_held body hb).1)

theorem popRefs_held {Γ Γ' : Ctx} {bs : List (String × Ty)} {body : Expr} {ob : Out} {mt : Bool}
    {sos : List Node} (hb : chk p C (pushRefs mt sos bs Γ) body = some ob)
    (hp : popRefs bs.reverse ob.ctx = some Γ') : Ctx.HeldLe Γ' Γ := by
  have hlen : (bs.reverse.map fun b => (b.1, Entry.ref ⟨.ref b.2, sos, mt, false⟩)).length =
      bs.length := by simp
  rw [popRefs_drop _ hp, List.length_reverse, ← hlen]
  exact Ctx.HeldLe.drop_app _ (by rw [← pushRefs_eq]; exact (chk_held body hb).1)

end KW.Soundness
