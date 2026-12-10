/-
Reasoning about `KW.Check`'s state monad for the refinement proof: every action only grows the
report and the instances reached, and keeps the mute depth, the program, the known summaries and
the divergence list (`Fr`); `QS m s P` says that if `m` reports nothing from `s`, `P` holds of
its result.
-/
module

public import KW.Check

@[expose] public section

namespace KW.Refine
open KW.Check

structure Keeps (s s' : St) : Prop where
  diags : s.diags <+: s'.diags
  /-- Uids are only handed out (`freshUid`), never taken back. -/
  uid : s.nextUid ≤ s'.nextUid
  mute : s'.mute = s.mute
  prog : s'.prog = s.prog
  known : s'.known = s.known
  diverging : s'.diverging = s.diverging
  reached : s.reached <+: s'.reached

theorem Keeps.refl (s : St) : Keeps s s :=
  ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩

theorem Keeps.trans {a b c : St} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h1.diags.trans h2.diags, Nat.le_trans h1.uid h2.uid, h2.mute.trans h1.mute, h2.prog.trans h1.prog, h2.known.trans h1.known,
   h2.diverging.trans h1.diverging, h1.reached.trans h2.reached⟩

/-- `m` keeps what `Keeps` keeps, from every state. -/
def Fr {α} (m : M α) : Prop := ∀ s, Keeps s (m.run s).2

/-- `s'` reported nothing beyond `s`. -/
def Quiet (s s' : St) : Prop := s'.diags = s.diags

/-- If `m` reports nothing from `s`, `P` holds of its value and final state. -/
def QS {α} (m : M α) (s : St) (P : α → St → Prop) : Prop :=
  Quiet s (m.run s).2 → P (m.run s).1 (m.run s).2

section
variable {α β : Type}

theorem fr_pure (a : α) : Fr (pure a : M α) := fun s => Keeps.refl s

theorem fr_bind {x : M α} {f : α → M β} (hx : Fr x) (hf : ∀ a, Fr (f a)) : Fr (x >>= f) :=
  fun s => Keeps.trans (hx s) (hf (x.run s).1 (x.run s).2)

theorem fr_get : Fr (get : M St) := fun s => Keeps.refl s

theorem fr_modifyGet {g : St → α × St} (h : ∀ s, Keeps s (g s).2) : Fr (modifyGet g : M α) := h

theorem fr_ite {c : Prop} [Decidable c] {x y : M α} (hx : Fr x) (hy : Fr y) :
    Fr (if c then x else y) := by
  split <;> assumption

theorem fr_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → M (ForInStep β)}
    (h : ∀ a b, Fr (f a b)) : Fr (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact fr_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine fr_bind (h a init) fun r => ?_
    cases r with
    | done b => exact fr_pure _
    | yield b => exact ih

theorem keeps_errBlamed (s : St) (r : String) (l : Nat) (m : String) (b : Blame) :
    Keeps s (if s.mute == 0 then { s with diags := s.diags ++ [⟨r, l, m, [b ++ s.under], none⟩] } else s) := by
  split
  · exact ⟨List.prefix_append _ _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  · exact Keeps.refl s

theorem fr_errBlamed (r : String) (l : Nat) (m : String) (b : Blame) : Fr (errBlamed r l m b) :=
  fun s => keeps_errBlamed s r l m b

theorem fr_errMsg (r : String) (l : Nat) (m : String) : Fr (errMsg r l m) := fr_errBlamed r l m []

theorem fr_err (r : String) (l : Nat) : Fr (err r l) := fr_errMsg r l ""

theorem keeps_errLoan (s : St) (l : Nat) (k : Option LoanKey) :
    Keeps s (if s.mute == 0 then
      { s with diags := s.diags ++ [{ rule := "R-Loan", line := l, blame := [s.under], loan := k }] }
      else s) := by
  split
  · exact ⟨List.prefix_append _ _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩
  · exact Keeps.refl s

theorem fr_errLoan (l : Nat) (k : Option LoanKey) : Fr (errLoan l k) := fun s => keeps_errLoan s l k

/-! ## Quiet specs -/

theorem qs_pure {a : α} {s : St} {P : α → St → Prop} (h : P a s) : QS (pure a : M α) s P :=
  fun _ => h

theorem qs_of {m : M α} {s : St} {P : α → St → Prop} (h : P (m.run s).1 (m.run s).2) : QS m s P :=
  fun _ => h

theorem prefix_eq_of {α} {a b c : List α} (h1 : a <+: b) (h2 : b <+: c) (h3 : c = a) : b = a := by
  subst h3
  exact List.IsPrefix.eq_of_length (h2) (Nat.le_antisymm h2.length_le h1.length_le)

theorem qs_bind {x : M α} {f : α → M β} {s : St} {P : β → St → Prop} (hx : Fr x)
    (hf : ∀ a, Fr (f a)) (h : QS x s fun a s1 => Keeps s s1 → QS (f a) s1 P) :
    QS (x >>= f) s P := by
  intro hq
  have k1 := hx s
  have k2 := hf (x.run s).1 (x.run s).2
  have e1 : (x.run s).2.diags = s.diags := prefix_eq_of k1.diags k2.diags hq
  refine h e1 k1 ?_
  change ((f (x.run s).1).run (x.run s).2).2.diags = (x.run s).2.diags
  rw [e1]; exact hq

theorem qs_mono {m : M α} {s : St} {P Q : α → St → Prop} (h : QS m s P)
    (hpq : ∀ a s', P a s' → Q a s') : QS m s Q := fun hq => hpq _ _ (h hq)

theorem qs_and {m : M α} {s : St} {P Q : α → St → Prop} (h1 : QS m s P) (h2 : QS m s Q) :
    QS m s fun a s' => P a s' ∧ Q a s' := fun hq => ⟨h1 hq, h2 hq⟩

theorem qs_get {s : St} {P : St → St → Prop} (h : P s s) : QS (get : M St) s P := fun _ => h

theorem qs_modify {g : St → St} {s : St} {P : Unit → St → Prop} (h : P () (g s)) :
    QS (modify g : M Unit) s P := fun _ => h

theorem qs_ite {c : Prop} [Decidable c] {x y : M α} {s : St} {P : α → St → Prop}
    (hx : c → QS x s P) (hy : ¬ c → QS y s P) : QS (if c then x else y) s P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- An error reported while not muted makes every quiet spec vacuous. -/
theorem qs_errBlamed {r : String} {l : Nat} {m : String} {b : Blame} {s : St}
    {P : Unit → St → Prop} (hm : s.mute = 0) : QS (errBlamed r l m b) s P := by
  intro h
  exfalso
  change (if s.mute == 0 then { s with diags := s.diags ++ [⟨r, l, m, [b ++ s.under], none⟩] } else s).diags = s.diags at h
  simp [hm] at h

theorem qs_errMsg {r : String} {l : Nat} {m : String} {s : St} {P : Unit → St → Prop}
    (hm : s.mute = 0) : QS (errMsg r l m) s P := qs_errBlamed hm

theorem qs_err {r : String} {l : Nat} {s : St} {P : Unit → St → Prop} (hm : s.mute = 0) :
    QS (err r l) s P := qs_errMsg hm

theorem qs_errLoan {l : Nat} {k : Option LoanKey} {s : St} {P : Unit → St → Prop} (hm : s.mute = 0) :
    QS (errLoan l k) s P := by
  intro h
  exfalso
  change (if s.mute == 0 then
    { s with diags := s.diags ++ [{ rule := "R-Loan", line := l, blame := [s.under], loan := k }] }
    else s).diags = s.diags at h
  simp [hm] at h

/-- An error followed by anything. -/
theorem qs_err_bind {r : String} {l : Nat} {f : Unit → M β} {s : St} {P : β → St → Prop}
    (hm : s.mute = 0) (hf : ∀ a, Fr (f a)) : QS (err r l >>= f) s P :=
  qs_bind (fr_err r l) hf (qs_err hm)

end

end KW.Refine
