/-
Immortal borrows (decision 1161): a context of W₂ entries and borrows whose origins are all
outside the code unit (`ImmCtx`). `check₂`'s borrow machinery leaves such a borrow alone: a use or
a kill reaches only `.state`/`.variant` nodes, `prune` only storage with a level, `reach` only
`.loc` nodes; a guard's view kills it, `hold` and `restore` keep it, a join keeps it. `chk_imm`:
`check₂` of W₂ code keeps an `ImmCtx` one. The context and origins are generalised over a set `P`
of immortal nodes holding `.stale` (`ImmSide`, decision 1511): a function's code borrows only
`.ext` (or what is dead), a clause's only `.frame`.
-/
module

public import KW.Refine.Rel
public import KW.Refine.W2Tys
public import KW.Soundness.Reach

@[expose] public section

namespace KW.Refine

/-- A set of nodes outside the unit that a kill stays in (`RefE.kill` gives `[.stale]`). -/
class ImmSide (P : W2.Node → Prop) : Prop where
  imm : ∀ n, P n → ImmNode n
  stale : P .stale

instance : ImmSide ImmNode := ⟨fun _ h => h, trivial⟩

instance : ImmSide (SideNode .ext) := ⟨fun n h => by rcases h with rfl | rfl <;> trivial, .inr rfl⟩
instance : ImmSide (SideNode .frame) := ⟨fun n h => by rcases h with rfl | rfl <;> trivial, .inr rfl⟩

variable {P : W2.Node → Prop}

/-- A set of nodes holding `.stale`: a kill stays in it. -/
class StaleIn (P : W2.Node → Prop) : Prop where
  stale : P .stale

instance [ImmSide P] : StaleIn P := ⟨ImmSide.stale⟩

/-- `P` nodes or a local of the unit by its level (`&x`, S1b). -/
def LocP (P : W2.Node → Prop) (n : W2.Node) : Prop := P n ∨ ∃ k, n = .loc k ∨ n = .variant k none

instance [StaleIn P] : StaleIn (LocP P) := ⟨.inl StaleIn.stale⟩

instance : StaleIn LocNode := ⟨trivial⟩

/-- An entry of an `ImmCtxP P`: a W₂ one, a borrow of `P` nodes, a capability instance
(decision 2483), or `self` of a handler with fields (slice B). -/
def ImmEP (P : W2.Node → Prop) (e : W2.Entry) : Prop :=
  e.old = true ∨ (∃ r, e = .ref r ∧ ImmRefP P r) ∨ (∃ i, e = .inst i) ∨
    ∃ hn own, e = .selfS hn own

/-- An entry of an `ImmCtx`: a W₂ one, an immortal borrow, a capability instance or a `self`. -/
abbrev ImmE (e : W2.Entry) : Prop := ImmEP ImmNode e

theorem ImmRefP.mono {Q : W2.Node → Prop} {r : W2.RefE} (h : ImmRefP P r) (hq : ∀ n, P n → Q n) :
    ImmRefP Q r :=
  fun n hn => hq n (h n hn)

theorem ImmEP.mono {Q : W2.Node → Prop} {e : W2.Entry} (h : ImmEP P e) (hq : ∀ n, P n → Q n) :
    ImmEP Q e :=
  h.imp id (Or.imp (fun ⟨r, he, hr⟩ => ⟨r, he, hr.mono hq⟩) id)

theorem ImmEP.ref {r : W2.RefE} (h : ImmEP P (.ref r)) : ImmRefP P r := by
  rcases h with h | ⟨r', he, hr⟩ | ⟨i, he⟩ | ⟨_, _, he⟩
  · simp [W2.Entry.old] at h
  · cases he; exact hr
  · cases he
  · cases he

theorem ImmEP.selfS {h : String} {o : Option (List (String × Bool))} : ImmEP P (.selfS h o) :=
  .inr (.inr (.inr ⟨_, _, rfl⟩))

theorem ImmNode.lvl {n : W2.Node} (h : ImmNode n) : n.lvl = none := by
  cases n <;> simp_all [ImmNode, W2.Node.lvl]

theorem ImmRefP.kill [StaleIn P] {r : W2.RefE} (_h : ImmRefP P r) : ImmRefP P r.kill :=
  fun n hn => by simp [W2.RefE.kill] at hn; subst hn; exact StaleIn.stale

theorem ImmEP.disown [StaleIn P] {e : W2.Entry} (h : ImmEP P e) : ImmEP P e.disown := by
  rcases h with h | ⟨r, rfl, hr⟩ | ⟨i, rfl⟩ | ⟨hn, own, rfl⟩
  · cases e <;> simp_all [ImmEP, W2.Entry.old, W2.Entry.disown]
  · simp only [W2.Entry.disown]
    split
    · exact .inr (.inl ⟨_, rfl, hr⟩)
    · exact .inr (.inl ⟨_, rfl, hr.kill⟩)
  · exact .inr (.inr (.inl ⟨i, rfl⟩))
  · cases own <;> exact ImmEP.selfS

theorem ImmEP.hold {e : W2.Entry} (h : ImmEP P e) : ImmEP P e.hold := by
  unfold W2.Entry.hold
  split
  · exact .inl rfl
  · exact h

theorem ImmEP.restore {a : W2.Entry} (h : ImmEP P a) (b : W2.Entry) : ImmEP P (a.restore b) := by
  unfold W2.Entry.restore
  split
  · exact .inl rfl
  · exact h

theorem ImmEP.join {p : Program} {a b e : W2.Entry} (ha : ImmEP P a) (hb : ImmEP P b)
    (h : W2.Entry.join p a b = some e) : ImmEP P e := by
  unfold W2.Entry.join at h
  split at h
  · split at h
    · cases h; exact .inl rfl
    · cases h
  · split at h
    · cases h; exact .inl rfl
    · cases h
  · split at h
    · cases h; exact .inl rfl
    · cases h
  · cases h; exact .inl rfl
  · split at h
    · cases h
      have h1 := ha.ref
      have h2 := hb.ref
      refine .inr (.inl ⟨_, rfl, fun n hn => ?_⟩)
      rcases List.mem_append.mp (List.mem_eraseDups.mp hn) with hn | hn
      · exact h1 n hn
      · exact h2 n hn
    · cases h
  · split at h
    · cases h; exact .inr (.inr (.inl ⟨_, rfl⟩))
    · cases h
  · split at h
    · obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact ImmEP.selfS
    · cases h
  · cases h

/-- Joined borrows (`Entry.join` unions their origins) keep `RefOK`. -/
theorem RefOK.join {r1 r2 : W2.RefE} (h1 : RefOK r1) (h2 : RefOK r2) :
    RefOK { r1 with os := (r1.os ++ r2.os).eraseDups } :=
  ⟨fun n hn => (List.mem_append.mp (List.mem_eraseDups.mp hn)).elim (h1.1 n) (h2.1 n), h1.2⟩

/-! ## Contexts -/

theorem ImmCtxP.mono {Q : W2.Node → Prop} {Γ : W2.Ctx} (h : ImmCtxP P Γ) (hq : ∀ n, P n → Q n) :
    ImmCtxP Q Γ :=
  fun e he => ImmEP.mono (h e he) hq

/-- An `ImmCtxP P` context is an `ImmCtx` one. -/
theorem ImmCtxP.imm [ImmSide P] {Γ : W2.Ctx} (h : ImmCtxP P Γ) : ImmCtx Γ := h.mono ImmSide.imm

theorem ImmCtxP.nil : ImmCtxP P [] := fun _ h => nomatch h

theorem ImmCtxP.cons {y : String} {e : W2.Entry} {Γ : W2.Ctx} (he : ImmEP P e) (h : ImmCtxP P Γ) :
    ImmCtxP P ((y, e) :: Γ) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem ImmCtxP.head {y : String} {e : W2.Entry} {Γ : W2.Ctx} (h : ImmCtxP P ((y, e) :: Γ)) : ImmEP P e :=
  h _ List.mem_cons_self

theorem ImmCtxP.tail' {y : String} {e : W2.Entry} {Γ : W2.Ctx} (h : ImmCtxP P ((y, e) :: Γ)) :
    ImmCtxP P Γ := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem ImmCtxP.sub {Γ Δ : W2.Ctx} (h : ImmCtxP P Γ) (hs : ∀ x ∈ Δ, x ∈ Γ) : ImmCtxP P Δ :=
  fun x hx => h x (hs x hx)

theorem ImmCtxP.tail {Γ : W2.Ctx} (h : ImmCtxP P Γ) : ImmCtxP P Γ.tail :=
  h.sub fun _ hx => List.mem_of_mem_tail hx

theorem ImmCtxP.drop {Γ : W2.Ctx} (h : ImmCtxP P Γ) (k : Nat) : ImmCtxP P (Γ.drop k) :=
  h.sub fun _ hx => List.mem_of_mem_drop hx

/-- What `find` gives in an `ImmCtxP P`: an old entry or a borrow of `P` nodes. -/
theorem find_imm {Γ : W2.Ctx} (h : ImmCtxP P Γ) : ∀ {x : String} {e : W2.Entry},
    Γ.find x = some e → ImmEP P e := by
  induction Γ with
  | nil => intro x e hf; simp [W2.Ctx.find] at hf
  | cons ye Γ ih =>
    obtain ⟨y, e'⟩ := ye
    intro x e hf
    simp only [W2.Ctx.find] at hf
    split at hf
    · cases hf; exact h.head
    · exact ih h.tail' hf

theorem ImmCtxP.disown [StaleIn P] {Γ : W2.Ctx} (h : ImmCtxP P Γ) (x : String) :
    ImmCtxP P (Γ.disown x) := by
  induction Γ with
  | nil => exact ImmCtxP.nil
  | cons ye Γ ih =>
    obtain ⟨y, e⟩ := ye
    simp only [W2.Ctx.disown]
    split
    · exact .cons h.head.disown h.tail'
    · exact .cons h.head (ih h.tail')

/-- A borrow local taking `P` origins keeps `ImmCtxP P`. -/
theorem ImmCtxP.setOs {Γ : W2.Ctx} (h : ImmCtxP P Γ) (x : String) {os : List W2.Node}
    (hos : ∀ n ∈ os, P n) : ImmCtxP P (Γ.setOs x os) := by
  induction Γ with
  | nil => exact ImmCtxP.nil
  | cons ye Γ ih =>
    obtain ⟨y, e⟩ := ye
    simp only [W2.Ctx.setOs]
    split
    · refine .cons ?_ h.tail'
      split
      · exact .inr (.inl ⟨_, rfl, hos⟩)
      · exact h.head
    · exact .cons h.head (ih h.tail')

/-- Re-owning a local keeps `ImmCtxP P`. -/
theorem ImmCtxP.reown {Γ : W2.Ctx} (h : ImmCtxP P Γ) (x : String) : ImmCtxP P (Γ.reown x) := by
  induction Γ with
  | nil => exact ImmCtxP.nil
  | cons ye Γ ih =>
    obtain ⟨y, e⟩ := ye
    simp only [W2.Ctx.reown]
    split
    · refine .cons ?_ h.tail'
      cases e with
      | loc t o => exact .inl rfl
      | _ => exact h.head
    · exact .cons h.head (ih h.tail')

theorem ImmCtxP.hold {Γ : W2.Ctx} (h : ImmCtxP P Γ) (H : List String) : ImmCtxP P (Γ.hold H) := by
  intro x hx
  obtain ⟨⟨y, e⟩, he, rfl⟩ := List.mem_map.mp hx
  have := h _ he
  dsimp only
  split
  · exact ImmEP.hold this
  · exact this

theorem ImmCtxP.restore : ∀ {A : W2.Ctx}, ImmCtxP P A → ∀ Γ : W2.Ctx, ImmCtxP P (W2.Ctx.restore A Γ)
  | [], _, Γ => by cases Γ <;> exact ImmCtxP.nil
  | (y, a) :: A, h, [] => by simpa [W2.Ctx.restore] using h
  | (y, a) :: A, h, (_, b) :: Γ => by
    simp only [W2.Ctx.restore]
    exact .cons (h.head.restore b) (ImmCtxP.restore h.tail' Γ)

theorem ImmCtxP.join {p : Program} : ∀ {Γ Δ J : W2.Ctx}, ImmCtxP P Γ → ImmCtxP P Δ →
    W2.Ctx.join p Γ Δ = some J → ImmCtxP P J
  | [], [], J, _, _, h => by
    simp only [W2.Ctx.join, Option.some.injEq] at h; subst h; exact ImmCtxP.nil
  | (x, a) :: Γ, (y, b) :: Δ, J, hΓ, hΔ, h => by
    simp only [W2.Ctx.join] at h
    split at h
    · split at h
      · rename_i e r he hr
        cases h
        exact .cons (hΓ.head.join hΔ.head he) (ImmCtxP.join hΓ.tail' hΔ.tail' hr)
      · cases h
    · cases h
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [W2.Ctx.join] at h

theorem ImmCtxP.joinAll {p : Program} : ∀ {Γ : W2.Ctx} {Ls : List W2.Ctx} {J : W2.Ctx}, ImmCtxP P Γ →
    (∀ L ∈ Ls, ImmCtxP P L) → W2.joinAll p Γ Ls = some J → ImmCtxP P J
  | Γ, [], J, hΓ, _, h => by
    simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, L :: Ls, J, hΓ, hL, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact ImmCtxP.joinAll (hΓ.join (hL L List.mem_cons_self) hJ')
        (fun L' h' => hL L' (List.mem_cons_of_mem _ h')) h
    · cases h

/-- The context a `with` leaves joins W₂ contexts and immortal borrows only. -/
theorem joined_imm {p : Program} {T : Ty} {Γb Γa : W2.Ctx} {own : List W2.Ctx}
    (h : (if T = .never then (match own with | [] => some Γb | L :: Ls => W2.joinAll p L Ls)
      else W2.joinAll p Γb own) = some Γa) (hb : ImmCtxP P Γb) (ho : ∀ L ∈ own, ImmCtxP P L) :
    ImmCtxP P Γa := by
  split at h
  · cases own with
    | nil => simp only [Option.some.injEq] at h; subst h; exact hb
    | cons L Ls =>
      simp only at h
      exact ImmCtxP.joinAll (ho L List.mem_cons_self) (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) h
  · exact ImmCtxP.joinAll hb ho h

/-! ## Origins: an immortal borrow reaches only its own nodes -/

theorem reachF_imm (Γ : W2.Ctx) : ∀ (k : Nat) {os : List W2.Node}, (∀ n ∈ os, ImmNode n) →
    ∀ n ∈ Γ.reachF k os, n ∈ os
  | 0, _, _, _, hn => hn
  | _ + 1, os, ho, n, hn => by
    simp only [W2.Ctx.reachF, List.mem_append, List.mem_flatMap] at hn
    rcases hn with hn | ⟨o, ho', hn⟩
    · exact hn
    · have := ho o ho'
      cases o <;> simp_all [ImmNode]

theorem reach_imm [ImmSide P] {Γ : W2.Ctx} {os : List W2.Node} (ho : ∀ n ∈ os, P n) :
    ∀ n ∈ Γ.reach os, P n :=
  fun n hn => ho n (reachF_imm Γ _ (fun n hn => ImmSide.imm n (ho n hn)) n hn)

/-- In a context whose borrows have origins in `Q`, origins in `Q` reach only `Q`. -/
theorem reach_loc {Q : W2.Node → Prop} {Γ : W2.Ctx} {os : List W2.Node} (hΓ : ImmCtxP Q Γ)
    (ho : ∀ n ∈ os, Q n) : ∀ n ∈ Γ.reach os, Q n :=
  KW.Soundness.Ctx.reachF_ind Q (fun _ r _ he o hoo => by
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem he
    rcases hΓ _ hy with h | ⟨r', h, hr⟩ | ⟨i, h⟩ | ⟨_, _, h⟩
    · simp [W2.Entry.old] at h
    · cases h; exact hr o hoo
    · cases h
    · cases h) _ _ ho

/-- Live origins reach only themselves. -/
theorem reach_live {Γ : W2.Ctx} {os : List W2.Node} (ho : ∀ n ∈ os, LiveNode n) :
    ∀ n ∈ Γ.reach os, LiveNode n :=
  fun n hn => ho n (reachF_imm Γ _ (fun n hn => (ho n hn).imm) n hn)

/-- Origins of what outlives the unit are alive in any context. -/
theorem alive_live {p : Program} {Γ : W2.Ctx} {os : List W2.Node} (ho : ∀ n ∈ os, LiveNode n) :
    Γ.alive p os = true := by
  unfold W2.Ctx.alive
  rw [List.all_eq_true]
  intro n hn
  have := ho n (reachF_imm Γ _ (fun n hn => (ho n hn).imm) n hn)
  cases n <;> simp_all [LiveNode, W2.Ctx.nodeOk]

theorem reachesFrom_imm {Γ : W2.Ctx} {k : Nat} {os : List W2.Node} (ho : ∀ n ∈ os, ImmNode n) :
    Γ.reachesFrom k os = false := by
  unfold W2.Ctx.reachesFrom
  rw [List.any_eq_false]
  intro n hn
  simp [(reach_imm ho n hn).lvl]

/-- `prune` kills no immortal borrow. -/
theorem prune_imm [ImmSide P] {Γ : W2.Ctx} (h : ImmCtxP P Γ) : Γ.prune = Γ := by
  unfold W2.Ctx.prune
  conv => rhs; rw [← List.map_id Γ]
  refine List.map_congr_left fun ye hye => ?_
  obtain ⟨y, e⟩ := ye
  rcases h _ hye with he | ⟨r, he, hr⟩ | ⟨i, he⟩ | ⟨hn, own, he⟩
  · simp only at he; cases e <;> simp_all [W2.Entry.old]
  · simp only at he; subst he; simp [reachesFrom_imm fun n hn => ImmSide.imm (P := P) n (hr n hn)]
  · simp only at he; subst he; rfl
  · simp only at he; subst he; rfl

/-- `prune` only kills borrows. -/
theorem ImmCtxP.prune [StaleIn P] {Γ : W2.Ctx} (h : ImmCtxP P Γ) : ImmCtxP P Γ.prune := by
  intro ye hye
  unfold W2.Ctx.prune at hye
  obtain ⟨⟨y, e⟩, hm, rfl⟩ := List.mem_map.mp hye
  rcases h _ hm with he | ⟨r, he, hr⟩ | ⟨i, he⟩ | ⟨hn, own, he⟩
  · cases e <;> simp_all [W2.Entry.old]
  · simp only at he; subst he; dsimp only; split
    · exact .inr (.inl ⟨_, rfl, hr.kill⟩)
    · exact .inr (.inl ⟨_, rfl, hr⟩)
  · simp only at he; subst he; exact .inr (.inr (.inl ⟨i, rfl⟩))
  · simp only at he; subst he; exact .inr (.inr (.inr ⟨hn, own, rfl⟩))

/-- Moving a field of `finally`'s `self` keeps the context's entries `ImmCtxP` (slice B). -/
theorem ImmCtxP.setField {Q : W2.Node → Prop} {Γ : W2.Ctx} (h : ImmCtxP Q Γ) (f : String)
    (b : Bool) : ImmCtxP Q (Γ.setField f b) := by
  intro ye hye
  unfold W2.Ctx.setField at hye
  obtain ⟨⟨y, e⟩, hm, rfl⟩ := List.mem_map.mp hye
  cases e with
  | selfS hn own => cases own <;> exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  | _ => exact h _ hm

/-- What a context bounds by its length (no dangling borrow) `prune` leaves alone. -/
theorem prune_bnd {Γ : W2.Ctx} (h : KW.Soundness.Ctx.Bnd Γ) : Γ.prune = Γ := by
  unfold W2.Ctx.prune
  conv => rhs; rw [← List.map_id Γ]
  refine List.map_congr_left fun ye hye => ?_
  obtain ⟨y, e⟩ := ye
  cases e with
  | ref r =>
    obtain ⟨n, hn⟩ : ∃ n, Γ.ent n = some (.ref r) := by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hye)
      exact ⟨n, by simp [W2.Ctx.ent, hn]⟩
    have hb := KW.Soundness.OsBnd.reach h (h.1 n r hn)
    have hr : Γ.reachesFrom Γ.length r.os = false := by
      unfold W2.Ctx.reachesFrom
      rw [List.any_eq_false]
      intro o ho
      cases hl : o.lvl with
      | none => simp
      | some m => simpa using hb o ho m hl
    simp [hr]
  | _ => rfl

/-! ## Kills and uses -/

theorem ImmCtxP.killIn [StaleIn P] {Δ : W2.Ctx} {bad : W2.Node → Bool} : ∀ {Γ Γ' : W2.Ctx},
    ImmCtxP P Γ → W2.Ctx.killIn Δ bad Γ = some Γ' → ImmCtxP P Γ'
  | [], Γ', _, h => by simp only [W2.Ctx.killIn, Option.some.injEq] at h; subst h; exact ImmCtxP.nil
  | (y, e) :: Γ, Γ', hΓ, h => by
    cases e with
    | ref r =>
      have hr := hΓ.head.ref
      simp only [W2.Ctx.killIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .cons (.inr (.inl ⟨_, rfl, hr.kill⟩)) (ImmCtxP.killIn hΓ.tail' hL)
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .cons (.inr (.inl ⟨_, rfl, hr⟩)) (ImmCtxP.killIn hΓ.tail' hL)
    | _ =>
      simp only [W2.Ctx.killIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cons hΓ.head (ImmCtxP.killIn hΓ.tail' hL)

theorem ImmCtxP.killSharedIn [StaleIn P] {Δ : W2.Ctx} {bad : W2.Node → Bool} : ∀ {Γ Γ' : W2.Ctx},
    ImmCtxP P Γ → W2.Ctx.killSharedIn Δ bad Γ = some Γ' → ImmCtxP P Γ'
  | [], Γ', _, h => by
    simp only [W2.Ctx.killSharedIn, Option.some.injEq] at h; subst h; exact ImmCtxP.nil
  | (y, e) :: Γ, Γ', hΓ, h => by
    cases e with
    | ref r =>
      have hr := hΓ.head.ref
      simp only [W2.Ctx.killSharedIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .cons (.inr (.inl ⟨_, rfl, hr.kill⟩)) (ImmCtxP.killSharedIn hΓ.tail' hL)
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .cons (.inr (.inl ⟨_, rfl, hr⟩)) (ImmCtxP.killSharedIn hΓ.tail' hL)
    | _ =>
      simp only [W2.Ctx.killSharedIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .cons hΓ.head (ImmCtxP.killSharedIn hΓ.tail' hL)

/-- A kill of nodes no immortal borrow reaches kills nothing. -/
theorem killIn_imm {Δ : W2.Ctx} {bad : W2.Node → Bool} (hb : ∀ n, ImmNode n → bad n = false) :
    ∀ {Γ : W2.Ctx}, ImmCtx Γ → W2.Ctx.killIn Δ bad Γ = some Γ
  | [], _ => rfl
  | (y, e) :: Γ, h => by
    have ih := killIn_imm (Δ := Δ) hb h.tail'
    cases e with
    | ref r =>
      have hr := h.head.ref
      have hn : (Δ.reach r.os).any bad = false := by
        rw [List.any_eq_false]
        intro n hn
        simp [hb n (reach_imm hr n hn)]
      simp [W2.Ctx.killIn, hn, ih]
    | _ => simp [W2.Ctx.killIn, ih]

theorem hit_imm {p : Program} {Γ : W2.Ctx} {E : List Nat} {n : W2.Node} (h : ImmNode n) :
    Γ.hit p E n = false := by
  cases n <;> simp_all [ImmNode, W2.Ctx.hit]

/-- A use handing immortal borrows changes no `ImmCtx` where check₂'s re-entry test passes
(slice B: a `finally` `self` is the only entry it reads). -/
theorem use_imm {p : Program} {Γ : W2.Ctx} {E : List Nat} {hs : List W2.Node} (h : ImmCtx Γ)
    (hh : ∀ n ∈ hs, ImmNode n) (hre : Γ.reentryOk p E = true) : Γ.use p E hs = some Γ := by
  have hr : (Γ.reach hs).any (Γ.hit p E) = false := by
    rw [List.any_eq_false]
    intro n hn
    simp [hit_imm (reach_imm hh n hn)]
  have hk : Γ.kill (Γ.hit p E) = some Γ := killIn_imm (fun _ hn => hit_imm hn) h
  simp [W2.Ctx.use, hr, hk, hre]

theorem ImmCtxP.use [StaleIn P] {p : Program} {Γ Γ' : W2.Ctx} {E : List Nat} {hs : List W2.Node}
    (h : ImmCtxP P Γ) (hu : Γ.use p E hs = some Γ') : ImmCtxP P Γ' := by
  unfold W2.Ctx.use at hu
  split at hu
  · cases hu
  · exact h.killIn hu

/-- A call whose operands' origins are immortal (borrowed function parameters or clause frames)
uses nothing of an immortal context, under a certificate with no modes or loan pairs (decision
2483: an instance may be exclusive, but no mode is checked and no value borrows its state). -/
theorem callUse_imm {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {f : String} {caps : List String}
    {hs : List W2.Node} (h : ImmCtx Γ) (hh : ∀ n ∈ hs, ImmNode n) (hM : C.modes = [])
    (hL : C.loans = []) (hre : Γ.reentryOk p (Γ.entered (caps.filterMap Γ.lvl)) = true) :
    W2.callUse p C Γ f caps hs = some Γ := by
  have hc : W2.Node.shared ∉ Γ.reach hs := fun hc => absurd (reach_imm hh _ hc) id
  simp [W2.callUse, W2.Ctx.modesOk, hM, hL, hc, use_imm h hh hre]

theorem ImmCtxP.callUse [StaleIn P] {p : Program} {C : W2.Cert} {Γ Γ' : W2.Ctx} {f : String}
    {caps : List String} {hs : List W2.Node} (h : ImmCtxP P Γ)
    (hu : W2.callUse p C Γ f caps hs = some Γ') : ImmCtxP P Γ' := by
  dsimp only [W2.callUse] at hu
  split at hu
  · cases hu
  · exact h.use hu

theorem finUse_imm {p : Program} {hd : HandlerDecl} {caps : List String} {Γ : W2.Ctx}
    {hs : List W2.Node} (h : ImmCtx Γ) (hh : ∀ n ∈ hs, ImmNode n)
    (hre : Γ.reentryOk p (Γ.entered (caps.filterMap Γ.lvl)) = true) :
    W2.finUse p hd caps Γ hs = some Γ := by
  unfold W2.finUse; split
  · rfl
  · exact use_imm h hh hre

theorem finArrs_imm {p : Program} {hd : HandlerDecl} {caps : List String} :
    ∀ {rs : List W2.Arr}, (∀ r ∈ rs, ImmCtx r.ctx) →
      (∀ r ∈ rs, r.ctx.reentryOk p (r.ctx.entered (caps.filterMap r.ctx.lvl)) = true) →
      W2.finArrs p hd caps rs = some rs
  | [], _, _ => rfl
  | r :: rs, hr, hre => by
    simp only [W2.finArrs, finUse_imm (hs := []) (hr r List.mem_cons_self) (fun _ h => nomatch h)
      (hre r List.mem_cons_self),
      finArrs_imm (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
        (fun r' h' => hre r' (List.mem_cons_of_mem _ h'))]

theorem ImmCtxP.finUse [StaleIn P] {p : Program} {hd : HandlerDecl} {caps : List String}
    {Γ Γ' : W2.Ctx} {hs : List W2.Node} (h : ImmCtxP P Γ) (hu : W2.finUse p hd caps Γ hs = some Γ') :
    ImmCtxP P Γ' := by
  unfold W2.finUse at hu
  split at hu
  · cases hu; exact h
  · exact h.use hu

theorem ImmCtxP.finArrs [StaleIn P] {p : Program} {hd : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List W2.Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, ImmCtxP P r.ctx) →
      ∀ r ∈ rs', ImmCtxP P r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha r List.mem_cons_self).finUse hL
      · exact ImmCtxP.finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

/-! ## Kills in a context borrowing locals (S1b) -/

/-- A kill of nodes no borrow of `Γ` reaches kills nothing. -/
theorem killIn_loc {Δ : W2.Ctx} {bad : W2.Node → Bool} :
    ∀ {Γ : W2.Ctx}, (∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ n ∈ Δ.reach r.os, bad n = false) →
      W2.Ctx.killIn Δ bad Γ = some Γ
  | [], _ => rfl
  | (y, e) :: Γ, hb => by
    have ih := killIn_loc (Δ := Δ) (bad := bad) fun z r hz => hb z r (List.mem_cons_of_mem _ hz)
    cases e with
    | ref r =>
      have hn : (Δ.reach r.os).any bad = false := by
        rw [List.any_eq_false]
        intro n hn
        simp [hb y r List.mem_cons_self n hn]
      simp [W2.Ctx.killIn, hn, ih]
    | _ => simp [W2.Ctx.killIn, ih]

/-- No borrow of `Γ` and none of `hs` holds the variant of a level a use entering `E` may enter
(S2): `match &x` gives its binders a local's variant, and a use enters capabilities' instances,
whose levels no local's are. -/
def VarOut (Γ : W2.Ctx) (E : List Nat) (hs : List W2.Node) : Prop :=
  ∀ m, Γ.mayEnter E m = true → W2.Node.variant m none ∉ hs ∧
    ∀ y r, (y, W2.Entry.ref r) ∈ Γ → W2.Node.variant m none ∉ r.os

theorem hit_loc {p : Program} {Γ : W2.Ctx} {E : List Nat} {n : W2.Node} (h : LocNode n)
    (hv : ∀ m, n = .variant m none → Γ.mayEnter E m = false) : Γ.hit p E n = false := by
  cases n with
  | variant m g =>
    cases g with
    | none => simpa [W2.Ctx.hit] using hv m rfl
    | some _ => simp [LocNode] at h
  | _ => simp_all [LocNode, W2.Ctx.hit]

/-- A use handing `LocNode` origins changes no context of `LocNode` borrows, when none holds the
variant of a level it may enter (`VarOut`, S2) and check₂'s re-entry test passes (slice B). -/
theorem use_loc {p : Program} {Γ : W2.Ctx} {E : List Nat} {hs : List W2.Node}
    (h : ImmCtxP LocNode Γ) (hh : ∀ n ∈ hs, LocNode n) (hE : VarOut Γ E hs)
    (hre : Γ.reentryOk p E = true) : Γ.use p E hs = some Γ := by
  -- a node reached from `hs` or from a borrow of `Γ` is `LocNode` and no variant `E` may enter
  let Q : W2.Node → Prop := fun n => LocNode n ∧ ∀ m, n = .variant m none → Γ.mayEnter E m = false
  have hr : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ o ∈ r.os, Q o := fun y r hy o ho =>
    ⟨(show ImmEP LocNode (W2.Entry.ref r) from h _ hy).ref o ho, fun m hm => by
      subst hm
      cases hme : Γ.mayEnter E m
      · rfl
      · exact absurd ho ((hE m hme).2 y r hy)⟩
  have hcl : ∀ {os : List W2.Node}, (∀ n ∈ os, Q n) → ∀ n ∈ Γ.reach os, Q n := fun ho =>
    KW.Soundness.Ctx.reachF_ind Q (fun _ r _ he o hoo => by
      obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem he
      exact hr y r hy o hoo) _ _ ho
  have hhs : ∀ n ∈ hs, Q n := fun n hn => ⟨hh n hn, fun m hm => by
    subst hm
    cases hme : Γ.mayEnter E m
    · rfl
    · exact absurd hn (hE m hme).1⟩
  have hrs : (Γ.reach hs).any (Γ.hit p E) = false := by
    rw [List.any_eq_false]
    intro n hn
    have hq := hcl hhs n hn
    simp [hit_loc hq.1 hq.2]
  have hk : Γ.kill (Γ.hit p E) = some Γ := killIn_loc fun y r hy n hn =>
    let hq := hcl (hr y r hy) n hn
    hit_loc hq.1 hq.2
  simp [W2.Ctx.use, hrs, hk, hre]

theorem callUse_loc {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {f : String} {caps : List String}
    {hs : List W2.Node} (h : ImmCtxP LocNode Γ) (hh : ∀ n ∈ hs, LocNode n) (hM : C.modes = [])
    (hL : C.loans = []) (hE : VarOut Γ (Γ.entered (caps.filterMap Γ.lvl)) hs)
    (hre : Γ.reentryOk p (Γ.entered (caps.filterMap Γ.lvl)) = true) :
    W2.callUse p C Γ f caps hs = some Γ := by
  have hc : W2.Node.shared ∉ Γ.reach hs := fun hc => absurd (reach_loc h hh _ hc) id
  simp [W2.callUse, W2.Ctx.modesOk, hM, hL, hc, use_loc h hh hE hre]

theorem finUse_loc {p : Program} {hd : HandlerDecl} {caps : List String} {Γ : W2.Ctx}
    {hs : List W2.Node} (h : ImmCtxP LocNode Γ) (hh : ∀ n ∈ hs, LocNode n)
    (hE : VarOut Γ (Γ.entered (caps.filterMap Γ.lvl)) hs)
    (hre : Γ.reentryOk p (Γ.entered (caps.filterMap Γ.lvl)) = true) :
    W2.finUse p hd caps Γ hs = some Γ := by
  unfold W2.finUse; split
  · rfl
  · exact use_loc h hh hE hre


/-! ## `check₂` of W₂ code keeps an `ImmCtx` -/

theorem tyOs_sub {t : Ty} {os : List W2.Node} {n : W2.Node} (h : n ∈ W2.tyOs t os) : n ∈ os := by
  unfold W2.tyOs at h; split at h
  · exact h
  · cases h

/-- A read `*…*x` in an `ImmCtxP P` context: the origins of what it finds are `P` nodes. -/
theorem derefPlace_imm {p : Program} {Γ : W2.Ctx} (hΓ : ImmCtxP P Γ) :
    ∀ (q : Place) {t : Ty} {os : List W2.Node}, W2.derefPlace p Γ q = some (t, os) → ∀ n ∈ os, P n
  | .var x, t, os, h => by
    simp only [W2.derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · cases h; exact (find_imm hΓ hf).ref
      · contradiction
    · contradiction
  | .deref q, t, os, h => by
    simp only [W2.derefPlace] at h
    split at h
    · rename_i u os' hd
      cases h; exact reach_loc hΓ (derefPlace_imm hΓ q hd)
    · contradiction
  | .selfField _, _, _, h | .field .., _, _, h => by simp [W2.derefPlace] at h

/-- `&x` in an `ImmCtxP Q` context where every local is `Q`: its origins are `Q`. -/
theorem borrowPlace_loc {Q : W2.Node → Prop} {p : Program} {Γ : W2.Ctx} {x : String} {t : Ty}
    {os : List W2.Node} (hΓ : ImmCtxP Q Γ) (hL : ∀ k, Q (.loc k))
    (h : W2.borrowPlace p Γ (.var x) = some (t, os)) : ∀ n ∈ os, Q n := by
  simp only [W2.borrowPlace] at h
  split at h
  · split at h
    · cases h; simp [hL]
    · contradiction
  · split at h
    · contradiction
    · cases h; simp [hL]
  · rename_i n r _ hf
    split at h
    · cases h
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hL _
      · exact (find_imm hΓ hf).ref m hm
    · contradiction
  · contradiction

theorem bindE_imm {t : Ty} {os : List W2.Node} (h : ∀ n ∈ os, P n) : ImmEP P (W2.bindE t os) := by
  unfold W2.bindE; split
  · exact .inr (.inl ⟨_, rfl, h⟩)
  · exact .inl rfl

theorem arrs_app {A B : List W2.Arr} (ha : ∀ r ∈ A, ImmCtxP P r.ctx) (hb : ∀ r ∈ B, ImmCtxP P r.ctx) :
    ∀ r ∈ A ++ B, ImmCtxP P r.ctx :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem os_app {A B : List W2.Node} (ha : ∀ n ∈ A, P n) (hb : ∀ n ∈ B, P n) :
    ∀ n ∈ A ++ B, P n :=
  fun n hn => (List.mem_append.mp hn).elim (ha n) (hb n)

theorem ImmCtxP.pushBinds : ∀ (bs : List (String × Ty)) {Γ : W2.Ctx}, ImmCtxP P Γ →
    ImmCtxP P (W2.pushBinds bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    simp only [W2.pushBinds, List.foldl_cons]
    exact ImmCtxP.pushBinds bs (Γ := (b.1, W2.Entry.loc b.2 true) :: Γ) (.cons (.inl rfl) h)

theorem popBinds_imm {p : Program} {t : Ty} : ∀ {L : List (String × Ty)} {Δ Γ' : W2.Ctx},
    W2.popBinds p t L Δ = some Γ' → ImmCtxP P Δ → ImmCtxP P Γ'
  | [], Δ, Γ', h, hΔ => by simp only [W2.popBinds, Option.some.injEq] at h; subst h; exact hΔ
  | (y, u) :: L, Δ, Γ', h, hΔ => by
    cases Δ with
    | nil => simp [W2.popBinds] at h
    | cons e Δ =>
      obtain ⟨z, en⟩ := e
      cases en with
      | loc v own =>
        simp only [W2.popBinds] at h
        split at h
        · exact popBinds_imm h hΔ.tail'
        · cases h
      | _ => simp [W2.popBinds] at h

theorem ImmCtxP.pushRefs {mt : Bool} {os : List W2.Node} (ho : ∀ n ∈ os, P n) :
    ∀ (bs : List (String × Ty)) {Γ : W2.Ctx}, ImmCtxP P Γ → ImmCtxP P (W2.pushRefs mt os bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    show ImmCtxP P (W2.pushRefs mt os bs ((b.1, W2.Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ))
    exact ImmCtxP.pushRefs ho bs (.cons (.inr (.inl ⟨_, rfl, ho⟩)) h)

theorem InstIn.pushRefs {p : Program} (mt : Bool) (os : List W2.Node) :
    ∀ (bs : List (String × Ty)) {Γ : W2.Ctx}, InstIn p Γ → InstIn p (W2.pushRefs mt os bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    show InstIn p (W2.pushRefs mt os bs ((b.1, W2.Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ))
    exact InstIn.pushRefs mt os bs (h.cons fun _ hi => by cases hi)

theorem popRefs_imm : ∀ {L : List (String × Ty)} {Δ Γ' : W2.Ctx},
    W2.popRefs L Δ = some Γ' → ImmCtxP P Δ → ImmCtxP P Γ'
  | [], Δ, Γ', h, hΔ => by simp only [W2.popRefs, Option.some.injEq] at h; subst h; exact hΔ
  | (y, u) :: L, Δ, Γ', h, hΔ => by
    cases Δ with
    | nil => simp [W2.popRefs] at h
    | cons e Δ =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [W2.popRefs] at h
        split at h
        · exact popRefs_imm h hΔ.tail'
        · cases h
      | _ => simp [W2.popRefs] at h

/-- What an outcome keeps: its context, its origins and its abort points' contexts. -/
def ImmOutP (P : W2.Node → Prop) (o : W2.Out) : Prop :=
  ImmCtxP P o.ctx ∧ (∀ n ∈ o.os, P n) ∧ ∀ r ∈ o.arr, ImmCtxP P r.ctx

theorem joinOut_imm {p : Program} {a b j : W2.Out} (ha : ImmOutP P a) (hb : ImmOutP P b)
    (h : W2.joinOut p a b = some j) : ImmOutP P j := by
  unfold W2.joinOut at h
  have harr := arrs_app ha.2.2 hb.2.2
  split at h
  · cases h; exact ⟨hb.1, hb.2.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, ha.2.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hb.1 hJ, os_app ha.2.1 hb.2.1, harr⟩

theorem joinArms_imm {p : Program} : ∀ {o : W2.Out} {os : List W2.Out} {j : W2.Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, ImmOutP P x) → ImmOutP P j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_imm h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_imm (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

section chk
variable {p : Program} {C : W2.Cert}

/-- A bound local is no instance (decision 2483). -/
theorem InstIn.bind {p : Program} {Γ : W2.Ctx} {x : String} {t : Ty} {os : List W2.Node}
    (h : InstIn p Γ) : InstIn p ((x, W2.bindE t os) :: Γ) :=
  h.cons fun i he => by unfold W2.bindE at he; split at he <;> cases he

/-- `Corr`'s context binds an instance only in a program with handler state (decision 2483). -/
theorem CorrN.instIn {s : Check.St} {f : Check.Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : InstIn p Γ := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih | self _ _ _ ih
  | selfS _ _ _ _ ih
  | ref _ _ _ _ _ ih => exact ih.cons fun _ h => by cases h
  | inst _ _ _ hs _ _ _ ih => exact ih.cons fun _ _ => hs

/-- What an instance of `Corr`'s context reaches is below it (decision 2483). -/
theorem CorrN.instBnd {s : Check.St} {f : Check.Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : KW.Soundness.Ctx.InstBnd Γ := by
  induction h with
  | nil => intro n i hn; simp [W2.Ctx.ent] at hn
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih | self _ _ _ ih
  | selfS _ _ _ _ ih
  | ref _ _ _ _ _ ih => exact ih.push fun _ h => by cases h
  | inst _ _ _ _ hr _ _ ih => exact ih.push fun _ h => by cases h; exact fun m hm => (hr m hm).1

theorem Corr.instIn {s : Check.St} {f : Check.Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : InstIn p Γ := CorrN.instIn h

theorem Corr.instBnd {s : Check.St} {f : Check.Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : KW.Soundness.Ctx.InstBnd Γ := CorrN.instBnd h

set_option maxHeartbeats 1000000 in
mutual
/-- `check₂` of W₂ code in a context of W₂ entries, borrows of `P` nodes and capability instances
leaves one, every abort point's context one, and a value borrowing only `P` nodes (under a
certificate whose calls borrow no capability, `callBorrows = []`; in a program where an instance
is one of handler state and no op returns a borrow there, decision 2483: a perform through an
instance borrows nothing of its state). -/
theorem chk_gen [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (e : Expr) {Γ : W2.Ctx} {o : W2.Out}, codeS1 e = true → (bfree e = true ∨ ∀ k, P (.loc k) ∧ P (.variant k none)) → ImmCtxP P Γ → InstIn p Γ →
      W2.chk p C Γ e = some o → ImmCtxP P o.ctx ∧ (∀ n ∈ o.os, P n) ∧ ∀ r ∈ o.arr, ImmCtxP P r.ctx
  | .unit _, Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
  | .int .., Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
  | .bool .., Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
  | .str .., Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
  | .coin _, Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
  | .read _ (.var x), Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp, by simp⟩
      split
      · exact hΓ
      · exact hΓ.disown x
    · split at h
      · cases h; exact ⟨hΓ, by simp, by simp⟩
      · contradiction
    · rename_i r hf
      split at h
      · cases h; exact ⟨hΓ, (find_imm hΓ hf).ref, by simp⟩
      · contradiction
    · contradiction
  | .read _ (.deref q), Γ, _, _, _, hΓ, _, h => by
    obtain ⟨u, os, hd, -, rfl⟩ := chk_deref h
    exact ⟨hΓ, fun n hn => reach_loc hΓ (derefPlace_imm hΓ q hd) n (tyOs_sub hn), by simp⟩
  | .let_ _ x ann init body, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oi hi
    obtain ⟨i1, i2, i3⟩ := chk_gen hin hB init hw.1.1.2 (hL.imp_left (·.1)) hΓ hI hi
    split at h
    · cases h; exact ⟨i1, by simp, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        obtain ⟨b1, b2, b3⟩ := chk_gen hin hB body hw.1.2 (hL.imp_left (·.2)) (.cons (bindE_imm i2) i1)
          (hI.later (KW.Soundness.chk_gle init hi)).bind hb
        refine ⟨b1.tail'.prune, fun n hn => b2 n (tyOs_sub hn), arrs_app i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').tail
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, -, a3⟩ := chk_gen hin hB a hw.1.1 (hL.imp_left (·.1)) hΓ hI ha
    split at h
    · cases h; exact ⟨a1, by simp, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨b1, b2, b3⟩ := chk_gen hin hB b hw.1.2 (hL.imp_left (·.2)) a1 (hI.later (KW.Soundness.chk_gle a ha)) hb
      cases h
      exact ⟨b1, b2, arrs_app a3 b3⟩
  | .if_ _ c t e, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oc hc
    obtain ⟨c1, -, c3⟩ := chk_gen hin hB c hw.1.1.1 (hL.imp_left (·.1.1)) hΓ hI hc
    split at h
    · cases h; exact ⟨c1, by simp, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have hIc := hI.later (KW.Soundness.chk_gle c hc)
      obtain ⟨t1, t2, t3⟩ := chk_gen hin hB t hw.1.1.2 (hL.imp_left (·.1.2)) c1 hIc hot
      obtain ⟨e1, e2, e3⟩ := chk_gen hin hB e hw.1.2 (hL.imp_left (·.2)) c1 hIc hoe
      have ha := arrs_app (arrs_app c3 t3) e3
      split at h
      · cases h; exact ⟨e1, e2, ha⟩
      split at h
      · cases h; exact ⟨t1, t2, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨t1.join e1 hj, os_app t2 e2, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, -, a3⟩ := chk_gen hin hB a hw.1.1 (hL.imp_left (·.1)) hΓ hI ha
    split at h
    · cases h; exact ⟨a1, by simp, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, -, b3⟩ := chk_gen hin hB b hw.1.2 (hL.imp_left (·.2)) a1 (hI.later (KW.Soundness.chk_gle a ha)) hb
    split at h
    · cases h; exact ⟨b1, by simp, arrs_app a3 b3⟩
    split at h
    · contradiction
    · cases h; exact ⟨b1, by simp, arrs_app a3 b3⟩
  | .structLit .., Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk] at h
    split at h
    · cases h; exact ⟨hΓ, by simp, by simp⟩
    · contradiction
  | .destroy _ x, Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hΓ
        · exact hΓ.disown x
    · cases h; exact ⟨hΓ, by simp, by simp⟩
    · contradiction
  | .discard _ x, Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · cases h; exact ⟨hΓ.disown x, by simp, by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, hΓ, _, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hΓ
        · exact hΓ.disown x
      · contradiction
    · cases h; exact ⟨hΓ, by simp, by simp⟩
    · cases h; exact ⟨hΓ, by simp, by simp⟩
    · cases h; exact ⟨hΓ, by simp, by simp⟩
    · contradiction
  | .event _ a, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1] at hw
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, -, a3⟩ := chk_gen hin hB a hw hL hΓ hI ha
    split at h
    · cases h; exact ⟨a1, by simp, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, by simp, a3⟩
  | .assign _ (.var x) e, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, a2, a3⟩ := chk_gen hin hB e hw.1.1.2 hL hΓ hI ha
    split at h
    · cases h; exact ⟨a1, by simp, a3⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨(a1.killIn hk).setOs x a2, by simp, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨a1.killIn hk, by simp, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨Γ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(a1.killIn h1).reown x, by simp, a3⟩
    · contradiction
  | .call _ f _ caps args, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [bfree] at hL
    simp only [W2.chk] at h
    generalize hF : findFn p f = F at h
    cases F with
    | none => split at h <;> contradiction
    | some fd =>
      split at h <;> try contradiction
      split at h
      · split at h
        · contradiction
        rename_i Γ' arr dead aos hargs
        obtain ⟨h1, h2, h3⟩ := chkArgs_gen hin hB args hw hL hΓ hI hargs
        split at h
        · cases h; exact ⟨h1, by simp, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := h1.callUse hk
        split at h
        · cases h
          refine ⟨hk1, fun n hn => ?_, arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
          -- the certificate names no capability a result borrows (`callBorrows`)
          have hcb : ∀ g cs (Δ : W2.Ctx), W2.callBorrows C g cs Δ = [] := fun _ _ _ => by
            simp [W2.callBorrows, hB]
          rw [hcb, List.append_nil] at hn
          exact reach_loc hk1 h2 n (tyOs_sub hn)
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_gen hin hB args hw hL hΓ hI hargs
          have hro : ∀ (u : Ty), ∀ n ∈ W2.tyOs u (Γ'.reach aos), P n :=
            fun _ n hn => reach_loc h1 h2 n (tyOs_sub hn)
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, hro _, arrs_app h3 fun r hr => by
                rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, hro _, h3⟩
      · contradiction
    · rename_i i hi
      have hs := hI.find hi
      split at h
      · rename_i k od l _ hod _
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, -, h3⟩ := chkArgs_gen hin hB args hw hL hΓ hI hargs
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := h1.use hk
          have hnr := hin.opTy hs hod k
          split at h
          · split at h
            · cases h
              exact ⟨hk1, by simp [W2.tyOs, hnr], arrs_app h3 fun r hr => by
                rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, by simp [W2.tyOs, hnr], h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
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
        obtain ⟨x1, x2, x3⟩ := chk_gen hin hB x hw.1.1 (hL.imp_left (·.1)) (hΓ.hold _) (hI.hold _) hx
        refine ⟨x1.restore _, x2, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        exact (chk_gen hin hB g hw.1.2 (hL.imp_left (·.2)) ((x3 r hr).restore Γ).prune
          (((hI.hold _).later ((KW.Soundness.chk_gle' x hx).2 r hr)).restore Γ).prune hog').1
  | .with_ _ c hn caps args body, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    have hargsw : codesS1 args = true := hw.1.1.1.1
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          obtain ⟨h0, -, a0⟩ := chkArgs_gen hin hB args hargsw (hL.imp_left (·.1)) hΓ hI hargs
          split at h
          · cases h; exact ⟨h0, by simp, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          have hwI : ImmEP P we := by
            rcases withEntry_cases hwe with rfl | ⟨-, i, rfl⟩
            · exact .inl rfl
            · exact .inr (.inr (.inl ⟨i, rfl⟩))
          split at h
          · rename_i T hd Γb arr bos hb
            obtain ⟨b1, b2, b3⟩ := chk_gen hin hB body hw.1.2 (hL.imp_left (·.2)) (.cons hwI h0)
              ((hI.later (KW.Soundness.chkArgs_gle args hargs)).cons (withEntry_inst hwe)) hb
            have hown : ∀ r ∈ arr, ImmCtxP P r.ctx.tail := fun r hr => (b3 r hr).tail
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map W2.Arr.tail, ImmCtxP P r.ctx := fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, ImmCtxP P r.ctx := fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : ImmCtxP P Γj := joined_imm hj b1.tail' fun L hL => by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact hown r (List.mem_filter.mp hr).1
              have hos : ∀ n ∈ W2.tyOs T bos, P n := fun n hn => b2 n (tyOs_sub hn)
              split at h
              · rename_i Γa pe hfu hfa
                have ha : ImmCtxP P Γa := hΓj.prune.finUse hfu
                have hpe : ∀ r ∈ pe, ImmCtxP P r.ctx := ImmCtxP.finArrs hfa (arrs_app hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, ImmCtxP P r.ctx :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, hos, arrs_app (arrs_app a0 hpe) (hfin _)⟩
                  | exact ⟨ha, hos, arrs_app (arrs_app a0 hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    obtain ⟨h1, -, h3⟩ := chkArgs_gen hin hB args hw hL hΓ hI hr
    exact ⟨h1, by simp, h3⟩
  | .match_ _ none x pats bodies, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [bfree, Bool.and_eq_true] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i ox hx
    obtain ⟨x1, -, x3⟩ := chk_gen hin hB x hw.1.1.2 (hL.imp_left (·.1)) hΓ hI hx
    split at h
    · cases h; exact ⟨x1, by simp, x3⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : W2.armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨x1, by simp, x3⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := joinArms_imm hj (armOuts_gen hin hB pats bodies hw.1.2 (hL.imp_left (·.2)) x1
            (hI.later (KW.Soundness.chk_gle x hx)) hA)
          exact ⟨hj'.1, hj'.2.1, arrs_app x3 hj'.2.2⟩
    · contradiction
  | .abort _ x, Γ, _, hw, hL, hΓ, hI, h => by
    simp only [codeS1] at hw
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, -, x3⟩ := chk_gen hin hB x hw hL hΓ hI hx
      split at h
      · cases h; exact ⟨x1, by simp, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, by simp, arrs_app x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .borrow _ (.var x), Γ, _, _, hL, hΓ, _, h => by
    simp only [bfree, Bool.false_eq_true, false_or] at hL
    simp only [W2.chk] at h
    split at h
    · rename_i t os hb
      cases h; exact ⟨hΓ, borrowPlace_loc hΓ (fun k => (hL k).1) hb, by simp⟩
    · contradiction
  | .read _ (.selfField f), Γ, _, _, _, hΓ, _, h => by
    obtain ⟨hn, own, t, -, -, -, harr, hos, hc⟩ := chk_selfField h
    refine ⟨?_, by simp [hos], by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hΓ
    · exact hΓ.setField f false
  | .borrow _ (.selfField _), _, _, hw, _, _, _, _ | .borrow _ (.deref _), _, _, hw, _, _, _, _
  | .borrow _ (.field ..), _, _, hw, _, _, _, _ | .borrowMut .., _, _, hw, _, _, _, _
  | .assign _ (.selfField _) _, _, _, hw, _, _, _, _
  | .assign _ (.field ..) _, _, _, hw, _, _, _, _
  | .resume .., _, _, hw, _, _, _, _
  | .cancel .., _, _, hw, _, _, _, _
  | .queue .., _, _, hw, _, _, _, _ | .push .., _, _, hw, _, _, _, _ | .pop .., _, _, hw, _, _, _, _
  | .dropEmpty .., _, _, hw, _, _, _, _ => by simp [codeS1] at hw
  | .assign _ (.deref q) e, Γ, _, hw, hL, hΓ, hI, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [bfree] at hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, -, a3⟩ := chk_gen hin hB e he hL hΓ hI ha
    split at h
    · cases h; exact ⟨a1, by simp, a3⟩
    split at h
    · split at h
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨a1.killSharedIn hk, by simp, a3⟩
      · contradiction
    · contradiction
  | .match_ _ (some m) x pats bodies, Γ, _, hw, hL, hΓ, hI, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    have hP : ∀ k, P (.loc k) ∧ P (.variant k none) := by simpa [bfree] using hL
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i n sos nu hmp
    obtain ⟨k, -, rfl⟩ := matchPlace_var_os hmp
    split at h
    · contradiction
    rename_i en hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Γ en m [.loc k, .variant k none] pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hΓ, by simp, by simp⟩
      | cons o os =>
        exact joinArms_imm h (armRefs_gen hin hB pats bodies hbw (.inr hP) hΓ hI
          (by simp [hP]) hA)

theorem chkArgs_gen [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (es : List Expr) {Γ : W2.Ctx} {done ts : List Ty} {r : W2.Ctx × List W2.Arr × Bool × List W2.Node},
      codesS1 es = true → (bfreeL es = true ∨ ∀ k, P (.loc k) ∧ P (.variant k none)) → ImmCtxP P Γ → InstIn p Γ → W2.chkArgs p C Γ done ts es = some r →
      ImmCtxP P r.1 ∧ (∀ n ∈ r.2.2.2, P n) ∧ ∀ a ∈ r.2.1, ImmCtxP P a.ctx
  | [], Γ, _, ts, _, _, _, hΓ, _, h => by
    cases ts with
    | nil =>
      simp only [W2.chkArgs, Option.some.injEq] at h; subst h; exact ⟨hΓ, by simp, by simp⟩
    | cons => simp [W2.chkArgs] at h
  | e :: es, Γ, _, ts, _, hw, hL, hΓ, hI, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [bfreeL, Bool.and_eq_true] at hL
    cases ts with
    | nil => simp [W2.chkArgs] at h
    | cons t ts =>
      simp only [W2.chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨h1, h2, h3⟩ := chk_gen hin hB e hw.1 (hL.imp_left (·.1)) hΓ hI ho
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, by simp, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_gen hin hB es hw.2 (hL.imp_left (·.2))
            (.cons (.inr (.inl ⟨(⟨t, o.os, false, true⟩ : W2.RefE), rfl, h2⟩)) h1)
            ((hI.later (KW.Soundness.chk_gle e ho)).cons fun _ h => by cases h) hr
          split at h
          · cases h
            refine ⟨g1.tail', os_app g1.head.ref g2, arrs_app h3 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact (g3 x' hx').tail
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_gen hin hB es hw.2 (hL.imp_left (·.2)) h1 (hI.later (KW.Soundness.chk_gle e ho)) hr
          cases h
          exact ⟨g1, g2, arrs_app h3 g3⟩

theorem armOuts_gen [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {en : EnumDecl} {os : List W2.Out},
      codesS1 bodies = true → (bfreeL bodies = true ∨ ∀ k, P (.loc k) ∧ P (.variant k none)) → ImmCtxP P Γ → InstIn p Γ → W2.armOuts p C Γ en pats bodies = some os →
      ∀ x ∈ os, ImmOutP P x
  | [], [], Γ, en, os, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, hw, hL, hΓ, hI, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [bfreeL, Bool.and_eq_true] at hL
    simp only [W2.armOuts] at h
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
    obtain ⟨b1, b2, b3⟩ := chk_gen hin hB body hw.1 (hL.imp_left (·.1)) (ImmCtxP.pushBinds bs hΓ) (hI.pushBinds bs) hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨(popBinds_imm hΓ' b1).prune, fun n hn => b2 n (tyOs_sub hn), fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (b3 r0 hr0).drop _
    · exact armOuts_gen hin hB pats bodies hw.2 (hL.imp_left (·.2)) hΓ hI hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_gen [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {en : EnumDecl} {mt : Bool} {sos : List W2.Node}
      {os : List W2.Out}, codesS1 bodies = true →
      (bfreeL bodies = true ∨ ∀ k, P (.loc k) ∧ P (.variant k none)) → ImmCtxP P Γ → InstIn p Γ →
      (∀ n ∈ sos, P n) → W2.armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, ImmOutP P x
  | [], [], Γ, en, mt, sos, os, _, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, hw, hL, hΓ, hI, hs, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [bfreeL, Bool.and_eq_true] at hL
    simp only [W2.armRefs] at h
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
    obtain ⟨b1, b2, b3⟩ := chk_gen hin hB body hw.1 (hL.imp_left (·.1))
      (ImmCtxP.pushRefs hs bs hΓ) (hI.pushRefs mt sos bs) hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨(popRefs_imm hΓ' b1).prune, fun n hn => b2 n (tyOs_sub hn), fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact (b3 r0 hr0).drop _
    · exact armRefs_gen hin hB pats bodies hw.2 (hL.imp_left (·.2)) hΓ hI hs hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

/-- `chk_gen` on code borrowing no local (`bfree`). -/
theorem chk_imm [ImmSide P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (e : Expr) {Γ : W2.Ctx} {o : W2.Out}, codeS1 e = true → bfree e = true → ImmCtxP P Γ →
      InstIn p Γ → W2.chk p C Γ e = some o →
      ImmCtxP P o.ctx ∧ (∀ n ∈ o.os, P n) ∧ ∀ r ∈ o.arr, ImmCtxP P r.ctx :=
  fun e _ _ hw hf => chk_gen hin hB e hw (.inl hf)

theorem chkArgs_imm [ImmSide P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (es : List Expr) {Γ : W2.Ctx} {done ts : List Ty} {r : W2.Ctx × List W2.Arr × Bool × List W2.Node},
      codesS1 es = true → bfreeL es = true → ImmCtxP P Γ → InstIn p Γ →
      W2.chkArgs p C Γ done ts es = some r →
      ImmCtxP P r.1 ∧ (∀ n ∈ r.2.2.2, P n) ∧ ∀ a ∈ r.2.1, ImmCtxP P a.ctx :=
  fun es _ _ _ _ hw hf => chkArgs_gen hin hB es hw (.inl hf)

theorem armOuts_imm [ImmSide P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {en : EnumDecl} {os : List W2.Out},
      codesS1 bodies = true → bfreeL bodies = true → ImmCtxP P Γ → InstIn p Γ →
      W2.armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ImmOutP P x :=
  fun pats bodies _ _ _ hw hf => armOuts_gen hin hB pats bodies hw (.inl hf)

/-- `chk_gen` on code that may borrow locals (`&x`, S1b): what it borrows is `P` or a local. -/
theorem chk_loc [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (e : Expr) {Γ : W2.Ctx} {o : W2.Out}, codeS1 e = true → ImmCtxP (LocP P) Γ → InstIn p Γ →
      W2.chk p C Γ e = some o → ImmCtxP (LocP P) o.ctx ∧ (∀ n ∈ o.os, LocP P n) ∧
        ∀ r ∈ o.arr, ImmCtxP (LocP P) r.ctx :=
  fun e _ _ hw => chk_gen hin hB e hw (.inr fun k => ⟨.inr ⟨k, .inl rfl⟩, .inr ⟨k, .inr rfl⟩⟩)

theorem chkArgs_loc [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (es : List Expr) {Γ : W2.Ctx} {done ts : List Ty} {r : W2.Ctx × List W2.Arr × Bool × List W2.Node},
      codesS1 es = true → ImmCtxP (LocP P) Γ → InstIn p Γ → W2.chkArgs p C Γ done ts es = some r →
      ImmCtxP (LocP P) r.1 ∧ (∀ n ∈ r.2.2.2, LocP P n) ∧ ∀ a ∈ r.2.1, ImmCtxP (LocP P) a.ctx :=
  fun es _ _ _ _ hw => chkArgs_gen hin hB es hw (.inr fun k => ⟨.inr ⟨k, .inl rfl⟩, .inr ⟨k, .inr rfl⟩⟩)

theorem armOuts_loc [StaleIn P] (hin : OpsInert p) (hB : C.borrows = []) :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {en : EnumDecl} {os : List W2.Out},
      codesS1 bodies = true → ImmCtxP (LocP P) Γ → InstIn p Γ →
      W2.armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ImmOutP (LocP P) x :=
  fun pats bodies _ _ _ hw => armOuts_gen hin hB pats bodies hw (.inr fun k => ⟨.inr ⟨k, .inl rfl⟩, .inr ⟨k, .inr rfl⟩⟩)

end chk

end KW.Refine
