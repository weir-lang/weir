/-
No dangling borrow (step 5a, decision W4g-2): what `chk` leaves names only levels it has (a scope
end's `prune` kills the borrow locals that do not, and a borrow local a guard holds names only
levels older than the guard, `chk_held`), so a local pushed on a context code continues in (a
`let`'s, an arm's binders, a `with`'s capability) revives no borrow of a scope that ended.
-/
module

public import KW.Soundness.Held

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-! ## Helpers: borrows of a context by membership -/

/-- Every borrow local of `Γ` names only levels below `L`. -/
private def MB (L : Nat) (Γ : Ctx) : Prop := ∀ y r, (y, Entry.ref r) ∈ Γ → OsBnd L r.os

private theorem ent_of_mem {Γ : Ctx} {y : String} {e : Entry} (h : (y, e) ∈ Γ) :
    ∃ n, Γ.ent n = some e := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr h)
  exact ⟨n, by simp [Ctx.ent, hn]⟩

private theorem bnd_iff {Γ : Ctx} :
    (∀ n r, Γ.ent n = some (.ref r) → OsBnd Γ.length r.os) ↔ MB Γ.length Γ := by
  constructor
  · intro h y r hm
    obtain ⟨n, hn⟩ := ent_of_mem hm
    exact h n r hn
  · intro h n r hn
    obtain ⟨y, hy⟩ := Ctx.ent_mem hn
    exact h y r hy

private theorem mb_of_bnd {Γ : Ctx} (hb : Ctx.Bnd Γ) : MB Γ.length Γ := bnd_iff.mp hb.1

private theorem bnd_of_mb {Γ Γ' : Ctx} (hl : Γ'.length = Γ.length) (h : MB Γ.length Γ')
    (hi : Ctx.InstBnd Γ') : Ctx.Bnd Γ' := ⟨bnd_iff.mpr (hl ▸ h), hi⟩

/-- Entries that are instances where they were. -/
private abbrev InstKeepRel (a b : Entry) : Prop := ∀ i, a = .inst i → b = .inst i

private theorem instBnd_of_pw {Γ' Γ : Ctx} (h : Ctx.Pw InstKeepRel Γ' Γ) (hb : Ctx.InstBnd Γ) :
    Ctx.InstBnd Γ' := fun n i hn => by
  obtain ⟨b, hb', hab⟩ := (h.ent).1 _ hn
  rw [hab i rfl] at hb'; exact hb n i hb'

private theorem osBnd_nil (L : Nat) : OsBnd L [] := fun _ h => by cases h

private theorem osBnd_stale (L : Nat) : OsBnd L [.stale] := by
  intro o ho m hm
  simp only [List.mem_singleton] at ho
  subst ho
  simp [Node.lvl] at hm

private theorem osBnd_append {L : Nat} {a b : List Node} (ha : OsBnd L a) (hb : OsBnd L b) :
    OsBnd L (a ++ b) := fun o ho => (List.mem_append.mp ho).elim (ha o) (hb o)

private theorem osBnd_tyOs {L : Nat} {t : Ty} {os : List Node} (h : OsBnd L os) :
    OsBnd L (tyOs t os) := by
  unfold tyOs; split
  · exact h
  · exact osBnd_nil L

private theorem MB.mono {L L' : Nat} {Γ : Ctx} (hl : L ≤ L') (h : MB L Γ) : MB L' Γ :=
  fun y r hm => (h y r hm).mono hl

private theorem MB.cons {L : Nat} {y : String} {e : Entry} {Γ : Ctx}
    (he : ∀ r, e = .ref r → OsBnd L r.os) (h : MB L Γ) : MB L ((y, e) :: Γ) := by
  intro z r hm
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm; exact he r rfl
  · exact h z r hm

private theorem MB.tail {L : Nat} {y : String} {e : Entry} {Γ : Ctx} (h : MB L ((y, e) :: Γ)) :
    MB L Γ := fun z r hm => h z r (List.mem_cons_of_mem _ hm)

private theorem MB.head {L : Nat} {y : String} {r : RefE} {Γ : Ctx} (h : MB L ((y, .ref r) :: Γ)) :
    OsBnd L r.os := h y r List.mem_cons_self

private theorem osBnd_of_reachesFrom {Γ : Ctx} {os : List Node}
    (h : Γ.reachesFrom Γ.length os = false) : OsBnd Γ.length os := by
  intro o ho m hm
  simp only [Ctx.reachesFrom, List.any_eq_false] at h
  have := h o (Ctx.reachF_self Γ _ os ho)
  rw [hm] at this
  simp at this
  omega

/-- Every borrow local a guard holds names only levels below `L` (decision 682). -/
private def HB (L : Nat) (Γ : Ctx) : Prop :=
  ∀ y r, (y, Entry.ref r) ∈ Γ → r.held = true → OsBnd L r.os

private theorem prune_mb {Γ : Ctx} (hh : HB Γ.length Γ) : MB Γ.length Γ.prune := by
  intro y r hm
  simp only [Ctx.prune, List.mem_map] at hm
  obtain ⟨⟨y0, e0⟩, h0, he⟩ := hm
  cases e0 with
  | ref r0 =>
    simp only at he
    split at he
    · cases he; exact osBnd_stale _
    · rename_i hn
      cases he
      cases hrh : r.held
      · have hc : Γ.reachesFrom Γ.length r.os = false := by simpa [hrh] using hn
        exact osBnd_of_reachesFrom hc
      · exact hh y r h0 hrh
  | _ => simp at he

private theorem prune_bnd {Γ : Ctx} (hi : Ctx.InstBnd Γ) (hh : HB Γ.length Γ) : Ctx.Bnd Γ.prune :=
  bnd_of_mb (Ctx.GLe.prune (p := default) Γ).length (prune_mb hh) (hi.of_gle (Ctx.GLe.prune (p := default) Γ))

/-- Below the guard order, keeping its held borrows, a context without dangling borrows holds them
bounded. -/
private theorem hb_of {A Γ : Ctx} (hg : Ctx.GLe p A Γ) (hk : Ctx.HeldLe A Γ) (hb : Ctx.Bnd Γ) :
    HB A.length A := by
  intro y r hm hr
  obtain ⟨n, hn⟩ := ent_of_mem hm
  obtain ⟨b, hb1, hb2⟩ := (hg.toPw.ent).1 _ hn
  cases b with
  | ref rb =>
    obtain ⟨-, -, hh⟩ := hb2
    obtain ⟨b', hb1', hk'⟩ := (hk.ent).1 _ hn
    rw [hb1] at hb1'; cases hb1'
    obtain ⟨r', he, -, hs⟩ := hk' rb rfl (hh ▸ hr)
    cases he
    rw [hg.length]
    exact (hb.1 n rb hb1).sub hs
  | _ => simp only [Entry.GLe] at hb2

/-- A context below `Γ` in the guard order, keeping `Γ`'s held borrows, is bounded once pruned:
what a crossed guard runs on (decision 333). -/
theorem Ctx.Bnd.prune_of {A Γ : Ctx} (hg : Ctx.GLe p A Γ) (hk : Ctx.HeldLe A Γ) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd A.prune :=
  prune_bnd (hb.2.of_gle hg) (hb_of hg hk hb)

private theorem HB.join {L : Nat} : ∀ {Γ Δ J : Ctx}, Ctx.join p Γ Δ = some J → HB L Γ → HB L Δ →
    HB L J
  | [], [], J, h, _, _ => by
    simp only [Ctx.join, Option.some.injEq] at h; subst h; exact fun _ _ h => by cases h
  | (x, a) :: Γ, (y, b) :: Δ, J, h, hΓ, hΔ => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e R he hR
        cases h
        intro z r hm hr
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm
          cases a <;> cases b <;> simp only [Entry.join] at he <;> (try split at he) <;>
            (try contradiction) <;> (try (cases he; done)) <;> (try (simp at he; done))
          rename_i ra rb hc
          cases he
          intro o ho
          rcases List.mem_append.mp (List.mem_eraseDups.mp ho) with ho | ho
          · exact hΓ x ra List.mem_cons_self hr o ho
          · exact hΔ y rb List.mem_cons_self (hc.2.2 ▸ hr) o ho
        · exact HB.join hR (fun z r hm => hΓ z r (List.mem_cons_of_mem _ hm))
            (fun z r hm => hΔ z r (List.mem_cons_of_mem _ hm)) z r hm hr
      · contradiction
    · contradiction
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [Ctx.join] at h

private theorem HB.joinAll {L : Nat} : ∀ {Γ J : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J →
    HB L Γ → (∀ L' ∈ Ls, HB L L') → HB L J
  | Γ, J, [], h, hs, _ => by simp only [KW.W2.joinAll, Option.some.injEq] at h; subst h; exact hs
  | Γ, J, L' :: Ls, h, hs, hL => by
    simp only [KW.W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact HB.joinAll h (HB.join hJ' hs (hL L' (by simp)))
        (fun L'' hL'' => hL L'' (List.mem_cons_of_mem _ hL''))
    · contradiction

private theorem killIn_mb {L : Nat} (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → MB L Γ → MB L Γ'
  | [], Γ', h, _ => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; exact fun _ _ h => by cases h
  | (y, e) :: Γ, Γ', h, hb => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact MB.cons (fun r' he => by cases he; exact osBnd_stale L) (killIn_mb Δ bad hR hb.tail)
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact MB.cons (fun r' he => by cases he; exact hb.head) (killIn_mb Δ bad hR hb.tail)
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact MB.cons (fun r' he => by cases he) (killIn_mb Δ bad hR hb.tail)

private theorem kill_bnd {Γ Γ' : Ctx} {bad : Node → Bool} (h : Γ.kill bad = some Γ')
    (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' :=
  bnd_of_mb (Ctx.GLe.kill (p := default) h).length (killIn_mb Γ bad h (mb_of_bnd hb))
    (hb.2.of_gle (Ctx.GLe.kill (p := default) h))

/-- `killSharedIn` keeps every entry's kind (a killed borrow only loses its origins). -/
private theorem bnd_killSharedIn_gle (Δ : Ctx) (bad : Node → Bool) :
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
          exact ⟨rfl, ⟨rfl, rfl, rfl⟩, bnd_killSharedIn_gle Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.GLe.refl _, bnd_killSharedIn_gle Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.GLe.refl _, bnd_killSharedIn_gle Δ bad hR⟩

private theorem killSharedIn_mb {L : Nat} (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → MB L Γ → MB L Γ'
  | [], Γ', h, _ => by
    simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; exact fun _ _ h => by cases h
  | (y, e) :: Γ, Γ', h, hb => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact MB.cons (fun r' he => by cases he; exact osBnd_stale L)
            (killSharedIn_mb Δ bad hR hb.tail)
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact MB.cons (fun r' he => by cases he; exact hb.head) (killSharedIn_mb Δ bad hR hb.tail)
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact MB.cons (fun r' he => by cases he) (killSharedIn_mb Δ bad hR hb.tail)

/-- A write through a `match &mut` binder (`writtenThrough`) keeps the context bounded. -/
private theorem writtenThrough_bnd {Γ Γ' : Ctx} {os : List Node} (h : Γ.writtenThrough os = some Γ')
    (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' :=
  bnd_of_mb (bnd_killSharedIn_gle (p := default) Γ _ h).length
    (killSharedIn_mb Γ _ h (mb_of_bnd hb))
    (hb.2.of_gle (bnd_killSharedIn_gle (p := default) Γ _ h))

private theorem use_bnd {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} (h : Γ.use p E hs = some Γ')
    (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · exact kill_bnd h hb

private theorem callUse_bnd {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node}
    (h : callUse p C Γ f caps hs = some Γ') (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' := by
  simp only [KW.W2.callUse] at h
  split at h
  · contradiction
  · exact use_bnd h hb

private theorem finUse_bnd {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (hu : finUse p h caps Γ hs = some Γ') (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' := by
  unfold KW.W2.finUse at hu
  split at hu
  · cases hu; exact hb
  · exact use_bnd hu hb

private theorem Entry.disown_ref {e : Entry} {r' : RefE} (h : e.disown = .ref r') :
    ∃ r, e = .ref r ∧ (r' = r ∨ r' = r.kill) := by
  cases e with
  | ref r0 =>
    simp only [Entry.disown] at h
    split at h
    · cases h; exact ⟨r', rfl, .inl rfl⟩
    · cases h; exact ⟨r0, rfl, .inr rfl⟩
  | selfS hn o => cases o <;> simp [Entry.disown] at h
  | loc t o => simp [Entry.disown] at h
  | _ => simp [Entry.disown] at h

private theorem disown_mb {L : Nat} (x : String) : ∀ {Γ : Ctx}, MB L Γ → MB L (Γ.disown x)
  | [], _ => fun _ _ h => by cases h
  | (y, e) :: Γ, hb => by
    simp only [Ctx.disown]
    split
    · refine MB.cons (fun r' he => ?_) hb.tail
      obtain ⟨r, rfl, rfl | rfl⟩ := Entry.disown_ref he
      · exact hb.head
      · exact osBnd_stale L
    · exact MB.cons (fun r he => by subst he; exact hb.head) (disown_mb x hb.tail)

private theorem disown_bnd (x : String) {Γ : Ctx} (hb : Ctx.Bnd Γ) : Ctx.Bnd (Γ.disown x) :=
  bnd_of_mb (Ctx.GLe.disown (p := default) x Γ).length (disown_mb x (mb_of_bnd hb))
    (hb.2.of_gle (Ctx.GLe.disown (p := default) x Γ))

/-- Owning a local again changes no instance. -/
private theorem reown_pw (x : String) : ∀ Γ : Ctx, Ctx.Pw InstKeepRel (Γ.reown x) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, fun i h => ?_, Ctx.Pw.refl (fun _ _ h => h) Γ⟩
      cases e <;> simp only [Entry.reown, reduceCtorEq] at h ⊢ <;> exact h
    · exact ⟨rfl, fun _ h => h, reown_pw x Γ⟩

private theorem reown_mb {L : Nat} (x : String) : ∀ {Γ : Ctx}, MB L Γ → MB L (Γ.reown x)
  | [], _ => fun _ _ h => by cases h
  | (y, e) :: Γ, hb => by
    simp only [Ctx.reown]
    split
    · refine MB.cons (fun r' he => ?_) hb.tail
      cases e <;> simp only [Entry.reown, reduceCtorEq] at he
      cases he; exact hb.head
    · exact MB.cons (fun r he => by subst he; exact hb.head) (reown_mb x hb.tail)

private theorem reinit_bnd {Γ Γ' : Ctx} {x : String} {n : Nat} (h : Γ.reinit x n = some Γ')
    (hb : Ctx.Bnd Γ) : Ctx.Bnd Γ' := by
  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk := kill_bnd hK hb
  exact bnd_of_mb (Ctx.reown_length x K) (reown_mb x (mb_of_bnd hk))
    (instBnd_of_pw (reown_pw x K) hk.2)

private theorem setField_bnd {Γ : Ctx} (f : String) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd (Γ.setField f false) := by
  refine bnd_of_mb (Ctx.GLe.setField (p := default) Γ f).length (fun y r hm => ?_)
    (hb.2.of_gle (Ctx.GLe.setField (p := default) Γ f))
  simp only [Ctx.setField, List.mem_map] at hm
  obtain ⟨⟨y0, e0⟩, h0, he⟩ := hm
  cases e0 with
  | ref r0 => simp only [Prod.mk.injEq] at he; obtain ⟨rfl, he⟩ := he; cases he
              exact mb_of_bnd hb _ _ h0
  | selfS hn o => cases o <;> simp at he
  | _ => simp at he

private theorem setOs_mb {L : Nat} (x : String) {os : List Node} (ho : OsBnd L os) :
    ∀ {Γ : Ctx}, MB L Γ → MB L (Γ.setOs x os)
  | [], _ => fun _ _ h => by cases h
  | (y, e) :: Γ, hb => by
    simp only [Ctx.setOs]
    split
    · refine MB.cons (fun r' he => ?_) hb.tail
      cases e with
      | ref r => cases he; exact ho
      | _ => cases he
    · exact MB.cons (fun r he => by subst he; exact hb.head) (setOs_mb x ho hb.tail)

private theorem entJoin_ref {a b e : Entry} {r : RefE} (h : Entry.join p a b = some e)
    (he : e = .ref r) : ∃ ra rb, a = .ref ra ∧ b = .ref rb ∧ r.os ⊆ ra.os ++ rb.os := by
  subst he
  cases a <;> cases b <;> simp only [Entry.join] at h <;>
    (try split at h) <;> (try simp at h) <;> (try contradiction)
  rename_i ra rb _
  cases h
  exact ⟨ra, rb, rfl, rfl, fun o ho => List.mem_eraseDups.mp ho⟩

private theorem join_mb {L : Nat} : ∀ {Γ Δ J : Ctx}, Ctx.join p Γ Δ = some J →
    MB L Γ → MB L Δ → MB L J
  | [], [], J, h, _, _ => by simp only [Ctx.join, Option.some.injEq] at h; subst h; exact fun _ _ h => by cases h
  | (x, a) :: Γ, (y, b) :: Δ, J, h, h1, h2 => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e r he hr
        cases h
        refine MB.cons (fun r' hr' => ?_) (join_mb hr h1.tail h2.tail)
        obtain ⟨ra, rb, rfl, rfl, hs⟩ := entJoin_ref he hr'
        exact OsBnd.sub hs (osBnd_append h1.head h2.head)
      · contradiction
    · contradiction
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [Ctx.join] at h

private theorem join_bnd {Γ Δ J : Ctx} (h : Ctx.join p Γ Δ = some J) (h1 : Ctx.Bnd Γ)
    (h2 : Ctx.Bnd Δ) : Ctx.Bnd J := by
  have hl1 := (Ctx.GLe.join h).length
  have hl2 := (Ctx.GLe.of_le (Ctx.join_le h).2).length
  have h2' := mb_of_bnd h2
  rw [← hl2, hl1] at h2'
  exact bnd_of_mb hl1 (join_mb h (mb_of_bnd h1) h2') (h1.2.of_gle (Ctx.GLe.join h))

private theorem find_mem : ∀ {Γ : Ctx} {x : String} {e : Entry}, Γ.find x = some e → ∃ y, (y, e) ∈ Γ
  | [], _, _, h => by simp [Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    simp only [Ctx.find] at h
    split at h
    · cases h; exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨z, hz⟩ := find_mem h
      exact ⟨z, List.mem_cons_of_mem _ hz⟩

private theorem lvl_lt {Γ : Ctx} {x : String} {n : Nat} (h : Γ.lvl x = some n) : n < Γ.length := by
  simp only [Ctx.lvl, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  omega

private theorem restore_length : ∀ (Γ Δ : Ctx), (Ctx.restore Γ Δ).length = Γ.length
  | (_, _) :: Γ, (_, _) :: Δ => by simp [Ctx.restore, restore_length Γ Δ]
  | [], _ => by simp [Ctx.restore]
  | _ :: _, [] => by simp [Ctx.restore]

private theorem restore_mb {L : Nat} : ∀ (Γ Δ : Ctx), MB L Γ → MB L (Ctx.restore Γ Δ)
  | (y, a) :: Γ, (_, b) :: Δ, hb => by
    simp only [Ctx.restore]
    refine MB.cons (fun r' he => ?_) (restore_mb Γ Δ hb.tail)
    cases a with
    | ref r =>
      cases b with
      | ref r0 => simp only [Entry.restore, Entry.ref.injEq] at he; subst he; exact hb.head
      | _ => simp only [Entry.restore] at he; cases he; exact hb.head
    | held t => cases b <;> simp [Entry.restore] at he
    | _ => cases b <;> simp [Entry.restore] at he
  | [], _, hb => by simpa [Ctx.restore] using hb
  | _ :: _, [], hb => by simpa [Ctx.restore] using hb

private theorem pw_refl : ∀ Γ : Ctx, Ctx.Pw InstKeepRel Γ Γ
  | [] => trivial
  | (_, _) :: Γ => ⟨rfl, fun _ h => h, pw_refl Γ⟩

private theorem pw_restore : ∀ (Γ Δ : Ctx), Ctx.Pw InstKeepRel (Ctx.restore Γ Δ) Γ
  | (y, a) :: Γ, (_, b) :: Δ => by
    simp only [Ctx.restore]
    refine ⟨rfl, fun i h => ?_, pw_restore Γ Δ⟩
    cases a <;> cases b <;> simp_all [Entry.restore]
  | [], _ => by simp only [Ctx.restore]; exact pw_refl _
  | _ :: _, [] => by simp only [Ctx.restore]; exact pw_refl _

private theorem pw_hold (H : List String) : ∀ Γ : Ctx, Ctx.Pw InstKeepRel (Γ.hold H) Γ
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.hold, List.map_cons]
    refine ⟨rfl, fun i h => ?_, pw_hold H Γ⟩
    split at h
    · cases e <;> simp_all [Entry.hold]
      split at h <;> simp_all
    · exact h

/-- Pushing a local whose origins (if a borrow) name levels below, or an instance reaching
levels below. -/
theorem Ctx.Bnd.pushI {Γ : Ctx} {x : String} {e : Entry} (hb : Ctx.Bnd Γ)
    (he : ∀ r, e = .ref r → OsBnd Γ.length r.os)
    (hi : ∀ i, e = .inst i → ∀ m ∈ i.reach.getD [], m < Γ.length) : Ctx.Bnd ((x, e) :: Γ) :=
  ⟨bnd_iff.mpr (MB.cons (fun r h => (he r h).mono (Nat.le_succ _))
    ((mb_of_bnd hb).mono (Nat.le_succ _))), hb.2.push hi⟩

/-- Pushing a local (no instance) whose origins (if a borrow) name levels below. -/
theorem Ctx.Bnd.push {Γ : Ctx} {x : String} {e : Entry} (hb : Ctx.Bnd Γ)
    (he : ∀ r, e = .ref r → OsBnd Γ.length r.os) (hn : ∀ i, e ≠ .inst i) :
    Ctx.Bnd ((x, e) :: Γ) :=
  hb.pushI he fun i h => absurd h (hn i)

theorem Ctx.Bnd.pushBinds {Γ : Ctx} (bs : List (String × Ty)) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd (pushBinds bs Γ) := by
  induction bs generalizing Γ with
  | nil => exact hb
  | cons b bs ih => exact ih (Ctx.Bnd.push hb (fun r h => by cases h) fun i h => by cases h)

theorem Ctx.Bnd.hold {Γ : Ctx} (H : List String) (hb : Ctx.Bnd Γ) : Ctx.Bnd (Γ.hold H) := by
  refine bnd_of_mb (Γ := Γ) (by simp [Ctx.hold]) (fun y r hm => ?_)
    (instBnd_of_pw (pw_hold H Γ) hb.2)
  simp only [Ctx.hold, List.mem_map] at hm
  obtain ⟨⟨y0, e0⟩, h0, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  split at he
  · cases e0 with
    | ref r0 => simp only [Entry.hold, Entry.ref.injEq] at he; subst he; exact mb_of_bnd hb _ r0 h0
    | loc t o => cases o <;> simp [Entry.hold] at he
    | _ => simp [Entry.hold] at he
  · subst he; exact mb_of_bnd hb _ _ h0

theorem Ctx.Bnd.restore {Γ Δ : Ctx} (hb : Ctx.Bnd Γ) : Ctx.Bnd (Ctx.restore Γ Δ) :=
  bnd_of_mb (restore_length Γ Δ) (restore_mb Γ Δ (mb_of_bnd hb))
    (instBnd_of_pw (pw_restore Γ Δ) hb.2)

/-- Changing the entry at one level by a map that makes no borrow and no instance keeps instances. -/
private theorem pw_modAt {f : Entry → Entry} (hfi : ∀ e i, f e = .inst i → e = .inst i) :
    ∀ (Γ : Ctx) (n : Nat), Ctx.Pw InstKeepRel (Γ.modAt n f) Γ
  | [], _ => trivial
  | (y, e) :: Γ, n => by
    simp only [Ctx.modAt]
    split
    · exact ⟨rfl, fun i h => hfi e i h, pw_refl Γ⟩
    · exact ⟨rfl, fun i h => h, pw_modAt hfi Γ n⟩

private theorem modAt_mb {L : Nat} {f : Entry → Entry} (hfr : ∀ e r, f e = .ref r → e = .ref r) :
    ∀ (Γ : Ctx) (n : Nat), MB L Γ → MB L (Γ.modAt n f)
  | [], _, h => by simpa [Ctx.modAt] using h
  | (y, e) :: Γ, n, h => by
    simp only [Ctx.modAt]
    split
    · exact MB.cons (fun r hr => by
        obtain rfl := hfr e r hr; exact h y r List.mem_cons_self) h.tail
    · exact MB.cons (fun r hr => by subst hr; exact h y r List.mem_cons_self)
        (modAt_mb hfr Γ n h.tail)

private theorem Ctx.Bnd.modAt {f : Entry → Entry} (hfr : ∀ e r, f e = .ref r → e = .ref r)
    (hfi : ∀ e i, f e = .inst i → e = .inst i) {Γ : Ctx} (n : Nat) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd (Γ.modAt n f) :=
  bnd_of_mb (Ctx.length_modAt Γ n f) (modAt_mb hfr Γ n (mb_of_bnd hb))
    (instBnd_of_pw (pw_modAt hfi Γ n) hb.2)

private theorem hold_keeps {e e' : Entry} (h : e.hold = e') (hn : ∀ t, e' ≠ .held t) : e = e' := by
  unfold Entry.hold at h
  split at h
  · exact absurd h.symm (hn _)
  · exact h

private theorem unhold_keeps {e e' : Entry} (h : e.unhold = e') (hn : ∀ t o, e' ≠ .loc t o) :
    e = e' := by
  unfold Entry.unhold at h
  split at h
  · exact absurd h.symm (hn _ _)
  · exact h

private theorem Ctx.Bnd.modHold {Γ : Ctx} (n : Nat) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd (Γ.modAt n Entry.hold) :=
  hb.modAt (fun _ _ h => hold_keeps h fun _ h' => by cases h')
    (fun _ _ h => hold_keeps h fun _ h' => by cases h') n

private theorem Ctx.Bnd.modUnhold {Γ : Ctx} (n : Nat) (hb : Ctx.Bnd Γ) :
    Ctx.Bnd (Γ.modAt n Entry.unhold) :=
  hb.modAt (fun _ _ h => unhold_keeps h fun _ _ h' => by cases h')
    (fun _ _ h => unhold_keeps h fun _ _ h' => by cases h') n

private theorem osBnd_cons {L : Nat} {o : Node} {os : List Node}
    (ho : ∀ m, o.lvl = some m → m < L) (h : OsBnd L os) : OsBnd L (o :: os) := by
  intro o' hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ho
  · exact h o' hm

private theorem borrowPlace_bnd {Γ : Ctx} {q : Place} {t : Ty} {os : List Node}
    (h : borrowPlace p Γ q = some (t, os)) (hb : Ctx.Bnd Γ) : OsBnd Γ.length os := by
  cases q with
  | var x =>
    simp only [borrowPlace] at h
    split at h
    · rename_i n _ hn _
      split at h
      · cases h; exact osBnd_cons (fun m hm => by cases hm; exact lvl_lt hn) (osBnd_nil _)
      · contradiction
    · rename_i n _ hn _
      split at h
      · contradiction
      · cases h; exact osBnd_cons (fun m hm => by cases hm; exact lvl_lt hn) (osBnd_nil _)
    · rename_i n r hn hf
      split at h
      · cases h
        obtain ⟨y, hy⟩ := find_mem hf
        exact osBnd_cons (fun m hm => by cases hm; exact lvl_lt hn) (mb_of_bnd hb y r hy)
      · contradiction
    · contradiction
  | selfField f =>
    simp only [borrowPlace] at h
    split at h
    · rename_i n _ hn _
      split at h
      · split at h
        · cases h
          have hl := lvl_lt hn
          refine osBnd_append (osBnd_cons (fun m hm => by cases hm; exact hl)
            (osBnd_cons (fun m hm => by cases hm; exact hl) (osBnd_nil _))) ?_
          split
          · split
            · exact osBnd_cons (fun m hm => by cases hm) (osBnd_nil _)
            · exact osBnd_nil _
          · exact osBnd_nil _
        · contradiction
      · contradiction
    · contradiction
  | deref q => simp [borrowPlace] at h
  | field q f | gen _ _ => simp [borrowPlace] at h

private theorem derefPlace_bnd {Γ : Ctx} (hb : Ctx.Bnd Γ) :
    ∀ {q : Place} {t : Ty} {os : List Node}, derefPlace p Γ q = some (t, os) → OsBnd Γ.length os
  | .var x, t, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · cases h
        obtain ⟨y, hy⟩ := find_mem hf
        exact mb_of_bnd hb y r hy
      · contradiction
    · contradiction
  | .deref q, t, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i u os0 hq
      cases h
      exact OsBnd.reach hb (derefPlace_bnd hb hq)
    · contradiction
  | .selfField _, _, _, h => by simp [derefPlace] at h

/-- The arms' contexts are pruned, and their values reach no binder. -/
private theorem armOuts_bnd : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, armOuts p C Γ en pats bodies = some os → Ctx.Bnd Γ →
    ∀ x ∈ os, Ctx.Bnd x.ctx ∧ OsBnd Γ.length x.os ∧ x.ctx.length = Γ.length
  | [], [], Γ, en, os, h, _ => by
    simp only [armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, h, hi => by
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
    rename_i hr
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hg := popBinds_gle _ hΓ' (by simpa using chk_gle body hob)
    have hl : Γ'.length = Γ.length := hg.length
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨prune_bnd (hi.2.of_gle hg) (hb_of hg (popBinds_held hob hΓ') hi),
        hl ▸ osBnd_of_reachesFrom (by simpa using hr), ?_⟩
      simp [Ctx.prune, hl]
    · exact armOuts_bnd pats bodies hos' hi x hx
  | [], _ :: _, _, _, _, h, _ => by simp [armOuts] at h
  | _ :: _, [], _, _, _, h, _ => by simp [armOuts] at h

private theorem armRefs_bnd : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out}, armRefs p C Γ en mt sos pats bodies = some os →
    Ctx.Bnd Γ → ∀ x ∈ os, Ctx.Bnd x.ctx ∧ OsBnd Γ.length x.os ∧ x.ctx.length = Γ.length
  | [], [], Γ, en, mt, sos, os, h, _ => by
    simp only [armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, h, hi => by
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
    rename_i hr
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hg := popRefs_gle _ hΓ' (by simpa using chk_gle body hob)
    have hl : Γ'.length = Γ.length := hg.length
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨prune_bnd (hi.2.of_gle hg) (hb_of hg (popRefs_held hob hΓ') hi),
        hl ▸ osBnd_of_reachesFrom (by simpa using hr), ?_⟩
      simp [Ctx.prune, hl]
    · exact armRefs_bnd pats bodies hos' hi x hx
  | [], _ :: _, _, _, _, _, _, h, _ => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp [armRefs] at h

private theorem joinOut_bnd {L : Nat} {ot oe j : Out} (h : joinOut p ot oe = some j)
    (ht : Ctx.Bnd ot.ctx ∧ OsBnd L ot.os ∧ ot.ctx.length = L)
    (he : Ctx.Bnd oe.ctx ∧ OsBnd L oe.os ∧ oe.ctx.length = L) :
    Ctx.Bnd j.ctx ∧ OsBnd L j.os ∧ j.ctx.length = L := by
  unfold joinOut at h
  split at h
  · cases h; exact he
  split at h
  · cases h; exact ht
  split at h
  · contradiction
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨join_bnd hJ ht.1 he.1, osBnd_append ht.2.1 he.2.1, (Ctx.GLe.join hJ).length.trans ht.2.2⟩

private theorem joinArms_bnd {L : Nat} : ∀ {o : Out} {os : List Out} {j : Out},
    joinArms p o os = some j →
    (∀ x ∈ o :: os, Ctx.Bnd x.ctx ∧ OsBnd L x.os ∧ x.ctx.length = L) →
    Ctx.Bnd j.ctx ∧ OsBnd L j.os ∧ j.ctx.length = L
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
      refine joinArms_bnd h ?_
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact joinOut_bnd hm (ho o (by simp)) (ho o' (by simp))
      · exact ho x (by simp [hx])

private theorem osBnd_gle {Γ Γ' : Ctx} {os : List Node} (h : Ctx.GLe p Γ' Γ)
    (ho : OsBnd Γ'.length os) : OsBnd Γ.length os := h.length ▸ ho

private theorem setOs_bnd {Γ : Ctx} (x : String) {os : List Node} (ho : OsBnd Γ.length os)
    (hb : Ctx.Bnd Γ) : Ctx.Bnd (Γ.setOs x os) :=
  bnd_of_mb (Ctx.GLe.setOs (p := default) x os Γ).length (setOs_mb x ho (mb_of_bnd hb))
    (hb.2.of_gle (Ctx.GLe.setOs (p := default) x os Γ))

theorem Ctx.lvl_cons (y : String) (e : Entry) (Γ : Ctx) (x : String) :
    Ctx.lvl ((y, e) :: Γ) x = if y = x then some Γ.length else Γ.lvl x := by
  unfold Ctx.lvl
  rw [List.findIdx?_cons]
  by_cases h : y = x
  · simp [h]
  · simp only [h, beq_iff_eq, ite_false, List.length_cons]
    cases Γ.findIdx? (·.1 == x) with
    | none => rfl
    | some i => simp; omega

/-- Contexts with the same names give every name the same level. -/
theorem Ctx.lvl_of_names : ∀ {Γ Δ : Ctx}, Γ.map Prod.fst = Δ.map Prod.fst → ∀ x : String,
    Γ.lvl x = Δ.lvl x
  | [], [], _, _ => rfl
  | (y, a) :: Γ, (y', b) :: Δ, h, x => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hl : Γ.length = Δ.length := by simpa using congrArg List.length h
    rw [Ctx.lvl_cons, Ctx.lvl_cons, Ctx.lvl_of_names h x, hl]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

/-- The binding `find` sees is at the name's level. -/
theorem Ctx.ent_of_find_lvl {x : String} {e : Entry} {l : Nat} :
    ∀ {Γ : Ctx}, Γ.find x = some e → Γ.lvl x = some l → Γ.ent l = some e
  | [], h, _ => by simp [Ctx.find] at h
  | (y, e') :: Γ, h, hl => by
    rw [Ctx.lvl_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      simp only [ite_true, Option.some.injEq] at hl
      subst h hl
      rw [Ctx.ent_cons]; simp
    · have hf : Ctx.find Γ x = some e := by simpa [Ctx.find, hyx] using h
      simp only [hyx, ite_false] at hl
      have hn := Ctx.ent_of_find_lvl hf hl
      rw [Ctx.ent_cons]; simp [Ctx.ent_lt hn, hn]

/-- What a perform's result borrows of the instance it uses (`opOrigins`) is below the context's
levels: the instance's own level and what it reaches (`Ctx.InstBnd`). -/
private theorem opOrigins_bnd {Γ : Ctx} {i : InstE} {l : Nat} {op : String} {k : Kind}
    (hb : Ctx.InstBnd Γ) (hl : l < Γ.length) (hi : Γ.ent l = some (.inst i)) :
    OsBnd Γ.length (opOrigins Γ i l op k) := by
  have hr : ∀ m ∈ i.reach.getD [], m < Γ.length := fun m hm => Nat.lt_trans (hb l i hi m hm) hl
  have hst : ∀ ls : List Nat, (∀ m ∈ ls, m < Γ.length) → OsBnd Γ.length (ls.map Node.state) :=
    fun ls h o ho m hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      simp only [Node.lvl, Option.some.injEq] at hm; subst hm; exact h _ hx
  unfold opOrigins
  split
  · split
    · refine hst _ fun m hm => ?_
      simp only [Ctx.entered, List.flatMap_cons, List.flatMap_nil, List.append_nil, hi,
        List.mem_append, List.mem_singleton] at hm
      rcases hm with rfl | hm
      · exact hl
      · exact hr m hm
    · refine osBnd_append ?_ ?_
      · split
        · exact hst [l] (by simpa using hl)
        · exact osBnd_nil _
      · split
        · exact hst _ hr
        · exact osBnd_nil _
  · exact hst [l] (by simpa using hl)

/-- What the capabilities at levels `ls` enter is below the context's levels. -/
theorem Ctx.InstBnd.entered_lt {Γ : Ctx} (hb : Ctx.InstBnd Γ) {ls : List Nat}
    (hl : ∀ l ∈ ls, l < Γ.length) : ∀ m ∈ Γ.entered ls, m < Γ.length := by
  intro m hm
  simp only [Ctx.entered, List.mem_append, List.mem_flatMap] at hm
  rcases hm with hm | ⟨l, hl', hm⟩
  · exact hl m hm
  · split at hm
    · rename_i i hi
      exact Nat.lt_trans (hb l i hi m hm) (hl l hl')
    · simp at hm

/-- What a call's result borrows of its capability arguments' states (`callBorrows`) is below the
context's levels (5c-res-c). -/
private theorem callBorrows_bnd {Γ : Ctx} {C : Cert} {f : String} {caps : List String}
    (hb : Ctx.InstBnd Γ) : OsBnd Γ.length (callBorrows C f caps Γ) := by
  intro o ho m hm
  simp only [callBorrows, List.mem_flatMap] at ho
  obtain ⟨j, -, ho⟩ := ho
  split at ho
  · rename_i l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    simp only [Node.lvl, Option.some.injEq] at hm; subst hm
    have hl' : l < Γ.length := by
      obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.mp hl
      exact lvl_lt hy
    exact hb.entered_lt (by simpa using hl') x hx
  · simp at ho

/-- A `with`'s capability instance reaches what it is supplied, below the context's levels. -/
theorem withEntry_reach_lt {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx}
    {we : Entry} (hb : Ctx.InstBnd Γ) (hw : withEntry p ce h caps Γ = some we) :
    ∀ i, we = .inst i → ∀ m ∈ i.reach.getD [], m < Γ.length := by
  intro i hi m hm
  unfold KW.W2.withEntry at hw
  split at hw
  · cases hw; cases hi
  · simp only at hw
    split at hw
    · contradiction
    · cases hw; cases hi
      simp only [Option.getD_some] at hm
      refine hb.entered_lt (fun l hl => ?_) m hm
      obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hl
      exact lvl_lt hx

private theorem params_noRef {ps : List Param} (h : ∀ q ∈ ps, isRefTy q.ty = false) :
    ∀ t ∈ ps.map (·.ty), isRefTy t = false := fun t ht => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
  exact h q hq

private theorem dropLast_noRef {ts : List Ty} (h : ∀ t ∈ ts, isRefTy t = false) :
    ∀ t ∈ ts.dropLast, isRefTy t = false := fun t ht => h t (List.dropLast_subset _ ht)

private theorem variantDecl_mem : ∀ (l : List EnumDecl) {v : String} {en : EnumDecl}
    {vd : VariantDecl},
    l.findSome? (fun e => (e.variants.find? (·.name == v)).map (e, ·)) = some (en, vd) →
    en ∈ l ∧ vd ∈ en.variants
  | [], _, _, _, h => by simp [List.findSome?] at h
  | e :: l, v, en, vd, h => by
    simp only [List.findSome?] at h
    split at h
    · rename_i x hx
      cases hf : e.variants.find? (·.name == v) with
      | none => simp [hf] at hx
      | some a =>
        simp [hf] at hx
        subst hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, List.mem_of_find?_eq_some hf⟩
    · obtain ⟨h1, h2⟩ := variantDecl_mem l h
      exact ⟨by simp [h1], h2⟩

private theorem payload_noRef (hf : Frag p) {v : String} {en : EnumDecl} {vd : VariantDecl}
    (h : Check.variantDecl p v = some (en, vd)) : ∀ t ∈ vd.payload, isRefTy t = false := by
  intro t ht
  obtain ⟨hen, hvd⟩ := variantDecl_mem p.enums (by simpa [Check.variantDecl] using h)
  have := (frag_enum hf en hen).2 vd hvd t ht
  cases t <;> simp_all [payloadW2, isRefTy]

/-! ### Pending borrow operands (5c-res-b, decision W4s-1)

`chkArgs` holds an evaluated borrow operand as a pseudo-local `""` pushed on the context while the
operands after it are checked, and pops it when they are done, checking its origins alive. In the
fragment the operands after a call's first borrow operand are atomic (`W4.atomic`), and an atomic
operand is checked past pseudo-locals exactly as below them (`chk_atomic_pend`): names other than
`""` skip them, levels count from the bottom, and origins naming levels below reach and live the
same (`Ctx.alive_pend`). So the operands after a pending one are checked from the context the
machine realizes (`chkArgs_pend`). -/

private theorem find_pend {x : String} (hx : x ≠ "") :
    ∀ (pend : Ctx), (∀ y ∈ pend, y.1 = "") → ∀ Γ : Ctx, (pend ++ Γ).find x = Γ.find x
  | [], _, _ => rfl
  | (y, e) :: pend, hp, Γ => by
    have hy : y = "" := hp (y, e) List.mem_cons_self
    subst hy
    simp only [List.cons_append, Ctx.find]
    rw [ite_eq_right (by simpa using Ne.symm hx)]
    exact find_pend hx pend (fun z hz => hp z (List.mem_cons_of_mem _ hz)) Γ

private theorem disown_pend {x : String} (hx : x ≠ "") :
    ∀ (pend : Ctx), (∀ y ∈ pend, y.1 = "") → ∀ Γ : Ctx, (pend ++ Γ).disown x = pend ++ Γ.disown x
  | [], _, _ => rfl
  | (y, e) :: pend, hp, Γ => by
    have hy : y = "" := hp (y, e) List.mem_cons_self
    subst hy
    simp only [List.cons_append, Ctx.disown]
    rw [ite_eq_right (by simpa using Ne.symm hx),
      disown_pend hx pend (fun z hz => hp z (List.mem_cons_of_mem _ hz)) Γ]

private theorem lvl_pend {x : String} (hx : x ≠ "") :
    ∀ (pend : Ctx), (∀ y ∈ pend, y.1 = "") → ∀ Γ : Ctx, (pend ++ Γ).lvl x = Γ.lvl x
  | [], _, _ => rfl
  | (y, e) :: pend, hp, Γ => by
    have hy : y = "" := hp (y, e) List.mem_cons_self
    subst hy
    have ih := lvl_pend hx pend (fun z hz => hp z (List.mem_cons_of_mem _ hz)) Γ
    have hne : ("" == x) = false := by simpa using Ne.symm hx
    unfold Ctx.lvl at ih ⊢
    rw [List.cons_append, List.findIdx?_cons, hne]
    simp only [Bool.false_eq_true, ite_false, Option.map_map]
    rw [← ih]
    congr 1
    funext i
    simp only [Function.comp, List.length_cons]
    omega

/-- An atomic operand's check: it aborts nowhere, leaves the context as it was or with a named
local disowned, and its origins name levels the context has. -/
theorem chk_atomic {Γ : Ctx} {e : Expr} {o : Out} (ha : W4.atomic e = true)
    (hc : chk p C Γ e = some o) (hb : Ctx.Bnd Γ) :
    o.arr = [] ∧ (o.ctx = Γ ∨ ∃ x, x ≠ "" ∧ o.ctx = Γ.disown x) ∧ OsBnd Γ.length o.os := by
  cases e with
  | unit | int | bool | str | coin =>
    simp only [chk, Option.some.injEq] at hc; subst hc; exact ⟨rfl, .inl rfl, osBnd_nil _⟩
  | structLit =>
    simp only [chk] at hc
    split at hc
    · cases hc; exact ⟨rfl, .inl rfl, osBnd_nil _⟩
    · contradiction
  | read _ q =>
    cases q with
    | var x =>
      simp only [W4.atomic, bne_iff_ne, ne_eq] at ha
      simp only [chk] at hc
      split at hc
      · split at hc
        · contradiction
        cases hc
        refine ⟨rfl, ?_, osBnd_nil _⟩
        split
        · exact .inl rfl
        · exact .inr ⟨x, ha, rfl⟩
      · split at hc
        · cases hc; exact ⟨rfl, .inl rfl, osBnd_nil _⟩
        · contradiction
      · rename_i r hr
        split at hc
        · cases hc
          obtain ⟨y, hy⟩ := find_mem hr
          exact ⟨rfl, .inl rfl, mb_of_bnd hb y r hy⟩
        · contradiction
      · contradiction
    | _ => simp [W4.atomic] at ha
  | borrow _ q =>
    cases q with
    | var x =>
      simp only [chk] at hc
      split at hc
      · rename_i t os hq
        cases hc; exact ⟨rfl, .inl rfl, borrowPlace_bnd hq hb⟩
      · contradiction
    | _ => simp [W4.atomic] at ha
  | _ => simp [W4.atomic] at ha

/-- An atomic operand is checked past pending pseudo-locals as below them. -/
theorem chk_atomic_pend {Γ : Ctx} (pend : Ctx) (hp : ∀ y ∈ pend, y.1 = "") {e : Expr}
    (ha : W4.atomic e = true) (hb : Ctx.Bnd Γ) :
    chk p C (pend ++ Γ) e = (chk p C Γ e).map fun o => ⟨o.ty, pend ++ o.ctx, o.arr, o.os⟩ := by
  cases e with
  | unit | int | bool | str | coin => simp [chk]
  | structLit => simp only [chk]; split <;> simp
  | read _ q =>
    cases q with
    | var x =>
      simp only [W4.atomic, bne_iff_ne, ne_eq] at ha
      simp only [chk, find_pend ha pend hp Γ]
      split
      · split
        · simp
        · split <;> simp [disown_pend ha pend hp Γ]
      · split <;> simp
      · rename_i r hr
        obtain ⟨y, hy⟩ := find_mem hr
        rw [Ctx.alive_pend pend hb (mb_of_bnd hb y r hy)]
        split <;> simp
      · simp
    | _ => simp [W4.atomic] at ha
  | borrow _ q =>
    cases q with
    | var x =>
      simp only [W4.atomic, bne_iff_ne, ne_eq] at ha
      simp only [chk, borrowPlace, find_pend ha pend hp Γ, lvl_pend ha pend hp Γ]
      cases hl : Γ.lvl x with
      | none => simp
      | some n =>
        cases hf : Γ.find x with
        | none => simp
        | some en =>
          cases en with
          | ref r =>
            obtain ⟨y, hy⟩ := find_mem hf
            simp only [Ctx.alive_pend pend hb (mb_of_bnd hb y r hy)]
            split <;> simp
          | _ => simp only; (try split) <;> simp
    | _ => simp [W4.atomic] at ha
  | _ => simp [W4.atomic] at ha

private theorem chkArgs_atoms_pend : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty},
    W4.atomsTs ts es = true → Ctx.Bnd Γ →
    (∀ {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ done ts es = some r →
      r.2.1 = [] ∧ Ctx.Bnd r.1 ∧ r.1.length = Γ.length ∧ OsBnd Γ.length r.2.2.2) ∧
    (∀ (pend : Ctx), (∀ y ∈ pend, y.1 = "") →
      chkArgs p C (pend ++ Γ) done ts es =
        (chkArgs p C Γ done ts es).map fun r => (pend ++ r.1, r.2.1, r.2.2.1, r.2.2.2))
  | [], Γ, done, ts, _, hb => by
    cases ts with
    | nil =>
      refine ⟨fun h => ?_, fun _ _ => by simp [chkArgs]⟩
      simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨rfl, hb, rfl, osBnd_nil _⟩
    | cons => exact ⟨fun h => by simp [chkArgs] at h, fun _ _ => by simp [chkArgs]⟩
  | e :: es, Γ, done, ts, ha, hb => by
    cases ts with
    | nil => exact ⟨fun h => by simp [chkArgs] at h, fun _ _ => by simp [chkArgs]⟩
    | cons t ts =>
      simp only [W4.atomsTs, Bool.and_eq_true] at ha
      cases hc : chk p C Γ e with
      | none =>
        refine ⟨fun h => by simp [chkArgs, hc] at h, fun pend hp => ?_⟩
        simp [chkArgs, chk_atomic_pend pend hp ha.1 hb, hc]
      | some o =>
        obtain ⟨ha0, hctx, hos⟩ := chk_atomic ha.1 hc hb
        have hbo : Ctx.Bnd o.ctx := by
          rcases hctx with h | ⟨x, -, h⟩
          · rw [h]; exact hb
          · rw [h]; exact disown_bnd x hb
        have hlo : o.ctx.length = Γ.length := by
          rcases hctx with h | ⟨x, -, h⟩
          · rw [h]
          · rw [h]; exact (Ctx.GLe.disown (p := p) x Γ).length
        have hab : o.ab = false := by simp [Out.ab, ha0]
        obtain ⟨IA, IP⟩ := chkArgs_atoms_pend es (Γ := o.ctx) (done := done ++ [t]) (ts := ts)
          ha.2 hbo
        have hpush : ∀ (pend : Ctx) (q : Entry), (("", q) :: (pend ++ o.ctx)) =
            (("", q) :: pend) ++ o.ctx := fun _ _ => rfl
        refine ⟨fun h => ?_, fun pend hp => ?_⟩
        · simp only [chkArgs, hc, hab, Bool.false_and, Bool.false_eq_true, ite_false] at h
          split at h
          · cases h; exact ⟨ha0, hbo, hlo, osBnd_nil _⟩
          split at h
          · contradiction
          split at h
          · rw [show (("", Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) =
                [("", Entry.ref ⟨t, o.os, false, true⟩)] ++ o.ctx from rfl,
              IP _ (by simp)] at h
            cases hr : chkArgs p C o.ctx (done ++ [t]) ts es with
            | none => simp [hr] at h
            | some r' =>
              obtain ⟨Γ', arr, dead, os⟩ := r'
              obtain ⟨a0, b1, l1, o1⟩ := IA hr
              simp only at a0 b1 l1 o1
              simp only [hr, Option.map_some, List.singleton_append] at h
              split at h
              · cases h
                exact ⟨by simp [ha0, a0], b1, l1.trans hlo,
                  osBnd_append hos (by simpa [hlo] using o1)⟩
              · contradiction
          · split at h
            · contradiction
            · rename_i Γ' arr dead os hr
              obtain ⟨a0, b1, l1, o1⟩ := IA hr
              simp only at a0 b1 l1 o1
              cases h
              exact ⟨by simp [ha0, a0], b1, l1.trans hlo, by simpa [hlo] using o1⟩
        · have hab' : Out.ab ⟨o.ty, pend ++ o.ctx, o.arr, o.os⟩ = false := hab
          simp only [chkArgs, chk_atomic_pend pend hp ha.1 hb, hc, Option.map_some, hab, hab',
            Bool.false_and, Bool.false_eq_true, ite_false]
          split
          · simp
          split
          · simp
          split
          · rw [hpush, IP _ (by simpa using hp),
              show (("", Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) =
                [("", Entry.ref ⟨t, o.os, false, true⟩)] ++ o.ctx from rfl, IP _ (by simp)]
            cases hr : chkArgs p C o.ctx (done ++ [t]) ts es with
            | none => simp
            | some r' =>
              obtain ⟨Γ', arr, dead, os⟩ := r'
              obtain ⟨-, b1, l1, o1⟩ := IA hr
              simp only [Option.map_some, List.cons_append, List.nil_append]
              rw [Ctx.alive_pend pend b1 (by rw [l1, hlo]; exact hos)]
              split <;> simp
          · rw [IP pend hp]
            cases chkArgs p C o.ctx (done ++ [t]) ts es <;> simp

/-- Atomic operands abort nowhere, leave a context without dangling borrows of its length, and
borrow only levels it has. -/
theorem chkArgs_atoms (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node} (ha : W4.atomsTs ts es = true) (hb : Ctx.Bnd Γ)
    (h : chkArgs p C Γ done ts es = some r) :
    r.2.1 = [] ∧ Ctx.Bnd r.1 ∧ r.1.length = Γ.length ∧ OsBnd Γ.length r.2.2.2 :=
  (chkArgs_atoms_pend es ha hb).1 h

/-- Atomic operands are checked past pending pseudo-locals as below them (5c-res-b). -/
theorem chkArgs_pend (pend : Ctx) (hp : ∀ y ∈ pend, y.1 = "") (es : List Expr) {Γ : Ctx}
    {done ts : List Ty} (ha : W4.atomsTs ts es = true) (hb : Ctx.Bnd Γ) :
    chkArgs p C (pend ++ Γ) done ts es =
      (chkArgs p C Γ done ts es).map fun r => (pend ++ r.1, r.2.1, r.2.2.1, r.2.2.2) :=
  (chkArgs_atoms_pend es ha hb).2 pend hp

theorem atomsTs_argsOkTs : ∀ {ts : List Ty} {es : List Expr}, W4.atomsTs ts es = true →
    W4.argsOkTs ts es = true
  | [], _, _ => by simp [W4.argsOkTs]
  | _ :: _, [], _ => by simp [W4.argsOkTs]
  | t :: ts, e :: es, h => by
    simp only [W4.atomsTs, Bool.and_eq_true] at h
    simp only [W4.argsOkTs]
    split
    · exact h.2
    · exact atomsTs_argsOkTs h.2

theorem argsOkTs_noRef : ∀ {ts : List Ty} (es : List Expr), (∀ t ∈ ts, isRefTy t = false) →
    W4.argsOkTs ts es = true
  | [], _, _ => by simp [W4.argsOkTs]
  | _ :: _, [], _ => by simp [W4.argsOkTs]
  | t :: ts, _ :: es, h => by
    simp only [W4.argsOkTs, h t List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact argsOkTs_noRef es fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- The context a `with` joins its body's exit and the aborts ending at it into holds the borrow
locals a guard holds bounded (`chk_held`, decision 682). -/
private theorem with_hb {Γ0 Γb Γj : Ctx} {c : String} {we : Entry} {hd : String × Entry}
    {body : Expr} {T : Ty} {arr : List Arr} {bos : List Node} (b0 : Ctx.Bnd Γ0)
    (hbody : chk p C ((c, we) :: Γ0) body = some ⟨T, hd :: Γb, arr, bos⟩)
    (hj : (if T = .never then (match (arr.filter (·.cap == c)).map (·.ctx.tail) with
        | [] => some Γb | L :: Ls => joinAll p L Ls)
      else joinAll p Γb ((arr.filter (·.cap == c)).map (·.ctx.tail))) = some Γj) :
    HB Γj.length Γj := by
  have hg := chk_gle' body hbody
  have hk := chk_held body hbody
  have hbb : HB Γ0.length Γb := by
    have := hb_of hg.1.2.2 hk.1.2.2 b0
    rwa [hg.1.2.2.length] at this
  have hown : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail),
      HB Γ0.length L ∧ L.length = Γ0.length := fun L hL => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    have hgr := hg.2 r (List.mem_filter.mp hr).1
    have hkr := hk.2 r (List.mem_filter.mp hr).1
    revert hgr hkr
    cases r.ctx with
    | nil => intro hgr; exact absurd hgr id
    | cons a R =>
      intro hgr hkr
      have := hb_of hgr.2.2 hkr.2.2 b0
      rw [hgr.2.2.length] at this
      exact ⟨this, hgr.2.2.length⟩
  have hlen : Γj.length = Γ0.length := by
    obtain ⟨hownL, hT, hnil⟩ := joined_spec hj
    by_cases hT0 : T = .never
    · cases hO : (arr.filter (·.cap == c)).map (·.ctx.tail) with
      | nil => rw [(Ctx.GLe.of_le (hnil hO)).length, hg.1.2.2.length]
      | cons L Ls =>
        have hLm : L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail) := by
          rw [hO]; exact List.mem_cons_self
        rw [(Ctx.GLe.of_le (hownL L hLm)).length, (hown L hLm).2]
    · rw [(Ctx.GLe.of_le (hT hT0)).length, hg.1.2.2.length]
  rw [hlen]
  split at hj
  · split at hj
    · cases hj; exact hbb
    · rename_i L Ls hLs
      exact HB.joinAll hj (hown L (by rw [hLs]; simp)).1
        (fun L' hL' => (hown L' (by rw [hLs]; exact List.mem_cons_of_mem _ hL')).1)
  · exact HB.joinAll hj hbb (fun L hL => (hown L hL).1)

private theorem mapM_some_mem {α β} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → ∀ b ∈ l', ∃ a ∈ l, g a = some b
  | [], l', h, b, hb => by simp at h; subst h; cases hb
  | a :: l, l', h, b, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b0, hb0, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hb0⟩
    · obtain ⟨a', ha', h'⟩ := mapM_some_mem hbs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- Each type `litTys` lists is a declared field's. -/
private theorem litTys_mem {sd : StructDecl} {fs : List (String × Nat)} {ts : List Ty}
    (h : litTys sd fs = some ts) : ∀ t ∈ ts, ∃ d ∈ sd.fields, d.ty = t := by
  unfold litTys at h
  split at h
  · intro t ht
    obtain ⟨f, -, hf⟩ := mapM_some_mem h t ht
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨d, List.mem_of_find?_eq_some hd, rfl⟩
  · cases h

set_option maxHeartbeats 400000 in
mutual
/-- What `chk` leaves names only levels it has (`prune` at a scope end kills the borrows that do
not); so does the value's origins. A call's pending borrow operands (5c-res-b) have only atomic
operands after them (`W4.argsIn`), which `chkArgs` checks as below the pseudo-locals
(`chkArgs_pend`). -/
theorem chk_bnd (hf : Frag p) : ∀ (e : Expr) {Γ : Ctx} {o : Out}, chk p C Γ e = some o →
    W4.argsIn (W4.sigOf p) e = true → Ctx.Bnd Γ → Ctx.Bnd o.ctx ∧ OsBnd Γ.length o.os
  | .unit _, Γ, _, h, hA, hb => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
  | .int .., Γ, _, h, hA, hb => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
  | .bool .., Γ, _, h, hA, hb => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
  | .str .., Γ, _, h, hA, hb => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
  | .coin _, Γ, _, h, hA, hb => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
  | .read _ q, Γ, _, h, hA, hb => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · split at h
        · contradiction
        cases h
        refine ⟨?_, osBnd_nil _⟩
        split
        · exact hb
        · exact disown_bnd x hb
      · split at h
        · cases h; exact ⟨hb, osBnd_nil _⟩
        · contradiction
      · rename_i r hr
        split at h
        · cases h
          obtain ⟨y, hy⟩ := find_mem hr
          exact ⟨hb, mb_of_bnd hb y r hy⟩
        · contradiction
      · contradiction
    | selfField f =>
      simp only [chk] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (cases h; exact ⟨hb, osBnd_nil _⟩)
        | (cases h; exact ⟨setField_bnd f hb, osBnd_nil _⟩)
    | deref q =>
      simp only [chk] at h
      split at h
      · rename_i u os hq
        split at h
        · cases h
          exact ⟨hb, osBnd_tyOs (OsBnd.reach hb (derefPlace_bnd hb hq))⟩
        · contradiction
      · contradiction
    | field q f =>
      simp only [chk, Option.map_eq_some_iff] at h
      obtain ⟨_, -, rfl⟩ := h; exact ⟨hb, osBnd_nil _⟩
    | gen _ _ => simp [chk] at h
  | .borrow _ q, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · rename_i t os hq
      cases h; exact ⟨hb, borrowPlace_bnd hq hb⟩
    · contradiction
  | .borrowMut _ q, Γ, _, h, hA, hb => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · rename_i n _ hn _
        split at h
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨kill_bnd hR hb, osBnd_cons (fun m hm => by
            cases hm; exact lvl_lt hn) (osBnd_nil _)⟩
        · contradiction
      · contradiction
    | _ => simp [chk] at h
  | .assign _ q e, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i o ho
    obtain ⟨b1, o1⟩ := chk_bnd hf e ho (by simpa [W4.argsIn] using hA) hb
    have hg := chk_gle e ho
    have o1' : OsBnd o.ctx.length o.os := hg.length ▸ o1
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨b1, osBnd_nil _⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨setOs_bnd _ (by rw [(Ctx.GLe.kill (p := default) hk).length]; exact o1')
           (kill_bnd hk b1), osBnd_nil _⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨kill_bnd hk b1, osBnd_nil _⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨reinit_bnd hk b1, osBnd_nil _⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨writtenThrough_bnd hk b1, osBnd_nil _⟩)
  | .let_ _ x ann init body, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨b1, o1⟩ := chk_bnd hf init hi hA.1 hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hbody
      split at h
      · rename_i hc
        cases h
        have hl : rest.length = Γ.length := by
          have := (chk_gle body hbody).length
          simp only [List.length_cons, Nat.add_right_cancel_iff] at this
          rw [this, (chk_gle init hi).length]
        have hg := (chk_gle body hbody).2.2
        exact ⟨prune_bnd (b1.2.of_gle hg) (hb_of hg (chk_held body hbody).1.2.2 b1),
          hl ▸ Ctx.osFrom_eq_false.mp hc.2.2⟩
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨b1, o1⟩ := chk_bnd hf a ha hA.1 hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb'
      obtain ⟨b2, o2⟩ := chk_bnd hf b hb' hA.2 b1
      cases h
      exact ⟨b2, osBnd_gle (chk_gle a ha) o2⟩
  | .if_ _ c t e, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨b1, o1⟩ := chk_bnd hf c hc hA.1.1 hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨b2, o2⟩ := chk_bnd hf e hoe hA.2 b1
      obtain ⟨b3, o3⟩ := chk_bnd hf t hot hA.1.2 b1
      have o2' := osBnd_gle (chk_gle c hc) o2
      have o3' := osBnd_gle (chk_gle c hc) o3
      split at h
      · cases h; exact ⟨b2, o2'⟩
      split at h
      · cases h; exact ⟨b3, o3'⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨join_bnd hj b3 b2, osBnd_append o3' o2'⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨b1, -⟩ := chk_bnd hf a ha hA.1 hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb'
    obtain ⟨b2, -⟩ := chk_bnd hf b hb' hA.2 b1
    split at h
    · cases h; exact ⟨b2, osBnd_nil _⟩
    split at h
    · contradiction
    · cases h; exact ⟨b2, osBnd_nil _⟩
  | .structLit .., Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hb, osBnd_nil _⟩
    · contradiction
  | .destroy _ x, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, osBnd_nil _⟩
        split
        · exact hb
        · exact disown_bnd x hb
    · cases h; exact ⟨hb, osBnd_nil _⟩
    · contradiction
  | .discard _ x, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨disown_bnd x hb, osBnd_nil _⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, osBnd_nil _⟩
        split
        · exact hb
        · exact disown_bnd x hb
      · contradiction
    · cases h; exact ⟨hb, osBnd_nil _⟩
    · cases h; exact ⟨hb, osBnd_nil _⟩
    · cases h; exact ⟨hb, osBnd_nil _⟩
    · contradiction
  | .event _ a, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨b1, -⟩ := chk_bnd hf a ha (by simpa [W4.argsIn] using hA) hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · contradiction
    · cases h; exact ⟨b1, osBnd_nil _⟩
  | .call _ f _ caps args, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h <;> try contradiction
    rename_i fd hfd _ _ _
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    have hsig : (W4.sigOf p).fn f = fd.params.map (·.ty) := by
      first | simp [W4.sigOf, hfd] | simp [W4.sigOf, findFn, hfd]
    rw [hsig] at hA
    split at h
    · rename_i hcaps
      split at h
      · contradiction
      rename_i Γ' arr dead aos hargs
      obtain ⟨b1, o1⟩ := chkArgs_bnd hf args hargs hA.1 hA.2 hb
      split at h
      · cases h; exact ⟨b1, osBnd_nil _⟩
      split at h
      · contradiction
      rename_i Γk hk
      split at h
      · cases h
        refine ⟨callUse_bnd hk b1, ?_⟩
        -- the result's origins are what the operands reach and the states of what the
        -- capability arguments it may borrow enter (5c-res, 5c-res-c)
        have hl : Γk.length = Γ.length :=
          ((Ctx.GLe.callUse hk).trans (chkArgs_gle args hargs)).length
        rw [← hl]
        exact osBnd_tyOs (osBnd_append (OsBnd.reach (callUse_bnd hk b1) (by rw [hl]; exact o1))
          (callBorrows_bnd (callUse_bnd hk b1).2))
      · contradiction
    · contradiction
  | .perform _ c op args, Γ, _, h, hA, hb => by
    simp only [chk] at h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    split at h
    · split at h
      · rename_i k od _ hod
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨b1, o1⟩ := chkArgs_bnd hf args hargs (argsOkTs_of_findOp hod hA.1) hA.2 hb
          have hl : Γ'.length = Γ.length := (chkArgs_gle args hargs).length
          -- the result borrows what the operands reach (5c-op-b)
          have hR : OsBnd Γ.length (Γ'.reach aos) := by
            rw [← hl]; exact OsBnd.reach b1 (by rw [hl]; exact o1)
          split at h
          · cases h; exact ⟨b1, osBnd_nil _⟩
          split at h
          · split at h
            · cases h; exact ⟨b1, osBnd_tyOs hR⟩
            · contradiction
          · cases h; exact ⟨b1, osBnd_tyOs hR⟩
      · contradiction
    · split at h
      · rename_i i hfi _ _ _ k od l _ hod hlv
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨b1, o1⟩ := chkArgs_bnd hf args hargs (argsOkTs_of_findOp hod hA.1) hA.2 hb
          split at h
          · cases h; exact ⟨b1, osBnd_nil _⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hg : Ctx.GLe p Γk Γ := (Ctx.GLe.use hk).trans (chkArgs_gle args hargs)
          have hl : Γk.length = Γ.length := hg.length
          have bk := use_bnd hk b1
          -- the result borrows what the operands reach and the instance's state and what it
          -- reaches (5c-op-b)
          have hent : Γk.ent l = some (.inst i) := by
            obtain ⟨a, ha, hab⟩ := (hg.toPw.ent).2 _ (Ctx.ent_of_find_lvl hfi hlv)
            cases a <;> simp only [Entry.GLe] at hab
            subst hab; exact ha
          have hR : OsBnd Γ.length (Γk.reach aos ++ opOrigins Γk i l op k) := by
            rw [← hl]
            exact osBnd_append (OsBnd.reach bk (by rw [hl]; exact o1))
              (opOrigins_bnd bk.2 (Ctx.ent_lt hent) hent)
          split at h
          · split at h
            · cases h; exact ⟨bk, osBnd_tyOs hR⟩
            · contradiction
          · cases h; exact ⟨bk, osBnd_tyOs hR⟩
      · contradiction
    · contradiction
  | .with_ _ c hn caps args body, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · rename_i hd sigs hhd _
      have hfl := frag_handler hf (List.mem_of_find?_eq_some hhd)
      split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          simp only [W4.argsIn, Bool.and_eq_true] at hA
          obtain ⟨b0, -⟩ := chkArgs_bnd hf args hargs
            (argsOkTs_noRef _ (params_noRef fun q hq => isRefTy_of_tyW2 (hfl.1 q hq))) hA.1 hb
          split at h
          · cases h; exact ⟨b0, osBnd_nil _⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd' Γb arr bos hbody
            split at h
            · contradiction
            · rename_i Γj hj
              have hl : Γb.length = Γ.length := by
                have := (chk_gle body hbody).length
                simp only [List.length_cons, Nat.add_right_cancel_iff] at this
                rw [this, (chkArgs_gle args hargs).length]
              split at h
              · rename_i Γa pe hfu hfa
                -- what the `with` leaves is above the body's exit or an abort's context to it
                have hij : Ctx.InstBnd Γj := by
                  have hIb : Ctx.InstBnd Γb := b0.2.of_gle (chk_gle body hbody).2.2
                  obtain ⟨hown, hT, hnil⟩ := joined_spec hj
                  have hIo : ∀ L ∈ ((arr.filter (·.cap == c)).map (·.ctx.tail)),
                      Ctx.InstBnd L := fun L hL => by
                    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                    have hg := (chk_gle' body hbody).2 r (List.mem_filter.mp hr).1
                    revert hg
                    cases r.ctx with
                    | nil => intro hg; exact absurd hg id
                    | cons a R => intro hg; exact b0.2.of_gle hg.2.2
                  by_cases hT0 : T = .never
                  · cases hO : (arr.filter (·.cap == c)).map (·.ctx.tail) with
                    | nil => exact hIb.of_gle (Ctx.GLe.of_le (hnil hO))
                    | cons L Ls =>
                      exact (hIo L (by rw [hO]; exact List.mem_cons_self)).of_gle
                        (Ctx.GLe.of_le (hown L (by rw [hO]; exact List.mem_cons_self)))
                  · exact hIb.of_gle (Ctx.GLe.of_le (hT hT0))
                -- the borrow locals a guard holds keep naming levels below the `with` (`chk_held`)
                have hhj : HB Γj.length Γj := with_hb b0 hbody hj
                have ha : Ctx.Bnd Γa := finUse_bnd hfu (prune_bnd hij hhj)
                split at h
                · contradiction
                split at h
                · contradiction
                rename_i hr
                have ho : OsBnd Γ.length (tyOs T bos) :=
                  hl ▸ osBnd_of_reachesFrom (by simpa using hr)
                repeat' (split at h)
                all_goals first | contradiction | (cases h; exact ⟨ha, ho⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, h, hA, hb => by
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
      simp only [W4.argsIn, Bool.and_eq_true] at hA
      obtain ⟨b1, o1⟩ := chk_bnd hf x hx hA.1 (Ctx.Bnd.hold _ hb)
      split at h
      · contradiction
      · cases h
        exact ⟨Ctx.Bnd.restore b1, by simpa [Ctx.hold] using o1⟩
  | .abort _ x, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨b1, -⟩ := chk_bnd hf x hx (by simpa [W4.argsIn] using hA) hb
      split at h
      · cases h; exact ⟨b1, osBnd_nil _⟩
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨b1, osBnd_nil _⟩
      · contradiction
  | .match_ _ none x pats bodies, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨b1, -⟩ := chk_bnd hf x hx hA.1 hb
    split at h
    · cases h; exact ⟨b1, osBnd_nil _⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hAO : armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨b1, osBnd_nil _⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := joinArms_bnd hj (armOuts_bnd pats bodies hAO b1)
          exact ⟨hj'.1, osBnd_gle (chk_gle x hx) hj'.2.1⟩
    · contradiction
  | .match_ _ (some mt) x pats bodies, Γ, _, h, hA, hb => by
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
      generalize hAO : armRefs p C Γ en mt os pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨hb, osBnd_nil _⟩
        | cons o os' =>
          simp only at h
          have hj := joinArms_bnd h (armRefs_bnd pats bodies hAO hb)
          exact ⟨hj.1, hj.2.1⟩
    | _ => simp [chk] at h
  | .variant _ v bare args, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en vd hv
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact ⟨(chkArgs_bnd hf args hr (argsOkTs_noRef _ (payload_noRef hf hv))
      (by simpa [W4.argsIn] using hA) hb).1, osBnd_nil _⟩
  | .resume _ k v, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      obtain ⟨b1, -⟩ := chk_bnd hf v hv (by simpa [W4.argsIn] using hA) hb
      split at h
      · cases h; exact ⟨b1, osBnd_nil _⟩
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨disown_bnd k b1, osBnd_nil _⟩
      · contradiction
    · contradiction
  | .cancel _ k, Γ, _, h, hA, hb => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨disown_bnd k hb, osBnd_nil _⟩
      · contradiction
    · contradiction
  | .queue .., _, _, h, _, _ | .push .., _, _, h, _, _
  | .pop .., _, _, h, _, _ | .dropEmpty .., _, _, h, _, _ => by simp [chk] at h
  -- WR stub group S1: `check₂`'s WR arms keep the context's borrows bounded
  | .fieldLit _ n fs args, Γ, _, h, hA, hb => by
    obtain ⟨ts, dead, aos, hts, hc, -, hos⟩ := chk_fieldLit_eq h
    rw [hos]
    refine ⟨(chkArgs_bnd hf args hc (argsOkTs_noRef _ fun t ht => ?_)
      (by simpa [W4.argsIn] using hA) hb).1, osBnd_nil _⟩
    cases hsd : findStruct p n with
    | none => simp [hsd] at hts
    | some sd =>
      simp only [hsd, Option.bind_some] at hts
      have hF := (frag_fieldsF hf (List.mem_of_find?_eq_some (by simpa [findStruct] using hsd))).1
      simp only [W4.fieldsF, Bool.and_eq_true, List.all_eq_true] at hF
      obtain ⟨⟨⟨⟨⟨⟨-, hty⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hF
      obtain ⟨d, hd, rfl⟩ := litTys_mem hts t ht
      have := hty d hd
      revert this; cases d.ty <;> simp [W2.tyW2, isRefTy]
  | .new _ c lit, Γ, _, h, hA, hb => by
    obtain ⟨r, ol, -, hl, rfl⟩ := chk_new_eq h
    exact ⟨(chk_bnd hf lit hl (by simpa [W4.argsIn] using hA) hb).1, osBnd_nil _⟩
  | .arena _ c, Γ, _, h, _, hb => by
    obtain ⟨-, rfl⟩ := chk_arena_eq h
    exact ⟨hb, osBnd_nil _⟩
  | .allocRef _ _ _ e, Γ, _, h, hA, hb => by
    obtain ⟨x, ov, -, hv, hr⟩ := chk_allocRef_eq h
    obtain ⟨hc, -, hos⟩ := refOut_eq hr
    rw [hc, hos]
    exact ⟨(chk_bnd hf e hv (by simpa [W4.argsIn] using hA) hb).1, osBnd_nil _⟩
  | .activate _ x body, Γ, _, h, hA, hb => by
    obtain ⟨n, ob, -, -, hob, ho⟩ := chk_activate_eq h
    have hb0 : Ctx.Bnd (("with", .other) :: Γ.modAt n Entry.hold) :=
      (hb.modHold n).push (fun r h => by cases h) (fun i h => by cases h)
    obtain ⟨b1, -⟩ := chk_bnd hf body hob (by simpa [W4.argsIn] using hA) hb0
    obtain ⟨y, Γb, hc, ho1, hrefs⟩ := actOut_osFrom ho
    obtain ⟨y', Γb', hc', rfl⟩ := actOut_eq ho
    rw [hc] at hc'
    obtain ⟨-, rfl⟩ := List.cons.inj hc'
    have hl : Γb.length = Γ.length := by
      have := (chk_gle body hob).length
      rw [hc] at this
      simpa [Ctx.length_modAt] using this
    rw [hc] at b1
    have bb : Ctx.Bnd Γb := bnd_of_mb rfl
      (fun z r hm => Ctx.osFrom_eq_false.mp (hrefs z r hm)) b1.2.tail
    exact ⟨bb.modUnhold n, hl ▸ Ctx.osFrom_eq_false.mp ho1⟩

/-- Operands leave a context without dangling borrows; their origins name levels the context had.
The operands after a borrow one are atomic (5c-res-b, `W4.argsOkTs`): its pending pseudo-local is
pushed and popped past them as if it were not there (`chkArgs_pend`). -/
theorem chkArgs_bnd (hf : Frag p) : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ done ts es = some r →
    W4.argsOkTs ts es = true → W4.argsIns (W4.sigOf p) es = true → Ctx.Bnd Γ →
    Ctx.Bnd r.1 ∧ OsBnd Γ.length r.2.2.2
  | [], Γ, _, ts, _, h, _, _, hb => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hb, osBnd_nil _⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, done, ts, r, h, hok, hA, hb => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [W4.argsIns, Bool.and_eq_true] at hA
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨b1, o1⟩ := chk_bnd hf e ho hA.1 hb
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨b1, osBnd_nil _⟩
      split at h
      · contradiction
      split at h
      · rename_i hr
        -- the operands after a borrow one are atomic: checked past its pseudo-local as below it
        simp only [W4.argsOkTs, hr, ite_true] at hok
        rw [show (("", Entry.ref ⟨t, o.os, false, true⟩) :: o.ctx) =
            [("", Entry.ref ⟨t, o.os, false, true⟩)] ++ o.ctx from rfl,
          chkArgs_pend _ (by simp) es hok b1] at h
        cases hr' : chkArgs p C o.ctx (done ++ [t]) ts es with
        | none => simp [hr'] at h
        | some r' =>
          obtain ⟨Γ', arr, dead, os⟩ := r'
          obtain ⟨-, b2, -, o2⟩ := chkArgs_atoms es hok b1 hr'
          simp only [hr', Option.map_some, List.singleton_append] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨b2, osBnd_append o1 (osBnd_gle (chk_gle e ho) o2)⟩
          · contradiction
      · rename_i hnref
        split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          simp only [W4.argsOkTs, ite_eq_right hnref] at hok
          obtain ⟨b2, o2⟩ := chkArgs_bnd hf es hr hok hA.2 b1
          cases h
          exact ⟨b2, osBnd_gle (chk_gle e ho) o2⟩
end

end KW.Soundness
