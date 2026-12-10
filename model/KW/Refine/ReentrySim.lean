/-
check₂'s re-entry test against weir's (slice B, round 3715). In `finally`, check₂'s `Ctx.use`
tests `reentryOk` wherever a use enters the level of a `finally` `self`; weir's `pointCheck` runs
`reentryCheck` where the point enters the own capability (`InstOwn` ties the two). Where weir's
check passes on the flow (`ReentryQuiet`), check₂'s does on a related context.
-/
module

public import KW.Refine.Rel

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : α} {b : β} :
    ∀ {fs : List (α × β)}, fs.lookup x = some b → x ∈ fs.map (·.1)
  | [], h => by simp at h
  | (y, c) :: fs, h => by
    by_cases hx : x = y
    · subst hx; simp
    · have hb : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {fs : List (α × β)}, x ∈ fs.map (·.1) → ∃ b, fs.lookup x = some b
  | [], h => by simp at h
  | (y, b) :: fs, h => by
    by_cases hx : x = y
    · subst hx; exact ⟨b, by simp⟩
    · have hb : (x == y) = false := by simpa using hx
      simp only [List.map_cons, List.mem_cons, hx, false_or] at h
      simp only [List.lookup_cons, hb]
      exact lookup_of_mem h

/-- A field check₂ owns as `b` is weir's field local of that name (`FieldsRel`, in order). -/
theorem FieldsRel.lookup_fs {p : Program} {s : St} {F : Flow} {hn x : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s F hn fs ws →
      ∀ {b}, fs.lookup x = some b → ∃ id, ws.lookup x = some id ∧ FieldLoc p s F hn x b id
  | [], [], _, _, h => by simp at h
  | a :: fs, w :: ws, ⟨he, hl, hr⟩, b, h => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨w1, w2⟩ := w
    simp only at he
    subst he
    by_cases hx : x = a1
    · subst hx
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ⟨w2, by simp, hl⟩
    · have hb : (x == a1) = false := by simpa using hx
      simp only [List.lookup_cons, hb] at h ⊢
      exact FieldsRel.lookup_fs hr h
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- Weir's field local of a name is a field check₂ owns as some `b` (`FieldsRel`, in order). -/
theorem FieldsRel.lookup_ws {p : Program} {s : St} {F : Flow} {hn x : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s F hn fs ws →
      ∀ {id}, ws.lookup x = some id → ∃ b, fs.lookup x = some b ∧ FieldLoc p s F hn x b id
  | [], [], _, _, h => by simp at h
  | a :: fs, w :: ws, ⟨he, hl, hr⟩, id, h => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨w1, w2⟩ := w
    simp only at he
    subst he
    by_cases hx : x = a1
    · subst hx
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ⟨a2, by simp, hl⟩
    · have hb : (x == a1) = false := by simpa using hx
      simp only [List.lookup_cons, hb] at h ⊢
      exact FieldsRel.lookup_ws hr h
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- A field check₂'s `.selfS` entry records as moved (`fs.lookup x = some false`) is a field local
weir does not own (`FieldsRel`'s `OwnRel`). -/
theorem FieldsRel.lookup_false {p : Program} {s : St} {f : Flow} {hn x : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s f hn fs ws →
      fs.lookup x = some false → ∃ id, ws.lookup x = some id ∧ f.get id = false
  | [], [], _, h => by simp at h
  | a :: fs, w :: ws, ⟨he, ⟨_, _, _, _, _, _, _, _, ho, _⟩, hr⟩, h => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨w1, w2⟩ := w
    simp only at he
    subst he
    by_cases hx : x = a1
    · subst hx
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      refine ⟨w2, by simp, ?_⟩
      cases hg : f.get w2
      · rfl
      · exact absurd (ho hg) (by simp)
    · have hb : (x == a1) = false := by simpa using hx
      simp only [List.lookup_cons, hb] at h ⊢
      exact FieldsRel.lookup_false hr h
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- check₂'s `reentryOk` passes on a context related to weir's state when weir's `reentryCheck`
passes at every `finally` `self` level the use enters (`FieldsRel`: a field `finally` still owns in
weir it owns in check₂). -/
theorem reentry_sim {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} {E : List Nat} (h : CorrN p s f G X ν cm bs Γ mk)
    (hq : ∀ k ∈ E, SelfFinAt Γ k → ReentryQuiet s f) : Γ.reentryOk p E = true := by
  -- a level of the tail is one of the context
  have tl : ∀ {a : String × W2.Entry} {Γ' : W2.Ctx},
      (∀ k ∈ E, SelfFinAt (a :: Γ') k → ReentryQuiet s f) →
      ∀ k ∈ E, SelfFinAt Γ' k → ReentryQuiet s f := fun hq k hk ⟨hn, fs, he⟩ =>
    hq k hk ⟨hn, fs, by rw [ent_cons_lt (ent_lt he)]; exact he⟩
  induction h with
  | nil => rfl
  | loc _ _ _ _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | masked _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | held _ _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | cap _ _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | inst _ _ _ _ _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | self _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | ref _ _ _ _ _ ih => simpa [W2.Ctx.reentryOk] using ih (tl hq)
  | @selfS _ _ hn own _ Γ' _ _ _ hrel _ ih =>
    have ih' := ih (tl hq)
    cases own with
    | none => simpa [W2.Ctx.reentryOk] using ih'
    | some fs =>
      simp only [W2.Ctx.reentryOk, ih', Bool.and_true, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hE : Γ'.length ∈ E
      · right
        have hqs := hq _ hE ⟨hn, fs, ent_cons_top _ _⟩
        obtain ⟨-, ⟨hd, -, hfd, -, -⟩, ws, hws, hre, hfr, -⟩ := hrel
        rw [hfd] at hre ⊢
        simp only [Option.map_some, Option.getD_some, List.all_eq_true, bne_iff_ne, ne_eq] at hre ⊢
        intro x hx hlk
        obtain ⟨id, hid, hg⟩ := FieldsRel.lookup_false hfr hlk
        have := hqs x (hre ▸ hx) id (by rw [hws]; exact hid)
        rw [hg] at this; cases this
      · left; simpa using hE

end KW.Refine
