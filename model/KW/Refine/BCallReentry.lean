/-
check₂'s re-entry test at a call's or a perform's use (slice B-a): where the use enters a
capability whose instance reaches a `finally` `self` (`InstOwn`), weir's quiet `pointCheck` ran its
`reentryCheck` (the point enters the own capability), so `reentry_sim` gives check₂'s `reentryOk`.
-/
module

public import KW.Refine.ReentrySim
public import KW.Refine.SimCallCause
public import KW.Refine.NoMv
public import KW.Refine.Spec
public import KW.Refine.RecDeadSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Flow Eff)

/-! ## Weir: a quiet `pointCheck` entering the own capability ran a quiet `reentryCheck` -/

theorem qs_reentryCheck {s : St} (line : Nat) (hm : s.mute = 0) :
    QS (Check.reentryCheck line) s fun _ _ => ReentryQuiet s s.flow := by
  unfold Check.reentryCheck
  qs_bindc
  apply qs_getCtx
  intro _ _
  split
  · rename_i fs hfs
    refine qs_mono (qs_forIn_unit (s := s) (fun _ _ => by fr_tac)
      (fun x => ∀ id, fs.lookup x = some id → s.flow.get id = true) fun x _ => ?_)
      fun _ _ ⟨_, h⟩ x hx id hid => ?_
    · split
      · rename_i id hid
        qs_bindc
        apply qs_owned
        intro _ _
        split
        · rename_i ho
          exact qs_bind (fr_err _ _) (fun _ => by fr_tac) (qs_err hm)
        · rename_i ho
          refine qs_pure ⟨rfl, rfl, fun id' hid' => ?_⟩
          rw [hid] at hid'; cases hid'
          simpa using ho
      · rename_i hn
        exact qs_pure ⟨rfl, rfl, fun id' hid' => (hn id' hid').elim⟩
    · rw [hfs] at hid; exact h x hx id hid
  · rename_i hn
    exact qs_pure fun x _ id hid => by
      cases h : s.ctx.selfFields with
      | none => simp [h] at hid
      | some fs => exact (hn fs h).elim

/-- A quiet `pointCheck` whose point enters the own capability ran a quiet `reentryCheck`. -/
theorem qs_pointCheck_reentry {blk : Expr → Check.M Check.Info} {here : Eff} {site : String}
    {line : Nat} {s : St} (hw0 : s.ctx.ownWrites = false)
    (hfe : Fr (Check.edgeCheck blk here site line)) (hm : s.mute = 0) :
    QS (Check.pointCheck blk here site line) s fun _ _ =>
      (s.ctx.ownCap.any here.enters.contains = true → ReentryQuiet s s.flow) := by
  unfold Check.pointCheck
  qs_bindc
  apply qs_getCtx
  intro _ _
  simp only [hw0, Bool.false_eq_true, ↓reduceIte]
  split
  · qs_bind0
    · fr_tac
    · intro _; fr_tac
    exact qs_mono (qs_reentryCheck line hm) fun _ _ hq _ _ => fun _ => fun _ => hq
  · rename_i hown
    exact fun _ h => absurd h hown

/-! ## What a call's and a perform's point enters -/

theorem any_contains_of {o : Option Nat} {L : List Nat} {u : Nat} (ho : o = some u) (h : u ∈ L) :
    o.any L.contains = true := by
  subst ho; simpa using h

theorem escapeInto_enters (ci : CapInfo) (O : Option (List String)) (e : Eff) :
    (ci.escapeInto O e).enters = e.enters := by
  rw [escapeInto_eq]; exact (foldl_addAbort_rest (s := none) _ _).2.2.2.2.1

theorem join_enters_left {e o : Eff} {u : Nat} (h : u ∈ e.enters) : u ∈ (e.join o).enters := by
  simp only [Eff.join]
  exact List.mem_eraseDups.mpr (List.mem_append_left _ h)

theorem join_enters_right {e o : Eff} {u : Nat} (h : u ∈ o.enters) : u ∈ (e.join o).enters := by
  simp only [Eff.join]
  exact List.mem_eraseDups.mpr (List.mem_append_right _ h)

theorem callStep_enters {sm : Option Check.Summary} {e : Eff} {x : CapInfo × Nat} {u : Nat}
    (h : u ∈ e.enters) : u ∈ (callStep sm e x).enters := by
  unfold callStep
  split
  · rw [escapeInto_enters]; exact join_enters_left h
  · exact join_enters_left h

/-- What capability argument `ci` enters, the call enters. -/
theorem callEff_enters {got : List CapInfo} {sm : Option Check.Summary} {dv : Bool} {j : Nat}
    {ci : CapInfo} {u : Nat} (hmem : (ci, j) ∈ got.zipIdx) (hu : u ∈ ci.entered) :
    u ∈ (Check.callEff got sm dv).enters := by
  rw [callEff_eq]
  refine foldl_at (callStep sm) (fun e => u ∈ e.enters) (fun _ _ h => callStep_enters h) _ _ _
    hmem fun e => ?_
  have h : u ∈ (e.join (callEffOne sm (ci, j))).enters := join_enters_right hu
  unfold callStep
  split
  · rw [escapeInto_enters]; exact h
  · exact h

/-! ## check₂: a use entering capabilities related to weir's -/

/-- An `.selfS` entry of a related context is `self`'s. -/
theorem corrN_selfS_name {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) :
    ∀ y hn o, (y, W2.Entry.selfS hn o) ∈ Γ → y = "self" := by
  induction h with
  | nil => intro _ _ _ hm; cases hm
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih
  | inst _ _ _ _ _ _ _ ih | self _ _ _ ih | ref _ _ _ _ _ ih =>
    intro y hn o hm
    rcases List.mem_cons.mp hm with hm | hm
    · simp at hm
    · exact ih y hn o hm
  | selfS _ _ _ _ ih =>
    intro y hn o hm
    rcases List.mem_cons.mp hm with hm | hm
    · simp only [Prod.mk.injEq] at hm; exact hm.1
    · exact ih y hn o hm

theorem nameAt_of_ent {Γ : W2.Ctx} {k : Nat} {e : W2.Entry} (h : Γ.ent k = some e) :
    ∃ y, nameAt Γ k = some y ∧ (y, e) ∈ Γ := by
  unfold W2.Ctx.ent at h
  unfold nameAt
  cases hk : Γ.reverse[k]? with
  | none => rw [hk] at h; cases h
  | some q =>
    rw [hk] at h
    obtain ⟨y, e'⟩ := q
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨y, rfl, List.mem_reverse.mp (List.mem_of_getElem? hk)⟩

/-- A capability weir binds is check₂'s capability or instance; an instance's reach is below it
and its `self` levels are entered by weir's capability (`InstOwn`). -/
theorem corrN_find_capInst {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) {c : String} {ci : CapInfo} (hc : c ≠ "self")
    (hb : (bs.find? (·.1 == c)).map (·.2) = some (.cap ci)) :
    (∃ sg, Γ.find c = some (.cap sg)) ∨ ∃ i, Γ.find c = some (.inst i) ∧
      (∀ m ∈ i.reach.getD [], m < Γ.length) ∧ InstOwn s Γ ci i := by
  induction h with
  | nil => simp at hb
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == c) = true
    · simp [hy] at hb
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | @cap _ _ y ci' sg _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == c) = true
    · exact .inl ⟨sg, by simp [W2.Ctx.find, hy]⟩
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | @inst _ _ y ci' i' _ _ _ _ _ _ _ hreach hown _ ih =>
    by_cases hy : (y == c) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq, Binding.cap.injEq] at hb
      subst hb
      refine .inr ⟨i', by simp [W2.Ctx.find, hy], fun m hm => by
        have := (hreach m hm).1; simp; omega, fun m hm hs => hown m hm ?_⟩
      rwa [nameAt_cons_lt (hreach m hm).1] at hs
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    have hsx : ("self" == c) = false := by simp; exact fun h => hc h.symm
    rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
    · exact .inl ⟨sg, by simpa [W2.Ctx.find, hsx] using hf⟩
    · refine .inr ⟨i, by simpa [W2.Ctx.find, hsx] using hf, fun m hm => by
        have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
      rwa [nameAt_cons_lt (hr m hm)] at hs

/-- check₂'s re-entry test at a use of capabilities `caps` weir binds passes when weir's own
`reentryCheck` passes wherever one of them enters the own capability. -/
theorem corrN_reentryOk {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") {caps : List String}
    (hcaps : ∀ c ∈ caps, ∃ ci, (bs.find? (·.1 == c)).map (·.2) = some (.cap ci))
    (hq : ∀ c ∈ caps, ∀ ci u, (bs.find? (·.1 == c)).map (·.2) = some (.cap ci) →
      s.ctx.ownCap = some u → u ∈ ci.entered → ReentryQuiet s f) :
    Γ.reentryOk p (Γ.entered (caps.filterMap Γ.lvl)) = true := by
  have hself : ∀ c ∈ caps, c ≠ "self" := fun c hc e => by
    subst e
    obtain ⟨ci, hb⟩ := hcaps _ hc
    cases hf : bs.find? (·.1 == "self") with
    | none => rw [hf] at hb; cases hb
    | some b => exact hns b (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
  refine reentry_sim h fun k hk ⟨hn, fs, hent⟩ => ?_
  unfold W2.Ctx.entered at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨c, hc, hl⟩ := List.mem_filterMap.mp hk
    obtain ⟨ci, hb⟩ := hcaps c hc
    rcases corrN_find_capInst h (hself c hc) hb with ⟨sg, hf⟩ | ⟨i, hf, -, -⟩ <;>
      rw [Soundness.Ctx.ent_of_find_lvl hf hl] at hent <;> cases hent
  · obtain ⟨l, hl, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨c, hc, hlc⟩ := List.mem_filterMap.mp hl
    obtain ⟨ci, hb⟩ := hcaps c hc
    rcases corrN_find_capInst h (hself c hc) hb with ⟨sg, hf⟩ | ⟨i, hf, -, ho⟩
    · rw [Soundness.Ctx.ent_of_find_lvl hf hlc] at hk; cases hk
    · rw [Soundness.Ctx.ent_of_find_lvl hf hlc] at hk
      obtain ⟨y, hy, hm⟩ := nameAt_of_ent hent
      rw [corrN_selfS_name h y hn (some fs) hm] at hy
      obtain ⟨u, hu, hue⟩ := ho k hk hy
      exact hq c hc ci u hb hu hue

end KW.Refine
