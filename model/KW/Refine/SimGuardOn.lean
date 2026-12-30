/-
The simulation statement of `x on_abort { g }` (`simK_onAbort`): `g` in the guard's view and on each
abort record of `x` with the guard's locals given back (decision 333), `x` with the guard's locals
held, the context after `x` with them owned again.
-/
module

public import KW.Refine.SimGuard
public import KW.Refine.Imm
public import KW.Refine.OuterBnd
public import KW.Soundness.Static

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Eff)

/-! ## Views, holds and lookups -/

theorem guard_maskOf_hold (H : List String) (y : String) :
    ∀ (Γ : W2.Ctx) (mk : List Bool), maskOf (Γ.hold H) mk y = maskOf Γ mk y
  | [], _ => rfl
  | (_, _) :: _, [] => rfl
  | (z, e) :: Γ, b :: mk => by
    rw [W2.Ctx.hold_cons]; simp only [maskOf]
    split
    · rfl
    · exact guard_maskOf_hold H y Γ mk

theorem guard_find_hold (H : List String) (y : String) :
    ∀ Γ : W2.Ctx, (Γ.hold H).find y = (Γ.find y).map fun e => if H.contains y then e.hold else e
  | [] => rfl
  | (z, e) :: Γ => by
    rw [W2.Ctx.hold_cons]; simp only [W2.Ctx.find]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
    · exact guard_find_hold H y Γ

theorem guard_find_hold_of {H : List String} {y : String} (hy : H.contains y = false) (Γ : W2.Ctx) :
    (Γ.hold H).find y = Γ.find y := by
  rw [guard_find_hold]
  cases Γ.find y with
  | none => rfl
  | some e => simp only [Option.map_some, hy, Bool.false_eq_true, ite_false]

theorem guard_find_hold_self {H : List String} {Γ : W2.Ctx} (h : Γ.find "self" = some .other) :
    (Γ.hold H).find "self" = some .other := by
  rw [guard_find_hold, h]; simp only [Option.map_some]; split <;> rfl

theorem GMono.names : ∀ {Γ Δ : W2.Ctx}, GMono Γ Δ → Γ.map (·.1) = Δ.map (·.1)
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨e, _, r⟩ => by simp only [List.map_cons, e, GMono.names r]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

/-- In bindings whose locals are distinct, a local is bound under one name. -/
theorem guard_loc_name {id : Nat} : ∀ {bs : List (String × Binding)} {a b : String},
    (locIds bs).Nodup → (a, Binding.loc id) ∈ bs → (b, Binding.loc id) ∈ bs → a = b
  | [], _, _, _, h, _ => by simp at h
  | (x, .loc j) :: bs, a, b, hnd, ha, hb => by
    simp only [locIds, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq, Binding.loc.injEq] at ha hb
    rcases ha with ⟨ha1, ha2⟩ | ha <;> rcases hb with ⟨hb1, hb2⟩ | hb
    · rw [ha1, hb1]
    · subst ha2; exact absurd (find_mem_locIds hb) hnd.1
    · subst hb2; exact absurd (find_mem_locIds ha) hnd.1
    · exact guard_loc_name hnd.2 ha hb
  | (x, .cap _) :: bs, a, b, hnd, ha, hb => by
    simp only [locIds] at hnd
    simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at ha hb
    exact guard_loc_name hnd ha hb
where
  find_mem_locIds {x : String} {bs : List (String × Binding)} (h : (x, Binding.loc id) ∈ bs) :
      id ∈ locIds bs := by
    induction bs with
    | nil => simp at h
    | cons b bs ih =>
      obtain ⟨y, c⟩ := b
      simp only [List.mem_cons, Prod.mk.injEq] at h
      cases c with
      | loc j =>
        simp only [locIds, List.mem_cons]
        rcases h with ⟨_, h⟩ | h
        · cases h; exact .inl rfl
        · exact .inr (ih h)
      | cap _ =>
        simp only [locIds]
        rcases h with ⟨_, h⟩ | h
        · cases h
        · exact ih h

/-! ## Aligned contexts -/

theorem restore_names : ∀ (Δ Γ : W2.Ctx), (W2.Ctx.restore Δ Γ).map (·.1) = Δ.map (·.1)
  | (_, _) :: Δ, (_, _) :: Γ => by simp only [W2.Ctx.restore, List.map_cons, restore_names Δ Γ]
  | [], _ => by simp [W2.Ctx.restore]
  | _ :: _, [] => by simp [W2.Ctx.restore]

/-- `x`'s context after it, with the locals the guard held owned again (`Ctx.restore`). -/
theorem CorrN.restoreG {p : Program} {s s0 : St} {f f0 : Flow} {G G' G0 X X0 : Nat → Prop}
    {ν ν0 : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Δ : W2.Ctx} {mk : List Bool}
    (hΔ : CorrN p s f G X ν cm bs Δ mk)
    (hG : ∀ id, G' id → G id) (hng : ∀ id, ¬ G0 id → ¬ G' id) :
    ∀ (Γ : W2.Ctx) (cm0 : Int), (∀ b ∈ bs, b.1 ≠ "self") → CorrN p s0 f0 G0 X0 ν0 cm0 bs Γ mk →
      Δ.map (·.1) = Γ.map (·.1) →
      CorrN p s f G' X ν cm bs (W2.Ctx.restore Δ Γ) mk := by
  induction hΔ with
  | nil =>
    intro Γ cm0 hns _ hn
    cases Γ with
    | nil => exact .nil _
    | cons _ _ => simp at hn
  | @loc _ x id t o bs' Δ' mk' h1 h2 h3 h4 h5 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | loc _ _ _ _ _ hr | held _ _ _ hr | ref _ _ _ _ hr =>
        exact .loc h1 h2 h3 (fun g => h4 (hG _ g)) h5 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)
  | @masked _ x id t bs' Δ' mk' h1 h2 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | masked _ _ hr => exact .masked h1 h2 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | ref _ _ _ _ hr => exact .masked h1 h2 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
  | @held _ x id t bs' Δ' mk' h1 h2 h3 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | loc _ _ _ g0 _ hr =>
        exact .loc h1 h2 ⟨fun _ => rfl, fun hmd _ => h3 hmd⟩ (hng _ g0) (fun _ => rfl) (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | held _ _ _ hr => exact .held h1 h2 h3 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)
      | ref _ _ _ _ hr => exact .held h1 h2 h3 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
  | @cap _ _ x ci _ bs' Δ' mk' h1 h2 h3 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | cap _ _ _ hr | inst _ _ _ _ _ _ hr =>
        exact .cap h1 h2 h3 (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)
  | @inst _ _ x ci i bs' Δ' mk' h1 h2 h3 h4 h5 h6 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | cap _ _ _ hr | inst _ _ _ _ _ _ hr =>
        exact .inst h1 h2 h3 h4 (instReach_names (restore_names Δ' Γ') h5)
          (h6.names (restore_names Δ' Γ'))
          (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)
  | @self _ _ bs' Δ' mk' h1 h2 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | self _ _ hr | selfS _ _ _ hr => exact .self h1 h2 (ih _ _ hns hr hn)
      | loc _ _ _ _ _ _ | held _ _ _ _ | cap _ _ _ _ | inst _ _ _ _ _ _ _ | ref _ _ _ _ _ =>
        exact absurd rfl (hns _ List.mem_cons_self)
  | @selfS _ _ _ _ bs' Δ' mk' h1 h2 h3 _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b Γ' =>
      obtain ⟨y, e⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | self _ _ hr | selfS _ _ _ hr => exact .selfS h1 h2 h3 (ih _ _ hns hr hn)
      | loc _ _ _ _ _ _ | held _ _ _ _ | cap _ _ _ _ | inst _ _ _ _ _ _ _ | ref _ _ _ _ _ =>
        exact absurd rfl (hns _ List.mem_cons_self)
  | @ref _ x id r b bs' Δ' mk' h1 h2 h3 hφ _ ih =>
    intro Γ cm0 hns hΓ hn
    cases Γ with
    | nil => simp at hn
    | cons b' Γ' =>
      obtain ⟨y, e⟩ := b'
      simp only [List.map_cons, List.cons.injEq] at hn
      obtain ⟨rfl, hn⟩ := hn
      cases hΓ with
      | loc _ _ _ _ _ hr | masked _ _ hr | held _ _ _ hr | ref _ _ _ _ hr =>
        exact .ref h1 h2 h3 hφ (ih _ _ (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hr hn)
      | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)

/-- `x`'s context after it, with the locals the guard held owned again (`Ctx.restore`). -/
theorem guard_corr_restore {p : Program} {s s0 : St} {f f0 : Flow} {G G' G0 : Nat → Prop}
    {cm : Int} {bs : List (String × Binding)} {Δ : W2.Ctx} {mk : List Bool}
    (hΔ : Corr p s f G cm bs Δ mk)
    (hG : ∀ id, G' id → G id) (hng : ∀ id, ¬ G0 id → ¬ G' id) :
    ∀ (Γ : W2.Ctx) (cm0 : Int), (∀ b ∈ bs, b.1 ≠ "self") → Corr p s0 f0 G0 cm0 bs Γ mk →
      Δ.map (·.1) = Γ.map (·.1) →
      Corr p s f G' cm bs (W2.Ctx.restore Δ Γ) mk := fun Γ cm0 hns hΓ hn => by
  have e : nuOf bs (W2.Ctx.restore Δ Γ) = nuOf bs Δ := nuOf_names bs (restore_names Δ Γ)
  unfold Corr; rw [e]; exact CorrN.restoreG hΔ hG hng Γ cm0 hns hΓ hn


theorem guard_nameLv_eq {s s' : St} (hb : binds s'.ctx = binds s.ctx) (hc : s'.ctx.clause = s.ctx.clause)
    {c : String} {t : Int} : NameLv s' c t ↔ NameLv s c t := by
  unfold NameLv; rw [hb, hc]

theorem guard_escLv_eq {s s' : St} (hb : binds s'.ctx = binds s.ctx)
    {c : String} {O : List String} {t : Int} {fs : Check.Fact} : EscLv s' c O t fs ↔ EscLv s c O t fs := by
  unfold EscLv; rw [hb]

theorem guard_find_mem {bs : List (String × Binding)} {y : String} {id : Nat}
    (h : (bs.find? (·.1 == y)).map (·.2) = some (.loc id)) : (y, Binding.loc id) ∈ bs := by
  cases e : bs.find? (·.1 == y) with
  | none => rw [e] at h; cases h
  | some b =>
    rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h
    have h1 := List.find?_some e
    simp only [beq_iff_eq] at h1
    have := List.mem_of_find?_eq_some e
    obtain ⟨b1, b2⟩ := b
    simp only at h1 h; subst h1 h; exact this

/-- `g` names no local the view masks: a bound local named by no name of `g` is not consumed. -/
theorem guard_unnamed_of {bs : List (String × Binding)} (hnd : (locIds bs).Nodup) {H : List String}
    {x : String} {id : Nat} (hx : (x, Binding.loc id) ∈ bs) (hxH : H.contains x = false) :
    ∀ y ∈ H, (bs.find? (·.1 == y)).map (·.2) ≠ some (.loc id) := fun y hy hf => by
  have := guard_loc_name hnd hx (guard_find_mem hf)
  subst this
  simp [hy] at hxH

/-- A guard's view of a context that holds nothing holds nothing. -/
theorem noHeld_view {Γ : W2.Ctx} (H : List String) (h : NoHeld Γ) : NoHeld (Γ.view H) := by
  intro x u hm
  simp only [W2.Ctx.view, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨⟨y, e⟩, he, rfl, heq⟩ := hm
  have : e = .held u := by
    split at heq
    · exact heq
    · revert heq
      cases e with
      | ref r => simp only [W2.Entry.disown]; split <;> simp
      | selfS hn o => cases o <;> simp [W2.Entry.disown]
      | _ => simp [W2.Entry.disown]
  subst this; exact h _ _ he

/-- Where an `on_abort` is checked, no `self` owns fields (`GImm`'s last conjunct: such an entry
is only `finally`'s of a handler with fields, whose body has no guard, `DeclW3.finGuard`). -/
theorem guard_noSelfFin {s : St} {Γ : W2.Ctx} {mk : List Bool} {l : Nat} {x g : Expr}
    (hgim : GImm s Γ mk (hasGuard (.onAbort l x g)) (bfree (.onAbort l x g))
      (Check.takesPayload (.onAbort l x g))) :
    ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → False :=
  hgim.2.2.2 (.inl (by simp [hasGuard]))

/-- `self`'s lookup stays a clause target under a view: `.other` and a clause's `selfS _ none`
are unchanged by `disown`. -/
theorem view_find_selfTgt {Γ : W2.Ctx} {H : List String} (h : SelfTgt (Γ.find "self")) :
    SelfTgt ((Γ.view H).find "self") := by
  induction Γ with
  | nil => simp [W2.Ctx.find, SelfTgt] at h
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    rw [W2.Ctx.view_cons]
    by_cases hy : y = "self"
    · subst hy
      simp only [W2.Ctx.find, beq_self_eq_true, ite_true] at h ⊢
      rcases SelfTgt.cases h with h | ⟨hn, h⟩ <;> cases h <;> split <;> trivial
    · have hyx : (y == "self") = false := by simpa using hy
      simp only [W2.Ctx.find, hyx, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

/-- `self`'s lookup stays a clause target under a hold (`Entry.hold` changes owned locals only). -/
theorem hold_find_selfTgt {Γ : W2.Ctx} {H : List String} (h : SelfTgt (Γ.find "self")) :
    SelfTgt ((Γ.hold H).find "self") := by
  rw [guard_find_hold]
  rcases SelfTgt.cases h with h | ⟨hn, h⟩ <;> rw [h] <;> simp only [Option.map_some] <;>
    split <;> trivial

/-- A hold keeps a `.selfS` entry as it is (`Entry.hold` changes owned locals only). -/
theorem hold_find_selfS {Γ : W2.Ctx} {H : List String} {y hn : String}
    {own : Option (List (String × Bool))} (h : Γ.find y = some (.selfS hn own)) :
    (Γ.hold H).find y = some (.selfS hn own) := by
  rw [guard_find_hold, h]; simp only [Option.map_some]; split <;> rfl

/-- A view keeps a `.selfS` entry a `.selfS` of the same handler (`disown` gives fields up). -/
theorem view_find_selfS {Γ : W2.Ctx} {H : List String} {y hn : String}
    {own : Option (List (String × Bool))} (h : Γ.find y = some (.selfS hn own)) :
    ∃ own', (Γ.view H).find y = some (.selfS hn own') := by
  induction Γ with
  | nil => simp [W2.Ctx.find] at h
  | cons a Γ ih =>
    obtain ⟨z, e⟩ := a
    rw [W2.Ctx.view_cons]
    by_cases hz : (z == y) = true
    · simp only [W2.Ctx.find, hz, ite_true, Option.some.injEq] at h ⊢
      subst h
      split
      · exact ⟨own, rfl⟩
      · cases own with
        | none => exact ⟨none, rfl⟩
        | some fs => exact ⟨_, rfl⟩
    · simp only [W2.Ctx.find, hz, Bool.false_eq_true, ite_false] at h ⊢
      exact ih h

theorem guard_inv_g {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (G : List String) (hi : Inv p C s Γ cm mk)
    (hns : ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → False) :
    Inv p C s (Γ.view (W2.guardNames Γ G)) cm (viewMk (W2.guardNames Γ G) (guardLvls Γ G) Γ mk) :=
  { hi with corr := corr_view G hi.corr hns, self := fun cl h1 h2 => view_find_selfTgt (hi.self cl h1 h2),
            capsU := fun x sg hf => hi.capsU x sg (view_find_cap hf),
            noHeld := fun h0 => noHeld_view _ (hi.noHeld h0),
            selfF := fun cl h => ⟨(hi.selfF cl h).1, fun hf => by
              obtain ⟨hn, own, he⟩ := (hi.selfF cl h).2 hf
              obtain ⟨own', he'⟩ := view_find_selfS (H := W2.guardNames Γ G) he
              exact ⟨hn, own', he'⟩⟩ }

/-! ## The guard on an abort's own record (decision 333) -/

/-- A record's entry with the guard's locals given back against the install context's: a local
the guarded code consumed is masked, and one it re-initialised (step 8.6) is not; a borrow the
record has dead is masked (`Ctx.GLe` keeps a record's borrow only up to its type; the guarded
code kills none the block names, `chk_sub`, decision 2481). -/
def recBit : W2.Entry → W2.Entry → Bool → Bool
  | .loc _ false, .loc _ true, _ => true
  | .loc _ true, .loc _ false, _ => false
  | .ref r, _, b => b || staleBit (.ref r)
  | _, _, b => b

/-- The mask list of a record's context with the guard's locals given back (`recBit`). -/
def recMk : W2.Ctx → W2.Ctx → List Bool → List Bool
  | (_, a) :: Δ, (_, e) :: Γ, b :: mk => recBit a e b :: recMk Δ Γ mk
  | _, _, mk => mk

/-- A moved local a record owns again (`Ctx.reinit`) needs no destruction: `Entry.GLe`'s
ownership clause binds every local that must be destroyed. -/
theorem md_false_of_reown {p : Program} {t : Ty}
    (ho : W2.md p t = true → true = true → false = true) : W2.md p t = false := by
  cases hmd : W2.md p t
  · rfl
  · exact absurd (ho hmd rfl) (by decide)

/-- Entry by entry, a record's context with the guard's locals given back is the install
context's, a local the guarded code consumed that the guard does not name, a moved local the
guarded code re-initialised, which needs no destruction, or the record's version of an immortal
borrow (its origins as the record has them). -/
theorem rec_ent {a e : W2.Entry} {c : Bool} (he : ImmEP LocNode e)
    (hns : ∀ hn fs, e ≠ .selfS hn (some fs))
    (h : KW.Soundness.Entry.GLe p a (if c then e.hold else e)) :
    a.restore e = e ∨ (∃ t, e = .loc t true ∧ a.restore e = .loc t false ∧ c = false) ∨
      (∃ t, e = .loc t false ∧ a.restore e = .loc t true ∧ W2.md p t = false) ∨
      (∃ r r', e = .ref r ∧ a = .ref r' ∧ a.restore e = .ref r' ∧ r'.ty = r.ty) := by
  rcases he with he | ⟨r, rfl, -⟩ | ⟨i, rfl⟩ | ⟨hn, own, rfl⟩
  · cases e with
    | loc t o =>
      cases c <;> cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, W2.Entry.hold] at h <;>
        cases a <;> simp only [KW.Soundness.Entry.GLe] at h <;> try exact absurd h id
      · obtain ⟨rfl, ho⟩ := h; rename_i o'; cases o'
        · exact .inl rfl
        · exact .inr (.inr (.inl ⟨_, rfl, rfl, md_false_of_reown ho⟩))
      · obtain ⟨rfl, ho⟩ := h; rename_i o'; cases o'
        · exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
        · exact .inl rfl
      · obtain ⟨rfl, ho⟩ := h; rename_i o'; cases o'
        · exact .inl rfl
        · exact .inr (.inr (.inl ⟨_, rfl, rfl, md_false_of_reown ho⟩))
      · subst h; exact .inl rfl
    | held t =>
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, W2.Entry.hold] at h <;>
        cases a <;> simp only [KW.Soundness.Entry.GLe] at h <;> try exact absurd h id
      all_goals (subst h; exact .inl rfl)
    | cap s =>
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, W2.Entry.hold] at h <;>
        cases a <;> simp only [KW.Soundness.Entry.GLe] at h <;> try exact absurd h id
      all_goals (subst h; exact .inl rfl)
    | other =>
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, W2.Entry.hold] at h <;>
        cases a <;> simp only [KW.Soundness.Entry.GLe] at h <;> try exact absurd h id
      all_goals exact .inl rfl
    | _ => simp [W2.Entry.old] at he
  · have h' : KW.Soundness.Entry.GLe p a (.ref r) := by cases c <;> exact h
    cases a with
    | ref r' =>
      have hty : r'.ty = r.ty := by
        simp only [KW.Soundness.Entry.GLe, KW.Soundness.Entry.RefGLe] at h'; exact h'.1
      exact .inr (.inr (.inr ⟨r, r', rfl, rfl, rfl, hty⟩))
    | _ => exact absurd h' id
  · have h' : KW.Soundness.Entry.GLe p a (.inst i) := by cases c <;> exact h
    cases a with
    | inst a =>
      simp only [KW.Soundness.Entry.GLe] at h'; subst h'; exact .inl rfl
    | _ => exact absurd h' id
  · cases own with
    | some fs => exact absurd rfl (hns hn fs)
    | none =>
      have h' : KW.Soundness.Entry.GLe p a (.selfS hn none) := by cases c <;> exact h
      cases a with
      | selfS g o =>
        simp only [KW.Soundness.Entry.GLe, KW.Soundness.Entry.SelfGLe] at h'
        obtain ⟨rfl, ho, -⟩ := h'
        cases o with
        | none => exact .inl rfl
        | some _ => simp at ho
      | _ => exact absurd h' id

theorem recBit_self (e : W2.Entry) (b : Bool) (he : ∀ r, e ≠ .ref r) : recBit e e b = b := by
  cases e with
  | loc t o => cases o <;> rfl
  | ref r => exact absurd rfl (he r)
  | _ => rfl


/-- A name of a record's context with the guard's locals given back finds what the install
context's finds, a local the guarded code consumed, a moved local it re-initialised, or the
record's version of an immortal borrow; one the guard names finds the same, such a re-initialised
local or such a borrow, unmasked where it was. -/
theorem rec_find (H : List String) (y : String) : ∀ {Γ A : W2.Ctx} {mk : List Bool}, ImmCtxP LocNode Γ →
    NoSelfFin Γ →
    KW.Soundness.Ctx.GLe p A (Γ.hold H) →
    ((W2.Ctx.restore A Γ).find y = Γ.find y ∨ (∃ t, Γ.find y = some (.loc t true) ∧
      (W2.Ctx.restore A Γ).find y = some (.loc t false)) ∨ (∃ t, Γ.find y = some (.loc t false) ∧
      (W2.Ctx.restore A Γ).find y = some (.loc t true)) ∨ ∃ r r', Γ.find y = some (.ref r) ∧
      (W2.Ctx.restore A Γ).find y = some (.ref r')) ∧
    (H.contains y = true → ((W2.Ctx.restore A Γ).find y = Γ.find y ∨ (∃ t,
      Γ.find y = some (.loc t false) ∧ (W2.Ctx.restore A Γ).find y = some (.loc t true)) ∨
      ∃ r r', Γ.find y = some (.ref r) ∧ (W2.Ctx.restore A Γ).find y = some (.ref r')) ∧
      ((∀ r, Γ.find y ≠ some (.ref r)) → maskOf Γ mk y = false →
        maskOf (W2.Ctx.restore A Γ) (recMk (W2.Ctx.restore A Γ) Γ mk) y = false) ∧
      maskOf (W2.Ctx.restore A Γ) mk y = maskOf Γ mk y)
  | [], [], _, _, _, _ => ⟨.inl rfl, fun _ => ⟨.inl rfl, fun _ h => h, rfl⟩⟩
  | (x, e) :: Γ, (z, a) :: A, mk, ho, hnf, hA => by
    rw [W2.Ctx.hold_cons] at hA
    obtain ⟨rfl, hab, hA'⟩ := hA
    have ih := rec_find H y (mk := mk.tail) ho.tail'
      (fun y' hn fs h => hnf y' hn fs (List.mem_cons_of_mem _ h)) hA'
    have hr := rec_ent ho.head (fun hn fs he => hnf z hn fs (he ▸ List.mem_cons_self)) hab
    simp only [W2.Ctx.restore]
    by_cases hxy : (z == y) = true
    · have hx : z = y := by simpa using hxy
      subst hx
      simp only [W2.Ctx.find, hxy, ite_true]
      have hmk : maskOf ((z, a.restore e) :: W2.Ctx.restore A Γ) mk z = maskOf ((z, e) :: Γ) mk z := by
        cases mk with
        | nil => rfl
        | cons b mk => simp only [maskOf, hxy, ite_true]
      refine ⟨?_, fun hc => ?_⟩
      · rcases hr with h | ⟨t, he, h, -⟩ | ⟨t, he, h, -⟩ | ⟨r, r', he, -, h, -⟩
        · exact .inl (by rw [h])
        · exact .inr (.inl ⟨t, by rw [he], by rw [h]⟩)
        · exact .inr (.inr (.inl ⟨t, by rw [he], by rw [h]⟩))
        · exact .inr (.inr (.inr ⟨r, r', by rw [he], by rw [h]⟩))
      · rcases hr with h | ⟨t, he, h, hc'⟩ | ⟨t, he, h, -⟩ | ⟨r, r', he, -, h, -⟩
        · refine ⟨.inl (by rw [h]), fun hnr hm => ?_, hmk⟩
          cases mk with
          | nil => rfl
          | cons b mk =>
            simp only [recMk, maskOf, hxy, ite_true, h,
              recBit_self e b fun r he => hnr r (by rw [he])] at hm ⊢
            exact hm
        · rw [hc] at hc'; cases hc'
        · subst he
          refine ⟨.inr (.inl ⟨t, rfl, by rw [h]⟩), fun _ _ => ?_, hmk⟩
          cases mk with
          | nil => rfl
          | cons b mk => simp only [recMk, maskOf, hxy, ite_true, h, recBit]
        · subst he
          exact ⟨.inr (.inr ⟨r, r', rfl, by rw [h]⟩), fun hnr => absurd rfl (hnr r), hmk⟩
    · have hxy' : (z == y) = false := by simpa using hxy
      simp only [W2.Ctx.find, hxy', Bool.false_eq_true, ite_false]
      refine ⟨ih.1, fun hc => ⟨(ih.2 hc).1, fun hnr hm => ?_, ?_⟩⟩
      · cases mk with
        | nil => rfl
        | cons b mk =>
          simp only [recMk, maskOf, hxy', Bool.false_eq_true, ite_false] at hm ⊢
          exact (ih.2 hc).2.1 hnr hm
      · cases mk with
        | nil => rfl
        | cons b mk =>
          simp only [maskOf, hxy', Bool.false_eq_true, ite_false]; exact (ih.2 hc).2.2
  | [], _ :: _, _, _, _, hA => absurd hA id
  | _ :: _, [], _, _, _, hA => by rw [W2.Ctx.hold_cons] at hA; exact absurd hA id


theorem guardArrs_some {run : W2.Ctx → Option W2.Out} {p : Program} {Γ : W2.Ctx} :
    ∀ {A : List W2.Arr}, (∀ r ∈ A, ∃ a, W2.guardArr run p Γ r = some a) →
      ∃ B, W2.guardArrs run p Γ A = some B
  | [], _ => ⟨[], rfl⟩
  | r :: rs, h => by
    obtain ⟨a, ha⟩ := h r List.mem_cons_self
    obtain ⟨B, hB⟩ := guardArrs_some fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    exact ⟨a ++ B, by simp only [W2.guardArrs, ha, hB]⟩


theorem guard_inv_x {p : Program} {C : W2.Cert} {s s1 : St} {tch : List Nat} {kp : Expr} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} (H : List String) (hi : Inv p C s Γ cm mk)
    (hc1 : Ctl p s s1) (hw1 : WInv p s1) (hkg : Keep H s s1) (hg0 : s.ctx.guards = [])
    (hsy : synOK kp = true) (hex : codeS1 kp = true) :
    Inv p C (guardSt s s1 tch kp) (Γ.hold H) cm mk := by
  have hb : binds (guardSt s s1 tch kp).ctx = binds s.ctx := by have := guard_binds_ctl hc1; exact this
  have hcl : (guardSt s s1 tch kp).ctx.clause = s.ctx.clause := hc1.clause
  have hle : LocExt s (guardSt s s1 tch kp) := ⟨hc1.locals.1, hc1.locals.2⟩
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf (guardSt s s1 tch kp) id = lvlOf s id := fun id hid =>
    LocExt.lvl hle (hi.winv.bindSz id hid)
  have hC : ∀ x id, (x, Binding.loc id) ∈ binds s.ctx → H.contains x = false →
      ¬ id ∈ guardCons s.flow s1.flow := fun x id hx hxH =>
    guard_not_cons hkg (guard_loc_name.find_mem_locIds hx) (guard_unnamed_of hi.nodup hx hxH)
  have hcorr : Corr p (guardSt s s1 tch kp) s.flow (Guarded (guardSt s s1 tch kp)) cm (binds s.ctx)
      (Γ.hold H) mk :=
    corr_hold H (C := fun id => id ∈ guardCons s.flow s1.flow)
      (fun id h => (guard_guarded_st.1 h).elim .inr fun h => .inl (by
        obtain ⟨g, hg, h⟩ := h; exact ⟨g, hc1.guards ▸ hg, h⟩))
      (fun id h => (guard_mem_cons.1 h).2.1) hC (corr_ext hle hcl hc1.frame hi.corr (hh := hc1.hdr))
  refine ⟨hw1.prog, hw1.mute, by rw [hb]; exact hcorr, hi.live, ?_, by rw [hb]; exact hi.noself,
    by rw [hb]; exact hi.nodup, ?_, ?_,
    (fun cl h1 => ⟨hc1.hdr.1.trans (hi.selfF cl (hcl ▸ h1)).1, fun hf => by
      obtain ⟨hn, own, he⟩ := (hi.selfF cl (hcl ▸ h1)).2 hf
      exact ⟨hn, own, hold_find_selfS he⟩⟩),
    clFr_mono hi.clFr hcl hc1.frame fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
    ?_, guard_winv_st _ hi.winv hc1 hw1 hg0 hsy hex, hi.frag, hi.decl,
    hi.cont,
    by show CertOK p C s1.known; rw [hc1.keeps.known]; exact hi.cert, hi.kinds,
    ?_, ?_, hi.effs, ?_, ?_, ?_, ?_, ?_, hi.hnames, ?_, hi.syn, hi.ops,
    fun x sg hf => hi.capsU x sg (W2_find_hold_cap hf),
    hi.withLow.of_eq hb hc1.withs fun id hid => hlv id hid, fun h0 => by simp [guardSt] at h0,
    FrLive.clause hcl (FrLive.of_eq hc1.frame (fun _ _ => rfl) rfl) hi.frLive⟩
  · show cm < s1.ctx.level; rw [hc1.level]; exact hi.lvl
  · intro id hid
    obtain ⟨l, hl, hk⟩ := hi.pendK id (hc1.pending ▸ hid)
    exact ⟨l, hc1.locals.2 id l hl, hk⟩
  · intro cl h1 h2; exact hold_find_selfTgt (hi.self cl (hcl ▸ h1) h2)
  · show KnownOK p C s1.known; rw [hc1.keeps.known]; exact hi.known
  · exact hi.selfOut.of_ctx hc1.clause hc1.withs
  · intro g hg id hid hidL
    rw [hb] at hidL; rw [hlv id hidL]
    simp only [guardSt, List.mem_cons] at hg
    rcases hg with rfl | hg
    · show lvlOf s id ≤ s1.ctx.level; rw [hc1.level]; exact hi.winv.bindLe id hidL
    · exact hi.guardLv g (hc1.guards ▸ hg) id hid hidL
  · intro c t ht htw id hid
    rw [hb] at hid; rw [hlv id hid]
    exact hi.capLow c t ((guard_nameLv_eq hb hcl).1 ht) (hc1.withs ▸ htw) id hid
  · intro c t ht htw
    show t < s1.ctx.level; rw [hc1.level]
    exact hi.capLv c t ((guard_nameLv_eq hb hcl).1 ht) (hc1.withs ▸ htw)
  · intro c O t fs ht htw id hid
    rw [hb] at hid; rw [hlv id hid]
    exact hi.escLow c O t fs ((guard_escLv_eq hb).1 ht) (hc1.withs ▸ htw) id hid
  · intro c O t fs ht htw
    show t < s1.ctx.level; rw [hc1.level]
    exact hi.escLv c O t fs ((guard_escLv_eq hb).1 ht) (hc1.withs ▸ htw)
  · refine ⟨by show Check.OUTER < s1.ctx.level; rw [hc1.level]; exact hi.outLow.1, fun id hid => ?_⟩
    rw [hb] at hid; rw [hlv id hid]; exact hi.outLow.2 id hid
  · show AnswersOK s1.known; rw [hc1.keeps.known]; exact hi.answers

theorem guard_qs_final {xs : List Nat} {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (forIn xs PUnit.unit fun id (_ : PUnit) => do
          let a ← Check.owned id
          let b ← Check.getFlow
          if (!a && !b.dead) = true then do
            Check.err "W-GuardMoved" l
            pure (ForInStep.yield PUnit.unit)
          else pure (ForInStep.yield PUnit.unit)) s
      fun _ s' => s' = s ∧ ∀ id ∈ xs, s.flow.get id = true ∨ s.flow.dead = true := by
  refine qs_mono (qs_forIn_each (fun id => s.flow.get id = true ∨ s.flow.dead = true)
    (fun _ _ => by no_tac) ?_) fun _ _ h => ⟨h.2, h.1⟩
  intro id _
  qs_bindc; apply qs_owned; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  split
  · qs_bindc; exact qs_err hm
  · rename_i h
    refine qs_pure ⟨rfl, ?_⟩
    cases hf : s.flow.get id <;> cases hd : s.flow.dead <;> simp_all

/-- Where `on_abort` installs its guard with no guard in force (`guardSt`), the state the guarded
code starts in has the guard's entry, from the install's invariant and the start's: the guard's
block borrows nothing in a clause body, and its names are visible there. -/
theorem GInst.install {p : Program} {C : W2.Cert} {s s1 : St} {tch : List Nat} {kp : Expr}
    {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {H : List String} {g : Check.GuardFrame}
    (hi : Inv p C s Γ cm mk) (hg0 : s.ctx.guards = []) (hc1 : Ctl p s s1)
    (hw1 : WInv p s1) (hix : Inv p C (guardSt s s1 tch kp) (Γ.hold H) cm mk)
    (hg : (guardSt s s1 tch kp).ctx.guards.head? = some g)
    (hek : codeS1 kp = true) (hsk : synOK kp = true)
    (hbf : s.ctx.clause ≠ none → bfree kp = true)
    (hvk : Vis Γ mk kp) (hak : W4.argsIn (W4.sigOf p) kp = true) (hnm : ∀ x ∈ W2.fv kp, x ∈ H)
    (hns : NoSelfFin Γ) :
    GInst p C g (guardSt s s1 tch kp) (Γ.hold H) mk s s1 Γ cm mk H := by
  have hga := guardAt_st s s1 tch kp hw1.kb hg
  have hgb : g.body = kp := by
    simp only [guardSt, List.head?_cons, Option.some.injEq] at hg; subst hg; rfl
  refine ⟨hi, hc1, hw1, hc1.guards.trans hg0, hga, hc1.keeps.known,
    ⟨_, _, Corr.ofCtx (s := guardSt s s1 tch kp) (s' := s1) rfl rfl rfl hix.corr⟩,
    by rw [hgb]; exact ⟨hek, hsk, hbf, hvk⟩,
    (by rw [hgb]; exact hak), (by rw [hgb]; exact hnm), hns,
    [], Γ.hold H, [], rfl, rfl, ?_, rfl, (fun _ h => nomatch h), KW.Soundness.Ctx.GLe.refl _⟩
  have hd := hga.depth
  simp only [guardSt] at hd ⊢
  simp [hd]

theorem guard_forall_st' {α} {m : Check.M α} {s s1 : St} {P : α → St → Prop} {t0 : List Nat} {k0 : Expr}
    (h : ∀ tch kp, kp = k0 → QS m (guardSt s s1 tch kp) P) : QS m (guardSt s s1 t0 k0) P := h t0 k0 rfl

theorem guard_ty_g {t : Ty} (h : (CTy.of t == CTy.unit || CTy.of t == CTy.never || CTy.of t == CTy.err) = true) :
    t = .unit ∨ t = .never := by
  cases t <;> first | exact .inl rfl | exact .inr rfl | (simp [CTy.of] at h; done) | (revert h; decide)

theorem guard_forall_st {α} {m : Check.M α} {s s1 : St} {P : α → St → Prop} {t0 : List Nat} {k0 : Expr}
    (h : ∀ tch kp, QS m (guardSt s s1 tch kp) P) : QS m (guardSt s s1 t0 k0) P := h t0 k0

theorem guard_getD_st {s s1 : St} {tch : List Nat} {kp : Expr} {id : Nat} {d : Local} :
    (guardSt s s1 tch kp).ctx.locals.getD id d = s1.ctx.locals.getD id d := rfl

/-- A record `guardArrs` passes on through a capability had its guard complete: a `!` guard ends
an abort through one (`W2.guardArr`). -/
theorem guardArrs_mem_ty {run : W2.Ctx → Option W2.Out} {p : Program} {Γ : W2.Ctx} :
    ∀ {A B : List W2.Arr}, W2.guardArrs run p Γ A = some B → ∀ r' ∈ B, ∃ r ∈ A, ∃ og,
      run (W2.Ctx.restore r.ctx Γ).prune = some og ∧ r' = { r with ctx := og.ctx } ∧
      (Γ.capName r.cap = true → og.ty ≠ .never) ∧
      (og.ty ≠ .never → og.ctx.abortFreeTo p r.cap = true)
  | [], B, h, r', hr' => by simp only [W2.guardArrs, Option.some.injEq] at h; subst h; cases hr'
  | r :: rs, B, h, r', hr' => by
    simp only [W2.guardArrs] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨og, h1, -, -, h4, h5⟩ := W2.guardArr_eq ha
        rcases h5 with ⟨rfl, h6⟩ | ⟨rfl, -⟩
        · rw [List.mem_singleton.mp hr']
          exact ⟨r, List.mem_cons_self .., og, h1, rfl, fun hc hn => h6 ⟨hn, hc⟩, h4⟩
        · cases hr'
      · obtain ⟨r0, hr0, og, h⟩ := guardArrs_mem_ty hb r' hr'
        exact ⟨r0, List.mem_cons_of_mem _ hr0, og, h⟩
    · cases h

theorem immCtx_view {Γ : W2.Ctx} (h : ImmCtx Γ) (H : List String) : ImmCtx (Γ.view H) := by
  intro x hx
  obtain ⟨⟨y, e⟩, he, rfl⟩ := List.mem_map.mp hx
  have := h _ he
  dsimp only
  split
  · exact this
  · exact ImmEP.disown this

/-- A level the alignment maps to a weir local holds a local's entry (copy of SimWithMain's
`corrN_nuOf_locK`, which this file does not import). -/
theorem aon_nuOf_locK {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) :
    (∀ b ∈ bs, b.1 ≠ "self") → ∀ m j, nuOf bs Γ m = some j →
      ∃ a, W2.Ctx.ent Γ m = some a ∧ locK a = true := by
  induction h with
  | nil => intro _ m j hj; simp [nuOf] at hj
  | @loc _ y _ _ _ bs' Γ' _ _ _ _ _ _ _ ih | @masked _ y _ _ bs' Γ' _ _ _ _ ih
  | @held _ y _ _ bs' Γ' _ _ _ _ _ ih | @ref _ y _ _ _ bs' Γ' _ _ _ _ _ _ ih =>
    intro hns m j hj
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_cons_lt hy hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      exact ⟨_, ent_cons_top _ _, rfl⟩
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    intro hns m j hj
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_cons_lt hy hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      simp [nuOf, hy] at hj
  | @self _ _ bs' Γ' _ _ _ _ ih | @selfS _ _ _ _ bs' Γ' _ _ _ _ _ ih =>
    intro hns m j hj
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_self_lt hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih hns m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      simp [nuOf] at hj

/-- The context `Corr` relates holds `OBC` as the whole outer part of a region (copy of
SimWithMain's `wm_obc0` at 409b0fe8^1). -/
theorem aon_obc0 {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk)
    (hns : ∀ b ∈ bs, b.1 ≠ "self") : OBC Γ.length Γ.length Γ Γ := by
  refine OBC.of_ent fun n r hn o ho => ⟨fun k hk => ⟨fun _ => ?_, fun _ => by omega⟩, fun m hm hlt => ?_⟩
  · obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
    obtain ⟨j, hj⟩ := corrN_refLoc h y r hy k
      (hk.elim (fun e => by subst e; exact .inl ho) (fun e => by subst e; exact .inr ho))
    exact nuOf_lt hj
  · subst hm
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
    obtain ⟨j, hj⟩ := corrN_refLoc h y r hy m (.inr ho)
    exact aon_nuOf_locK h hns m j hj

set_option maxHeartbeats 40000000 in
theorem simK_onAbort {p : Program} {C : W2.Cert} {n : Nat} (hB : SimB p C n) (hE : SimE p C n)
    (hcB : CtlB p n) (hcE : CtlE p n) :
    ∀ l x g, 3 * wd (.onAbort l x g) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.onAbort l x g) (n + 1 + 1 - 3 * wd (.onAbort l x g)) := by
  intro l x g hd s Γ cm mk hw2 hsyn hai hvis hasg hgim hi hgh
  -- in a clause body, an `on_abort` is code with a guard: `bfree` over an `ImmCtx` context (`GImm`)
  have hcl : s.ctx.clause ≠ none → (bfree x = true ∧ bfree g = true) ∧ ImmCtx Γ := fun hc => by
    have h := hgim.2.1 ⟨.inl (by simp [hasGuard]), hc⟩
    simp only [bfree, Bool.and_eq_true] at h
    exact h
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  obtain ⟨hdx, hdg⟩ := guard_wd_onAbort hd
  have hm0 := hi.mute
  have hgsA : GSyn s (.onAbort l x g) := ⟨hsyn, hgh.nest⟩
  simp only [codeS1, guardSide, Bool.and_eq_true, Bool.not_eq_true'] at hw2
  obtain ⟨⟨hcx, hcg⟩, ⟨⟨⟨hasf, hdj⟩, htk⟩, hoa⟩, -⟩ := hw2
  simp only [synOK, Bool.and_eq_true, List.all_eq_true] at hsyn
  obtain ⟨⟨⟨hsx, hsg⟩, hngx⟩, hdisj⟩ := hsyn
  -- no guard in force where an `on_abort` is checked (the nested-guard clause, `GH.nest`)
  have hg0 : s.ctx.guards = [] := hgh.nest.resolve_right (by simp [noGuard])
  -- the guard's view keeps the locals it names (`view_named`)
  have hvg0 : Vis Γ mk g := hvis.sub (fun y hy => by simp [W2.fv, hy])
  have hvg : Vis (Γ.view (W2.guardNames Γ (W2.fv g)))
      (viewMk (W2.guardNames Γ (W2.fv g)) (guardLvls Γ (W2.fv g)) Γ mk) g := fun y hy => by
    obtain ⟨h1, h2⟩ := view_named (Γ := Γ) (mk := mk) (G := W2.fv g) (x := y) hy
    rw [h1, h2]; exact hvg0 y hy
  have hasx : ∀ y ∈ asgs x, NoMv Γ y ∧ NoBr Γ y := fun y hy => hasg y (by simp [asgs, hy])
  simp only [Check.chkKind, guard_apart hgsA.syn hcx hcg, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor htk, pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  -- the guard's block is checked with `inGuard` set (decision 3664): a context field no invariant
  -- reads
  have hi0 : Inv p C (inGSt s true) Γ cm mk :=
    { hi with corr := corr_ctx (s := s) rfl rfl rfl hi.corr, winv := winv_inGSt true hi.winv,
              frLive := fun cl h1 h2 => FrLive.ctx rfl rfl rfl (hi.frLive cl h1 h2) }
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac)
    (qs_mono (qs_and (hB g hdg _ _ cm _ hcg hsg hai.2 hvg
        (AsgOK.view (fun y hy => hasg y (by simp [asgs, hy]))
          (fun y hy => by simpa using List.all_eq_true.mp hasf y hy))
        ⟨MaskCl.view _ (CorrN.len hi.corr) hgim.1, fun ⟨_, hc⟩ => ⟨(hcl hc).1.2, immCtx_view (hcl hc).2 _⟩,
          fun h => absurd hg0 h, fun _ => (show NoSelfFin Γ from guard_noSelfFin hgim).view⟩
        (guard_inv_g _ hi0 (guard_noSelfFin hgim)) (GH.nil hg0))
      (hcB g _ (w2T hcg) (winv_inGSt true hi.winv) (hgsA.sub rfl (by gpart) (by gpart))))
      fun gi s1 ⟨⟨og, hog, hpg, _⟩, hc1, hw1, hkg, _⟩ hm1 _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  replace hkg := keep_inGSt true s.ctx.inGuard hkg
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hkg hm1 ⊢
  have hm0' : (guardRes s s1).mute = 0 := by rw [← hm0, ← hm1]; rfl
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  change QS _ (guardRes s s1) _
  qs_bindc
  refine qs_mono (qs_guardBlockCheck hm0') fun _ s' ⟨hs', htyg, habg⟩ _ _ => ?_
  subst hs'
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardSt s s1 _ g) _
  refine guard_forall_st' fun tch kp hkp => ?_
  have hvx : Vis (Γ.hold (W2.fv g)) mk x := fun y hy => by
    have hyg : (W2.fv g).contains y = false := by simpa using hdisj y hy
    rw [guard_maskOf_hold, guard_find_hold_of hyg]
    exact (hvis.sub (e' := x) (fun y hy => by simp [W2.fv, hy])) y hy
  have hasgx : AsgOK (Γ.hold (W2.fv g)) x := fun y hy =>
    ⟨NoMv.hold _ (hasx y hy).1, NoBr.hold _ (hasx y hy).2⟩
  have hsk : synOK kp = true := by rw [hkp]; exact hsg
  have hek : codeS1 kp = true := by rw [hkp]; exact hcg
  have hix := guard_inv_x (tch := tch) (kp := kp) (W2.fv g) hi hc1 hw1 hkg hg0 hsk hek
  have hgs : (guardSt s s1 tch kp).ctx.guards = _ :: s1.ctx.guards := rfl
  rw [hc1.guards, hg0] at hgs
  -- the entry of the guard this `on_abort` installs
  have hgi : ∀ g' ∈ (guardSt s s1 tch kp).ctx.guards,
      GInst p C g' (guardSt s s1 tch kp) (Γ.hold (W2.fv g)) mk s s1 Γ cm mk (W2.fv g) := by
    intro g' hg'
    rw [hgs, List.mem_singleton] at hg'
    exact GInst.install hi hg0 hc1 hw1 hix (by rw [hgs, hg']; rfl) hek hsk
      (fun hc => by rw [hkp]; exact (hcl hc).1.2) (by rw [hkp]; exact hvg0) (by rw [hkp]; exact hai.2)
      (fun y h => by rw [hkp] at h; exact h) (guard_noSelfFin hgim)
  have hghx : GH p C (guardSt s s1 tch kp) (Γ.hold (W2.fv g)) mk (noGuard x) (n - 3 * wd x) := by
    refine ⟨fun g' hg' => ⟨_, _, _, _, _, _, hgi g' hg'⟩, fun g' hg' => ?_, .inr hngx⟩
    rw [hgs, List.mem_singleton] at hg'
    subst hg'
    show 3 * wd kp < _
    rw [hkp]; simp only [wd] at hd; omega
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (qs_mono (qs_and (call_later_sim (fr_chkExpr' n x) (hE x hdx) hcx hsx hai.1 hvx hasgx
        ⟨MaskCl.hold _ hgim.1, fun ⟨_, hc⟩ => ⟨(hcl (hc1.clause ▸ hc)).1.1, (hcl (hc1.clause ▸ hc)).2.hold _⟩,
          fun _ => htk, fun _ => (show NoSelfFin Γ from guard_noSelfFin hgim).hold⟩ hix hghx)
      (call_later_ctl (fr_chkExpr' n x) (hcE x) hcx
        (guard_winv_st _ hi.winv hc1 hw1 hg0 hsk hek) (guard_gsyn_x hgsA)))
      fun i s3 ⟨⟨ox, hox, hpx, _⟩, hc3, hw3, _, _⟩ _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardPop s3) _
  qs_bindc
  refine qs_mono (guard_qs_final (guard_winv_pop hw3).mute) fun _ s5 ⟨hs5, _⟩ _ _ => ?_
  subst s5
  apply qs_pure
  have hb2 : binds (guardSt s s1 tch kp).ctx = binds s.ctx := by have := guard_binds_ctl hc1; exact this
  have hcl2 : (guardSt s s1 tch kp).ctx.clause = s.ctx.clause := hc1.clause
  have hnself : ∀ c ci, ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci) → c ≠ "self" := by
    rintro c ci hb rfl
    cases h : (binds s.ctx).find? (·.1 == "self") with
    | none => rw [h] at hb; cases hb
    | some b => exact hi.noself b (List.mem_of_find?_eq_some h) (by simpa using List.find?_some h)
  have hcapN : ∀ r ∈ ox.arr, r.cap ≠ "self" → Γ.capName r.cap = true := by
    intro r hr hns
    obtain ⟨t0, ht0, -⟩ := hpx.eff r hr
    rcases (guard_nameLv_eq hb2 hcl2).1 ht0 with ⟨ci, hb, -⟩ | ⟨hs, -⟩
    · obtain ⟨sg, hf, -⟩ := call_corr_find_cap hi.corr hns hb
      rcases capSig_cases hf with he | ⟨_, he, -⟩ <;> simp [W2.Ctx.capName, he]
    · exact absurd hs hns
  have hgp : (guardPop s3).ctx.guards = s.ctx.guards := by
    show s3.ctx.guards.drop 1 = _; rw [hc3.guards]; exact hc1.guards
  -- the install's part of every abort record of `x` names install levels only (`chk_outerBnd`):
  -- the guard's run on it kills nothing (`CutOK`)
  have hcut : ∀ r ∈ ox.arr, CutOK r.ctx kp := by
    have hL : (Γ.hold (W2.fv g)).length = Γ.length := by simp [W2.Ctx.hold]
    have hns : ∀ b ∈ binds (guardSt s s1 tch kp).ctx, b.1 ≠ "self" := fun b hb hs =>
      hix.noself b hb (by simp [hs])
    have hob := aon_obc0 hix.corr hns
    rw [hL] at hob
    have hO := chk_outerBnd hi.frag.frag x hcx hoa
      (.inr ⟨hix.corr.bnd, ⟨fun y k hk hk' _ _ _ => absurd (lvl_lt hk) (by omega),
        fun _ h => nomatch h⟩, hai.1⟩)
      (Nat.le_refl _) (by rw [hL]; exact Nat.le_refl _) (fun _ _ _ h => ⟨_, h, rfl⟩) hob
      (fun _ _ _ _ h1 h2 => absurd h2 (by omega)) hox
    intro r hr
    have hA : KW.Soundness.Ctx.GLe p r.ctx (Γ.hold (W2.fv g)) := (KW.Soundness.chk_gle' x hox).2 r hr
    -- G2 (b): `CutOK.2` on `x`'s abort records: every `y ∈ asgs g` is in `fv g` (`hasf`), not in
    -- `consumes x ++ borrowsOf x` (`hdj`), and `NoMv`/`NoBr` in `Γ` (`hasg`), so `chk_noMvO` /
    -- `chk_noBrO` on `x` (from `Γ.hold (W2.fv g)`) give `NoMv`/`NoBr` of `y` at `r.ctx`.
    have hasr : AsgOK r.ctx kp := by
      intro y hy
      rw [hkp] at hy
      have hag := hasg y (by simp [asgs, hy])
      have hdy : ¬y ∈ W4.consumes x ∧ ¬y ∈ borrowsOf x := by
        have h := hdj
        simp [disj] at h
        exact h y hy
      have hc : (W4.consumes x).contains y = false := by simpa using hdy.1
      have hbc : (borrowsOf x).contains y = false := by simpa using hdy.2
      exact ⟨(chk_noMvO x hcx hc (NoMv.hold _ hag.1) hox).2 r hr,
        (chk_noBrO hi.frag.frag x hcx hai.1 hbc hix.corr.bnd (NoBr.hold _ hag.2) hox).2.2 r hr⟩
    exact ⟨ABnd.of_obc (by rw [KW.Soundness.Ctx.GLe.length hA, hL]) (hO.2.2 r hr), hasr⟩
  -- check₂'s run of the guard on each abort record of `x`, with the guard's locals given back
  -- (decision 333): `x`'s `crossOk` at the guard this `on_abort` installs (weir's run of `g` at
  -- the abort point): it cannot abort, its value is `()` or `!`, and a completed one owes nothing
  -- down to the record's capability and no must-destroy local above a level the record reaches
  have hco : ∀ r ∈ ox.arr, ∀ t, ALv s r.cap r.ops t → ∃ og2,
      W2.chk p C (W2.Ctx.restore r.ctx Γ).prune g = some og2 ∧ og2.arr = [] ∧
      (og2.ty = .unit ∨ og2.ty = .never) ∧
      (og2.ty ≠ .never → (NameLv s r.cap t → W2.Ctx.abortFreeTo p og2.ctx r.cap = true) ∧
        ∀ id ∈ mdOwnIds p (binds s.ctx) og2.ctx mk, lvlOf s id ≤ t) := by
    intro r hr t ht
    have hA : KW.Soundness.Ctx.GLe p r.ctx (Γ.hold (W2.fv g)) := (KW.Soundness.chk_gle' x hox).2 r hr
    have hlt : t < (guardSt s s1 tch kp).ctx.level := by
      show t < s1.ctx.level
      rw [hc1.level]
      by_cases htw : t ∈ s.ctx.withs
      · exact hi.winv.withsLt t htw
      rcases ht with h | ⟨fs, h⟩
      · exact hi.capLv _ t h htw
      · exact hi.escLv _ _ t fs h htw
    obtain ⟨og2, h1, h2⟩ := hpx.crossOk r hr t ((ALv.of_eq hb2 hcl2).2 ht) _ List.mem_cons_self
      hlt s s1 Γ cm mk (W2.fv g) (hgi _ List.mem_cons_self) [] r.ctx rfl
      (by rw [KW.Soundness.Ctx.GLe.length hA]; simp [W2.Ctx.hold]) (hcut r hr)
    exact ⟨og2, by rw [← hkp]; exact h1, h2⟩
  -- the guard cannot abort, and its value is `()` or `!`
  have hgarr : og.arr = [] := by
    cases h : og.arr with
    | nil => rfl
    | cons r _ =>
      obtain ⟨t, _, ht⟩ := hpg.eff r (by simp [h])
      have : gi.eff.aborts = [] := by simpa using habg
      rw [this] at ht; simp at ht
  have hgty : og.ty = .unit ∨ og.ty = .never := by
    by_cases hn : og.ty = .never
    · exact .inr hn
    · obtain ⟨_, _, hity, _⟩ := hpg.ok hn
      have : (gi.ty == CTy.unit || gi.ty == CTy.never || gi.ty == CTy.err) = true := by
        revert htyg; cases (gi.ty == CTy.unit || gi.ty == CTy.never || gi.ty == CTy.err) <;> simp
      rw [hity] at this; exact guard_ty_g this
  have hrecs : ∀ r ∈ ox.arr, ∃ a, W2.guardArr (fun Δ => W2.chk p C Δ g) p Γ r = some a := by
    intro r hr
    obtain ⟨t, ht, -⟩ := hpx.eff r hr
    obtain ⟨og2, h1, h2, h3, h4⟩ := hco r hr t ((ALv.of_eq hb2 hcl2).1 (.inl ht))
    have hab' : og2.ab = false := by simp [W2.Out.ab, h2]
    simp only [W2.guardArr, h1, hab', Bool.false_eq_true, ite_false]
    rw [ite_eq_right (fun ⟨a, b⟩ => h3.elim a b),
      ite_eq_right (fun ⟨a, b⟩ => by rw [(h4 a).1 ((guard_nameLv_eq hb2 hcl2).1 ht)] at b; cases b)]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨arr, harr⟩ := guardArrs_some hrecs
  have hchk : W2.chk p C Γ (.onAbort l x g) =
      some ⟨ox.ty, W2.Ctx.restore ox.ctx Γ, arr, ox.os⟩ := by
    have hnu : ¬(og.ty ≠ .unit ∧ og.ty ≠ .never) := fun ⟨h1, h2⟩ => hgty.elim h1 h2
    simp only [W2.chk, guardSelfOk_of (fun y hn fs hm => (guard_noSelfFin hgim y hn fs hm).elim),
      Bool.not_true, hog, W2.Out.ab,
      hgarr, List.isEmpty_nil, Bool.false_eq_true, ite_false, hnu, hox, harr]
  refine ⟨_, hchk, ⟨guard_ctl_pop hc1 hc3, guard_winv_pop hw3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun h => by simp [noGuard] at h⟩
  · intro hn
    obtain ⟨hcxo, hlx, hixo, htx⟩ := hpx.ok hn
    replace hcxo := Corr.ofExNil hcxo
    rw [hb2] at hcxo
    have hnm : ox.ctx.map (·.1) = Γ.map (·.1) :=
      (GMono.names ((GMono.hold _ Γ).trans
        (guard_chk_mono p C x _ ox hox).1)).symm
    refine ⟨?_, hlx, hixo, htx.1, ?_⟩
    · exact CorrN.X_mono (fun _ h => Or.inr h) <| Corr.ofCtx (s := s3) rfl rfl rfl (guard_corr_restore hcxo
        (fun id ⟨g, hg, h⟩ => ⟨g, List.mem_of_mem_drop hg, h⟩)
        (fun id hng ⟨g, hg, h⟩ => hng ⟨g, hgp ▸ hg, h⟩) Γ cm hi.noself hi.corr hnm)
    · have e := nuOf_names (binds s.ctx) (restore_names ox.ctx Γ)
      show PhiVal _ (nuOf (binds s.ctx) (W2.Ctx.restore ox.ctx Γ)) _ _ _
      rw [e, ← hb2]; exact htx.2
  · intro r' hr'
    obtain ⟨r, hr, -, -, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
    obtain ⟨t, ht, ht'⟩ := hpx.eff r hr
    exact ⟨t, (guard_nameLv_eq hb2 hcl2).1 ht, ht'⟩
  · -- a record at a `with` level of this unit: the one the guard's run left (`x`'s `abX`)
    intro r' hr' t ht htw _
    obtain ⟨r, hr, og2, hog2, rfl, hty2, -⟩ := guardArrs_mem_ty harr r' hr'
    change ALv s r.cap r.ops t at ht
    have hA : KW.Soundness.Ctx.GLe p r.ctx (Γ.hold (W2.fv g)) := (KW.Soundness.chk_gle' x hox).2 r hr
    have hns : r.cap ≠ "self" := by
      intro hs
      rcases ht with (⟨ci, hb, -⟩ | ⟨-, cl, hcl, rfl⟩) | ⟨fs, ci, hb, -⟩
      · exact hnself _ _ hb hs
      · exact hi.selfOut cl hcl htw
      · exact hnself _ _ hb hs
    have hn := hty2 (hcapN r hr hns)
    have hlt : t < (guardSt s s1 tch kp).ctx.level := by
      show t < s1.ctx.level; rw [hc1.level]; exact hi.winv.withsLt t htw
    obtain ⟨F, hF, og4, hog4, hrc⟩ := hpx.abX r hr t ((ALv.of_eq hb2 hcl2).2 ht)
      (by show t ∈ s1.ctx.withs; rw [hc1.withs]; exact htw) _ List.mem_cons_self hlt
      s s1 Γ cm mk (W2.fv g) (hgi _ List.mem_cons_self) [] r.ctx rfl
      (by rw [KW.Soundness.Ctx.GLe.length hA]; simp [W2.Ctx.hold]) (hcut r hr)
    have hog' : W2.chk p C (W2.Ctx.restore r.ctx Γ).prune g = some og4 := by
      rw [← hkp]; exact hog4
    have hog2' : W2.chk p C (W2.Ctx.restore r.ctx Γ).prune g = some og2 := hog2
    rw [hog2'] at hog'; cases hog'
    obtain ⟨hd, hc⟩ := hrc hn
    exact ⟨F, hF, hd, RecRel.of_ctx (s := s3) (s' := guardPop s3) rfl rfl rfl hc⟩
  · intro r' hr'
    obtain ⟨r, hr, -, -, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
    intro t ht id hid hlt ho
    have hid1 := hi.winv.pendSz id hid
    have := hpx.pend r hr t ((ALv.of_eq hb2 hcl2).2 ht) id (hc1.pending ▸ hid)
      (by rw [LocExt.lvl (s' := guardSt s s1 tch kp) ⟨hc1.locals.1, hc1.locals.2⟩ hid1]; exact hlt) ho
    rwa [guard_getD_st, LocExt.getD hc1.locals hid1] at this
  · intro r' _ t _; exact CrossOk.nil hg0
  · intro r' hr'
    obtain ⟨r, hr, -, -, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
    intro hcap
    obtain ⟨cl, h1, h2, h3⟩ := hpx.selfOk r hr hcap
    exact ⟨cl, hcl2 ▸ h1, h2, h3⟩
  · intro r' hr'
    obtain ⟨r, hr, -, -, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
    intro ci hci sg hsg
    exact hpx.cause r hr ci (by rw [hb2]; exact hci) sg (hold_find_cap_rev hsg)
  · intro r' hr'
    obtain ⟨r, hr, -, -, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
    intro t fs ht
    exact hpx.escEff r hr t fs ((guard_escLv_eq hb2).2 ht)
  · intro r' hr' hns t ht id hid
    obtain ⟨r, hr, og2, hog2, rfl, hty2, -⟩ := guardArrs_mem_ty harr r' hr'
    obtain ⟨og3, h1, -, -, h4⟩ := hco r hr t ht
    have hog2' : W2.chk p C (W2.Ctx.restore r.ctx Γ).prune g = some og2 := hog2
    rw [hog2'] at h1; cases h1
    exact (h4 (hty2 (hcapN r hr hns))).2 id hid
  · intro r' _ t _ _; exact CrossAb.nil hg0

end KW.Refine
