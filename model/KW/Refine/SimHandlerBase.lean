/-
Helpers for a handler's body instance (`chkHandlerBody`): `clauseWithTy` leaves the unit as it
was (`inert_clauseWithTy`), and `bindCaps` hands out consecutive fresh uids (`bindCaps_uids`).
-/
module

public import KW.Refine.SimWithCert
public import KW.Refine.SimWithSite
public import KW.Refine.SimWithFin

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound)

/-- `m` leaves the context, the flow and the abort paths as they were (what `Inert` asks besides
`Keeps`, for actions that change `mute` on the way). -/
def CFA {α} (m : Check.M α) : Prop :=
  ∀ s, (m.run s).2.ctx = s.ctx ∧ (m.run s).2.flow = s.flow ∧ (m.run s).2.aborted = s.aborted

section
variable {α β : Type}
theorem cfa_bind {x : Check.M α} {f : α → Check.M β} (hx : CFA x) (hf : ∀ a, CFA (f a)) :
    CFA (x >>= f) := fun s => by
  obtain ⟨a1, a2, a3⟩ := hx s
  obtain ⟨b1, b2, b3⟩ := hf (x.run s).1 (x.run s).2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
theorem cfa_pure (a : α) : CFA (pure a : Check.M α) := fun _ => ⟨rfl, rfl, rfl⟩
theorem cfa_of_inert {m : Check.M α} (h : Inert m) : CFA m := fun s => ⟨(h s).ctx, (h s).flow, (h s).aborted⟩
theorem cfa_get : CFA (get : Check.M St) := fun _ => ⟨rfl, rfl, rfl⟩
theorem cfa_prog : CFA Check.prog := fun _ => ⟨rfl, rfl, rfl⟩
theorem cfa_modify {g : St → St} (h : ∀ s, (g s).ctx = s.ctx ∧ (g s).flow = s.flow ∧ (g s).aborted = s.aborted) :
    CFA (modify g : Check.M Unit) := h
theorem cfa_ite {c : Prop} [Decidable c] {x y : Check.M α} (hx : CFA x) (hy : CFA y) :
    CFA (if c then x else y) := by split <;> assumption
theorem cfa_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a b, CFA (f a b)) : CFA (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact cfa_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine cfa_bind (h a init) fun r => ?_
    cases r with
    | done b => exact cfa_pure _
    | yield b => exact ih
theorem cfa_discard {x : Check.M α} (hx : CFA x) : CFA (discard x) := fun s => hx s
end

theorem cfa_clauseWithTy (n h i info) : CFA (Check.clauseWithTy n h i info) := by
  cases n with
  | zero => exact cfa_pure _
  | succ n =>
    unfold Check.clauseWithTy
    repeat
      first
      | (with_reducible apply cfa_pure)
      | (with_reducible apply cfa_prog)
      | (with_reducible apply cfa_get)
      | (with_reducible apply cfa_modify; intro; exact ⟨rfl, rfl, rfl⟩)
      | (with_reducible apply cfa_of_inert (inert_chkClause _ _ _ _ _ _ _ _))
      | (with_reducible apply cfa_of_inert (inert_chkFinally _ _ _ _ _ _ _))
      | (with_reducible apply cfa_forIn)
      | (with_reducible apply cfa_discard)
      | (with_reducible apply cfa_ite)
      | (with_reducible apply cfa_bind)
      | split
      | dsimp only
      | with_reducible intro

theorem inert_clauseWithTy (n h i info) : Inert (Check.clauseWithTy n h i info) :=
  fun s => ⟨fr_clauseWithTy n h i info s, (cfa_clauseWithTy n h i info s).1,
    (cfa_clauseWithTy n h i info s).2.1, (cfa_clauseWithTy n h i info s).2.2⟩

section
variable {γ δ β : Type}
theorem wp_forIn_preS {xs : List γ} {init : δ} {f : γ → δ → Check.M (ForInStep δ)}
    {g : δ → Check.M β} {s : St} {Q : β → St → Prop} (I : List γ → δ → St → Prop)
    (hf : ∀ a ∈ xs, ∀ pre b t, I pre b t → WP (f a b) t fun r t' => ∃ b', r = .yield b' ∧ I (pre ++ [a]) b' t')
    (hi : I [] init s) (hg : ∀ b t, I xs b t → WP (g b) t Q) : WP (forIn xs init f >>= g) s Q := by
  have key : ∀ (ys pre : List γ) (b : δ) (s : St), pre ++ ys = xs → I pre b s →
      WP (forIn ys b f >>= g) s Q := by
    intro ys
    induction ys with
    | nil => intro pre b s hp hb; simp only [List.append_nil] at hp; subst hp; exact hg b s hb
    | cons a ys ih =>
      intro pre b s hp hb
      rw [List.forIn_cons, bind_assoc]
      apply wp_bind
      refine wp_mono (hf a (by rw [← hp]; simp) pre b s hb) fun r t ⟨b', hr, hI⟩ => ?_
      subst hr
      exact ih (pre ++ [a]) b' t (by rw [← hp]; simp) hI
  exact key xs [] init s rfl hi
end

/-- The uid of a capability binding (`0` for a local). -/
def capUid (b : String × Binding) : Nat := match b.2 with
  | .cap c => c.uid
  | _ => 0

/-- `bindCaps` hands out fresh, consecutive uids. -/
theorem bindCaps_uids (cps : List CapParam) (sigs : List CapSig) (s : St) :
    WP (Check.bindCaps cps sigs) s fun r s' =>
      r.1.map capUid = List.range' s.nextUid (cps.zip sigs).length ∧
      s'.nextUid = s.nextUid + (cps.zip sigs).length := by
  unfold Check.bindCaps
  wp_let; wp_let
  refine wp_forIn_preS (fun pre (b : List (String × Binding) × List (Nat × Nat)) t =>
    b.1.map capUid = List.range' s.nextUid pre.length ∧ t.nextUid = s.nextUid + pre.length) ?_ ⟨rfl, rfl⟩ ?_
  · intro a _ pre b t ⟨h1, h2⟩
    obtain ⟨cp, sig⟩ := a
    wp_let; wp_let
    dsimp only
    apply wp_bind
    refine wp_mono (show WP Check.freshUid t (fun u t' => u = t.nextUid ∧ t'.nextUid = t.nextUid + 1)
      from ⟨rfl, rfl⟩) fun u t1 ⟨hu, hn1⟩ => ?_
    apply wp_bind
    refine wp_mono (show WP (Check.newLocal ⟨cp.name, .inst, .unit, Check.OUTER, 0⟩ true []) t1
      (fun _ t' => t'.nextUid = t1.nextUid) from rfl) fun nd t2 hn2 => ?_
    apply wp_bind
    refine wp_mono (show WP (Check.newLocal ⟨cp.name, .state, .unit, Check.OUTER, 0⟩ true [nd]) t2
      (fun _ t' => t'.nextUid = t2.nextUid) from rfl) fun st t3 hn3 => ?_
    repeat wp_let
    apply wp_pure
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [List.map_append, h1, List.map_cons, List.map_nil, List.length_append,
        List.length_cons, List.length_nil]
      rw [← List.range'_append (s := s.nextUid) (m := pre.length) (n := 0 + 1)]
      simp [capUid, hu, h2]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · intro b t ⟨h1, h2⟩
    exact ⟨h1, h2⟩

end KW.Refine
