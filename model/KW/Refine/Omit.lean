/-
Leaving ops out of a unit's capability signatures (core.md §9 "Refinement", decisions 341, 747):
if `chk` types an expression with its unit's capabilities at signatures `B`, it types it the same
way with them at `B'`, each the same signature without some of its aborting and some of its
suspending ops (`sigOm`), as long as the expression consults none of the aborting ops left out
(`uses`: the ops it performs, the aborting ops of a callee's bounds it passes the capability for,
the ops `N` says a `with` it supplies the capability to consults at that index) and loses no
`linear` op where one matters (`suses`: an op it performs, one of a callee's bounds it passes the
capability for, one the handler of a `with` it supplies pauses through there, `NS`). `B` may hold `.other` entries (`self` without fields), the same in `B'`. The outcome is the
same but for the abort points: one through a capability keeps only the ops its signature at `B'`
still lists at an aborting kind, and goes when that leaves none (`swO`: a `with`'s escapes by an
op the narrowed pair no longer lists). A pure fact about `W2.chk`, given that every pair's escapes
are by ops their signatures list at aborting kinds (`EscAb`).
-/
module

public import KW.Soundness.Static
public import KW.Refine.Narrow
public import KW.Refine.UnitsArr
public import KW.Refine.W2Tys

@[expose] public section

namespace KW.Refine
open KW.W2

/-! ## The unit's capabilities, with and without the ops -/

/-- `s` without the aborting ops `keep` rejects and without the ops `fin` (ones `s` lets suspend,
`FinOK`). -/
def sigOm (s : Sig) (keep : String → Bool) (fin : String → Bool) : Sig :=
  ⟨s.effect, s.kinds.filter fun x => (!kindAb x.2 || keep x.1) && !fin x.1⟩

/-- `s'`'s aborting lookups are `s`'s. -/
def AbOf (s' s : Sig) : Prop :=
  ∀ o ks, s'.kinds.lookup o = some ks → kindAb ks = true → s.kinds.lookup o = some ks

/-- No op `fin` leaves out is one `s` serves at a kind with neither edge. -/
def FinOK (s : Sig) (fin : String → Bool) : Prop :=
  ∀ o k, s.kinds.lookup o = some k → fin o = true → kindS k = true ∨ kindAb k = true

/-- `B'` is `B`, capabilities, instances and `.other` entries only, each signature without some of
its aborting and some of its suspending ops, its aborting lookups unchanged; an instance keeps everything but its signature (decision
2483). -/
def BOm : Ctx → Ctx → Prop
  | [], [] => True
  | (x', e') :: B', (x, e) :: B => x' = x ∧
      ((∃ s keep fin, e = .cap s ∧ e' = .cap (sigOm s keep fin) ∧ AbOf (sigOm s keep fin) s ∧
          FinOK s fin) ∨
        (∃ i keep fin, e = .inst i ∧ e' = .inst { i with sig := sigOm i.sig keep fin } ∧
          AbOf (sigOm i.sig keep fin) i.sig ∧ FinOK i.sig fin) ∨
        (e = .other ∧ e' = .other)) ∧ BOm B' B
  | _, _ => False

/-- A context of capabilities, instances (decision 2483) and `.other` entries only. -/
def CapsOnly (B : Ctx) : Prop := ∀ x ∈ B, (∃ s, x.2 = .cap s) ∨ (∃ i, x.2 = .inst i) ∨ x.2 = .other

theorem BOm.caps : ∀ {B' B : Ctx}, BOm B' B → CapsOnly B ∧ CapsOnly B'
  | [], [], _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | (x', e') :: B', (x, e) :: B, ⟨_, he, h⟩ => by
    obtain ⟨h1, h2⟩ := BOm.caps h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · rcases he with ⟨s, keep, fin, he, -, -⟩ | ⟨i, keep, fin, he, -, -⟩ | ⟨he, -⟩
        · exact .inl ⟨s, he⟩
        · exact .inr (.inl ⟨i, he⟩)
        · exact .inr (.inr he)
      · exact h1 y hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · rcases he with ⟨s, keep, fin, -, he', -⟩ | ⟨i, keep, fin, -, he', -⟩ | ⟨-, he'⟩
        · exact .inl ⟨_, he'⟩
        · exact .inr (.inl ⟨_, he'⟩)
        · exact .inr (.inr he')
      · exact h2 y hy
  | [], _ :: _, h | _ :: _, [], h => absurd h id
/-- What a name finds in the unit's capabilities, with and without the ops. -/
theorem BOm.find : ∀ {B' B : Ctx}, BOm B' B → ∀ x,
    (B.find x = none ∧ B'.find x = none) ∨ (B.find x = some .other ∧ B'.find x = some .other) ∨
      (∃ s keep fin, B.find x = some (.cap s) ∧ B'.find x = some (.cap (sigOm s keep fin)) ∧
        AbOf (sigOm s keep fin) s ∧ FinOK s fin) ∨
      ∃ i keep fin, B.find x = some (.inst i) ∧
        B'.find x = some (.inst { i with sig := sigOm i.sig keep fin }) ∧
        AbOf (sigOm i.sig keep fin) i.sig ∧ FinOK i.sig fin
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | (x', e') :: B', (y, e) :: B, ⟨hn, he, h⟩, x => by
    subst hn
    simp only [Ctx.find]
    split
    · rcases he with ⟨s, keep, fin, rfl, rfl, ha⟩ | ⟨i, keep, fin, rfl, rfl, ha⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨s, keep, fin, rfl, rfl, ha⟩))
      · exact .inr (.inr (.inr ⟨i, keep, fin, rfl, rfl, ha⟩))
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact BOm.find h x
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem find_append (c Γ : Ctx) (x : String) :
    (c ++ Γ).find x = match c.find x with
      | some e => some e
      | none => Γ.find x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨y, e⟩ := a
    simp only [List.cons_append, Ctx.find]
    split <;> simp_all

theorem find_append_some {c Γ : Ctx} {x : String} {e : Entry} (h : c.find x = some e) :
    (c ++ Γ).find x = some e := by
  rw [find_append, h]

theorem find_append_none {c Γ : Ctx} {x : String} (h : c.find x = none) :
    (c ++ Γ).find x = Γ.find x := by
  rw [find_append, h]

/-- An expression that names a capability the prefix does not bind finds it in `B`, else in `c`. -/
theorem find_om {B' B : Ctx} (hB : BOm B' B) (c : Ctx) (x : String) :
    (∃ e, c.find x = some e ∧ (c ++ B).find x = some e ∧ (c ++ B').find x = some e) ∨
      (c.find x = none ∧ (((c ++ B).find x = none ∧ (c ++ B').find x = none) ∨
        ((c ++ B).find x = some .other ∧ (c ++ B').find x = some .other) ∨
        (∃ s keep fin, (c ++ B).find x = some (.cap s) ∧
          (c ++ B').find x = some (.cap (sigOm s keep fin)) ∧ AbOf (sigOm s keep fin) s ∧
          FinOK s fin) ∨
        ∃ i keep fin, (c ++ B).find x = some (.inst i) ∧
          (c ++ B').find x = some (.inst { i with sig := sigOm i.sig keep fin }) ∧
          AbOf (sigOm i.sig keep fin) i.sig ∧ FinOK i.sig fin)) := by
  cases hc : c.find x with
  | some e => exact .inl ⟨e, rfl, find_append_some hc, find_append_some hc⟩
  | none =>
    rw [find_append_none hc, find_append_none hc]
    exact .inr ⟨rfl, BOm.find hB x⟩

/-- `B` and `B'` are invisible to the edits `chk` makes. -/
theorem disown_caps : ∀ {B : Ctx}, CapsOnly B → ∀ x, B.disown x = B
  | [], _, _ => rfl
  | (y, e) :: B, h, x => by
    have ih := disown_caps (fun z hz => h z (List.mem_cons_of_mem _ hz)) x
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.disown]
      split
      · rfl
      · rw [ih]

theorem disown_append {B : Ctx} (hB : CapsOnly B) (x : String) :
    ∀ c : Ctx, (c ++ B).disown x = c.disown x ++ B
  | [] => by simp [Ctx.disown, disown_caps hB]
  | (y, e) :: c => by
    simp only [List.cons_append, Ctx.disown]
    split
    · rfl
    · rw [disown_append hB x c]; rfl

theorem reown_caps : ∀ {B : Ctx}, CapsOnly B → ∀ x, B.reown x = B
  | [], _, _ => rfl
  | (y, e) :: B, h, x => by
    have ih := reown_caps (fun z hz => h z (List.mem_cons_of_mem _ hz)) x
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.reown]
      split
      · rfl
      · rw [ih]

theorem reown_append {B : Ctx} (hB : CapsOnly B) (x : String) :
    ∀ c : Ctx, (c ++ B).reown x = c.reown x ++ B
  | [] => by simp [Ctx.reown, reown_caps hB]
  | (y, e) :: c => by
    simp only [List.cons_append, Ctx.reown]
    split
    · rfl
    · rw [reown_append hB x c]; rfl

theorem hold_caps : ∀ {B : Ctx}, CapsOnly B → ∀ H, B.hold H = B
  | [], _, _ => rfl
  | (y, e) :: B, h, H => by
    have := hold_caps (fun z hz => h z (List.mem_cons_of_mem _ hz)) H
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.hold, List.map_cons] at this ⊢
      rw [this]; split <;> rfl

theorem view_caps : ∀ {B : Ctx}, CapsOnly B → ∀ H, B.view H = B
  | [], _, _ => rfl
  | (y, e) :: B, h, H => by
    have := view_caps (fun z hz => h z (List.mem_cons_of_mem _ hz)) H
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.view, List.map_cons] at this ⊢
      rw [this]; split <;> rfl

theorem hold_append {B : Ctx} (hB : CapsOnly B) (H : List String) (c : Ctx) :
    (c ++ B).hold H = c.hold H ++ B := by
  have := hold_caps hB H
  simp only [Ctx.hold, List.map_append] at this ⊢
  rw [this]

theorem view_append {B : Ctx} (hB : CapsOnly B) (H : List String) (c : Ctx) :
    (c ++ B).view H = c.view H ++ B := by
  have := view_caps hB H
  simp only [Ctx.view, List.map_append] at this ⊢
  rw [this]

theorem restore_caps : ∀ {B : Ctx}, CapsOnly B → Ctx.restore B B = B
  | [], _ => rfl
  | (y, e) :: B, h => by
    have ih := restore_caps (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.restore, Entry.restore]
      rw [ih]

theorem restore_append {B : Ctx} (hB : CapsOnly B) :
    ∀ {a b : Ctx}, a.length = b.length → Ctx.restore (a ++ B) (b ++ B) = Ctx.restore a b ++ B
  | [], [], _ => by simp [Ctx.restore, restore_caps hB]
  | (x, e) :: a, (y, f) :: b, h => by
    simp only [List.cons_append, Ctx.restore]
    rw [restore_append hB (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem join_caps (p : Program) : ∀ {X : Ctx}, CapsOnly X → Ctx.join p X X = some X
  | [], _ => rfl
  | (x, e) :: X, h => by
    have ih := join_caps p (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases h (x, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
      simp [Ctx.join, Entry.join, ih]

theorem join_append (p : Program) {X : Ctx} (hX : CapsOnly X) :
    ∀ {a b : Ctx}, a.length = b.length →
      Ctx.join p (a ++ X) (b ++ X) = (Ctx.join p a b).map (· ++ X)
  | [], [], _ => by simp [Ctx.join, join_caps p hX]
  | (x, e) :: a, (y, f) :: b, h => by
    simp only [List.cons_append, Ctx.join]
    rw [join_append p hX (by simpa using h)]
    split
    · cases e.join p f <;> cases Ctx.join p a b <;> rfl
    · rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem abortFreeTo_caps (p : Program) : ∀ {B : Ctx}, CapsOnly B → ∀ x, Ctx.abortFreeTo p B x = true
  | [], _, _ => rfl
  | (y, e) :: B, h, x => by
    have ih := abortFreeTo_caps p (fun z hz => h z (List.mem_cons_of_mem _ hz)) x
    rcases h (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
    · simp only [Ctx.abortFreeTo, Entry.guarded, Bool.true_and]
      split
      · rfl
      · exact ih

theorem abortFreeTo_append {p : Program} {B' B : Ctx} (hB : BOm B' B) (x : String) :
    ∀ c : Ctx, Ctx.abortFreeTo p (c ++ B') x = Ctx.abortFreeTo p (c ++ B) x
  | [] => by simp [abortFreeTo_caps p hB.caps.1, abortFreeTo_caps p hB.caps.2]
  | (y, e) :: c => by
    simp only [List.cons_append, Ctx.abortFreeTo]
    rw [abortFreeTo_append hB x c]

theorem all_caps_free {p : Program} {B : Ctx} (hB : CapsOnly B) :
    (B.all fun x => x.2.guarded p) = true ∧ (B.all fun x => x.2.free p) = true := by
  constructor <;> refine List.all_eq_true.mpr fun x hx => ?_ <;>
    rcases hB x hx with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp [hs, Entry.guarded, Entry.free]

theorem abortFree_append {p : Program} {B' B : Ctx} (hB : BOm B' B) (c : Ctx) :
    (c ++ B').abortFree p = (c ++ B).abortFree p := by
  simp only [Ctx.abortFree, List.all_append, (all_caps_free (p := p) hB.caps.1).1,
    (all_caps_free (p := p) hB.caps.2).1]

theorem mdFree_append {p : Program} {B' B : Ctx} (hB : BOm B' B) (c : Ctx) :
    (c ++ B').mdFree p = (c ++ B).mdFree p := by
  simp only [Ctx.mdFree, List.all_append, (all_caps_free (p := p) hB.caps.1).2,
    (all_caps_free (p := p) hB.caps.2).2]

theorem gle_caps_eq : ∀ {B Γ : Ctx}, CapsOnly B → KW.Soundness.Ctx.GLe p Γ B → Γ = B
  | [], [], _, _ => rfl
  | (z, f) :: B, (y, e) :: Γ, hB, ⟨h1, h2, h3⟩ => by
    have ih := gle_caps_eq (fun z hz => hB z (List.mem_cons_of_mem _ hz)) h3
    rcases hB (z, f) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs h1 <;> subst hs h1
    · cases e <;> simp only [KW.Soundness.Entry.GLe] at h2
      subst h2; rw [ih]
    · cases e <;> simp only [KW.Soundness.Entry.GLe] at h2
      subst h2; rw [ih]
    · cases e <;> simp only [KW.Soundness.Entry.GLe] at h2 ⊢
      rw [ih]
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id

/-- A context below `c ++ B` is `d ++ B`, `d` below `c`. -/
theorem gle_split {B : Ctx} (hB : CapsOnly B) :
    ∀ {c Γ : Ctx}, KW.Soundness.Ctx.GLe p Γ (c ++ B) → ∃ d, Γ = d ++ B ∧ KW.Soundness.Ctx.GLe p d c
  | [], Γ, h => ⟨[], by simpa using gle_caps_eq hB h, trivial⟩
  | a :: c, Γ, h => by
    cases Γ with
    | nil => exact absurd h id
    | cons x Γ =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨d, rfl, hd⟩ := gle_split hB h3
      exact ⟨x :: d, rfl, h1, h2, hd⟩

theorem gle_cancel {B : Ctx} (hX : CapsOnly B) {K d : Ctx}
    (h : KW.Soundness.Ctx.GLe p (K ++ B) (d ++ B)) : KW.Soundness.Ctx.GLe p K d := by
  obtain ⟨d', hd', hg⟩ := gle_split hX h
  rw [List.append_cancel_right hd']; exact hg

theorem gle_find_none : ∀ {Γ Δ : Ctx}, KW.Soundness.Ctx.GLe p Γ Δ → ∀ x, (Γ.find x = none ↔ Δ.find x = none)
  | [], [], _, _ => Iff.rfl
  | (y, a) :: Γ, (z, b) :: Δ, ⟨h1, h2, h3⟩, x => by
    subst h1
    simp only [Ctx.find]
    split
    · simp
    · exact gle_find_none h3 x
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-! ## What an expression consults of its capabilities -/

/-- What an expression consults of a capability by name: an op, whose aborting kind (if it has
one) a narrowed signature must keep. -/
abbrev Use := String × String

/-- The ops a call consults of each capability argument: the aborting ops of the callee's bounds,
those it is checked at and those it takes abort points by (`callArrs`, and `sat` at both). -/
def callUses (p : Program) (C : Cert) (f : String) (caps : List String) : List Use :=
  match findFn p f with
  | some fd => (caps.zip (fnSigs p C fd) ++ caps.zip (fnCalls p C fd)).flatMap fun x =>
      (x.2.kinds.filter fun y => kindAb y.2).map fun y => (x.1, y.1)
  | none => []

/-- What a `with` consults of the capabilities it supplies: at index `j`, the ops `N hn j` the
handler's clauses and `finally` consult there. -/
def withUses (N : String → Nat → List String) (hn : String) (caps : List String) : List Use :=
  caps.zipIdx.flatMap fun x => (N hn x.2).map fun o => (x.1, o)

mutual
/-- The (capability name, op) pairs an expression consults, its names free. -/
def uses (p : Program) (C : Cert) (N : String → Nat → List String) : Expr → List Use
  | .let_ _ x _ a b => uses p C N a ++ (uses p C N b).filter (·.1 != x)
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => uses p C N a ++ uses p C N b
  | .if_ _ c t e => uses p C N c ++ uses p C N t ++ uses p C N e
  | .event _ e | .abort _ e | .resume _ _ e => uses p C N e
  | .call _ f _ caps args => usesL p C N args ++ callUses p C f caps
  | .perform _ c op args => (c, op) :: usesL p C N args
  | .with_ _ c hn caps args body =>
    usesL p C N args ++ (uses p C N body).filter (·.1 != c) ++ withUses N hn caps
  | .match_ _ none e pats bodies => uses p C N e ++ usesArms p C N pats bodies
  | .match_ _ (some _) _ pats bodies => usesArms p C N pats bodies
  | .assign _ _ e => uses p C N e
  | .variant _ _ _ args => usesL p C N args
  | .fieldLit _ _ _ args => usesL p C N args
  | .new _ _ lit => uses p C N lit
  | .activate _ _ body => uses p C N body
  | .allocRef _ _ _ e => uses p C N e
  | _ => []
def usesL (p : Program) (C : Cert) (N : String → Nat → List String) : List Expr → List Use
  | [] => []
  | e :: es => uses p C N e ++ usesL p C N es
def usesArms (p : Program) (C : Cert) (N : String → Nat → List String) :
    List Pat → List Expr → List Use
  | pat :: pats, body :: bodies =>
    (uses p C N body).filter (fun u => !(pat.binders.any fun b => b.1 != "_" && b.1 == u.1)) ++
      usesArms p C N pats bodies
  | _, _ => []
end

/-- What an expression does with a capability whose suspending ops matter: performs op `o`
through it, passes it to a call of `f` at index `j`, supplies it to a `with` of handler `hn` at
index `j`. -/
inductive SK where
  | op (o : String)
  | call (f : String) (j : Nat)
  | with_ (hn : String) (j : Nat)

abbrev SUse := String × SK

mutual
/-- What an expression does with its capabilities, by name, its names free (shaped as `uses`). -/
def suses : Expr → List SUse
  | .let_ _ x _ a b => suses a ++ (suses b).filter (·.1 != x)
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => suses a ++ suses b
  | .if_ _ c t e => suses c ++ suses t ++ suses e
  | .event _ e | .abort _ e | .resume _ _ e => suses e
  | .call _ f _ caps args => susesL args ++ caps.zipIdx.map fun x => (x.1, .call f x.2)
  | .perform _ c op args => (c, .op op) :: susesL args
  | .with_ _ c hn caps args body =>
    susesL args ++ (suses body).filter (·.1 != c) ++ caps.zipIdx.map fun x => (x.1, .with_ hn x.2)
  | .match_ _ none e pats bodies => suses e ++ susesArms pats bodies
  | .match_ _ (some _) _ pats bodies => susesArms pats bodies
  | .assign _ _ e => suses e
  | .variant _ _ _ args => susesL args
  | .fieldLit _ _ _ args => susesL args
  | .new _ _ lit => suses lit
  | .activate _ _ body => suses body
  | .allocRef _ _ _ e => suses e
  | _ => []
def susesL : List Expr → List SUse
  | [] => []
  | e :: es => suses e ++ susesL es
def susesArms : List Pat → List Expr → List SUse
  | pat :: pats, body :: bodies =>
    (suses body).filter (fun u => !(pat.binders.any fun b => b.1 != "_" && b.1 == u.1)) ++
      susesArms pats bodies
  | _, _ => []
end

/-- `B'` serves what the expression does with a capability (or an instance, decision 2483) as `B`
does, where its suspending ops matter: `NS` says which ops each use may pause through (a perform,
its op; a call, those the callee's bound there lets suspend; a `with`, those its handler pauses
through at the index), and a `linear` one of them is kept. -/
def SUseOK (NS : SK → String → Prop) (B' B : Ctx) (u : SUse) : Prop :=
  ∀ s s', capSig (B.find u.1) = some s → capSig (B'.find u.1) = some s' →
    ∀ o k, NS u.2 o → s.kinds.lookup o = some k → kindS k = true → kindAb k = false →
      s'.kinds.lookup o = some k

/-- What `NS` must say of a perform and of a call: the op; every op the callee's bound there lets
suspend. The bounds a call takes abort points by list no op those the body is checked at do not. -/
def FnNS (p : Program) (C : Cert) (NS : SK → String → Prop) : Prop :=
  (∀ o, NS (.op o) o) ∧ ∀ f fd, findFn p f = some fd →
    (∀ (i : Nat) b, (fnSigs p C fd)[i]? = some b → ∀ o kb, b.kinds.lookup o = some kb →
      kindS kb = true → NS (.call f i) o) ∧
    ∀ (i : Nat) b, (fnCalls p C fd)[i]? = some b → ∃ b', (fnSigs p C fd)[i]? = some b' ∧
      b.effect = b'.effect ∧ ∀ x ∈ b.kinds, x ∈ b'.kinds

theorem sigOm_true (s : Sig) : sigOm s (fun _ => true) (fun _ => false) = s := by
  cases s; simp [sigOm]

theorem sigOm_sigOm (s : Sig) (k1 k2 : String → Bool) (f1 f2 : String → Bool) :
    sigOm (sigOm s k1 f1) k2 f2 = sigOm s (fun o => k1 o && k2 o) (fun o => f1 o || f2 o) := by
  obtain ⟨e, ks⟩ := s
  simp only [sigOm, List.filter_filter, Sig.mk.injEq, true_and]
  refine List.filter_congr fun x _ => ?_
  cases kindAb x.2 <;> cases k1 x.1 <;> cases k2 x.1 <;> cases f1 x.1 <;> cases f2 x.1 <;> rfl

theorem AbOf.refl (s : Sig) : AbOf s s := fun _ _ h _ => h

theorem AbOf.trans {s2 s1 s0 : Sig} (h21 : AbOf s2 s1) (h10 : AbOf s1 s0) : AbOf s2 s0 :=
  fun o ks h ha => h10 o ks (h21 o ks h ha) ha

theorem lookup_ne_none {α : Type} {op : String} {k : α} :
    ∀ {l : List (String × α)}, (op, k) ∈ l → l.lookup op ≠ none
  | (z, _) :: l, h => by
    simp only [List.lookup]
    split
    · simp
    · rename_i hne
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hne
      · exact lookup_ne_none h

theorem lookup_filter_all {α : Type} {P : String × α → Bool} {op : String}
    (hP : ∀ k, P (op, k) = true) : ∀ (l : List (String × α)), (l.filter P).lookup op = l.lookup op
  | [] => rfl
  | (a, b) :: l => by
    by_cases ha : op = a
    · subst ha
      simp [List.filter, hP b, List.lookup]
    · have hne : (op == a) = false := by simpa using ha
      simp only [List.filter]
      split
      · simp only [List.lookup, hne]; exact lookup_filter_all hP l
      · simp only [List.lookup, hne]; exact lookup_filter_all hP l

/-- An op `sigOm` lists at an aborting kind it leaves out no entry of. -/
theorem sigOm_abKey {s : Sig} {keep : String → Bool} {fin : String → Bool} {y : String × Kind}
    (hy : y ∈ (sigOm s keep fin).kinds) (hab : kindAb y.2 = true) :
    keep y.1 = true ∧ fin y.1 = false := by
  simp only [sigOm, List.mem_filter] at hy
  simpa [hab] using hy.2

/-- An op `sigOm` lists at an aborting kind it serves as the original does. -/
theorem sigOm_abLookup {s : Sig} {keep : String → Bool} {fin : String → Bool} {y : String × Kind}
    (hy : y ∈ (sigOm s keep fin).kinds) (hab : kindAb y.2 = true) :
    (sigOm s keep fin).kinds.lookup y.1 = s.kinds.lookup y.1 := by
  obtain ⟨hk, hf⟩ := sigOm_abKey hy hab
  unfold sigOm
  exact lookup_filter_all (fun k => by simp [hk, hf]) s.kinds

/-- An aborting lookup of `sigOm` is the original's. -/
theorem sigOm_abOf (s : Sig) (keep : String → Bool) (fin : String → Bool) :
    AbOf (sigOm s keep fin) s := fun _ _ h hab => by
  rw [← h]; exact (sigOm_abLookup (lookup_mem h) hab).symm

/-- A non-aborting lookup `sigOm` keeps: a `linear` one where it is said to, any other always. -/
theorem sigOm_lookup_nab {s : Sig} {keep : String → Bool} {fin : String → Bool} {o : String} {ks : Kind}
    (h : s.kinds.lookup o = some ks) (ha : kindAb ks = false) (hf : FinOK s fin)
    (hk : kindS ks = true → (sigOm s keep fin).kinds.lookup o = some ks) :
    (sigOm s keep fin).kinds.lookup o = some ks := by
  cases hs : kindS ks
  · have : fin o = false := by
      cases hfo : fin o
      · rfl
      · rcases hf o ks h hfo with h' | h'
        · rw [hs] at h'; cases h'
        · rw [ha] at h'; cases h'
    exact lookup_filter_of h (by simp [ha, this])
  · exact hk hs

/-- `B'` serves the op at the aborting kind `B` serves it at, if any (through a capability or an
instance, decision 2483). -/
def UseOK (B' B : Ctx) (u : Use) : Prop :=
  ∀ s s', capSig (B.find u.1) = some s → capSig (B'.find u.1) = some s' →
    ∀ ks, s.kinds.lookup u.2 = some ks → kindAb ks = true → s'.kinds.lookup u.2 = some ks

/-- `s'` is `s` without some aborting and some suspending ops, its aborting lookups `s`'s. -/
def NarrowSig (s' s : Sig) : Prop :=
  (∃ keep fin, s' = sigOm s keep fin ∧ FinOK s fin) ∧ AbOf s' s

theorem NarrowSig.refl (s : Sig) : NarrowSig s s :=
  ⟨⟨fun _ => true, fun _ => false, (sigOm_true s).symm, fun _ _ _ h => nomatch h⟩, AbOf.refl s⟩

/-- `s` lists `o` at an aborting kind. -/
def abIn (s : Sig) (o : String) : Bool := s.kinds.any fun y => y.1 == o && kindAb y.2

/-- Capability `j` of `sigs` lists `o` at an aborting kind. -/
def abAt (sigs : List Sig) (j : Nat) (o : String) : Bool := (sigs[j]?).any (abIn · o)

/-- What `NS` says of performs and calls (`FnNS`), and what the certificate gives a `with` whose
capabilities lose aborting ops its clauses and `finally` do not consult there (`N`), and no
`linear` op the handler pauses through there (`NS`): a pair of the same type, its escapes those by ops the narrowed signatures still list at
aborting kinds, `finally` aborting only if one is left, and (W₄) the same op results, loan pairs
and modes. -/
def PairOm (p : Program) (C : Cert) (N : String → Nat → List String) (NS : SK → String → Prop)
    (U : Sig → Prop) : Prop :=
  FnNS p C NS ∧ ∀ hn sigs sigs' ce, findCert C hn sigs = some ce →
    sigs'.length = sigs.length →
    (∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → NarrowSig s' s) →
    (∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → ∀ o k, NS (.with_ hn j) o →
      s.kinds.lookup o = some k → kindS k = true → kindAb k = false → s'.kinds.lookup o = some k) →
    (∀ s ∈ sigs', U s) →
    (∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → ∀ o ∈ N hn j, ∀ ks,
      s.kinds.lookup o = some ks → kindAb ks = true → s'.kinds.lookup o = some ks) →
    ∃ ce', findCert C hn sigs' = some ce' ∧ ce'.wty = ce.wty ∧
      ce'.escs = ce.escs.filter (fun x => abAt sigs' x.2.1 x.2.2) ∧
      ce'.finEscs = ce.finEscs.filter (fun x => abAt sigs' x.1 x.2) ∧
      ce'.finAb = (ce.finAb && !ce'.finEscs.isEmpty) ∧ ce'.results = ce.results ∧
      ce'.loans = ce.loans ∧ ce'.modes = ce.modes

/-- A context on `B`, moved onto `B'`. -/
def sw (B' B Γ : Ctx) : Ctx := Γ.take (Γ.length - B.length) ++ B'

/-- The ops of an abort point through `x` that `Γ` still lists: those its capability's (or
instance's) signature lists at aborting kinds. -/
def opsIn (Γ : Ctx) (x : String) (ops : List String) : List String :=
  match KW.Soundness.Ctx.capSig Γ x with
  | some s => ops.filter (abIn s)
  | none => ops

/-- An abort point moved onto `B'`: by the ops its capability there still lists. -/
def swA (B' B : Ctx) (r : Arr) : Arr :=
  { r with ctx := sw B' B r.ctx, ops := opsIn (sw B' B r.ctx) r.cap r.ops }

/-- An abort point moved onto `B'`, unless that leaves it none of its ops. -/
def swR (B' B : Ctx) (r : Arr) : Option Arr :=
  if r.ops.isEmpty || !(swA B' B r).ops.isEmpty then some (swA B' B r) else none

def swO (B' B : Ctx) (o : Out) : Out := ⟨o.ty, sw B' B o.ctx, o.arr.filterMap (swR B' B), o.os⟩

theorem sw_app (B' B d : Ctx) : sw B' B (d ++ B) = d ++ B' := by
  simp [sw]

/-- A prefix with the names of `c` that binds no capability `c` does not. -/
def PreLe (d c : Ctx) : Prop :=
  (∀ x, d.find x = none ↔ c.find x = none) ∧ ∀ x s, capSig (d.find x) = some s → capSig (c.find x) = some s

theorem PreLe.of_gle {d c : Ctx} (h : KW.Soundness.Ctx.GLe p d c) : PreLe d c :=
  ⟨gle_find_none h, fun _ _ hf => capSig_gle h hf⟩

theorem find_hold (H : List String) (x : String) : ∀ c : Ctx,
    (c.hold H).find x = (c.find x).map fun e => if H.contains x then e.hold else e
  | [] => rfl
  | (y, e) :: c => by
    have := find_hold H x c
    simp only [Ctx.hold, List.map_cons, Ctx.find] at this ⊢
    by_cases hy : y = x
    · subst hy; simp
    · have : (y == x) = false := by simpa using hy
      simp_all

theorem PreLe.hold (H : List String) (c : Ctx) : PreLe (c.hold H) c := by
  refine ⟨fun x => ?_, fun x s h => ?_⟩
  · rw [find_hold]; cases c.find x <;> simp
  · rw [find_hold] at h
    cases hc : c.find x with
    | none => rw [hc] at h; cases h
    | some e =>
      rw [hc] at h
      simp only [Option.map_some] at h
      split at h
      · cases e with
        | loc t o => cases o <;> simp [Entry.hold, capSig] at h
        | ref r => simp [Entry.hold, capSig] at h
        | _ => simpa only [Entry.hold] using h
      · exact h

theorem PreLe.cons {d c : Ctx} (h : PreLe d c) (x : String) (e : Entry) :
    PreLe ((x, e) :: d) ((x, e) :: c) := by
  refine ⟨fun y => ?_, fun y s hf => ?_⟩
  · simp only [Ctx.find]; split
    · simp
    · exact h.1 y
  · simp only [Ctx.find] at hf ⊢; split at hf
    · simp_all
    · simp_all [h.2 y s hf]

section
variable {B' B : Ctx} {U : Sig → Prop}

theorem ub_mono {β : Type} {P : String × β → Prop} {d c : Ctx} (hd : PreLe d c) {L : List (String × β)}
    (h : ∀ u ∈ L, c.find u.1 = none → P u) : ∀ u ∈ L, d.find u.1 = none → P u :=
  fun u hu hn => h u hu ((hd.1 u.1).mp hn)

theorem ub_sub {β : Type} {P : String × β → Prop} {c : Ctx} {L M : List (String × β)}
    (hs : ∀ u ∈ M, u ∈ L) (h : ∀ u ∈ L, c.find u.1 = none → P u) : ∀ u ∈ M, c.find u.1 = none → P u :=
  fun u hu => h u (hs u hu)

/-- Under a binding: a name the binding shadows was not free. -/
theorem ub_cons {β : Type} {P : String × β → Prop} {d : Ctx} {L : List (String × β)}
    (h : ∀ u ∈ L, d.find u.1 = none → P u)
    (y : String) (e : Entry) : ∀ u ∈ L, Ctx.find ((y, e) :: d) u.1 = none → P u := by
  intro u hu hn
  simp only [Ctx.find] at hn
  split at hn
  · cases hn
  · exact h u hu hn

/-- Under a binding of `y`: the uses of a body, `y`'s filtered out, from the enclosing ones. -/
theorem ub_filter {β : Type} {P : String × β → Prop} {d c : Ctx} (hd : PreLe d c) {L M : List (String × β)}
    (y : String) (e : Entry) (hs : ∀ u ∈ M, u.1 ≠ y → u ∈ L) (h : ∀ u ∈ L, c.find u.1 = none → P u) :
    ∀ u ∈ M, Ctx.find ((y, e) :: d) u.1 = none → P u := by
  intro u hu hn
  simp only [Ctx.find] at hn
  split at hn
  · cases hn
  · rename_i hy
    exact h u (hs u hu fun e => hy (by simp [e])) ((hd.1 u.1).mp hn)

theorem hu_mono {d c : Ctx} (hd : PreLe d c)
    (h : ∀ x s', capSig ((c ++ B').find x) = some s' → U s') :
    ∀ x s', capSig ((d ++ B').find x) = some s' → U s' := by
  intro x s' hf
  rw [find_append] at hf
  cases hdx : d.find x with
  | some e =>
    rw [hdx] at hf
    have hc := hd.2 x s' (by rw [hdx]; exact hf)
    obtain ⟨e', he', hs⟩ := capSig_some hc
    exact h x s' (by rw [find_append_some he']; exact hs)
  | none =>
    rw [hdx] at hf
    exact h x s' (by rw [find_append_none ((hd.1 x).mp hdx)]; exact hf)

theorem hu_cons {c : Ctx} (h : ∀ x s', capSig ((c ++ B').find x) = some s' → U s')
    (y : String) {e : Entry} (he : ∀ s, capSig (some e) = some s → U s) :
    ∀ x s', capSig (Ctx.find (((y, e) :: c) ++ B') x) = some s' → U s' := by
  intro x s' hf
  simp only [List.cons_append, Ctx.find] at hf
  split at hf
  · exact he s' hf
  · exact h x s' hf

theorem find_noncap (hB : BOm B' B) {c : Ctx} {x : String} {e : Entry}
    (h : (c ++ B).find x = some e) (he : ∀ s, capSig (some e) ≠ some s) :
    (c ++ B').find x = some e := by
  rcases find_om hB c x with ⟨e', -, h1, h2⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨s, keep, fin, h1, -⟩ |
    ⟨i, keep, fin, h1, -⟩⟩
  · rw [h1] at h; cases h; exact h2
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h; exact h2
  · rw [h1] at h; cases h; exact absurd rfl (he s)
  · rw [h1] at h; cases h; exact absurd rfl (he i.sig)

theorem find_none_om (hB : BOm B' B) {c : Ctx} {x : String} (h : (c ++ B).find x = none) :
    (c ++ B').find x = none := by
  rcases find_om hB c x with ⟨e', -, h1, -⟩ | ⟨-, ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨s, keep, fin, h1, -⟩ |
    ⟨i, keep, fin, h1, -⟩⟩
  · rw [h1] at h; cases h
  · exact h2
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h

/-- A capability the expression names: in the prefix the same, else in `B'` with fewer ops. -/
theorem find_cap_om (hB : BOm B' B) {c : Ctx} {x : String} {s : Sig}
    (h : (c ++ B).find x = some (.cap s)) :
    ∃ s', (c ++ B').find x = some (.cap s') ∧ s'.effect = s.effect ∧ NarrowSig s' s ∧
      (c.find x = none → B.find x = some (.cap s) ∧ B'.find x = some (.cap s')) ∧
      (c.find x ≠ none → s' = s) := by
  rcases find_om hB c x with ⟨e', hc, h1, h2⟩ | ⟨hc, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨s0, keep, fin, h1, h2, ha, hk⟩ |
    ⟨i, keep, fin, h1, -⟩⟩
  · rw [h1] at h; cases h
    refine ⟨s, h2, rfl, NarrowSig.refl s, fun h => ?_, fun _ => rfl⟩
    rw [hc] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
    refine ⟨sigOm s keep fin, h2, rfl, ⟨⟨keep, fin, rfl, hk⟩, ha⟩, fun _ => ?_, fun h => absurd hc h⟩
    rw [find_append_none hc] at h1 h2
    exact ⟨h1, h2⟩
  · rw [h1] at h; cases h

/-- An instance the expression names: in the prefix the same, else in `B'` the same instance with
fewer ops (decision 2483). -/
theorem find_inst_om (hB : BOm B' B) {c : Ctx} {x : String} {i : InstE}
    (h : (c ++ B).find x = some (.inst i)) :
    ∃ s', (c ++ B').find x = some (.inst { i with sig := s' }) ∧ s'.effect = i.sig.effect ∧
      NarrowSig s' i.sig ∧
      (c.find x = none → B.find x = some (.inst i) ∧ B'.find x = some (.inst { i with sig := s' })) ∧
      (c.find x ≠ none → s' = i.sig) := by
  rcases find_om hB c x with ⟨e', hc, h1, h2⟩ | ⟨hc, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨s0, keep, fin, h1, -⟩ |
    ⟨i0, keep, fin, h1, h2, ha, hk⟩⟩
  · rw [h1] at h; cases h
    refine ⟨i.sig, h2, rfl, NarrowSig.refl _, fun h => ?_, fun _ => rfl⟩
    rw [hc] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h
    refine ⟨sigOm i.sig keep fin, h2, rfl, ⟨⟨keep, fin, rfl, hk⟩, ha⟩, fun _ => ?_, fun h => absurd hc h⟩
    rw [find_append_none hc] at h1 h2
    exact ⟨h1, h2⟩

theorem lookup_filter_none {α : Type} {P : String × α → Bool} {op : String} :
    ∀ {l : List (String × α)}, l.lookup op = none → (l.filter P).lookup op = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    have hne : (op == a) = false := by
      cases he : (op == a)
      · rfl
      · simp [List.lookup, he] at h
    simp only [List.lookup, hne] at h
    simp only [List.filter]
    split
    · simp only [List.lookup, hne]; exact lookup_filter_none h
    · exact lookup_filter_none h

/-- A performed op through what `B` binds at `s` and `B'` at the narrowed `s'`: `B'` serves it as
`B` does (an aborting one by `UseOK`, a `linear` one by `SUseOK`, any other always; decision 2483:
a capability or an instance alike). -/
theorem use_lookup_sig {NS : SK → String → Prop} {x op : String} (hop : NS (.op op) op) {s s' : Sig}
    (hu : UseOK B' B (x, op)) (hsu : SUseOK NS B' B (x, .op op))
    (hb : capSig (B.find x) = some s) (hb' : capSig (B'.find x) = some s') (hn : NarrowSig s' s) :
    s'.kinds.lookup op = s.kinds.lookup op := by
  obtain ⟨⟨keep, fin, rfl, hfo⟩, -⟩ := hn
  cases hl : s.kinds.lookup op with
  | none => exact lookup_filter_none hl
  | some k =>
    cases hab : kindAb k
    · exact sigOm_lookup_nab hl hab hfo fun hS => hsu s _ hb hb' op k hop hl hS hab
    · exact hu s _ hb hb' k hl hab

/-- A performed op: `B'` serves it as `B` does (an aborting one by `UseOK`, a `linear` one by
`SUseOK`, any other always). -/
theorem use_lookup {NS : SK → String → Prop} (hop : ∀ o, NS (.op o) o) (hB : BOm B' B) {c : Ctx}
    {x op : String} {s : Sig}
    (hu : c.find x = none → UseOK B' B (x, op)) (hsu : c.find x = none → SUseOK NS B' B (x, .op op))
    (h : (c ++ B).find x = some (.cap s)) :
    ∃ s', (c ++ B').find x = some (.cap s') ∧ s'.effect = s.effect ∧
      s'.kinds.lookup op = s.kinds.lookup op ∧ NarrowSig s' s := by
  obtain ⟨s', h1, h2, hn, h3, h4⟩ := find_cap_om hB h
  refine ⟨s', h1, h2, ?_, hn⟩
  by_cases hc : c.find x = none
  · obtain ⟨hb, hb'⟩ := h3 hc
    exact use_lookup_sig (hop op) (hu hc) (hsu hc) (by rw [hb]; rfl) (by rw [hb']; rfl) hn
  · rw [h4 hc]

/-- A perform through an instance: `B'` serves the op as `B` does (decision 2483). -/
theorem use_lookup_inst {NS : SK → String → Prop} (hop : ∀ o, NS (.op o) o) (hB : BOm B' B) {c : Ctx} {x op : String}
    {i : InstE} (hu : c.find x = none → UseOK B' B (x, op))
    (hsu : c.find x = none → SUseOK NS B' B (x, .op op)) (h : (c ++ B).find x = some (.inst i)) :
    ∃ s', (c ++ B').find x = some (.inst { i with sig := s' }) ∧ s'.effect = i.sig.effect ∧
      s'.kinds.lookup op = i.sig.kinds.lookup op ∧ NarrowSig s' i.sig := by
  obtain ⟨s', h1, h2, hn, h3, h4⟩ := find_inst_om hB h
  refine ⟨s', h1, h2, ?_, hn⟩
  by_cases hc : c.find x = none
  · obtain ⟨hb, hb'⟩ := h3 hc
    exact use_lookup_sig (hop op) (hu hc) (hsu hc) (by rw [hb]; rfl) (by rw [hb']; rfl) hn
  · rw [h4 hc]

/-! ## Shapes: every context `chk` passes through is a prefix on `B` -/

/-- A context on `B` whose prefix is below `c`. -/
def Sh (p : Program) (B c Γ : Ctx) : Prop := ∃ d, Γ = d ++ B ∧ KW.Soundness.Ctx.GLe p d c

theorem chk_sh {p : Program} {C : Cert} (hB : CapsOnly B) {c : Ctx} {e : Expr} {o : Out}
    (h : chk p C (c ++ B) e = some o) : Sh p B c o.ctx ∧ ∀ r ∈ o.arr, Sh p B c r.ctx := by
  obtain ⟨h1, h2⟩ := KW.Soundness.chk_gle' e h
  exact ⟨gle_split hB h1, fun r hr => gle_split hB (h2 r hr)⟩

theorem chkArgs_sh {p : Program} {C : Cert} (hB : CapsOnly B) {c : Ctx} {es : List Expr}
    {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node}
    (h : chkArgs p C (c ++ B) done ts es = some r) :
    Sh p B c r.1 ∧ ∀ a ∈ r.2.1, Sh p B c a.ctx := by
  obtain ⟨h1, h2⟩ := KW.Soundness.chkArgs_gle' es h
  exact ⟨gle_split hB h1, fun a ha => gle_split hB (h2 a ha)⟩

theorem Sh.cons {c : Ctx} {a : String × Entry} {Γ : Ctx} (h : Sh p B (a :: c) Γ) :
    ∃ a' d, Γ = (a' :: d) ++ B ∧ KW.Soundness.Ctx.GLe p d c := by
  obtain ⟨d, rfl, hd⟩ := h
  cases d with
  | nil => exact absurd hd id
  | cons a' d => exact ⟨a', d, rfl, hd.2.2⟩

theorem sw_cons (B' B : Ctx) (a : String × Entry) (d : Ctx) :
    sw B' B ((a :: d) ++ B) = a :: sw B' B (d ++ B) := by
  rw [sw_app, sw_app]; rfl

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons_self ..),
      filterMap_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem any_congr_mem {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a (List.mem_cons_self ..),
      any_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

@[simp] theorem swA_cap (r : Arr) : (swA B' B r).cap = r.cap := rfl
@[simp] theorem swA_val (r : Arr) : (swA B' B r).val = r.val := rfl
@[simp] theorem swA_ctx (r : Arr) : (swA B' B r).ctx = sw B' B r.ctx := rfl

theorem gle_app : ∀ {d c : Ctx} (X : Ctx), KW.Soundness.Ctx.GLe p d c →
    KW.Soundness.Ctx.GLe p (d ++ X) (c ++ X)
  | [], [], X, _ => KW.Soundness.Ctx.GLe.refl X
  | (_, _) :: _, (_, _) :: _, X, ⟨h1, h2, h3⟩ => ⟨h1, h2, gle_app X h3⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id

/-- What an abort point's capability is after the move: what the shape of its context gives. -/
theorem sw_capSig {c Γ : Ctx} (h : Sh p B c Γ) (x : String) :
    KW.Soundness.Ctx.capSig (sw B' B Γ) x = KW.Soundness.Ctx.capSig (c ++ B') x := by
  obtain ⟨d, rfl, hd⟩ := h
  rw [sw_app]; exact KW.Soundness.Ctx.GLe.capSig x (gle_app B' hd)

theorem ctx_capSig_eq (Γ : Ctx) (x : String) :
    KW.Soundness.Ctx.capSig Γ x = capSig (Γ.find x) := by
  unfold KW.Soundness.Ctx.capSig capSig
  generalize Γ.find x = o
  cases o with
  | none => rfl
  | some e => cases e <;> rfl

theorem capSig_cons_ne {y x : String} {e : Entry} {Γ : Ctx} (h : y ≠ x) :
    KW.Soundness.Ctx.capSig ((y, e) :: Γ) x = KW.Soundness.Ctx.capSig Γ x := by
  have : (y == x) = false := by simpa using h
  simp only [ctx_capSig_eq, Ctx.find, this, Bool.false_eq_true, ite_false]

theorem capSig_pre_none {P X : Ctx} {x : String} (h : P.find x = none) :
    KW.Soundness.Ctx.capSig (P ++ X) x = KW.Soundness.Ctx.capSig X x := by
  simp only [ctx_capSig_eq, find_append_none h]

theorem find_some_mem : ∀ {Γ : Ctx} {x : String} {e : Entry}, Γ.find x = some e → (x, e) ∈ Γ
  | [], _, _, h => by cases h
  | (y, f) :: Γ, x, e, h => by
    simp only [Ctx.find] at h
    split at h
    · rename_i hy; cases h; simp at hy; subst hy; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_some_mem h)

/-- An abort point out of code checked under a prefix of locals goes through none of them. -/
theorem arrCap_pre {P X : Ctx} {r : Arr} (h : ArrCap (P ++ X) r)
    (hP : ∀ z ∈ P, capSig (some z.2) = none) : r.ops = [] ∨ P.find r.cap = none := by
  rcases h with ⟨-, h⟩ | ⟨-, s, hf, -⟩
  · exact .inl h
  · right
    cases hp : P.find r.cap with
    | none => rfl
    | some e =>
      have he := hP _ (find_some_mem hp)
      rw [find_append_some hp] at hf
      rcases hf with hf | ⟨i, hf, -⟩ <;> cases hf <;> simp [capSig] at he

theorem abIn_of_lookup {s : Sig} {o : String} (h : (s.kinds.lookup o).any kindAb = true) :
    abIn s o = true := by
  cases hl : s.kinds.lookup o with
  | none => rw [hl] at h; cases h
  | some k =>
    rw [hl] at h
    exact List.any_eq_true.mpr ⟨(o, k), lookup_mem hl, by simpa using h⟩

theorem opsIn_nil (Γ : Ctx) (x : String) : opsIn Γ x [] = [] := by
  unfold opsIn; split <;> rfl

theorem opsIn_congr {Γ Γ' : Ctx} {x : String}
    (h : KW.Soundness.Ctx.capSig Γ x = KW.Soundness.Ctx.capSig Γ' x) (ops : List String) :
    opsIn Γ x ops = opsIn Γ' x ops := by
  unfold opsIn; rw [h]

/-- Ops the capability lists at aborting kinds are all kept. -/
theorem opsIn_all {Γ : Ctx} {x : String} {s : Sig} (hs : KW.Soundness.Ctx.capSig Γ x = some s)
    {ops : List String} (h : ∀ o ∈ ops, (s.kinds.lookup o).any kindAb = true) : opsIn Γ x ops = ops := by
  unfold opsIn; rw [hs]
  exact List.filter_eq_self.mpr fun o ho => abIn_of_lookup (h o ho)

theorem opsIn_sub (Γ : Ctx) (x : String) (ops : List String) : ∀ o ∈ opsIn Γ x ops, o ∈ ops := by
  intro o ho
  unfold opsIn at ho
  split at ho
  · exact (List.mem_filter.mp ho).1
  · exact ho

theorem swR_some {r r' : Arr} (h : swR B' B r = some r') :
    r' = swA B' B r ∧ r'.cap = r.cap ∧ r'.val = r.val ∧ r'.ctx = sw B' B r.ctx ∧ ∀ o ∈ r'.ops, o ∈ r.ops := by
  unfold swR at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, opsIn_sub _ _ _⟩
  · cases h

/-- An abort point re-contexted keeps its ops after the move if its capability is the same there. -/
theorem swR_recx {r : Arr} {L : Ctx}
    (h : r.ops = [] ∨ KW.Soundness.Ctx.capSig (sw B' B L) r.cap =
      KW.Soundness.Ctx.capSig (sw B' B r.ctx) r.cap) :
    swR B' B { r with ctx := L } = (swR B' B r).map fun r' => { r' with ctx := sw B' B L } := by
  have ho : opsIn (sw B' B L) r.cap r.ops = opsIn (sw B' B r.ctx) r.cap r.ops := by
    rcases h with h | h
    · rw [h, opsIn_nil, opsIn_nil]
    · exact opsIn_congr h r.ops
  unfold swR swA
  simp only [ho]
  split <;> rfl

theorem filterMap_swR_map {A : List Arr} {f g : Arr → Arr}
    (h : ∀ r ∈ A, swR B' B (f r) = (swR B' B r).map g) :
    (A.map f).filterMap (swR B' B) = (A.filterMap (swR B' B)).map g := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, h r List.mem_cons_self,
      ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')]
    cases swR B' B r <;> rfl

theorem filter_cap_swR (A : List Arr) {P : Arr → Bool}
    (hP : ∀ r r', r'.cap = r.cap → P r' = P r) :
    (A.filterMap (swR B' B)).filter P = (A.filter P).filterMap (swR B' B) := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hs : swR B' B r with
    | none =>
      simp only
      rw [ih]
      split
      · rw [List.filterMap_cons, hs]
      · rfl
    | some r' =>
      have hc := hP r r' (swR_some hs).2.1
      simp only [List.filter_cons, hc]
      rw [ih]
      split
      · rw [List.filterMap_cons, hs]
      · rfl

/-- An abort point through the innermost binding, gone with it: by the same ops after the move. -/
theorem swR_tail {r : Arr} {a : String × Entry} {d : Ctx} (hr : r.ctx = (a :: d) ++ B)
    (hn : r.ops = [] ∨ a.1 ≠ r.cap) : swR B' B r.tail = (swR B' B r).map Arr.tail := by
  obtain ⟨y, e⟩ := a
  have e1 : r.tail = { r with ctx := d ++ B } := by simp [Arr.tail, hr]
  have hsw : sw B' B r.ctx = (y, e) :: (d ++ B') := by rw [hr, sw_cons, sw_app]
  rw [e1, swR_recx (hn.imp id fun hne => by rw [hsw, sw_app]; exact (capSig_cons_ne hne).symm)]
  cases hs : swR B' B r with
  | none => rfl
  | some r' =>
    have := (swR_some hs).2.2.2.1
    simp only [Option.map_some, Arr.tail, this, hsw, sw_app, List.tail_cons]

/-- An abort point leaving the arm's binders, `n` of them: by the same ops after the move. -/
theorem swR_drop {r : Arr} {P d : Ctx} (hr : r.ctx = (P ++ d) ++ B)
    (hn : r.ops = [] ∨ P.find r.cap = none) :
    swR B' B { r with ctx := r.ctx.drop P.length } =
      (swR B' B r).map fun r' => { r' with ctx := r'.ctx.drop P.length } := by
  have e1 : r.ctx.drop P.length = d ++ B := by rw [hr, List.append_assoc, List.drop_left]
  have hsw : sw B' B r.ctx = P ++ (d ++ B') := by rw [hr, sw_app, List.append_assoc]
  rw [e1, swR_recx (hn.imp id fun hne => by
    rw [hsw, sw_app]; exact (capSig_pre_none hne).symm)]
  cases hs : swR B' B r with
  | none => rfl
  | some r' =>
    have := (swR_some hs).2.2.2.1
    simp only [Option.map_some, this, hsw, sw_app, List.drop_left]

theorem find_none_iff : ∀ {Γ : Ctx} {x : String}, Γ.find x = none ↔ x ∉ Γ.map Prod.fst
  | [], _ => by simp [Ctx.find]
  | (y, e) :: Γ, x => by
    simp only [Ctx.find, List.map_cons, List.mem_cons]
    by_cases h : y = x
    · subst h; simp
    · have : (y == x) = false := by simpa using h
      simp only [this, Bool.false_eq_true, ite_false, find_none_iff]
      constructor
      · intro h1 h2
        rcases h2 with h2 | h2
        · exact h h2.symm
        · exact h1 h2
      · intro h1 h2; exact h1 (.inr h2)

/-- An abort point out of an arm's body, which goes through none of its binders `Q`, keeps its
ops when they end. -/
theorem swR_drop_of {Q c0 : Ctx} {r : Arr} (hQ : ∀ z ∈ Q, capSig (some z.2) = none)
    (hr : Sh p B (Q ++ c0) r.ctx) (ha : ArrCap (Q ++ (c0 ++ B)) r) :
    swR B' B { r with ctx := r.ctx.drop Q.length } =
      (swR B' B r).map fun r' => { r' with ctx := r'.ctx.drop Q.length } := by
  obtain ⟨dr, hdr, hgr⟩ := hr
  have hn := KW.Soundness.Ctx.GLe.names hgr
  have hlq : Q.length ≤ dr.length := by
    have := congrArg List.length hn; simp only [List.length_map, List.length_append] at this; omega
  have hl : (dr.take Q.length).length = Q.length := by simp; omega
  have hnames : (dr.take Q.length).map Prod.fst = Q.map Prod.fst := by
    rw [List.map_take, hn, List.map_append, List.take_left' (by simp)]
  have hdr' : r.ctx = (dr.take Q.length ++ dr.drop Q.length) ++ B := by
    rw [List.take_append_drop]; exact hdr
  have := swR_drop (B' := B') hdr' ((arrCap_pre ha hQ).imp id fun h => by
    rw [find_none_iff, hnames]; exact find_none_iff.mp h)
  rw [hl] at this; exact this

/-- The abort points a `with` adds through its handler's capabilities, after the move: by the
ops the narrowed signatures still list at aborting kinds. -/
theorem escArrs_swR {E : Nat → List String} {caps : List String} {L : Ctx} {sigs' : List Sig}
    (hsig : ∀ (j : Nat) y, caps[j]? = some y → ∃ s', sigs'[j]? = some s' ∧
      KW.Soundness.Ctx.capSig (sw B' B L) y = some s') :
    (escArrs E caps L).filterMap (swR B' B) =
      escArrs (fun j => (E j).filter (abAt sigs' j)) caps (sw B' B L) := by
  unfold escArrs
  rw [List.filterMap_filterMap]
  refine filterMap_congr_mem fun j _ => ?_
  cases hc : caps[j]? with
  | none => rfl
  | some y =>
    obtain ⟨s', hs', hcs⟩ := hsig j y hc
    have hf : (E j).filter (abAt sigs' j) = (E j).filter (abIn s') := by
      exact List.filter_congr fun o _ => by simp [abAt, hs']
    dsimp only
    simp only [hf]
    cases he : E j with
    | nil => rfl
    | cons o os =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.bind_some, swR, swA, opsIn,
        hcs, Bool.false_or]
      split <;> simp_all

theorem escOps_filter (escs : List (String × Nat × String)) (P : Nat → String → Bool)
    (ops : List String) (j : Nat) :
    escOps (escs.filter fun x => P x.2.1 x.2.2) ops j = (escOps escs ops j).filter (P j) := by
  induction escs with
  | nil => rfl
  | cons x escs ih =>
    obtain ⟨o, k, o'⟩ := x
    simp only [escOps, List.filter_cons, List.filterMap_cons] at ih ⊢
    by_cases hk : k = j <;> cases hc : ops.contains o <;> cases hp : P k o' <;> simp_all

theorem finOps_filter (fs : List (Nat × String)) (P : Nat → String → Bool) (j : Nat) :
    finOps (fs.filter fun x => P x.1 x.2) j = (finOps fs j).filter (P j) := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    obtain ⟨k, o'⟩ := x
    simp only [finOps, List.filter_cons, List.filterMap_cons] at ih ⊢
    by_cases hk : k = j <;> cases hp : P k o' <;> simp_all

/-- An abort point by ops its capability (after the move) lists at aborting kinds keeps them. -/
theorem swR_point {r : Arr} {s : Sig}
    (hs : KW.Soundness.Ctx.capSig (sw B' B r.ctx) r.cap = some s)
    (h : ∀ o ∈ r.ops, (s.kinds.lookup o).any kindAb = true) :
    swR B' B r = some { r with ctx := sw B' B r.ctx } := by
  unfold swR swA
  rw [opsIn_all hs h]
  simp

/-- An abort point to a `with`'s own capability keeps its ops: its signature lists them. -/
theorem swR_own {c0 : Ctx} {x : String} {e : Entry} {r : Arr} (hr : Sh p B ((x, e) :: c0) r.ctx)
    (ha : ArrCap ((x, e) :: (c0 ++ B)) r) (hx : r.cap = x) :
    swR B' B r = some { r with ctx := sw B' B r.ctx } := by
  have hops : opsIn (sw B' B r.ctx) r.cap r.ops = r.ops := by
    rcases ha with ⟨-, h⟩ | ⟨-, s, hf, -, hall⟩
    · rw [h, opsIn_nil]
    · refine opsIn_all ?_ hall
      rw [sw_capSig hr, List.cons_append]
      subst hx
      simp only [Ctx.find, beq_self_eq_true, ite_true] at hf
      rcases hf with hf | ⟨i, hf, rfl⟩ <;> cases hf <;>
        simp [KW.Soundness.Ctx.capSig, Ctx.find]
  unfold swR swA
  simp only [hops, Bool.or_not_self, ite_true]

theorem all_swR {A : List Arr} {f : Arr → Bool}
    (hf : ∀ r ∈ A, ∀ r', swR B' B r = some r' → f r = true → f r' = true) (h : A.all f = true) :
    (A.filterMap (swR B' B)).all f = true := by
  refine List.all_eq_true.mpr fun r' hr' => ?_
  obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
  exact hf r hr r' hs (List.all_eq_true.mp h r hr)

theorem isEmpty_swR {A : List Arr} (h : A.isEmpty = true) : (A.filterMap (swR B' B)).isEmpty = true := by
  rw [List.isEmpty_iff] at h; subst h; rfl

@[simp] theorem swO_ty (o : Out) : (swO B' B o).ty = o.ty := rfl
@[simp] theorem swO_ctx (o : Out) : (swO B' B o).ctx = sw B' B o.ctx := rfl
@[simp] theorem swO_arr (o : Out) : (swO B' B o).arr = o.arr.filterMap (swR B' B) := rfl
@[simp] theorem swO_os (o : Out) : (swO B' B o).os = o.os := rfl

theorem swO_ab_false {o : Out} (h : o.ab = false) : (swO B' B o).ab = false := by
  simp only [Out.ab, Bool.not_eq_false', swO_arr] at h ⊢
  exact isEmpty_swR h

theorem join_sw {p : Program} (hX : CapsOnly B) (hX' : CapsOnly B') {a b J : Ctx}
    (hl : a.length = b.length) (h : Ctx.join p (a ++ B) (b ++ B) = some J) :
    ∃ j, J = j ++ B ∧ j.length = a.length ∧ Ctx.join p (a ++ B') (b ++ B') = some (j ++ B') := by
  rw [join_append p hX hl] at h
  rw [join_append p hX' hl]
  cases hj : Ctx.join p a b with
  | none => rw [hj] at h; cases h
  | some j =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨j, rfl, ?_, rfl⟩
    have := (KW.Soundness.Ctx.join_le (p := p) hj).1
    exact KW.Soundness.Ctx.GLe.length (KW.Soundness.Ctx.GLe.of_le this)

theorem joinAll_sw {p : Program} (hB : BOm B' B) (n : Nat) :
    ∀ (Ls : List Ctx) (a : Ctx) (J : Ctx), a.length = n → (∀ L ∈ Ls, ∃ d, L = d ++ B ∧ d.length = n) →
      joinAll p (a ++ B) Ls = some J →
      (∃ j, J = j ++ B ∧ j.length = n) ∧ joinAll p (a ++ B') (Ls.map (sw B' B)) = some (sw B' B J)
  | [], a, J, ha, _, h => by
    simp only [joinAll, Option.some.injEq] at h
    subst h
    exact ⟨⟨a, rfl, ha⟩, by simp [joinAll, sw_app]⟩
  | L :: Ls, a, J, ha, hL, h => by
    obtain ⟨d, rfl, hd⟩ := hL L (List.mem_cons_self ..)
    simp only [joinAll] at h
    cases hj : Ctx.join p (a ++ B) (d ++ B) with
    | none => rw [hj] at h; cases h
    | some J1 =>
      rw [hj] at h
      simp only at h
      obtain ⟨j, rfl, hjl, hj'⟩ := join_sw hB.caps.1 hB.caps.2 (ha.trans hd.symm) hj
      obtain ⟨h1, h2⟩ := joinAll_sw hB n Ls j J (hjl.trans ha)
        (fun L' hL' => hL L' (List.mem_cons_of_mem _ hL')) h
      refine ⟨h1, ?_⟩
      rw [List.map_cons, sw_app, joinAll, hj']
      exact h2

theorem restore_sw (hB : BOm B' B) {a b : Ctx} (hl : a.length = b.length) :
    Ctx.restore (a ++ B') (b ++ B') = sw B' B (Ctx.restore (a ++ B) (b ++ B)) := by
  rw [restore_append hB.caps.1 hl, restore_append hB.caps.2 hl, sw_app]

theorem abortFreeTo_sw {p : Program} (hB : BOm B' B) {Γ : Ctx} {d : Ctx} (h : Γ = d ++ B) (x : String) :
    Ctx.abortFreeTo p (sw B' B Γ) x = Ctx.abortFreeTo p Γ x := by
  subst h; rw [sw_app, abortFreeTo_append hB]

theorem abortFree_sw {p : Program} (hB : BOm B' B) {Γ : Ctx} {d : Ctx} (h : Γ = d ++ B) :
    (sw B' B Γ).abortFree p = Γ.abortFree p := by
  subst h; rw [sw_app, abortFree_append hB]

/-- A crossed guard run on each abort record (`guardArrs`, decision 333) commutes with the move
onto `B'`, given that on each record's moved context it does what it did on the record's, the
context it leaves is on `B`, the record's capability lists the same ops after it as before, and
the two contexts bind the same capability names (a `!` guard's record through one ends, decision
800). -/
theorem guardArrs_om {p : Program} (hB : BOm B' B) {run run' : Ctx → Option Out} {Γ Γ' : Ctx}
    (hcn : ∀ x, Γ'.capName x = Γ.capName x) :
    ∀ {A arr : List Arr}, guardArrs run p Γ A = some arr →
    (∀ r ∈ A, ∀ og, run (Ctx.restore r.ctx Γ).prune = some og →
      (∃ d, og.ctx = d ++ B) ∧
      opsIn (sw B' B og.ctx) r.cap r.ops = opsIn (sw B' B r.ctx) r.cap r.ops ∧
      ∀ r1, swR B' B r = some r1 → run' (Ctx.restore r1.ctx Γ').prune = some (swO B' B og)) →
    guardArrs run' p Γ' (A.filterMap (swR B' B)) = some (arr.filterMap (swR B' B))
  | [], arr, h, _ => by simp only [guardArrs, Option.some.injEq] at h; subst h; rfl
  | r :: rs, arr, h, hr => by
    simp only [guardArrs] at h
    split at h
    · rename_i a b ha hb
      cases h
      have ih := guardArrs_om hB hcn hb fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')
      obtain ⟨og, hog, hab, hty, hfree, ha'⟩ := guardArr_eq ha
      obtain ⟨⟨d, hd⟩, hops, hrun⟩ := hr r List.mem_cons_self og hog
      have hnu : ¬(og.ty ≠ .unit ∧ og.ty ≠ .never) := by
        rintro ⟨h1, h2⟩; rcases hty with h | h <;> contradiction
      rw [List.filterMap_cons, List.filterMap_append]
      rcases ha' with ⟨rfl, hnd⟩ | ⟨rfl, hnv, hc⟩
      · have hsw : swR B' B { r with ctx := og.ctx } =
            (swR B' B r).map fun r1 => { r1 with ctx := sw B' B og.ctx } := by
          unfold swR swA
          dsimp only
          rw [hops]
          by_cases hc : (r.ops.isEmpty || !(opsIn (sw B' B r.ctx) r.cap r.ops).isEmpty) = true <;>
            simp [hc]
        rw [List.filterMap_cons, List.filterMap_nil, hsw]
        cases hs : swR B' B r with
        | none => simpa using ih
        | some r1 =>
          obtain ⟨-, hcap, -, -, -⟩ := swR_some hs
          have hga : guardArr run' p Γ' r1 = some [{ r1 with ctx := sw B' B og.ctx }] := by
            simp only [guardArr, hrun r1 hs, swO_ab_false hab, swO_ty, swO_ctx, Bool.false_eq_true,
              ite_false, abortFreeTo_sw hB hd, hcap, hcn]
            rw [ite_eq_right hnu, ite_eq_right (by rintro ⟨h1, h2⟩; rw [hfree h1] at h2; cases h2), ite_eq_right hnd]
          simp only [Option.map_some, guardArrs, hga, ih, List.singleton_append]
      · rw [List.filterMap_nil, List.nil_append]
        cases hs : swR B' B r with
        | none => exact ih
        | some r1 =>
          obtain ⟨-, hcap, -, -, -⟩ := swR_some hs
          have hga : guardArr run' p Γ' r1 = some [] := by
            simp only [guardArr, hrun r1 hs, swO_ab_false hab, swO_ty, swO_ctx, Bool.false_eq_true,
              ite_false, abortFreeTo_sw hB hd, hcap, hcn]
            rw [ite_eq_right hnu, ite_eq_right (fun h => h.1 hnv), ite_eq_left ⟨hnv, hc⟩]
          simp only [guardArrs, hga, ih, List.nil_append]
    · cases h

/-- The capabilities a `with` supplies, seen through `B'` (capabilities or instances alike,
decision 2483). -/
theorem capSigs_om (hB : BOm B' B) (c : Ctx) : ∀ (caps : List String) (sigs : List Sig),
    capSigs (c ++ B) caps = some sigs →
    ∃ sigs', capSigs (c ++ B') caps = some sigs' ∧ sigs'.length = sigs.length ∧
      ∀ (j : Nat) s s', sigs[j]? = some s → sigs'[j]? = some s' → ∃ x, caps[j]? = some x ∧
        capSig ((c ++ B').find x) = some s' ∧ NarrowSig s' s ∧
        (c.find x = none → capSig (B.find x) = some s ∧ capSig (B'.find x) = some s') ∧
        (c.find x ≠ none → s' = s)
  | [], sigs, h => by
    simp only [capSigs, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, fun j s s' h => by simp at h⟩
  | x :: xs, sigs, h => by
    simp only [capSigs] at h
    split at h
    · rename_i s ss hx hxs
      cases h
      obtain ⟨s', h1, h2, h3, h4, h5⟩ := find_cap_om hB hx
      obtain ⟨ss', h6, h7, h8⟩ := capSigs_om hB c xs ss hxs
      refine ⟨s' :: ss', by simp [capSigs, h1, h6], by simp [h7], fun j t t' ht ht' => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht ht'
        subst ht ht'
        exact ⟨x, rfl, by rw [h1]; rfl, h3, fun hn => by rw [(h4 hn).1, (h4 hn).2]; exact ⟨rfl, rfl⟩,
          h5⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at ht ht'
        exact h8 j t t' ht ht'
    · rename_i i ss hx hxs
      cases h
      obtain ⟨s', h1, h2, h3, h4, h5⟩ := find_inst_om hB hx
      obtain ⟨ss', h6, h7, h8⟩ := capSigs_om hB c xs ss hxs
      refine ⟨s' :: ss', by simp [capSigs, h1, h6], by simp [h7], fun j t t' ht ht' => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht ht'
        subst ht ht'
        exact ⟨x, rfl, by rw [h1]; rfl, h3, fun hn => by rw [(h4 hn).1, (h4 hn).2]; exact ⟨rfl, rfl⟩,
          h5⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at ht ht'
        exact h8 j t t' ht ht'
    · cases h

/-! ## W₄'s context helpers see `B` and `B'` alike

`B` and `B'` bind the same names to capabilities or alike to `.other`, and no W₄ helper looks
into a capability's signature. -/

theorem BOm.length : ∀ {B' B : Ctx}, BOm B' B → B'.length = B.length
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, _, h⟩ => by simp [BOm.length h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem BOm.names : ∀ {B' B : Ctx}, BOm B' B → B'.map Prod.fst = B.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨hx, _, h⟩ => by simp [hx, BOm.names h]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- `e'` is `e` at another signature: both capabilities, or the same instance but for its
signature (decision 2483). -/
def SigVar (e' e : Entry) : Prop :=
  (∃ s s', e = .cap s ∧ e' = .cap s') ∨ ∃ i s', e = .inst i ∧ e' = .inst { i with sig := s' }

/-- The entries at an index of `B` and `B'`: the same, or one at another signature. -/
theorem BOm.get : ∀ {B' B : Ctx}, BOm B' B → ∀ i : Nat,
    (B'[i]?).map (·.2) = (B[i]?).map (·.2) ∨
      ∃ e e', (B[i]?).map (·.2) = some e ∧ (B'[i]?).map (·.2) = some e' ∧ SigVar e' e
  | [], [], _, _ => .inl rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, he, _⟩, 0 => by
    rcases he with ⟨s, keep, fin, rfl, rfl, -⟩ | ⟨i, keep, fin, rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, .inl ⟨s, _, rfl, rfl⟩⟩
    · exact .inr ⟨_, _, rfl, rfl, .inr ⟨i, _, rfl, rfl⟩⟩
    · exact .inl rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩, i + 1 => by
    simpa using BOm.get h i
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem len_om (hB : BOm B' B) (d : Ctx) : (d ++ B').length = (d ++ B).length := by
  simp [hB.length]

/-- `actOk` reads only reference entries and the length: `BOm`'s sides agree on both. -/
theorem actOk_om (hB : BOm B' B) (d : Ctx) (o : Out) : actOk (d ++ B') o = actOk (d ++ B) o := by
  simp only [actOk, len_om hB d, List.all_append]
  congr 2
  rw [List.all_eq_true.mpr (fun ye hy => ?_), List.all_eq_true.mpr (fun ye hy => ?_)]
  · rcases hB.caps.1 ye hy with ⟨s, hs⟩ | ⟨i, hs⟩ | hs <;> simp [hs]
  · rcases hB.caps.2 ye hy with ⟨s, hs⟩ | ⟨i, hs⟩ | hs <;> simp [hs]

theorem names_om (hB : BOm B' B) (d : Ctx) : (d ++ B').map Prod.fst = (d ++ B).map Prod.fst := by
  simp [hB.names]

theorem findIdx_names : ∀ {l1 l2 : Ctx}, l1.map Prod.fst = l2.map Prod.fst → ∀ x : String,
    l1.findIdx? (·.1 == x) = l2.findIdx? (·.1 == x)
  | [], [], _, _ => rfl
  | a :: l1, b :: l2, h, x => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.findIdx?_cons, h.1, findIdx_names h.2 x]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem lvl_om (hB : BOm B' B) (d : Ctx) : (d ++ B').lvl = (d ++ B).lvl := by
  funext x
  simp only [Ctx.lvl, findIdx_names (names_om hB d) x, len_om hB d]

theorem ent_om (hB : BOm B' B) (d : Ctx) (n : Nat) :
    (d ++ B').ent n = (d ++ B).ent n ∨
      ∃ e e', (d ++ B).ent n = some e ∧ (d ++ B').ent n = some e' ∧ SigVar e' e := by
  simp only [Ctx.ent, List.reverse_append]
  by_cases hn : n < B.length
  · have hn1 : n < B.reverse.length := by simpa using hn
    have hn2 : n < B'.reverse.length := by simpa [hB.length] using hn
    rw [List.getElem?_append_left hn1, List.getElem?_append_left hn2,
      List.getElem?_reverse hn, List.getElem?_reverse (by rw [hB.length]; exact hn), hB.length]
    exact BOm.get hB _
  · left
    have hn1 : B.reverse.length ≤ n := by simpa using hn
    have hn2 : B'.reverse.length ≤ n := by simpa [hB.length] using hn
    rw [List.getElem?_append_right hn1, List.getElem?_append_right hn2]
    simp [hB.length]

theorem revName_om (hB : BOm B' B) (d : Ctx) (n : Nat) :
    ((d ++ B').reverse[n]?).map (·.1) = ((d ++ B).reverse[n]?).map (·.1) := by
  have h : (d ++ B').reverse.map Prod.fst = (d ++ B).reverse.map Prod.fst := by
    rw [List.map_reverse, List.map_reverse, names_om hB d]
  have := congrArg (·[n]?) h
  simp only [List.getElem?_map] at this
  exact this

theorem find_rel (hB : BOm B' B) (c : Ctx) (x : String) :
    (c ++ B').find x = (c ++ B).find x ∨
      ∃ e e', (c ++ B).find x = some e ∧ (c ++ B').find x = some e' ∧ SigVar e' e := by
  rcases find_om hB c x with ⟨e, -, h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, keep, fin, h1, h2, -⟩ |
    ⟨i, keep, fin, h1, h2, -⟩⟩
  · left; rw [h1, h2]
  · left; rw [h1, h2]
  · left; rw [h1, h2]
  · right; exact ⟨_, _, h1, h2, .inl ⟨s, _, rfl, rfl⟩⟩
  · right; exact ⟨_, _, h1, h2, .inr ⟨i, _, rfl, rfl⟩⟩

theorem capName_om (hB : BOm B' B) (c : Ctx) (x : String) :
    (c ++ B').capName x = (c ++ B).capName x := by
  unfold Ctx.capName
  rcases find_rel hB c x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem reachF_om (hB : BOm B' B) (d : Ctx) : ∀ (k : Nat) (os : List Node),
    (d ++ B').reachF k os = (d ++ B).reachF k os
  | 0, _ => rfl
  | k + 1, os => by
    simp only [Ctx.reachF]
    congr 1
    congr 1
    funext o
    cases o with
    | loc n =>
      dsimp only
      rcases ent_om hB d n with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
      · rw [h]
        cases (d ++ B).ent n with
        | none => rfl
        | some e => cases e <;> simp only [reachF_om hB d k]
      all_goals rw [h1, h2]
    | _ => rfl

theorem reach_om (hB : BOm B' B) (d : Ctx) : (d ++ B').reach = (d ++ B).reach := by
  funext os
  simp only [Ctx.reach]
  rw [len_om hB d, reachF_om hB d]

theorem nodeOk_om (hB : BOm B' B) (d : Ctx) (p : Program) : (d ++ B').nodeOk p = (d ++ B).nodeOk p := by
  funext o
  cases o with
  | loc n | state n | field n _ =>
    simp only [Ctx.nodeOk]
    rcases ent_om hB d n with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals rw [h1, h2]
  | variant n _ => simp only [Ctx.nodeOk, len_om hB d]
  | _ => rfl

theorem alive_om (hB : BOm B' B) (d : Ctx) (p : Program) : (d ++ B').alive p = (d ++ B).alive p := by
  funext os
  simp only [Ctx.alive, reach_om hB d, nodeOk_om hB d p]

theorem reachesFrom_om (hB : BOm B' B) (d : Ctx) : (d ++ B').reachesFrom = (d ++ B).reachesFrom := by
  funext n os
  simp only [Ctx.reachesFrom, reach_om hB d]

theorem excl_om (hB : BOm B' B) (d : Ctx) (p : Program) : (d ++ B').excl p = (d ++ B).excl p := by
  funext m
  simp only [Ctx.excl]
  rcases ent_om hB d m with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem param_om (hB : BOm B' B) (d : Ctx) : (d ++ B').param = (d ++ B).param := by
  funext m
  simp only [Ctx.param]
  rcases ent_om hB d m with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem keeps_om (hB : BOm B' B) (d : Ctx) : (d ++ B').keeps = (d ++ B).keeps := by
  funext a m
  simp only [Ctx.keeps]
  rcases ent_om hB d a with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem entered_om (hB : BOm B' B) (d : Ctx) : (d ++ B').entered = (d ++ B).entered := by
  funext ls
  simp only [Ctx.entered]
  congr 1
  congr 1
  funext l
  rcases ent_om hB d l with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem mayEnter_om (hB : BOm B' B) (d : Ctx) : (d ++ B').mayEnter = (d ++ B).mayEnter := by
  funext E m
  simp only [Ctx.mayEnter, param_om hB d, keeps_om hB d]

theorem hit_om (hB : BOm B' B) (d : Ctx) (p : Program) : (d ++ B').hit p = (d ++ B).hit p := by
  funext E o
  cases o <;> simp only [Ctx.hit, mayEnter_om hB d, excl_om hB d p]

theorem loanBad_om (hB : BOm B' B) (d : Ctx) (p : Program) :
    (d ++ B').loanBad p = (d ++ B).loanBad p := by
  funext own ls ab
  simp only [Ctx.loanBad, Ctx.lent, entered_om hB d, hit_om hB d p]

theorem modesOk_om (hB : BOm B' B) (d : Ctx) (p : Program) :
    (d ++ B').modesOk p = (d ++ B).modesOk p := by
  funext M ls
  simp only [Ctx.modesOk, excl_om hB d p, entered_om hB d]

theorem handedOk_om (hB : BOm B' B) (d : Ctx) : (d ++ B').handedOk = (d ++ B).handedOk := by
  funext o
  cases o <;> simp only [Ctx.handedOk, lvl_om hB d]

theorem guardSelfOk_om (hB : BOm B' B) (d : Ctx) (H : List String) :
    guardSelfOk (d ++ B') H = guardSelfOk (d ++ B) H := by
  have hc : ∀ X : Ctx, CapsOnly X → ∀ f : String × Entry → Bool, (∀ y s, f (y, .cap s) = true) →
      (∀ y i, f (y, .inst i) = true) → (∀ y, f (y, .other) = true) →
      X.all f = true := fun X hX f hf hi ho => List.all_eq_true.mpr fun ye hye => by
    obtain ⟨y, e⟩ := ye
    rcases hX _ hye with ⟨s, hs⟩ | ⟨i, hs⟩ | hs <;> simp only at hs <;> subst hs
    · exact hf y s
    · exact hi y i
    · exact ho y
  simp only [guardSelfOk, List.all_append]
  rw [hc _ hB.caps.1 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
    hc _ hB.caps.2 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]

theorem reentryOk_omB : ∀ {B' B : Ctx}, BOm B' B → ∀ (p : Program) (E : List Nat),
    B'.reentryOk p E = B.reentryOk p E
  | [], [], _, _, _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨_, he, h⟩, p, E => by
    rcases he with ⟨s, keep, fin, rfl, rfl, -⟩ | ⟨i, keep, fin, rfl, rfl, -⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Ctx.reentryOk] <;> exact reentryOk_omB h p E
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => absurd h id

theorem reentryOk_om (hB : BOm B' B) (d : Ctx) (p : Program) :
    (d ++ B').reentryOk p = (d ++ B).reentryOk p := by
  funext E
  induction d with
  | nil => exact reentryOk_omB hB p E
  | cons ye d ih =>
    obtain ⟨y, e⟩ := ye
    have hl : (d ++ B').length = (d ++ B).length := len_om hB d
    cases e with
    | selfS hn own => cases own <;> simp only [List.cons_append, Ctx.reentryOk, hl, ih]
    | _ => simp only [List.cons_append, Ctx.reentryOk, ih]

theorem guardNames_om (hB : BOm B' B) (d : Ctx) (H : List String) :
    guardNames (d ++ B') H = guardNames (d ++ B) H := by
  unfold guardNames
  congr 1
  congr 1
  funext y
  rcases find_rel hB d y with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
    cases (d ++ B).find y with
    | none => rfl
    | some e =>
      cases e with
      | ref r =>
        simp only [reach_om hB d]
        congr 1
        funext o
        cases o with
        | loc n => dsimp only; exact revName_om hB d n
        | _ => rfl
      | _ => rfl
  all_goals rw [h1, h2]

theorem map_caps_id {X : Ctx} (hX : CapsOnly X) (f : String × Entry → String × Entry)
    (hf : ∀ y s, f (y, .cap s) = (y, .cap s)) (hi : ∀ y i, f (y, .inst i) = (y, .inst i))
    (ho : ∀ y, f (y, .other) = (y, .other)) : X.map f = X := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have ih' := ih (fun z hz => hX z (List.mem_cons_of_mem _ hz))
    obtain ⟨y, e⟩ := a
    rcases hX (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨i, hs⟩ | hs <;> simp only at hs <;> subst hs
    · rw [List.map_cons, hf, ih']
    · rw [List.map_cons, hi, ih']
    · rw [List.map_cons, ho, ih']

theorem killIn_caps (Δ : Ctx) (bad : Node → Bool) : ∀ {X : Ctx}, CapsOnly X → Ctx.killIn Δ bad X = some X
  | [], _ => rfl
  | (x, e) :: X, h => by
    have ih := killIn_caps Δ bad (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases h (x, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
      simp [Ctx.killIn, ih]

theorem killIn_app (Δ : Ctx) (bad : Node → Bool) {X : Ctx} (hX : CapsOnly X) :
    ∀ d : Ctx, Ctx.killIn Δ bad (d ++ X) = (Ctx.killIn Δ bad d).map (· ++ X)
  | [] => by simp [Ctx.killIn, killIn_caps Δ bad hX]
  | (y, e) :: d => by
    cases e with
    | ref r =>
      simp only [List.cons_append, Ctx.killIn, killIn_app Δ bad hX d]
      split
      · split
        · rfl
        · cases Ctx.killIn Δ bad d <;> rfl
      · cases Ctx.killIn Δ bad d <;> rfl
    | _ =>
      simp only [List.cons_append, Ctx.killIn, killIn_app Δ bad hX d]
      cases Ctx.killIn Δ bad d <;> rfl

theorem killIn_congr {Δ1 Δ2 : Ctx} (h : Δ1.reach = Δ2.reach) (bad : Node → Bool) :
    ∀ Γ : Ctx, Ctx.killIn Δ1 bad Γ = Ctx.killIn Δ2 bad Γ
  | [] => rfl
  | (y, e) :: Γ => by
    cases e <;> simp only [Ctx.killIn, h, killIn_congr h bad Γ]

theorem kill_om (hB : BOm B' B) (d : Ctx) (bad : Node → Bool) :
    (d ++ B).kill bad = (Ctx.killIn (d ++ B) bad d).map (· ++ B) ∧
      (d ++ B').kill bad = (Ctx.killIn (d ++ B) bad d).map (· ++ B') := by
  refine ⟨killIn_app _ bad hB.caps.1 d, ?_⟩
  simp only [Ctx.kill]
  rw [killIn_app _ bad hB.caps.2 d, killIn_congr (reach_om hB d) bad d]

/-- What a field write invalidates reads of the context only whether a level is `finally`'s
`self` or a capability, which an omitted signature keeps. -/
theorem writtenFieldBad_om (hB : BOm B' B) (d : Ctx) (n : Nat) (f : String) :
    (d ++ B').writtenFieldBad n f = (d ++ B).writtenFieldBad n f := by
  have hany : ∀ (P : Entry → Bool), (∀ e e', SigVar e' e → P e' = P e) → ∀ k,
      ((d ++ B').ent k).any P = ((d ++ B).ent k).any P := fun P hP k => by
    rcases ent_om hB d k with h | ⟨e, e', h1, h2, hv⟩
    · rw [h]
    · rw [h1, h2]; exact hP e e' hv
  have hv : ∀ (P : Entry → Bool), (∀ s s', P (.cap s') = P (.cap s)) →
      (∀ i s', P (.inst { i with sig := s' }) = P (.inst i)) → ∀ e e', SigVar e' e → P e' = P e :=
    fun P hc hi e e' hv => by
      rcases hv with ⟨s, s', rfl, rfl⟩ | ⟨i, s', rfl, rfl⟩
      · exact hc s s'
      · exact hi i s'
  funext o
  cases o with
  | state m =>
    simp only [Ctx.writtenFieldBad]
    rw [hany Entry.isFinSelf (hv _ (fun _ _ => rfl) fun _ _ => rfl) n,
      hany Entry.isCap (hv _ (fun _ _ => rfl) fun _ _ => rfl) m]
  | variant m g => cases g <;> rfl
  | _ => rfl

theorem killSharedIn_caps (Δ : Ctx) (bad : Node → Bool) :
    ∀ {X : Ctx}, CapsOnly X → Ctx.killSharedIn Δ bad X = some X
  | [], _ => rfl
  | (x, e) :: X, h => by
    have ih := killSharedIn_caps Δ bad (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rcases h (x, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
      simp [Ctx.killSharedIn, ih]

theorem killSharedIn_app (Δ : Ctx) (bad : Node → Bool) {X : Ctx} (hX : CapsOnly X) :
    ∀ d : Ctx, Ctx.killSharedIn Δ bad (d ++ X) = (Ctx.killSharedIn Δ bad d).map (· ++ X)
  | [] => by simp [Ctx.killSharedIn, killSharedIn_caps Δ bad hX]
  | (y, e) :: d => by
    cases e with
    | ref r =>
      simp only [List.cons_append, Ctx.killSharedIn, killSharedIn_app Δ bad hX d]
      split
      · split
        · rfl
        · cases Ctx.killSharedIn Δ bad d <;> rfl
      · cases Ctx.killSharedIn Δ bad d <;> rfl
    | _ =>
      simp only [List.cons_append, Ctx.killSharedIn, killSharedIn_app Δ bad hX d]
      cases Ctx.killSharedIn Δ bad d <;> rfl

theorem killSharedIn_congr {Δ1 Δ2 : Ctx} (h : Δ1.reach = Δ2.reach) (bad : Node → Bool) :
    ∀ Γ : Ctx, Ctx.killSharedIn Δ1 bad Γ = Ctx.killSharedIn Δ2 bad Γ
  | [] => rfl
  | (y, e) :: Γ => by
    cases e <;> simp only [Ctx.killSharedIn, h, killSharedIn_congr h bad Γ]

theorem writtenThrough_om (hB : BOm B' B) (d : Ctx) (os : List Node) :
    ∃ R : Option Ctx, (d ++ B).writtenThrough os = R.map (· ++ B) ∧
      (d ++ B').writtenThrough os = R.map (· ++ B') := by
  unfold Ctx.writtenThrough
  exact ⟨_, killSharedIn_app _ _ hB.caps.1 d, by
    rw [killSharedIn_app _ _ hB.caps.2 d, killSharedIn_congr (reach_om hB d) _ d]⟩

theorem use_om (hB : BOm B' B) (p : Program) (d : Ctx) (E : List Nat) (hs : List Node) :
    ∃ R : Option Ctx, (d ++ B).use p E hs = R.map (· ++ B) ∧ (d ++ B').use p E hs = R.map (· ++ B') := by
  simp only [Ctx.use, reach_om hB d, hit_om hB d p, reentryOk_om hB d p]
  split
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨_, (kill_om hB d _).1, (kill_om hB d _).2⟩

theorem callUse_om (hB : BOm B' B) (p : Program) (C : Cert) (d : Ctx) (f : String)
    (caps : List String) (hs : List Node) :
    ∃ R : Option Ctx, callUse p C (d ++ B) f caps hs = R.map (· ++ B) ∧
      callUse p C (d ++ B') f caps hs = R.map (· ++ B') := by
  simp only [callUse, lvl_om hB d, modesOk_om hB d p, loanBad_om hB d p, reach_om hB d,
    entered_om hB d]
  split
  · exact ⟨none, rfl, rfl⟩
  · exact use_om hB p d _ hs

theorem finUse_om (hB : BOm B' B) (p : Program) (h : HandlerDecl) (caps : List String) (d : Ctx)
    (hs : List Node) :
    ∃ R : Option Ctx, finUse p h caps (d ++ B) hs = R.map (· ++ B) ∧
      finUse p h caps (d ++ B') hs = R.map (· ++ B') := by
  simp only [finUse, lvl_om hB d, entered_om hB d]
  split
  · exact ⟨some d, rfl, rfl⟩
  · exact use_om hB p d _ hs

theorem finArrs_om (hB : BOm B' B) (p : Program) (h : HandlerDecl) (caps : List String) :
    ∀ (rs rs' : List Arr), (∀ r ∈ rs, ∃ d, r.ctx = d ++ B) → finArrs p h caps rs = some rs' →
      (∀ r ∈ rs', ∃ d, r.ctx = d ++ B) ∧
        finArrs p h caps (rs.filterMap (swR B' B)) = some (rs'.filterMap (swR B' B))
  | [], rs', _, hf => by
    simp only [finArrs, Option.some.injEq] at hf; subst hf
    exact ⟨fun _ h => (nomatch h), rfl⟩
  | r :: rs, rs', hs, hf => by
    obtain ⟨d, hd⟩ := hs r (List.mem_cons_self ..)
    obtain ⟨R, h1, h2⟩ := finUse_om hB p h caps d []
    simp only [finArrs] at hf
    rw [hd, h1] at hf
    cases R with
    | none => simp at hf
    | some L =>
      cases hr : finArrs p h caps rs with
      | none => rw [hr] at hf; simp at hf
      | some rs0 =>
        rw [hr] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        obtain ⟨ih1, ih2⟩ := finArrs_om hB p h caps rs rs0
          (fun r hr => hs r (List.mem_cons_of_mem _ hr)) hr
        refine ⟨fun r' hr' => ?_, ?_⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨L, rfl⟩
          · exact ih1 r' hr'
        · have hg : KW.Soundness.Ctx.GLe p L d :=
            gle_cancel hB.caps.1 (KW.Soundness.Ctx.GLe.finUse (p := p) (h1.trans rfl))
          have hrec := swR_recx (B' := B') (B := B) (r := r) (L := L ++ B) (.inr (by
            rw [hd, sw_app, sw_app]; exact KW.Soundness.Ctx.GLe.capSig _ (gle_app B' hg)))
          rw [List.filterMap_cons, List.filterMap_cons, hrec]
          cases hs' : swR B' B r with
          | none => exact ih2
          | some r' =>
            obtain ⟨-, -, -, hc, -⟩ := swR_some hs'
            simp only [Option.map_some, finArrs, hc, hd, sw_app, h2, ih2]

theorem prune_om (hB : BOm B' B) (d : Ctx) :
    ∃ P : Ctx, (d ++ B).prune = P ++ B ∧ (d ++ B').prune = P ++ B' ∧ P.length = d.length := by
  unfold Ctx.prune
  rw [List.map_append, List.map_append,
    map_caps_id hB.caps.1 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
    map_caps_id hB.caps.2 _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl), len_om hB d,
    reachesFrom_om hB d]
  exact ⟨_, rfl, rfl, by simp⟩

theorem setOs_app {X : Ctx} (hX : CapsOnly X) (x : String) (os : List Node) :
    ∀ d : Ctx, (d ++ X).setOs x os = d.setOs x os ++ X
  | [] => by
    induction X with
    | nil => rfl
    | cons a X ih =>
      have ih' := ih (fun z hz => hX z (List.mem_cons_of_mem _ hz))
      obtain ⟨y, e⟩ := a
      rcases hX (y, e) (List.mem_cons_self ..) with ⟨s, hs⟩ | ⟨s, hs⟩ | hs <;> simp only at hs <;> subst hs <;>
      · simp only [List.nil_append, Ctx.setOs] at ih' ⊢
        split
        · rfl
        · rw [ih']
  | (y, e) :: d => by
    simp only [List.cons_append, Ctx.setOs]
    split
    · rfl
    · rw [setOs_app hX x os d]; rfl

theorem setField_app {X : Ctx} (hX : CapsOnly X) (f : String) (b : Bool) (d : Ctx) :
    (d ++ X).setField f b = d.setField f b ++ X := by
  unfold Ctx.setField
  rw [List.map_append, map_caps_id hX _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]

theorem borrowPlace_om (hB : BOm B' B) (p : Program) (d : Ctx) (q : Place) :
    borrowPlace p (d ++ B') q = borrowPlace p (d ++ B) q := by
  cases q with
  | var x =>
    simp only [borrowPlace, lvl_om hB d, alive_om hB d p]
    rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals (rw [h1, h2]; cases (d ++ B).lvl x <;> rfl)
  | selfField f =>
    simp only [borrowPlace, lvl_om hB d]
    rcases find_rel hB d "self" with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals (rw [h1, h2]; cases (d ++ B).lvl "self" <;> rfl)
  | deref _ => rfl
  | field _ _ | gen _ _ => rfl

theorem derefPlace_om (hB : BOm B' B) (p : Program) (d : Ctx) :
    ∀ q : Place, derefPlace p (d ++ B') q = derefPlace p (d ++ B) q
  | .var x => by
    simp only [derefPlace, alive_om hB d p]
    rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals rw [h1, h2]
  | .deref q => by
    simp only [derefPlace, derefPlace_om hB p d q, reach_om hB d]
  | .selfField _ => rfl
  | .field _ _ | .gen _ _ => rfl

theorem matchPlace_om (hB : BOm B' B) (p : Program) (d : Ctx) (mt : Bool) (q : Place) :
    matchPlace p (d ++ B') mt q = matchPlace p (d ++ B) mt q := by
  cases q with
  | var x =>
    simp only [matchPlace, lvl_om hB d]
    rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals (rw [h1, h2]; cases (d ++ B).lvl x <;> rfl)
  | selfField f =>
    simp only [matchPlace, lvl_om hB d]
    rcases find_rel hB d "self" with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals (rw [h1, h2]; cases (d ++ B).lvl "self" <;> rfl)
  | deref q =>
    cases q with
    | var x =>
      simp only [matchPlace, alive_om hB d p, reach_om hB d]
      rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
      · rw [h]
      all_goals rw [h1, h2]
    | _ => rfl
  | field _ _ | gen _ _ => rfl

theorem withEntry_om (hB : BOm B' B) (p : Program) (ce : HCert) (h : HandlerDecl) (caps : List String)
    (d : Ctx) : withEntry p ce h caps (d ++ B') = withEntry p ce h caps (d ++ B) := by
  simp only [withEntry, lvl_om hB d, entered_om hB d, len_om hB d, modesOk_om hB d p]
  rw [← List.cons_append, ← List.cons_append, loanBad_om hB]

theorem callBorrows_om (hB : BOm B' B) (C : Cert) (f : String) (caps : List String) (d : Ctx) :
    callBorrows C f caps (d ++ B') = callBorrows C f caps (d ++ B) := by
  simp only [callBorrows, lvl_om hB d, entered_om hB d]

theorem opOrigins_om (hB : BOm B' B) (d : Ctx) (i : InstE) (l : Nat) (op : String) (k : Kind) :
    opOrigins (d ++ B') i l op k = opOrigins (d ++ B) i l op k := by
  simp only [opOrigins, entered_om hB d]

/-- A capability argument still satisfies the callee's bound: the aborting ops it consults are
kept, and so is every non-aborting one (a `linear` one by `SUseOK`). -/
theorem capArgSat_om (hB : BOm B' B) {c : Ctx} {x : String} {b : Sig}
    (hu : ∀ y ∈ b.kinds, kindAb y.2 = true → c.find x = none → UseOK B' B (x, y.1))
    (hsu : c.find x = none → ∀ s s', capSig (B.find x) = some s → capSig (B'.find x) = some s' →
      ∀ o kb k, b.kinds.lookup o = some kb → kindS kb = true → s.kinds.lookup o = some k →
        kindS k = true → kindAb k = false → s'.kinds.lookup o = some k)
    (h : capArgSat (c ++ B) x b = true) : capArgSat (c ++ B') x b = true := by
  -- the bound's ops through the narrowed signature, of a capability or an instance alike
  have key : ∀ {s s' : Sig}, s'.effect = s.effect → NarrowSig s' s →
      (c.find x = none → capSig (B.find x) = some s ∧ capSig (B'.find x) = some s') →
      (c.find x ≠ none → s' = s) → s.sat b = true → s'.sat b = true := by
    intro s s' h2 hn h3 h4 h
    unfold Sig.sat at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h ⊢
    refine ⟨by rw [h2]; exact h.1, fun y hy => ?_⟩
    obtain ⟨op, kb⟩ := y
    have hy' := h.2 (op, kb) hy
    simp only at hy' ⊢
    cases hl : s.kinds.lookup op with
    | none => rw [hl] at hy'; cases hy'
    | some ks =>
      rw [hl] at hy'
      simp only [Option.any_some] at hy'
      have : s'.kinds.lookup op = some ks := by
        by_cases hc : c.find x = none
        · cases hab : kindAb ks
          · have hkl := hsu hc s s' (h3 hc).1 (h3 hc).2
            obtain ⟨⟨keep, fin, rfl, hfo⟩, -⟩ := hn
            refine sigOm_lookup_nab hl hab hfo fun hS => ?_
            -- the kind the bound serves the op at: one a suspending kind conforms to
            cases hlb : b.kinds.lookup op with
            | none => exact absurd hlb (lookup_ne_none hy)
            | some kb0 =>
              have h0 := h.2 (op, kb0) (lookup_mem hlb)
              simp only [hl, Option.any_some] at h0
              exact hkl op kb0 ks hlb (kindLe_s h0 hS) hl hS hab
          · have hkb : kindAb kb = true := by
              cases hkb : kindAb kb
              · rw [kindLe_nab hy' hkb] at hab; cases hab
              · rfl
            exact hu (op, kb) hy hkb hc s s' (h3 hc).1 (h3 hc).2 ks hl hab
        · rw [h4 hc]; exact hl
      rw [this]; simpa using hy'
  unfold capArgSat at h ⊢
  cases hf : (c ++ B).find x with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    cases e with
    | cap s =>
      obtain ⟨s', h1, h2, hn, h3, h4⟩ := find_cap_om hB hf
      rw [h1]
      exact key h2 hn (fun hc => by rw [(h3 hc).1, (h3 hc).2]; exact ⟨rfl, rfl⟩) h4 h
    | inst i =>
      obtain ⟨s', h1, h2, hn, h3, h4⟩ := find_inst_om hB hf
      rw [h1]
      exact key h2 hn (fun hc => by rw [(h3 hc).1, (h3 hc).2]; exact ⟨rfl, rfl⟩) h4 h
    | _ => simp at h

/-- Whether a narrowed signature serves an op at an aborting kind: as the full one does, when
its aborting lookup is kept. -/
theorem abLookup_om {s s' : Sig} (ha : AbOf s' s) {o : String}
    (hu : ∀ ks, s.kinds.lookup o = some ks → kindAb ks = true → s'.kinds.lookup o = some ks) :
    (s'.kinds.lookup o).any kindAb = (s.kinds.lookup o).any kindAb := by
  cases hl : s.kinds.lookup o with
  | none =>
    cases hl' : s'.kinds.lookup o with
    | none => rfl
    | some k' =>
      cases hk : kindAb k'
      · simp [hk]
      · have := ha o k' hl' hk; rw [hl] at this; cases this
  | some ks =>
    cases hk : kindAb ks
    · cases hl' : s'.kinds.lookup o with
      | none => simp [hk]
      | some k' =>
        cases hk' : kindAb k'
        · simp [hk, hk']
        · have := ha o k' hl' hk'; rw [hl] at this; cases this; rw [hk] at hk'
    · rw [hu ks hl hk]

/-- A call's abort points through a signature that serves the callee bound's aborting ops alike. -/
theorem abOps_om {s s' b : Sig}
    (h : ∀ y ∈ b.kinds, kindAb y.2 = true →
      (s'.kinds.lookup y.1).any kindAb = (s.kinds.lookup y.1).any kindAb) :
    s'.abOn b = s.abOn b ∧ s'.abOps b = s.abOps b := by
  constructor
  · unfold Sig.abOn
    refine any_congr_mem fun ⟨op, kb⟩ hy => ?_
    cases hk : kindAb kb
    · simp [hk]
    · simp [hk, h (op, kb) hy hk]
  · unfold Sig.abOps
    congr 1
    refine List.filter_congr fun ⟨op, kb⟩ hy => ?_
    cases hk : kindAb kb
    · simp [hk]
    · simp [hk, h (op, kb) hy hk]

/-- A call's abort points, seen through `B'`: the same, since the ops they come from are kept. -/
theorem callArrs_om (hB : BOm B' B) {c d : Ctx} (hd : KW.Soundness.Ctx.GLe p d c) {caps : List String}
    {bs : List Sig}
    (hu : ∀ x b, (x, b) ∈ caps.zip bs → ∀ y ∈ b.kinds, kindAb y.2 = true → c.find x = none →
      UseOK B' B (x, y.1)) :
    callArrs caps bs (d ++ B') = (callArrs caps bs (d ++ B)).filterMap (swR B' B) := by
  unfold callArrs
  rw [List.filterMap_filterMap]
  refine filterMap_congr_mem fun ⟨x, b⟩ hxb => ?_
  simp only
  cases hf : (d ++ B).find x with
  | none => rw [find_none_om hB hf]; rfl
  | some e =>
    cases e with
    | cap s =>
      obtain ⟨s', h1, -, ⟨-, hao⟩, h3, h4⟩ := find_cap_om hB hf
      rw [h1]
      have hlk : ∀ y ∈ b.kinds, kindAb y.2 = true →
          (s'.kinds.lookup y.1).any kindAb = (s.kinds.lookup y.1).any kindAb := by
        intro y hy hk
        by_cases hc : d.find x = none
        · exact abLookup_om hao fun ks hl hab =>
            hu x b hxb y hy hk (((PreLe.of_gle hd).1 x).mp hc) s s' (by rw [(h3 hc).1]; rfl)
              (by rw [(h3 hc).2]; rfl) ks hl hab
        · rw [h4 hc]
      obtain ⟨hon, hops⟩ := abOps_om hlk
      have hcs : KW.Soundness.Ctx.capSig (d ++ B') x = some s' := by
        rw [ctx_capSig_eq, h1]; rfl
      have hall : opsIn (d ++ B') x (s.abOps b) = s.abOps b :=
        opsIn_all hcs fun o ho => by rw [← hops] at ho; exact unit_abOps_lookup ho
      simp only [hon, hops]
      split
      · simp [swR, swA, sw_app, hall]
      · rfl
    | inst i =>
      obtain ⟨s', h1, -, ⟨-, hao⟩, h3, h4⟩ := find_inst_om hB hf
      rw [h1]
      have hlk : ∀ y ∈ b.kinds, kindAb y.2 = true →
          (s'.kinds.lookup y.1).any kindAb = (i.sig.kinds.lookup y.1).any kindAb := by
        intro y hy hk
        by_cases hc : d.find x = none
        · exact abLookup_om hao fun ks hl hab =>
            hu x b hxb y hy hk (((PreLe.of_gle hd).1 x).mp hc) i.sig s' (by rw [(h3 hc).1]; rfl)
              (by rw [(h3 hc).2]; rfl) ks hl hab
        · rw [h4 hc]
      obtain ⟨hon, hops⟩ := abOps_om hlk
      have hcs : KW.Soundness.Ctx.capSig (d ++ B') x = some s' := by
        rw [ctx_capSig_eq, h1]; rfl
      have hall : opsIn (d ++ B') x (i.sig.abOps b) = i.sig.abOps b :=
        opsIn_all hcs fun o ho => by rw [← hops] at ho; exact unit_abOps_lookup ho
      simp only [hon, hops]
      split
      · simp [swR, swA, sw_app, hall]
      · rfl
    | _ => rw [find_noncap hB hf (fun _ h => nomatch h)]; rfl

/-- A name bound to a local (owned, held, or a borrow). -/
def isLocal : Option Entry → Bool
  | some (.loc ..) | some (.held _) | some (.ref _) => true
  | _ => false

/-- The call arm of `chk`, with the callee's name a local or not. -/
theorem chk_call_eq {p : Program} {C : Cert} (Γ : Ctx) (l : Nat) (f : String) (caps : List String)
    (args : List Expr) :
    chk p C Γ (.call l f ts caps args) =
      if isLocal (Γ.find f) then none
      else match findFn p f with
        | none => none
        | some fd =>
          if fd.caps.length = caps.length ∧
              (caps.zip (fnSigs p C fd)).all (fun (c, b) => capArgSat Γ c b) ∧
              (caps.zip (fnCalls p C fd)).all (fun (c, b) => capArgSat Γ c b) then
            match chkArgs p C Γ [] (fd.params.map (·.ty)) args with
            | none => none
            | some (Γ', arr, dead, aos) =>
              if dead then some (⟨.never, Γ', arr, []⟩ : Out)
              else
                match callUse p C Γ' fd.name caps aos with
                | none => none
                | some Γk =>
                  if (callArrs caps (fnCalls p C fd) Γk).all (fun r => Γk.abortFreeTo p r.cap) then
                    some (⟨fd.ret, Γk, arr ++ callArrs caps (fnCalls p C fd) Γk,
                      tyOs fd.ret (Γk.reach aos ++ callBorrows C fd.name caps Γk)⟩ : Out)
                  else none
          else none := by
  cases hf : Γ.find f with
  | none => cases hfn : findFn p f <;> simp only [chk, hf, hfn, isLocal] <;> rfl
  | some e => cases e <;> cases hfn : findFn p f <;> simp only [chk, hf, hfn, isLocal] <;> rfl

theorem isLocal_om (hB : BOm B' B) (c : Ctx) (x : String) :
    isLocal ((c ++ B').find x) = isLocal ((c ++ B).find x) := by
  rcases find_om hB c x with ⟨e', -, h1, h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨s, keep, fin, h1, h2, -⟩ |
    ⟨i, keep, fin, h1, h2, -⟩⟩ <;> rw [h1, h2] <;> rfl

/-- The rest of `chk`'s `with` arm, from the body's outcome. -/
def withRes (p : Program) (h : HandlerDecl) (ce : HCert) (caps : List String) (c : String) (T : Ty)
    (Γb : Ctx) (arr : List Arr) (bos : List Node) (aarr : List Arr) : Option Out :=
  let wty := ce.wty
  let own := (arr.filter (·.cap == c)).map (·.ctx.tail)
  let pass := (arr.filter (·.cap != c)).map Arr.tail
  let esc := withEscs h ce caps c arr
  let finAb := h.finBody.isSome && ce.finAb
  let Tw := if T = .never then (if own.isEmpty then .never else wty) else T
  let joined := if T = .never then
      (match own with
       | [] => some Γb
       | L :: Ls => joinAll p L Ls)
    else joinAll p Γb own
  match joined with
  | none => none
  | some Γj =>
    match finUse p h caps (Ctx.prune Γj) (tyOs T bos), finArrs p h caps (pass ++ esc) with
    | some Γa, some pe =>
      let fin := if finAb && decide (Tw ≠ .never) then escArrs (finOps ce.finEscs) caps Γa else []
      if T ≠ .never ∧ wty ≠ .never ∧ T ≠ wty then none
      else if Ctx.reachesFrom Γb Γb.length (tyOs T bos) then none
      else if !(esc ++ fin).all (fun r => r.ctx.abortFreeTo p r.cap) then none
      else if finAb && (!(pass ++ esc).isEmpty || (Tw ≠ .never && md p Tw)) then none
      else some ⟨Tw, Γa, aarr ++ pe ++ fin, tyOs T bos⟩
    | _, _ => none

theorem chk_with_eq {p : Program} {C : Cert} (Γ : Ctx) (l : Nat) (c hn : String) (caps : List String)
    (args : List Expr) (body : Expr) :
    chk p C Γ (.with_ l c hn caps args body) =
      match findHandler p hn, capSigs Γ caps with
      | some h, some sigs =>
        match findCert C hn sigs with
        | none => none
        | some ce =>
          if h.caps.length = caps.length then
            match chkArgs p C Γ [] (h.fields.map (·.ty)) args with
            | none => none
            | some (Γ0, aarr, adead, _) =>
              if adead then some ⟨.never, Γ0, aarr, []⟩
              else
              match withEntry p ce h caps Γ0 with
              | none => none
              | some we =>
              match chk p C ((c, we) :: Γ0) body with
              | some ⟨T, _ :: Γb, arr, bos⟩ => withRes p h ce caps c T Γb arr bos aarr
              | _ => none
          else none
      | _, _ => none := by
  rw [chk]; rfl

theorem Sh.tail {c0 : Ctx} {a : String × Entry} {Γ : Ctx} (h : Sh p B (a :: c0) Γ) : Sh p B c0 Γ.tail := by
  obtain ⟨a', d, rfl, hd⟩ := h.cons
  exact ⟨d, rfl, hd⟩

theorem Sh.cons' {c0 : Ctx} {a : String × Entry} {Γ : Ctx} (h : Sh p B (a :: c0) Γ) :
    ∃ a' d, Γ = (a' :: d) ++ B ∧ a'.1 = a.1 ∧ KW.Soundness.Ctx.GLe p d c0 := by
  obtain ⟨d, rfl, hd⟩ := h
  cases d with
  | nil => exact absurd hd id
  | cons a' d => exact ⟨a', d, rfl, hd.1, hd.2.2⟩

theorem all_congr_mem {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, List.all_cons, h a (List.mem_cons_self ..),
      all_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {A : List α}, (∀ a ∈ A, f a = some (g a)) → A.filterMap f = A.map g
  | [], _ => rfl
  | a :: A, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      filterMap_eq_map_of fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {A : List α}, (∀ a ∈ A, f a = g a) → A.flatMap f = A.flatMap g
  | [], _ => rfl
  | a :: A, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem escArrs_none {E : Nat → List String} (h : ∀ j, E j = []) (caps : List String) (L : Ctx) :
    escArrs E caps L = [] := by
  unfold escArrs
  refine List.filterMap_eq_nil_iff.mpr fun j _ => ?_
  cases caps[j]? <;> simp [h j]

/-- The `with` arm after the body, through `B'`: the narrowed pair gives the same outcome, but
for the escapes by ops the narrowed signatures no longer list at aborting kinds. -/
theorem withRes_sw {p : Program} (hB : BOm B' B) {c0 cc : Ctx} {e0 : Entry} {h : HandlerDecl}
    {ce ce' : HCert} {caps : List String} {c : String} {T : Ty} {Γb : Ctx} {arr : List Arr}
    {bos : List Node} {aarr : List Arr} {o : Out} {sigs' : List Sig}
    (hw : ce'.wty = ce.wty) (he : ce'.escs = ce.escs.filter (fun x => abAt sigs' x.2.1 x.2.2))
    (hf : ce'.finEscs = ce.finEscs.filter (fun x => abAt sigs' x.1 x.2))
    (ha : ce'.finAb = (ce.finAb && !ce'.finEscs.isEmpty))
    (hΓb : Sh p B c0 Γb) (hgc : KW.Soundness.Ctx.GLe p c0 cc)
    (harr : ∀ r ∈ arr, Sh p B ((c, e0) :: c0) r.ctx)
    (hown : ∀ r ∈ arr, r.cap = c → swR B' B r = some { r with ctx := sw B' B r.ctx })
    (hsig : ∀ (j : Nat) y, caps[j]? = some y → ∃ s', sigs'[j]? = some s' ∧
      KW.Soundness.Ctx.capSig (cc ++ B') y = some s')
    (hres : withRes p h ce caps c T Γb arr bos aarr = some o) (ho : Sh p B cc o.ctx) :
    withRes p h ce' caps c T (sw B' B Γb) (arr.filterMap (swR B' B)) bos
      (aarr.filterMap (swR B' B)) = some (swO B' B o) := by
  have tail_cons_app : ∀ (a : String × Entry) (d X : Ctx), ((a :: d) ++ X).tail = d ++ X :=
    fun _ _ _ => rfl
  have harrF : ∀ r ∈ arr.filter (·.cap == c), Sh p B ((c, e0) :: c0) r.ctx :=
    fun r hr => harr r (List.mem_filter.mp hr).1
  have hshc : ∀ r ∈ arr, Sh p B cc r.ctx.tail := fun r hr => by
    obtain ⟨d, hd, hg⟩ := (harr r hr).tail
    exact ⟨d, hd, KW.Soundness.Ctx.GLe.trans hg hgc⟩
  -- the abort points that end here keep their ops; those that pass lose the binding
  have hownA : (arr.filterMap (swR B' B)).filter (·.cap == c) =
      (arr.filter (·.cap == c)).map fun r => { r with ctx := sw B' B r.ctx } := by
    rw [filter_cap_swR arr (P := (·.cap == c)) (fun r r' e => by simp [e])]
    exact filterMap_eq_map_of fun r hr =>
      hown r (List.mem_filter.mp hr).1 (by simpa using (List.mem_filter.mp hr).2)
  have hown' : ((arr.filterMap (swR B' B)).filter (·.cap == c)).map (·.ctx.tail) =
      ((arr.filter (·.cap == c)).map (·.ctx.tail)).map (sw B' B) := by
    rw [hownA, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨a', d, hd, -, -⟩ := (harrF r hr).cons'
    simp only [Function.comp, hd, tail_cons_app, sw_app]
  have hpass' : ((arr.filterMap (swR B' B)).filter (·.cap != c)).map Arr.tail =
      ((arr.filter (·.cap != c)).map Arr.tail).filterMap (swR B' B) := by
    rw [filter_cap_swR arr (P := (·.cap != c)) (fun r r' e => by simp [e])]
    refine (filterMap_swR_map fun r hr => ?_).symm
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
    obtain ⟨a', d, hd, ha', -⟩ := (harr r hr).cons'
    exact swR_tail hd (.inr (by rw [ha']; intro e; subst e; simp at hc))
  have hesc' : withEscs h ce' caps c (arr.filterMap (swR B' B)) =
      (withEscs h ce caps c arr).filterMap (swR B' B) := by
    unfold withEscs
    rw [hownA, List.flatMap_map, List.filterMap_flatMap]
    refine flatMap_congr_mem fun r hr => ?_
    obtain ⟨a', d, hd, -, -⟩ := (harrF r hr).cons'
    have hL : (sw B' B r.ctx).tail = sw B' B r.ctx.tail := by
      rw [hd]; simp only [tail_cons_app, sw_app]
    simp only [hL]
    rw [escArrs_swR (fun j y hy => by
      obtain ⟨s', h1, h2⟩ := hsig j y hy
      exact ⟨s', h1, by rw [sw_capSig (hshc r (List.mem_filter.mp hr).1)]; exact h2⟩)]
    congr 1
    funext j
    rw [he, escOps_filter]
  have hownSh : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), Sh p B c0 L := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    exact (harrF r hr).tail
  have hlen : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail),
      ∃ d, L = d ++ B ∧ d.length = c0.length := by
    intro L hL
    obtain ⟨d, hd, hg⟩ := hownSh L hL
    exact ⟨d, hd, KW.Soundness.Ctx.GLe.length hg⟩
  have hpeSh : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail ++ withEscs h ce caps c arr,
      ∃ d, r.ctx = d ++ B := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      obtain ⟨d, hd, -⟩ := (harr r0 (List.mem_filter.mp hr0).1).tail
      exact ⟨d, hd⟩
    · obtain ⟨r0, hr0, -, hr'⟩ := withEscs_mem hr
      obtain ⟨d, hd, -⟩ := (harr r0 hr0).tail
      exact ⟨d, by rw [escArrs_ctx hr']; exact hd⟩
  have hescSh : ∀ r ∈ withEscs h ce caps c arr, ∃ d, r.ctx = d ++ B :=
    fun r hr => hpeSh r (List.mem_append_right _ hr)
  obtain ⟨db, hdb, hgb⟩ := hΓb
  unfold withRes at hres ⊢
  simp only [hown', hpass', hesc', hw, List.isEmpty_map] at hres ⊢
  generalize hOwn : (arr.filter (·.cap == c)).map (·.ctx.tail) = own at *
  generalize hPass : (arr.filter (·.cap != c)).map Arr.tail = pass at *
  generalize hEsc : withEscs h ce caps c arr = esc at *
  -- the context after the `with`
  have hjoin : ∀ Γa, (if T = .never then (match own with | [] => some Γb | L :: Ls => joinAll p L Ls)
      else joinAll p Γb own) = some Γa →
      (∃ j, Γa = j ++ B ∧ j.length = c0.length) ∧
      (if T = .never then (match own.map (sw B' B) with
          | [] => some (sw B' B Γb) | L :: Ls => joinAll p L Ls)
        else joinAll p (sw B' B Γb) (own.map (sw B' B))) = some (sw B' B Γa) := by
    intro Γa hj
    split at hj
    · rename_i hT
      rw [ite_eq_left hT]
      cases own with
      | nil =>
        simp only [Option.some.injEq] at hj; subst hj
        exact ⟨⟨db, hdb, KW.Soundness.Ctx.GLe.length hgb⟩, rfl⟩
      | cons L Ls =>
        obtain ⟨dL, hdL, hlL⟩ := hlen L (List.mem_cons_self ..)
        subst hdL
        obtain ⟨h1, h2⟩ := joinAll_sw hB c0.length Ls dL Γa hlL
          (fun L' hL' => hlen L' (List.mem_cons_of_mem _ hL')) hj
        refine ⟨h1, ?_⟩
        simp only [List.map_cons, sw_app]; exact h2
    · rename_i hT
      rw [ite_eq_right hT]
      subst hdb
      obtain ⟨h1, h2⟩ :=
        joinAll_sw hB c0.length own db Γa (KW.Soundness.Ctx.GLe.length hgb) hlen hj
      exact ⟨h1, by rw [sw_app]; exact h2⟩
  split at hres
  · cases hres
  rename_i Γj hΓj
  obtain ⟨⟨ja, hja, -⟩, hΓj'⟩ := hjoin Γj hΓj
  rw [hΓj']
  simp only
  subst hdb
  obtain ⟨P, hP1, hP2, -⟩ := prune_om hB ja
  obtain ⟨R, hR1, hR2⟩ := finUse_om hB p h caps P (tyOs T bos)
  rw [hja, hP1, hR1] at hres
  rw [hja, sw_app B' B ja, hP2, hR2, sw_app B' B db, ← List.filterMap_append]
  cases hpe : finArrs p h caps (pass ++ esc) with
  | none => rw [hpe] at hres; cases R <;> cases hres
  | some pe =>
    obtain ⟨-, hpe2⟩ := finArrs_om hB p h caps _ pe hpeSh hpe
    rw [hpe] at hres
    rw [hpe2]
    cases R with
    | none => cases hres
    | some Ga =>
      simp only [Option.map_some] at hres ⊢
      rw [reachesFrom_om hB db, len_om hB db, ← sw_app B' B Ga]
      generalize hTw : (if T = Ty.never then
          (if (List.filter (fun x => x.cap == c) arr).isEmpty = true then Ty.never else ce.wty)
          else T) = Tw at hres ⊢
      have hfinSh : ∀ r ∈ (if (h.finBody.isSome && ce.finAb) && decide (Tw ≠ Ty.never) then
          escArrs (finOps ce.finEscs) caps (Ga ++ B) else []), ∃ d, r.ctx = d ++ B := by
        split
        · exact fun r hr => ⟨Ga, escArrs_ctx hr⟩
        · intro r hr; cases hr
      by_cases h1 : T ≠ Ty.never ∧ ce.wty ≠ Ty.never ∧ T ≠ ce.wty
      · rw [ite_eq_left h1] at hres; cases hres
      rw [ite_eq_right h1] at hres ⊢
      by_cases h0 : Ctx.reachesFrom (db ++ B) (db ++ B).length (tyOs T bos) = true
      · rw [ite_eq_left h0] at hres; cases hres
      rw [ite_eq_right h0] at hres ⊢
      generalize hfin0 : (if (h.finBody.isSome && ce.finAb) && decide (Tw ≠ Ty.never) then
          escArrs (finOps ce.finEscs) caps (Ga ++ B) else []) = fin at hres hfinSh
      by_cases h2 : (!(esc ++ fin).all fun r => Ctx.abortFreeTo p r.ctx r.cap) = true
      · rw [ite_eq_left h2] at hres; cases hres
      rw [ite_eq_right h2] at hres
      by_cases h3 : ((h.finBody.isSome && ce.finAb) &&
          (!(pass ++ esc).isEmpty || (decide (Tw ≠ Ty.never) && md p Tw))) = true
      · rw [ite_eq_left h3] at hres; cases hres
      rw [ite_eq_right h3] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      -- `finally`'s abort points after the `with`, by the ops the narrowed pair still lists
      have hfin' : (if (h.finBody.isSome && ce'.finAb) && decide (Tw ≠ Ty.never) then
          escArrs (finOps ce'.finEscs) caps (sw B' B (Ga ++ B)) else []) =
          fin.filterMap (swR B' B) := by
        have hE : escArrs (finOps ce'.finEscs) caps (sw B' B (Ga ++ B)) =
            (escArrs (finOps ce.finEscs) caps (Ga ++ B)).filterMap (swR B' B) := by
          rw [escArrs_swR (fun j y hy => by
            obtain ⟨s', h1, h2⟩ := hsig j y hy
            exact ⟨s', h1, by rw [sw_capSig ho]; exact h2⟩)]
          congr 1
          funext j
          rw [hf, finOps_filter]
        have hfa' : ce'.finAb = true → ce.finAb = true := by
          rw [ha]; intro h'; simp only [Bool.and_eq_true] at h'; exact h'.1
        rw [← hfin0]
        by_cases hc : ((h.finBody.isSome && ce.finAb) && decide (Tw ≠ Ty.never)) = true
        · rw [ite_eq_left hc]
          by_cases hc' : ((h.finBody.isSome && ce'.finAb) && decide (Tw ≠ Ty.never)) = true
          · rw [ite_eq_left hc', hE]
          · rw [ite_eq_right hc']
            have hnil : ce'.finEscs = [] := by
              cases hfe : ce'.finEscs.isEmpty
              · exfalso; apply hc'
                simp only [Bool.and_eq_true] at hc ⊢
                exact ⟨⟨hc.1.1, by rw [ha, hc.1.2, hfe]; rfl⟩, hc.2⟩
              · exact List.isEmpty_iff.mp hfe
            rw [← hE, escArrs_none (fun j => by rw [hnil]; rfl) caps]
        · rw [ite_eq_right hc]
          have hc' : ¬ ((h.finBody.isSome && ce'.finAb) && decide (Tw ≠ Ty.never)) = true := by
            intro h'; apply hc
            simp only [Bool.and_eq_true] at h' ⊢
            exact ⟨⟨h'.1.1, hfa' h'.1.2⟩, h'.2⟩
          rw [ite_eq_right hc']; rfl
      rw [hfin', ← List.filterMap_append]
      have hall : ((esc ++ fin).filterMap (swR B' B)).all (fun r => Ctx.abortFreeTo p r.ctx r.cap) =
          true := by
        refine all_swR (fun r hr r' hs hf0 => ?_) (by
          revert h2; cases (esc ++ fin).all (fun r => Ctx.abortFreeTo p r.ctx r.cap) <;> simp)
        obtain ⟨-, hc, -, hx, -⟩ := swR_some hs
        obtain ⟨d, hd⟩ : ∃ d, r.ctx = d ++ B := by
          rcases List.mem_append.mp hr with hr | hr
          · exact hescSh r hr
          · exact hfinSh r hr
        rw [hc, hx, abortFreeTo_sw hB hd]; exact hf0
      have hn2 : ¬ (!((esc ++ fin).filterMap (swR B' B)).all
          (fun r => Ctx.abortFreeTo p r.ctx r.cap)) = true := by
        rw [hall]; decide
      rw [ite_eq_right hn2]
      have hF : ((h.finBody.isSome && ce'.finAb) &&
          (!((pass ++ esc).filterMap (swR B' B)).isEmpty ||
            (decide (Tw ≠ Ty.never) && md p Tw))) = false := by
        have hfa' : ce'.finAb = true → ce.finAb = true := by
          rw [ha]; intro h'; simp only [Bool.and_eq_true] at h'; exact h'.1
        cases hfa : ce'.finAb
        · simp
        · have h3' := hfa' hfa
          cases hfb : h.finBody.isSome
          · simp
          · cases hpe0 : (pass ++ esc).isEmpty
            · exfalso; apply h3; simp [hfb, h3', hpe0]
            · rw [isEmpty_swR hpe0]
              cases hx : (decide (Tw ≠ Ty.never) && md p Tw)
              · rfl
              · exfalso; apply h3; simp only [hfb, h3', hpe0, hx]; rfl
      have hn3 : ¬ ((h.finBody.isSome && ce'.finAb) &&
          (!((pass ++ esc).filterMap (swR B' B)).isEmpty ||
            (decide (Tw ≠ Ty.never) && md p Tw))) = true := by
        rw [hF]; decide
      rw [ite_eq_right hn3]
      simp only [swO, List.filterMap_append]

/-- Holding locals binds no capability. -/
theorem capSig_hold_app (H : List String) (X : Ctx) (x : String) : ∀ c : Ctx,
    KW.Soundness.Ctx.capSig (c.hold H ++ X) x = KW.Soundness.Ctx.capSig (c ++ X) x
  | [] => rfl
  | (y, e) :: c => by
    have ih := capSig_hold_app H X x c
    rw [ctx_capSig_eq, ctx_capSig_eq] at ih ⊢
    simp only [Ctx.hold, List.map_cons, List.cons_append, Ctx.find] at ih ⊢
    split
    · split
      · cases e with
        | loc t o => cases o <;> rfl
        | _ => rfl
      · rfl
    · exact ih

theorem capSig_view_app (H : List String) (X : Ctx) (x : String) (c : Ctx) :
    KW.Soundness.Ctx.capSig (c.view H ++ X) x = KW.Soundness.Ctx.capSig (c ++ X) x :=
  KW.Soundness.Ctx.GLe.capSig x (gle_app X (KW.Soundness.Ctx.GLe.view (p := default) H c))

/-! ## The omission lemma -/

section om
variable {p : Program} {C : Cert} {N : String → Nat → List String} {NS : SK → String → Prop}

theorem pushBinds_app (bs : List (String × Ty)) (c X : Ctx) :
    pushBinds bs (c ++ X) = pushBinds bs c ++ X := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => exact ih ((b.1, Entry.loc b.2 true) :: c)

theorem pushBinds_find_none (bs : List (String × Ty)) (c : Ctx) (x : String)
    (h : (pushBinds bs c).find x = none) : (∀ b ∈ bs, b.1 ≠ x) ∧ c.find x = none := by
  induction bs generalizing c with
  | nil => exact ⟨(fun _ hb => nomatch hb), h⟩
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih ((b.1, Entry.loc b.2 true) :: c) h
    simp only [Ctx.find] at h2
    split at h2
    · cases h2
    · rename_i hc
      refine ⟨fun b' hb' => ?_, h2⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · intro e; exact hc (by simp [e])
      · exact h1 b' hb'

theorem hu_push (bs : List (String × Ty)) : ∀ (c : Ctx),
    (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
    ∀ x s', capSig ((pushBinds bs c ++ B').find x) = some s' → U s' := by
  induction bs with
  | nil => intro c h; exact h
  | cons b bs ih =>
    intro c h
    exact ih _ (hu_cons h b.1 (e := .loc b.2 true) (fun _ e => by simp [capSig] at e))

theorem popBinds_app (p : Program) (t : Ty) (bs : List (String × Ty)) :
    ∀ (d X : Ctx), bs.length ≤ d.length →
      popBinds p t bs (d ++ X) = (popBinds p t bs d).map (· ++ X) := by
  induction bs with
  | nil => intro d X _; rfl
  | cons b bs ih =>
    intro d X hl
    cases d with
    | nil => simp only [List.length_nil, List.length_cons] at hl; omega
    | cons e d0 =>
      obtain ⟨z, en⟩ := e
      cases en with
      | loc v own =>
        simp only [List.cons_append, popBinds]
        by_cases hc : b.1 = z ∧ b.2 = v ∧ (t = .never ∨ (own && md p b.2) = false)
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact ih d0 X (by simp only [List.length_cons] at hl; omega)
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
      | _ => simp [popBinds]

theorem popBinds_len (p : Program) (t : Ty) (bs : List (String × Ty)) :
    ∀ (d G : Ctx), popBinds p t bs d = some G → G.length + bs.length = d.length := by
  induction bs with
  | nil =>
    intro d G h
    simp only [popBinds, Option.some.injEq] at h
    subst h; simp
  | cons b bs ih =>
    intro d G h
    cases d with
    | nil => simp [popBinds] at h
    | cons e d0 =>
      obtain ⟨z, en⟩ := e
      cases en with
      | loc v own =>
        simp only [popBinds] at h
        split at h
        · have := ih d0 G h; simp only [List.length_cons]; omega
        · cases h
      | _ => simp [popBinds] at h

/-- An output whose context is `d ++ B` with `d` of length `n`. -/
def OB (B : Ctx) (n : Nat) (o : Out) : Prop := ∃ d, o.ctx = d ++ B ∧ d.length = n

theorem joinOut_OB (hc : CapsOnly B) {n : Nat} {ot oe j : Out} (ho : OB B n ot) (he : OB B n oe)
    (h : joinOut p ot oe = some j) : OB B n j := by
  obtain ⟨d1, h1, hl1⟩ := ho
  obtain ⟨d2, h2, hl2⟩ := he
  by_cases hn1 : ot.ty = .never
  · simp only [joinOut, hn1, ↓reduceIte, Option.some.injEq] at h
    subst h; exact ⟨d2, h2, hl2⟩
  · by_cases hn2 : oe.ty = .never
    · simp only [joinOut, hn1, hn2, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨d1, h1, hl1⟩
    · by_cases hne : ot.ty = oe.ty
      · simp only [joinOut, hn2, hne, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rw [h1, h2] at h
        cases hj : Ctx.join p (d1 ++ B) (d2 ++ B) with
        | none => rw [hj] at h; cases h
        | some J =>
          rw [hj] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨j', hJ, hjl, -⟩ := join_sw (B' := B) hc hc (hl1.trans hl2.symm) hj
          exact ⟨j', hJ, hjl.trans hl1⟩
      · simp [joinOut, hn1, hn2, hne] at h

theorem joinOut_sw (hB : BOm B' B) {n : Nat} {ot oe j : Out} (ho : OB B n ot) (he : OB B n oe)
    (h : joinOut p ot oe = some j) : joinOut p (swO B' B ot) (swO B' B oe) = some (swO B' B j) := by
  obtain ⟨d1, h1, hl1⟩ := ho
  obtain ⟨d2, h2, hl2⟩ := he
  by_cases hn1 : ot.ty = .never
  · simp only [joinOut, hn1, swO_ty, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h; simp [swO]
  · by_cases hn2 : oe.ty = .never
    · simp only [joinOut, hn1, hn2, swO_ty, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; simp [swO]
    · by_cases hne : ot.ty = oe.ty
      · simp only [joinOut, hn2, hne, ne_eq, not_true_eq_false, swO_ty, ↓reduceIte] at h ⊢
        rw [h1, h2] at h
        rw [swO_ctx ot, swO_ctx oe, h1, h2, sw_app, sw_app]
        cases hj : Ctx.join p (d1 ++ B) (d2 ++ B) with
        | none => rw [hj] at h; cases h
        | some J =>
          rw [hj] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨j', hJ, -, hj'⟩ := join_sw hB.caps.1 hB.caps.2 (hl1.trans hl2.symm) hj
          rw [hj']
          subst hJ
          simp [swO, sw_app]
      · simp [joinOut, hn1, hn2, hne] at h

theorem joinArms_OB_sw (hB : BOm B' B) {n : Nat} : ∀ (os : List Out) (o j : Out), OB B n o →
    (∀ o' ∈ os, OB B n o') → joinArms p o os = some j →
    joinArms p (swO B' B o) (os.map (swO B' B)) = some (swO B' B j)
  | [], o, j, _, _, h => by
    simp only [joinArms, Option.some.injEq] at h
    subst h; simp [joinArms]
  | o' :: os, o, j, ho, hos, h => by
    simp only [joinArms, List.map_cons] at h ⊢
    cases hj : joinOut p o o' with
    | none => rw [hj] at h; cases h
    | some j1 =>
      rw [hj] at h
      rw [joinOut_sw hB ho (hos o' (by simp)) hj]
      simp only [Option.bind] at h ⊢
      exact joinArms_OB_sw hB os j1 j (joinOut_OB hB.caps.1 ho (hos o' (by simp)) hj)
        (fun o'' hm => hos o'' (by simp [hm])) h

theorem pushRefs_app (mt : Bool) (os : List Node) (bs : List (String × Ty)) (c X : Ctx) :
    pushRefs mt os bs (c ++ X) = pushRefs mt os bs c ++ X := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => exact ih ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: c)

theorem pushRefs_length (mt : Bool) (os : List Node) (bs : List (String × Ty)) (Γ : Ctx) :
    (pushRefs mt os bs Γ).length = bs.length + Γ.length := by
  rw [KW.Soundness.pushRefs_eq]; simp

theorem pushRefs_find_none (mt : Bool) (os : List Node) (bs : List (String × Ty)) (c : Ctx)
    (x : String) (h : (pushRefs mt os bs c).find x = none) : (∀ b ∈ bs, b.1 ≠ x) ∧ c.find x = none := by
  induction bs generalizing c with
  | nil => exact ⟨(fun _ hb => nomatch hb), h⟩
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := ih ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: c) h
    simp only [Ctx.find] at h2
    split at h2
    · cases h2
    · rename_i hc
      refine ⟨fun b' hb' => ?_, h2⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · intro e; exact hc (by simp [e])
      · exact h1 b' hb'

theorem hu_pushRefs (mt : Bool) (os : List Node) (bs : List (String × Ty)) : ∀ (c : Ctx),
    (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
    ∀ x s', capSig ((pushRefs mt os bs c ++ B').find x) = some s' → U s' := by
  induction bs with
  | nil => intro c h; exact h
  | cons b bs ih =>
    intro c h
    exact ih _ (hu_cons h b.1 (e := .ref ⟨.ref b.2, os, mt, false⟩) (fun _ e => by simp [capSig] at e))

theorem popRefs_app (bs : List (String × Ty)) :
    ∀ (d X : Ctx), bs.length ≤ d.length → popRefs bs (d ++ X) = (popRefs bs d).map (· ++ X) := by
  induction bs with
  | nil => intro d X _; rfl
  | cons b bs ih =>
    intro d X hl
    cases d with
    | nil => simp only [List.length_nil, List.length_cons] at hl; omega
    | cons e d0 =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [List.cons_append, popRefs]
        by_cases hc : b.1 = z ∧ r.ty = .ref b.2
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact ih d0 X (by simp only [List.length_cons] at hl; omega)
        · rw [ite_eq_right hc, ite_eq_right hc]
          rfl
      | _ => simp [popRefs]

theorem popRefs_len (bs : List (String × Ty)) :
    ∀ (d G : Ctx), popRefs bs d = some G → G.length + bs.length = d.length := by
  induction bs with
  | nil =>
    intro d G h
    simp only [popRefs, Option.some.injEq] at h
    subst h; simp
  | cons b bs ih =>
    intro d G h
    cases d with
    | nil => simp [popRefs] at h
    | cons e d0 =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [popRefs] at h
        split at h
        · have := ih d0 G h; simp only [List.length_cons]; omega
        · cases h
      | _ => simp [popRefs] at h

theorem withEntry_sig {p : Program} {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx}
    {we : Entry} (hw : withEntry p ce h caps Γ = some we) : capSig (some we) = some (handlerSig p h) := by
  unfold withEntry at hw
  split at hw
  · cases hw; rfl
  · dsimp only at hw
    split at hw
    · cases hw
    · cases hw; rfl

theorem withEntry_congr {p : Program} {ce ce' : HCert} (hr : ce'.results = ce.results)
    (hl : ce'.loans = ce.loans) (hm : ce'.modes = ce.modes) (h : HandlerDecl) (caps : List String)
    (Γ : Ctx) : withEntry p ce' h caps Γ = withEntry p ce h caps Γ := by
  simp only [withEntry, hr, hl, hm]

theorem bindE_capSig (t : Ty) (os : List Node) : capSig (some (bindE t os)) = none := by
  unfold bindE; split <;> rfl

/-- A name none of an arm's bindings binds passes the arm's filter. -/
theorem arm_keep {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)} (hbs : armBinds en pat = some bs)
    {y : String} (hnb : ∀ b ∈ bs, b.1 ≠ y) :
    (!(pat.binders.any fun b => b.1 != "_" && b.1 == y)) = true := by
  cases hany : pat.binders.any (fun b => b.1 != "_" && b.1 == y) with
  | false => rfl
  | true =>
    obtain ⟨b, hbm, hbeq⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true] at hbeq
    have hbn : b.1 ≠ "_" := by simpa using hbeq.1
    have hbu : b.1 = y := by simpa using hbeq.2
    have hmem := armBinds_mem hbs b hbm hbn
    rw [hbu] at hmem
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
    exact absurd hxe (hnb x hx)

/-- An abort point out of code under a local binding, which goes through no local, keeps its
ops when the binding ends. -/
theorem swR_tail_of {x : String} {E : Entry} {c0 : Ctx} {r : Arr} (hE : capSig (some E) = none)
    (hr : Sh p B ((x, E) :: c0) r.ctx) (ha : ArrCap ((x, E) :: (c0 ++ B)) r) :
    swR B' B r.tail = (swR B' B r).map Arr.tail := by
  obtain ⟨a', d, hd, ha', -⟩ := hr.cons'
  refine swR_tail hd ?_
  rcases arrCap_pre (P := [(x, E)]) (X := c0 ++ B) ha (by simp [hE]) with h | h
  · exact .inl h
  · right; rw [ha']; intro e; subst e; simp [Ctx.find] at h

/-! ### WR: the checks `chk`'s WR arms make see `B'` as `B` -/

theorem ownerAt_om (hB : BOm B' B) (d : Ctx) : (d ++ B').ownerAt = (d ++ B).ownerAt := by
  funext m
  simp only [Ctx.ownerAt]
  rcases ent_om hB d m with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]

theorem ownedOwner_om (hB : BOm B' B) (d : Ctx) : (d ++ B').ownedOwner = (d ++ B).ownedOwner := by
  funext m
  simp only [Ctx.ownedOwner]
  rcases ent_om hB d m with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]; rfl

theorem activeOwner_om (hB : BOm B' B) (d : Ctx) : (d ++ B').activeOwner = (d ++ B).activeOwner := by
  funext m
  simp only [Ctx.activeOwner]
  rcases ent_om hB d m with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  all_goals rw [h1, h2]; rfl

theorem regionLive_om (hB : BOm B' B) (d : Ctx) : (d ++ B').regionLive = (d ++ B).regionLive := by
  funext r
  simp only [Ctx.regionLive, len_om hB d, ownerAt_om hB d]

theorem structAt_om (hB : BOm B' B) (d : Ctx) :
    ∀ (own : Bool) (t : Ty), (d ++ B').structAt own t = (d ++ B).structAt own t
  | own, t => by
    cases t with
    | box u => simp only [Ctx.structAt, structAt_om hB d true u]
    | rbox r u => simp only [Ctx.structAt, structAt_om hB d true u, regionLive_om hB d]
    | rref r u => simp only [Ctx.structAt, structAt_om hB d true u, regionLive_om hB d]
    | _ => rfl

theorem placeStruct_om (hB : BOm B' B) (p : Program) (d : Ctx) :
    ∀ q : Place, placeStruct p (d ++ B') q = placeStruct p (d ++ B) q
  | .var x => by
    simp only [placeStruct, structAt_om hB d]
    rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [h]
    all_goals rw [h1, h2]
  | .deref q => by
    cases q with
    | var x =>
      simp only [placeStruct, structAt_om hB d]
      rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
      · rw [h]
      all_goals rw [h1, h2]
    | _ => rfl
  | .field q f => by simp only [placeStruct, placeStruct_om hB p d q]
  | .selfField _ => rfl
  | .gen _ _ => rfl

theorem fieldRead_om (hB : BOm B' B) (p : Program) (d : Ctx) (q : Place) (f : String) :
    fieldRead p (d ++ B') q f = fieldRead p (d ++ B) q f := by
  simp only [fieldRead, placeStruct_om hB p d q]

theorem allocCap_om (hB : BOm B' B) (d : Ctx) (x : String) :
    (d ++ B').allocCap x = (d ++ B).allocCap x := by
  simp only [Ctx.allocCap]
  rcases find_rel hB d x with h | ⟨_, _, h1, h2, ⟨s, s', rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
  · rw [h]
  · obtain ⟨s'', h3, he, -⟩ := find_cap_om hB h1
    rw [h2] at h3; cases h3
    rw [h1, h2]; simp only [he]
  · rw [h1, h2]

theorem newRegion_om (hB : BOm B' B) (d : Ctx) (x : String) :
    newRegion (d ++ B') x = newRegion (d ++ B) x := by
  simp only [newRegion, lvl_om hB d, activeOwner_om hB d, allocCap_om hB d]

theorem BOm.any {f : String × Entry → Bool}
    (hf : ∀ x s keep fin, f (x, .cap (sigOm s keep fin)) = f (x, .cap s))
    (hi : ∀ x (i : InstE) keep fin, f (x, .inst { i with sig := sigOm i.sig keep fin }) = f (x, .inst i)) :
    ∀ {B' B : Ctx}, BOm B' B → B'.any f = B.any f
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨hx, he, h⟩ => by
    subst hx
    simp only [List.any_cons, BOm.any hf hi h]
    rcases he with ⟨s, keep, fin, rfl, rfl, -⟩ | ⟨i, keep, fin, rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · rw [hf]
    · rw [hi]
    · rfl
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem destroyOk_om (hB : BOm B' B) (d : Ctx) (t : Ty) :
    destroyOk (d ++ B') t = destroyOk (d ++ B) t := by
  cases t with
  | box u =>
    simp only [destroyOk, List.any_append]
    rw [BOm.any (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hB]
  | rbox r u => simp only [destroyOk, regionLive_om hB d]
  | owner b =>
    cases b with
    | none => rfl
    | some r =>
      simp only [destroyOk, List.any_append]
      rw [BOm.any (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hB]
  | _ => rfl

/-- An entry change that keeps capabilities, instances and `.other` entries. -/
def FixCaps (f : Entry → Entry) : Prop :=
  (∀ s, f (.cap s) = .cap s) ∧ (∀ i, f (.inst i) = .inst i) ∧ f .other = .other ∧
    ∀ e, capSig (some (f e)) = capSig (some e)

theorem FixCaps.hold : FixCaps Entry.hold :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun e => by
    cases e with
    | loc t o => cases o <;> rfl
    | _ => rfl⟩

theorem FixCaps.unhold : FixCaps Entry.unhold :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, fun e => by cases e <;> rfl⟩

theorem modAt_caps {f : Entry → Entry} (hf : FixCaps f) (n : Nat) :
    ∀ {X : Ctx}, CapsOnly X → X.modAt n f = X
  | [], _ => rfl
  | (y, e) :: X, h => by
    have ih := modAt_caps hf n (X := X) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have he : f e = e := by
      rcases h (y, e) (by simp) with ⟨s, hs⟩ | ⟨i, hs⟩ | hs <;> simp only at hs <;> subst hs
      · exact hf.1 s
      · exact hf.2.1 i
      · exact hf.2.2.1
    simp only [Ctx.modAt, he, ih, ite_self]

theorem PreLe.refl (c : Ctx) : PreLe c c := ⟨fun _ => Iff.rfl, fun _ _ h => h⟩

/-- `modAt` on `c ++ B` and `c ++ B'` changes the same prefix, a prefix with `c`'s names and
capabilities. -/
theorem modAt_app {f : Entry → Entry} (hf : FixCaps f) (hB : BOm B' B) (n : Nat) :
    ∀ c : Ctx, ∃ d, (c ++ B).modAt n f = d ++ B ∧ (c ++ B').modAt n f = d ++ B' ∧
      d.length = c.length ∧ PreLe d c
  | [] => ⟨[], by simp [modAt_caps hf n hB.caps.1], by simp [modAt_caps hf n hB.caps.2], rfl,
      PreLe.refl []⟩
  | (y, e) :: c => by
    obtain ⟨d, h1, h2, hl, hp⟩ := modAt_app hf hB n c
    have hlen : (c ++ B').length = (c ++ B).length := len_om hB c
    by_cases hn : (c ++ B).length = n
    · refine ⟨(y, f e) :: c, ?_, ?_, rfl, ?_⟩
      · simp only [List.cons_append, Ctx.modAt, hn, ite_true]
      · simp only [List.cons_append, Ctx.modAt, hlen, hn, ite_true]
      · refine ⟨fun x => ?_, fun x s h => ?_⟩
        · simp only [Ctx.find]; split <;> simp
        · simp only [Ctx.find] at h ⊢
          split
          · rename_i hyx; rw [ite_eq_left hyx, hf.2.2.2] at h; exact h
          · rename_i hyx; rw [ite_eq_right hyx] at h; exact h
    · refine ⟨(y, e) :: d, ?_, ?_, by simp [hl], hp.cons y e⟩
      · simp only [List.cons_append, Ctx.modAt, hn, ite_false, h1]
      · simp only [List.cons_append, Ctx.modAt, hlen, hn, ite_false, h2]

theorem capSig_modAt {f : Entry → Entry} (hf : FixCaps f) (n : Nat) (x : String) :
    ∀ Γ : Ctx, KW.Soundness.Ctx.capSig (Γ.modAt n f) x = KW.Soundness.Ctx.capSig Γ x
  | [] => rfl
  | (y, e) :: Γ => by
    simp only [ctx_capSig_eq] at *
    simp only [Ctx.modAt]
    split
    · simp only [Ctx.find]; split
      · exact hf.2.2.2 e
      · rfl
    · simp only [Ctx.find]; split
      · rfl
      · have := capSig_modAt hf n x Γ; simp only [ctx_capSig_eq] at this; exact this

variable (hesc : ∀ hn sigs, EscAb C hn sigs)
include hesc

mutual
/-- **Omission.** `chk` types `e` with the unit's capabilities at `B'` as at `B`, but for the
abort points' ops their capabilities no longer list (`swO`), given that `e` consults none of the
aborting ops left out, loses no `linear` op where one matters, and the certificate has the
pairs that leaving them out needs. -/
theorem chk_om (hB : BOm B' B) (hP : PairOm p C N NS U) (hH : ∀ h ∈ p.handlers, U (handlerSig p h)) :
    ∀ (e : Expr) (c : Ctx) (o : Out), chk p C (c ++ B) e = some o →
      (∀ u ∈ uses p C N e, c.find u.1 = none → UseOK B' B u) →
      (∀ u ∈ suses e, c.find u.1 = none → SUseOK NS B' B u) →
      (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
      chk p C (c ++ B') e = some (swO B' B o)
  | .unit _, c, o, h, _, _, _ => by
    simp only [chk, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
  | .int .., c, o, h, _, _, _ => by
    simp only [chk, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
  | .bool .., c, o, h, _, _, _ => by
    simp only [chk, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
  | .str .., c, o, h, _, _, _ => by
    simp only [chk, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
  | .coin _, c, o, h, _, _, _ => by
    simp only [chk, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
  | .structLit _ n, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    split at h
    · rename_i hs; rw [ite_eq_left hs]; simp only [Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
    · cases h
  | .read _ q, c, o, h, _, _, _ => by
    cases q with
    | var x =>
      simp only [chk] at h ⊢
      cases hf : (c ++ B).find x with
      | none => rw [hf] at h; cases h
      | some e =>
        rw [hf] at h
        cases e with
        | loc t own =>
          rw [find_noncap hB hf (fun _ h => nomatch h)]
          cases own with
          | false => simp at h
          | true =>
            by_cases hct : isCont t = true
            · simp [hct] at h
            simp only [hct, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢; subst h
            by_cases hcp : copyTy p t = true
            · simp [hcp, swO, sw_app]
            · simp [hcp, swO, sw_app, disown_append hB.caps.1, disown_append hB.caps.2]
        | held t =>
          rw [find_noncap hB hf (fun _ h => nomatch h)]
          by_cases hcp : copyTy p t = true
          · simp only [hcp, ite_true, Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
          · simp [hcp] at h
        | ref r =>
          rw [find_noncap hB hf (fun _ h => nomatch h), alive_om hB c p]
          simp only at h ⊢
          split at h
          · rename_i hc
            rw [ite_eq_left hc]
            simp only [Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
          · cases h
        | _ => simp at h
    | selfField f =>
      simp only [chk] at h ⊢
      cases hf : (c ++ B).find "self" with
      | none => rw [hf] at h; cases h
      | some e =>
        rw [hf] at h
        cases e with
        | selfS hn own =>
          rw [find_noncap hB hf (fun _ h => nomatch h)]
          simp only at h ⊢
          cases hft : fieldTy p hn f with
          | none => rw [hft] at h; cases h
          | some t =>
            rw [hft] at h
            simp only at h ⊢
            split at h
            · rename_i hcp
              rw [ite_eq_left hcp]
              split at h
              · rename_i ho
                rw [ite_eq_left ho]; simp only [Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
              · cases h
            · rename_i hcp
              rw [ite_eq_right hcp]
              cases own with
              | none => simp at h
              | some fs =>
                simp only at h ⊢
                split at h
                · rename_i hl
                  rw [ite_eq_left hl]; simp only [Option.some.injEq] at h ⊢; subst h
                  simp [swO, setField_app hB.caps.1, setField_app hB.caps.2, sw_app]
                · cases h
        | _ => simp at h
    | deref q =>
      simp only [chk] at h ⊢
      rw [derefPlace_om hB p c q, reach_om hB c]
      split at h
      · rename_i u os hd
        split at h
        · rename_i hc
          rw [ite_eq_left hc]; simp only [Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
        · cases h
      · cases h
    -- WR stub group S3: a field read finds the same struct where `BOm` relates the capabilities
    | field q f =>
      obtain ⟨t, ht, rfl⟩ := chk_readField_eq h
      simp only [chk, fieldRead_om hB p c, ht, Option.map_some]
      simp [swO, sw_app]
    | gen _ _ => simp [chk] at h
  | .borrow _ q, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    rw [borrowPlace_om hB p c q]
    split at h
    · rename_i t os hb
      simp only [Option.some.injEq] at h ⊢; subst h; simp [swO, sw_app]
    · cases h
  | .borrowMut _ q, c, o, h, _, _, _ => by
    cases q with
    | var x =>
      simp only [chk] at h ⊢
      rw [lvl_om hB c]
      split at h
      · rename_i n t hn hf
        simp only [hn, find_noncap hB hf (fun s => by simp [capSig])]
        split at h
        · rename_i hpt
          simp only [hpt, ↓reduceIte] at h ⊢
          simp only [Ctx.written] at h ⊢
          rw [(kill_om hB c _).1] at h
          rw [(kill_om hB c _).2]
          obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
          simp [hK, swO, sw_app]
        · cases h
      · cases h
    | _ => simp [chk] at h
  | .destroy _ x, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find x with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | loc t own =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        cases own with
        | false => simp at h
        | true =>
          simp only [destroyOk_om hB c] at h ⊢
          split at h
          · cases h
          rename_i hl; rw [ite_eq_right hl]
          split at h
          · cases h
          rename_i hd; rw [ite_eq_right hd]
          simp only [Option.some.injEq] at h ⊢; subst h
          by_cases hcp : copyTy p t = true
          · simp [hcp, swO, sw_app]
          · simp [hcp, swO, sw_app, disown_append hB.caps.1, disown_append hB.caps.2]
      | ref r =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        simp only [Option.some.injEq] at h ⊢; subst h
        simp [swO, sw_app]
      | _ => simp at h
  | .discard _ x, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find x with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | loc t own =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        cases t with
        | struct n =>
          cases own with
          | false => simp at h
          | true =>
            simp only at h ⊢
            split at h
            · rename_i hl
              rw [ite_eq_left hl]
              simp only [Option.some.injEq] at h ⊢; subst h
              simp [swO, sw_app, disown_append hB.caps.1, disown_append hB.caps.2]
            · cases h
        | _ => simp at h
      | _ => simp at h
  | .forget _ x, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find x with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | loc t own =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        cases own with
        | false => simp at h
        | true =>
          simp only at h ⊢
          split at h
          · rename_i hl
            rw [ite_eq_left hl]
            simp only [Option.some.injEq] at h ⊢; subst h
            by_cases hcp : copyTy p t = true
            · simp [hcp, swO, sw_app]
            · simp [hcp, swO, sw_app, disown_append hB.caps.1, disown_append hB.caps.2]
          · cases h
      | cap s =>
        obtain ⟨s', h1, -⟩ := find_cap_om hB hf
        rw [h1]
        simp only [Option.some.injEq] at h ⊢; subst h
        simp [swO, sw_app]
      | inst i =>
        obtain ⟨s', h1, -⟩ := find_inst_om hB hf
        rw [h1]
        simp only [Option.some.injEq] at h ⊢; subst h
        simp [swO, sw_app]
      | ref r =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        simp only [Option.some.injEq] at h ⊢; subst h
        simp [swO, sw_app]
      | _ => simp at h
  | .event _ a, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha (by simpa [uses] using hub) (by simpa [suses] using hsb) hu]
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        by_cases hs : oa.ty ≠ .str
        · rw [ite_eq_left hs] at h; cases h
        · rw [ite_eq_right hs] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
  | .assign _ q a, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha (by simpa [uses] using hub) (by simpa [suses] using hsb) hu]
      obtain ⟨⟨d, hd, -⟩, -⟩ := chk_sh hB.caps.1 ha
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa, swO_os oa]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        rw [hd] at h; rw [hd, sw_app]
        cases q with
        | var x =>
          simp only [lvl_om hB d] at h ⊢
          split at h
          · rename_i n r hl hfx
            rw [hl, find_noncap hB hfx (fun _ h => nomatch h)]
            simp only at h ⊢
            split at h
            · cases h
            · rename_i hc
              rw [ite_eq_right hc]
              rw [(kill_om hB d _).1] at h
              rw [(kill_om hB d _).2]
              obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
              simp [hK, swO, sw_app, setOs_app hB.caps.1, setOs_app hB.caps.2]
          · rename_i n t hl hfx
            rw [hl, find_noncap hB hfx (fun _ h => nomatch h)]
            simp only at h ⊢
            split at h
            · cases h
            · rename_i hc
              rw [ite_eq_right hc]
              simp only [Ctx.written] at h ⊢
              rw [(kill_om hB d _).1] at h
              rw [(kill_om hB d _).2]
              obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
              simp [hK, swO, sw_app]
          · rename_i n t hl hfx
            rw [hl, find_noncap hB hfx (fun _ h => nomatch h)]
            simp only at h ⊢
            split at h
            · cases h
            · rename_i hc
              rw [ite_eq_right hc]
              simp only [Ctx.reinit] at h ⊢
              rw [(kill_om hB d _).1] at h
              rw [(kill_om hB d _).2]
              cases hK : Ctx.killIn (d ++ B)
                  (fun o => o == Node.loc n || o == Node.variant n none) d with
              | none => simp [hK] at h
              | some K =>
                simp only [hK, Option.map_some, Option.some.injEq] at h ⊢; subst h
                simp [swO, sw_app, reown_append hB.caps.1, reown_append hB.caps.2]
          · cases h
        | selfField f =>
          simp only [lvl_om hB d] at h ⊢
          split at h
          · rename_i n hn own hl hfx
            rw [hl, find_noncap hB hfx (fun _ h => nomatch h)]
            simp only at h ⊢
            cases hft : fieldTy p hn f with
            | none => rw [hft] at h; cases h
            | some t =>
              rw [hft] at h
              simp only at h ⊢
              split at h
              · cases h
              · rename_i hc
                rw [ite_eq_right hc]
                simp only [Ctx.writtenField] at h ⊢
                rw [writtenFieldBad_om hB d]
                rw [(kill_om hB d _).1] at h
                rw [(kill_om hB d _).2]
                obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
                obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
                simp [hK, swO, sw_app]
          · cases h
        | deref q =>
          cases q with
          | var b =>
            simp only at h ⊢
            cases hfb : (d ++ B).find b with
            | none => rw [hfb] at h; cases h
            | some e =>
              rw [hfb] at h
              cases e with
              | ref r =>
                rw [find_noncap hB hfb (fun _ h => nomatch h), alive_om hB d p]
                simp only at h ⊢
                split at h
                · rename_i hc
                  obtain ⟨R, hR, hR'⟩ := writtenThrough_om hB d r.os
                  rw [ite_eq_left hc, hR']
                  rw [hR] at h
                  obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
                  obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
                  simp [hK, swO, sw_app]
                · cases h
              | _ => simp at h
          | _ => simp at h
        | field _ _ | gen _ _ => simp at h
  | .abort _ a, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    have key : (match chk p C (c ++ B) a with
        | none => none
        | some ox =>
          if ox.ty = .never then some ⟨.never, ox.ctx, ox.arr, []⟩
          else if !(tyOs ox.ty ox.os).isEmpty then none
          else if ox.ctx.abortFreeTo p "self" then
            some ⟨.never, ox.ctx, ox.arr ++ [⟨"self", ox.ctx, ox.ty, []⟩], []⟩
          else none) = some o →
        (match chk p C (c ++ B') a with
        | none => none
        | some ox =>
          if ox.ty = .never then some ⟨.never, ox.ctx, ox.arr, []⟩
          else if !(tyOs ox.ty ox.os).isEmpty then none
          else if ox.ctx.abortFreeTo p "self" then
            some ⟨.never, ox.ctx, ox.arr ++ [⟨"self", ox.ctx, ox.ty, []⟩], []⟩
          else none) = some (swO B' B o) := by
      intro h
      cases ha : chk p C (c ++ B) a with
      | none => rw [ha] at h; cases h
      | some oa =>
        rw [ha] at h
        rw [chk_om hB hP hH a c oa ha (by simpa [uses] using hub) (by simpa [suses] using hsb) hu]
        obtain ⟨⟨d, hd, -⟩, -⟩ := chk_sh hB.caps.1 ha
        dsimp only at h ⊢
        rw [swO_ty oa, swO_ctx oa, swO_arr oa, swO_os oa]
        by_cases hn : oa.ty = .never
        · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
        · rw [ite_eq_right hn] at h ⊢
          split at h
          · cases h
          rename_i hos
          rw [ite_eq_right hos]
          rw [abortFreeTo_sw hB hd]
          split at h
          · rename_i hf
            rw [ite_eq_left hf]
            simp only [Option.some.injEq] at h ⊢; subst h
            simp [swO, swR, swA, opsIn_nil]
          · cases h
    rcases find_rel hB c "self" with hs | ⟨_, _, h1, h2, ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
    · rw [hs]
      split at h
      · exact key h
      · exact key h
      · cases h
    all_goals (rw [h1] at h; simp at h)
  | .seq l a b, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha
        (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_left _ hu) hub)
        (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_left _ hu) hsb) hu]
      obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 ha
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        by_cases hm : md p oa.ty = true
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h ⊢
          rw [hd] at h; rw [hd, sw_app]
          cases hb : chk p C (d ++ B) b with
          | none => rw [hb] at h; cases h
          | some ob =>
            rw [hb] at h
            rw [chk_om hB hP hH b d ob hb
              (ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_right _ hu) hub))
              (ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_right _ hu) hsb))
              (hu_mono (PreLe.of_gle hgd) hu)]
            simp only [Option.some.injEq] at h ⊢; subst h
            simp [swO]
  | .bin l op a b, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha
        (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_left _ hu) hub)
        (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_left _ hu) hsb) hu]
      obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 ha
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        by_cases hi : oa.ty ≠ .int
        · rw [ite_eq_left hi] at h; cases h
        · rw [ite_eq_right hi] at h ⊢
          rw [hd] at h; rw [hd, sw_app]
          cases hb : chk p C (d ++ B) b with
          | none => rw [hb] at h; cases h
          | some ob =>
            rw [hb] at h
            rw [chk_om hB hP hH b d ob hb
              (ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_right _ hu) hub))
              (ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_right _ hu) hsb))
              (hu_mono (PreLe.of_gle hgd) hu)]
            dsimp only at h ⊢
            rw [swO_ty ob, swO_ctx ob, swO_arr ob]
            by_cases hn2 : ob.ty = .never
            · rw [ite_eq_left hn2] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h
              simp [swO]
            · rw [ite_eq_right hn2] at h ⊢
              by_cases hi2 : ob.ty ≠ .int
              · rw [ite_eq_left hi2] at h; cases h
              · rw [ite_eq_right hi2] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h
                simp [swO]
  | .if_ l cnd t f, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases hc : chk p C (c ++ B) cnd with
    | none => rw [hc] at h; cases h
    | some oc =>
      rw [hc] at h
      rw [chk_om hB hP hH cnd c oc hc
        (ub_sub (fun u hu => by
          simp only [uses]; exact List.mem_append_left _ (List.mem_append_left _ hu)) hub)
        (ub_sub (fun u hu => by
          simp only [suses]; exact List.mem_append_left _ (List.mem_append_left _ hu)) hsb) hu]
      obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 hc
      dsimp only at h ⊢
      rw [swO_ty oc, swO_ctx oc, swO_arr oc]
      by_cases hn : oc.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        by_cases hbo : oc.ty ≠ .bool
        · rw [ite_eq_left hbo] at h; cases h
        · rw [ite_eq_right hbo] at h ⊢
          rw [hd] at h; rw [hd, sw_app]
          cases ht : chk p C (d ++ B) t with
          | none => rw [ht] at h; cases h
          | some ot =>
            cases hf : chk p C (d ++ B) f with
            | none => rw [ht, hf] at h; cases h
            | some of =>
              rw [ht, hf] at h
              rw [chk_om hB hP hH t d ot ht
                  (ub_mono (PreLe.of_gle hgd) (ub_sub (fun u hu => by
                    simp only [uses]; exact List.mem_append_left _ (List.mem_append_right _ hu)) hub))
                  (ub_mono (PreLe.of_gle hgd) (ub_sub (fun u hu => by
                    simp only [suses]; exact List.mem_append_left _ (List.mem_append_right _ hu)) hsb))
                  (hu_mono (PreLe.of_gle hgd) hu),
                chk_om hB hP hH f d of hf
                  (ub_mono (PreLe.of_gle hgd) (ub_sub (fun u hu => by
                    simp only [uses]; exact List.mem_append_right _ hu) hub))
                  (ub_mono (PreLe.of_gle hgd) (ub_sub (fun u hu => by
                    simp only [suses]; exact List.mem_append_right _ hu) hsb))
                  (hu_mono (PreLe.of_gle hgd) hu)]
              obtain ⟨⟨dt, hdt, hgt⟩, -⟩ := chk_sh hB.caps.1 ht
              obtain ⟨⟨df, hdf, hgf⟩, -⟩ := chk_sh hB.caps.1 hf
              dsimp only at h ⊢
              rw [swO_ty ot, swO_ctx ot, swO_arr ot, swO_ty of, swO_ctx of, swO_arr of]
              by_cases hn1 : ot.ty = .never
              · rw [ite_eq_left hn1] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h
                simp [swO]
              · rw [ite_eq_right hn1] at h ⊢
                by_cases hn2 : of.ty = .never
                · rw [ite_eq_left hn2] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h
                  simp [swO]
                · rw [ite_eq_right hn2] at h ⊢
                  by_cases hne : ot.ty ≠ of.ty
                  · rw [ite_eq_left hne] at h; cases h
                  · rw [ite_eq_right hne] at h ⊢
                    rw [hdt, hdf] at h
                    rw [hdt, hdf, sw_app, sw_app]
                    cases hj : Ctx.join p (dt ++ B) (df ++ B) with
                    | none => rw [hj] at h; cases h
                    | some J =>
                      rw [hj] at h
                      obtain ⟨j, rfl, -, hj'⟩ :=
                        join_sw (p := p) hB.caps.1 hB.caps.2
                          ((KW.Soundness.Ctx.GLe.length hgt).trans
                            (KW.Soundness.Ctx.GLe.length hgf).symm) hj
                      rw [hj']
                      simp only [Option.some.injEq] at h ⊢; subst h
                      simp [swO, sw_app]
  | .let_ l x ann a b, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha
        (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_left _ hu) hub)
        (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_left _ hu) hsb) hu]
      obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 ha
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa, swO_os oa]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
      · rw [ite_eq_right hn] at h ⊢
        by_cases hann : (ann.any fun a => decide (a ≠ oa.ty)) = true
        · rw [ite_eq_left hann] at h; cases h
        · rw [ite_eq_right hann] at h ⊢
          rw [hd] at h; rw [hd, sw_app]
          cases hb : chk p C (((x, bindE oa.ty oa.os) :: d) ++ B) b with
          | none => rw [List.cons_append] at hb; rw [hb] at h; cases h
          | some ob =>
            have hb0 := hb
            rw [List.cons_append] at hb0
            rw [hb0] at h
            have hub' : ∀ u ∈ uses p C N b, Ctx.find ((x, bindE oa.ty oa.os) :: d) u.1 = none →
                UseOK B' B u := by
              intro u hu' hn'
              have hux : (x == u.1) = false := by
                cases hxu : (x == u.1)
                · rfl
                · simp only [Ctx.find, hxu, ite_true] at hn'; cases hn'
              have hdn : d.find u.1 = none := by simpa [Ctx.find, hux] using hn'
              refine hub u ?_ (((PreLe.of_gle hgd).1 u.1).mp hdn)
              simp only [uses, List.mem_append, List.mem_filter]
              refine .inr ⟨hu', ?_⟩
              have hne : x ≠ u.1 := by simpa using hux
              simpa using Ne.symm hne
            have hsb' := ub_filter (PreLe.of_gle hgd) x (bindE oa.ty oa.os) (M := suses b)
              (fun u hu hne => by
                simp only [suses, List.mem_append, List.mem_filter]
                exact .inr ⟨hu, by simpa using hne⟩) hsb
            have hb' := chk_om hB hP hH b ((x, bindE oa.ty oa.os) :: d) ob hb hub' hsb'
              (hu_cons (hu_mono (PreLe.of_gle hgd) hu) x
                (fun _ h => by rw [bindE_capSig] at h; cases h))
            rw [List.cons_append] at hb'
            rw [hb']
            obtain ⟨hsh, harr⟩ := chk_sh hB.caps.1 hb
            obtain ⟨a2, d3, hd3, hg3⟩ := hsh.cons
            obtain ⟨t2, octx, arr, bos⟩ := ob
            simp only at hd3 harr h ⊢
            subst hd3
            rw [List.cons_append] at h
            simp only [swO]
            rw [sw_cons, sw_app]
            obtain ⟨y, e2⟩ := a2
            simp only at h ⊢
            rw [len_om hB d3]
            obtain ⟨P, hP1, hP2, -⟩ := prune_om hB d3
            rw [hP1] at h
            rw [hP2]
            split at h
            · rename_i hc
              rw [ite_eq_left hc]
              simp only [Option.some.injEq] at h ⊢; subst h
              simp only [sw_app, List.filterMap_append, Out.mk.injEq, true_and]
              rw [(filterMap_swR_map fun r hr => swR_tail_of (bindE_capSig _ _) (harr r hr)
                (unit_arr_chk hesc b hb r hr)).symm]
              exact ⟨rfl, trivial⟩
            · cases h
  | .onAbort l x g, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    rw [guardNames_om hB c, guardSelfOk_om hB c]
    generalize guardNames (c ++ B) (fv g) = H at h ⊢
    split at h
    · cases h
    rename_i hok
    rw [ite_eq_right hok]
    rw [view_append hB.caps.1] at h
    rw [view_append hB.caps.2]
    have hgv : PreLe (c.view H) c := PreLe.of_gle (KW.Soundness.Ctx.GLe.view (p := p) _ c)
    cases hg : chk p C (c.view H ++ B) g with
    | none => rw [hg] at h; cases h
    | some og =>
      rw [hg] at h
      rw [chk_om hB hP hH g (c.view H) og hg
        (ub_mono hgv (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_right _ hu) hub))
        (ub_mono hgv (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_right _ hu) hsb))
        (hu_mono hgv hu)]
      dsimp only at h ⊢
      rw [swO_ty og]
      by_cases hab : og.ab = true
      · rw [ite_eq_left hab] at h; cases h
      · rw [ite_eq_right hab] at h
        rw [ite_eq_right (by rw [swO_ab_false (by simpa using hab)]; decide)]
        by_cases hty : og.ty ≠ .unit ∧ og.ty ≠ .never
        · rw [ite_eq_left hty] at h; cases h
        · rw [ite_eq_right hty] at h ⊢
          rw [hold_append hB.caps.1] at h
          rw [hold_append hB.caps.2]
          have hxv : PreLe (c.hold (fv g)) c := PreLe.hold _ c
          cases hx : chk p C (c.hold (fv g) ++ B) x with
          | none => rw [hx] at h; cases h
          | some ox =>
            rw [hx] at h
            rw [chk_om hB hP hH x (c.hold (fv g)) ox hx
              (ub_mono hxv (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_left _ hu) hub))
              (ub_mono hxv (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_left _ hu) hsb))
              (hu_mono hxv hu)]
            obtain ⟨⟨dx, hdx, hgx⟩, harx⟩ := chk_sh hB.caps.1 hx
            dsimp only at h ⊢
            rw [swO_ty ox, swO_ctx ox, swO_arr ox, swO_os ox]
            split at h
            · cases h
            rename_i arr harr
            simp only [Option.some.injEq] at h; subst h
            -- the guard on each record's moved context does what it did on the record's
            have hper : ∀ r ∈ ox.arr, ∀ og', chk p C (Ctx.restore r.ctx (c ++ B)).prune g = some og' →
                (∃ d, og'.ctx = d ++ B) ∧
                opsIn (sw B' B og'.ctx) r.cap r.ops = opsIn (sw B' B r.ctx) r.cap r.ops ∧
                ∀ r1, swR B' B r = some r1 →
                  chk p C (Ctx.restore r1.ctx (c ++ B')).prune g = some (swO B' B og') := by
              intro r hr og' hog'
              obtain ⟨d, hd, hdg'⟩ := harx r hr
              have hl : d.length = c.length := by
                rw [KW.Soundness.Ctx.GLe.length hdg']; simp [Ctx.hold]
              obtain ⟨P, hP1, hP2, -⟩ := prune_om hB (Ctx.restore d c)
              have hrB : (Ctx.restore r.ctx (c ++ B)).prune = P ++ B := by
                rw [hd, restore_append hB.caps.1 hl, hP1]
              have hPc : KW.Soundness.Ctx.GLe p P c := by
                have h1 : KW.Soundness.Ctx.GLe p (P ++ B) (c ++ B) := by
                  rw [← hrB]
                  refine (KW.Soundness.Ctx.GLe.prune _).trans (KW.Soundness.Ctx.GLe.restore (fv g) ?_)
                  rw [hold_append hB.caps.1]; exact (KW.Soundness.chk_gle' x hx).2 r hr
                obtain ⟨P', hP', hg'⟩ := gle_split hB.caps.1 h1
                rw [List.append_cancel_right hP']; exact hg'
              rw [hrB] at hog'
              have hPv : PreLe P c := PreLe.of_gle hPc
              have hom := chk_om hB hP hH g P og' hog'
                (ub_mono hPv (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_right _ hu) hub))
                (ub_mono hPv (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_right _ hu) hsb))
                (hu_mono hPv hu)
              obtain ⟨⟨dg, hdg2, hgg⟩, -⟩ := chk_sh hB.caps.1 hog'
              refine ⟨⟨dg, hdg2⟩, opsIn_congr ?_ _, fun r1 hs => ?_⟩
              · rw [sw_capSig ⟨dg, hdg2, hgg.trans hPc⟩, sw_capSig (harx r hr), capSig_hold_app]
              · obtain ⟨-, -, -, hc1, -⟩ := swR_some hs
                rw [hc1, hd, sw_app, restore_append hB.caps.2 hl, hP2]
                exact hom
            rw [guardArrs_om hB (capName_om hB c) harr hper]
            dsimp only
            rw [hdx, sw_app, restore_sw hB (by
              rw [KW.Soundness.Ctx.GLe.length hgx]; simp [Ctx.hold])]
            rfl
  | .perform l cp op args, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find cp with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | cap s =>
        obtain ⟨s', h1, h2, h3, -⟩ := use_lookup hP.1.1 hB (op := op)
          (fun hn => hub (cp, op) (by simp [uses]) hn)
          (fun hn => hsb (cp, .op op) (by simp [suses]) hn) hf
        rw [h1]
        simp only at h ⊢
        rw [h3, h2]
        cases hk : s.kinds.lookup op with
        | none => rw [hk] at h; cases h
        | some k =>
          cases hod : findOp p s.effect op with
          | none => rw [hk, hod] at h; cases h
          | some od =>
            rw [hk, hod] at h
            simp only at h ⊢
            cases hA : chkArgs p C (c ++ B) [] (od.params.map (·.ty)) args with
            | none => rw [hA] at h; cases h
            | some r =>
              rw [hA] at h
              obtain ⟨Γ', arr, dead, aos⟩ := r
              rw [chkArgs_om hB hP hH args c [] _ _ hA
                (ub_sub (fun u hu => by simp only [uses]; exact List.mem_cons_of_mem _ hu) hub)
                (ub_sub (fun u hu => by simp only [suses]; exact List.mem_cons_of_mem _ hu) hsb) hu]
              obtain ⟨⟨d, hd, hgd⟩, -⟩ := chkArgs_sh hB.caps.1 hA
              simp only at h hd ⊢
              cases dead
              · simp only [Bool.false_eq_true, ite_false] at h ⊢
                by_cases hab : kindAb k = true
                · rw [ite_eq_left hab] at h ⊢
                  rw [abortFreeTo_sw hB hd]
                  split at h
                  · rename_i hfr
                    rw [ite_eq_left hfr]
                    simp only [Option.some.injEq] at h ⊢; subst h
                    have hpt : swR B' B ⟨cp, Γ', .never, [op]⟩ = some ⟨cp, sw B' B Γ', .never, [op]⟩ :=
                      swR_point (s := s') (by
                        dsimp only
                        rw [hd, sw_app, KW.Soundness.Ctx.GLe.capSig _ (gle_app B' hgd), ctx_capSig_eq,
                          h1]; rfl)
                        (by simp [h3, hk, hab])
                    rw [hd, sw_app] at hpt
                    simp [swO, List.filterMap_append, hpt, hd, sw_app, reach_om hB d]
                  · cases h
                · rw [ite_eq_right hab] at h ⊢
                  simp only [Option.some.injEq] at h ⊢; subst h
                  simp [swO, hd, sw_app, reach_om hB d]
              · simp only [ite_true, Option.some.injEq] at h ⊢; subst h; rfl
      | inst i =>
        obtain ⟨s', h1, h2, h3, -⟩ := use_lookup_inst hP.1.1 hB (op := op)
          (fun hn => hub (cp, op) (by simp [uses]) hn)
          (fun hn => hsb (cp, .op op) (by simp [suses]) hn) hf
        have hoi : ∀ (Γ : Ctx) (l : Nat) (k : Kind),
            opOrigins Γ { i with sig := s' } l op k = opOrigins Γ i l op k := fun _ _ _ => rfl
        rw [h1]
        simp only at h ⊢
        rw [h3, h2, lvl_om hB c]
        split at h
        · rename_i k od l hk hod hl
          cases hA : chkArgs p C (c ++ B) [] (od.params.map (·.ty)) args with
          | none => rw [hA] at h; cases h
          | some r =>
            rw [hA] at h
            obtain ⟨Γ', arr, dead, aos⟩ := r
            rw [chkArgs_om hB hP hH args c [] _ _ hA
              (ub_sub (fun u hu => by simp only [uses]; exact List.mem_cons_of_mem _ hu) hub)
              (ub_sub (fun u hu => by simp only [suses]; exact List.mem_cons_of_mem _ hu) hsb) hu]
            obtain ⟨⟨d, hd, hgd⟩, -⟩ := chkArgs_sh hB.caps.1 hA
            simp only at h hd ⊢
            cases dead
            · simp only [Bool.false_eq_true, ite_false] at h ⊢
              rw [hd] at h; rw [hd, sw_app, entered_om hB d]
              obtain ⟨R, hR1, hR2⟩ := use_om hB p d ((d ++ B).entered [l]) aos
              rw [hR1] at h; rw [hR2]
              cases R with
              | none => cases h
              | some K =>
                simp only [Option.map_some] at h ⊢
                rw [opOrigins_om hB K, hoi]
                have hgK : KW.Soundness.Ctx.GLe p K c :=
                  KW.Soundness.Ctx.GLe.trans
                    (gle_cancel hB.caps.1 (KW.Soundness.Ctx.GLe.use (p := p) (hR1.trans rfl))) hgd
                by_cases hab : kindAb k = true
                · rw [ite_eq_left hab] at h ⊢
                  rw [abortFreeTo_append hB]
                  split at h
                  · rename_i hfr
                    rw [ite_eq_left hfr]
                    simp only [Option.some.injEq] at h ⊢; subst h
                    have hpt : swR B' B ⟨cp, K ++ B, .never, [op]⟩ = some ⟨cp, K ++ B', .never, [op]⟩ := by
                      refine (swR_point (s := s') ?_ (by simp [h3, hk, hab])).trans (by simp [sw_app])
                      dsimp only
                      rw [sw_app, KW.Soundness.Ctx.GLe.capSig _ (gle_app B' hgK), ctx_capSig_eq, h1]
                      rfl
                    simp [swO, List.filterMap_append, hpt, sw_app, reach_om hB K]
                  · cases h
                · rw [ite_eq_right hab] at h ⊢
                  simp only [Option.some.injEq] at h ⊢; subst h
                  simp [swO, sw_app, reach_om hB K]
            · simp only [ite_true, Option.some.injEq] at h ⊢; subst h; rfl
        · cases h
      | _ => simp at h
  | .call l f _ caps args, c, o, h, hub, hsb, hu => by
    rw [chk_call_eq] at h ⊢
    rw [isLocal_om hB]
    split at h
    · cases h
    rename_i hloc
    rw [ite_eq_right hloc]
    cases hfd : findFn p f with
    | none => rw [hfd] at h; cases h
    | some fd =>
      rw [hfd] at h
      simp only at h ⊢
      have hcu : ∀ x b, ((x, b) ∈ caps.zip (fnSigs p C fd) ∨ (x, b) ∈ caps.zip (fnCalls p C fd)) →
          ∀ y ∈ b.kinds, kindAb y.2 = true → c.find x = none → UseOK B' B (x, y.1) := by
        intro x b hxb y hy hab hn
        refine hub (x, y.1) ?_ hn
        simp only [uses, List.mem_append]
        refine .inr ?_
        simp only [callUses, hfd, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_append]
        exact ⟨(x, b), hxb, y, ⟨hy, hab⟩, rfl⟩
      obtain ⟨hNS, hCS⟩ := hP.1.2 f fd hfd
      have hcs : ∀ x b, (x, b) ∈ caps.zip (fnSigs p C fd) → c.find x = none →
          ∀ s s', capSig (B.find x) = some s → capSig (B'.find x) = some s' → ∀ o kb k,
            b.kinds.lookup o = some kb → kindS kb = true → s.kinds.lookup o = some k →
              kindS k = true → kindAb k = false → s'.kinds.lookup o = some k := by
        intro x b hxb hn s s' h1 h2 o kb k hb hkb
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxb
        obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
        exact hsb (x, .call f i) (by
          simp only [suses, List.mem_append, List.mem_map]
          exact .inr ⟨(x, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi1), rfl⟩) hn
          s s' h1 h2 o k (hNS i b hi2 o kb hb hkb)
      split at h
      · rename_i hcond
        have hsat1 : ∀ x b, (x, b) ∈ caps.zip (fnSigs p C fd) → capArgSat (c ++ B') x b = true :=
          fun x b hxb => capArgSat_om hB (fun y hy hab hn => hcu x b (.inl hxb) y hy hab hn)
            (hcs x b hxb) (List.all_eq_true.mp hcond.2.1 (x, b) hxb)
        have hcond' : fd.caps.length = caps.length ∧
            ((caps.zip (fnSigs p C fd)).all fun x => capArgSat (c ++ B') x.1 x.2) = true ∧
            ((caps.zip (fnCalls p C fd)).all fun x => capArgSat (c ++ B') x.1 x.2) = true := by
          refine ⟨hcond.1, List.all_eq_true.mpr fun ⟨x, b⟩ hxb => hsat1 x b hxb,
            List.all_eq_true.mpr fun ⟨x, b⟩ hxb => ?_⟩
          -- a bound the call takes abort points by lists no op the body's does not
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxb
          obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
          obtain ⟨b', hb', he, hsub⟩ := hCS i b hi2
          have h1 := hsat1 x b' (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hi1, hb'⟩))
          unfold capArgSat at h1 ⊢
          simp only
          split at h1
          · exact sat_sub h1 he hsub
          · exact sat_sub h1 he hsub
          · cases h1
        rw [ite_eq_left hcond']
        cases hA : chkArgs p C (c ++ B) [] (fd.params.map (·.ty)) args with
        | none => rw [hA] at h; cases h
        | some r =>
          rw [hA] at h
          obtain ⟨Γ', arr, dead, aos⟩ := r
          rw [chkArgs_om hB hP hH args c [] _ _ hA
            (ub_sub (fun u hu => by simp only [uses]; exact List.mem_append_left _ hu) hub)
            (ub_sub (fun u hu => by simp only [suses]; exact List.mem_append_left _ hu) hsb) hu]
          obtain ⟨⟨d, hd, hgd⟩, -⟩ := chkArgs_sh hB.caps.1 hA
          simp only at h hd ⊢
          cases dead
          · simp only [Bool.false_eq_true, ite_false] at h ⊢
            rw [hd] at h; rw [hd, sw_app]
            obtain ⟨R, hR1, hR2⟩ := callUse_om hB p C d fd.name caps aos
            rw [hR1] at h; rw [hR2]
            cases R with
            | none => cases h
            | some K =>
              simp only [Option.map_some] at h ⊢
              have hgK : KW.Soundness.Ctx.GLe p K c :=
                KW.Soundness.Ctx.GLe.trans (gle_cancel hB.caps.1 (KW.Soundness.Ctx.GLe.callUse hR1)) hgd
              rw [callArrs_om hB hgK (fun x b hxb => hcu x b (.inr hxb)), callBorrows_om hB]
              split at h
              · rename_i hfr
                have hfr' : ((callArrs caps (fnCalls p C fd) (K ++ B)).filterMap (swR B' B)).all
                    (fun r => Ctx.abortFreeTo p (K ++ B') r.cap) = true := by
                  refine List.all_eq_true.mpr fun r' hr' => ?_
                  obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
                  rw [(swR_some hs).2.1, abortFreeTo_append hB]
                  exact List.all_eq_true.mp hfr r hr
                rw [ite_eq_left hfr']
                simp only [Option.some.injEq] at h ⊢; subst h
                simp [swO, List.filterMap_append, sw_app, reach_om hB K]
              · cases h
          · simp only [ite_true, Option.some.injEq] at h ⊢; subst h; rfl
      · cases h
  | .with_ l cw hn caps args body, c, o, h, hub, hsb, hu => by
    have hwsh := (chk_sh hB.caps.1 h).1
    rw [chk_with_eq] at h ⊢
    cases hh : findHandler p hn with
    | none => rw [hh] at h; cases h
    | some hd =>
      cases hs : capSigs (c ++ B) caps with
      | none => rw [hh, hs] at h; cases h
      | some sigs =>
        rw [hh, hs] at h
        simp only at h
        obtain ⟨sigs', hs', hl', hrel⟩ := capSigs_om hB c caps sigs hs
        rw [hs']
        simp only
        cases hce : findCert C hn sigs with
        | none => rw [hce] at h; cases h
        | some ce =>
          rw [hce] at h
          simp only at h
          have hwu : ∀ u ∈ withUses N hn caps, c.find u.1 = none → UseOK B' B u := fun u hu' =>
            hub u (by simp only [uses, List.mem_append]; exact .inr hu')
          obtain ⟨ce', hce', hw, he, hf, ha, hrs, hlo, hmo⟩ := hP.2 hn sigs sigs' ce hce hl'
            (fun j s s' h1 h2 => by obtain ⟨x, -, -, hk, -⟩ := hrel j s s' h1 h2; exact hk)
            (fun j s s' h1 h2 o k hns hlo hS hA => by
              obtain ⟨x, hx, -, -, h6, h7⟩ := hrel j s s' h1 h2
              by_cases hc : c.find x = none
              · exact hsb (x, .with_ hn j) (by
                  simp only [suses, List.mem_append, List.mem_map]
                  exact .inr ⟨(x, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hx), rfl⟩)
                  hc s s' (h6 hc).1 (h6 hc).2 o k hns hlo hS hA
              · rw [h7 hc]; exact hlo)
            (fun s' hs => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
              have hj' : j < sigs.length := by
                rw [← hl']; exact (List.getElem?_eq_some_iff.mp hj).1
              obtain ⟨x, -, h3, -⟩ := hrel j sigs[j] s' (List.getElem?_eq_getElem hj') hj
              exact hu x s' h3)
            (fun j s s' h1 h2 o ho ks hl hab => by
              obtain ⟨x, hx, -, -, h6, h7⟩ := hrel j s s' h1 h2
              by_cases hc : c.find x = none
              · exact hwu (x, o) (by
                  simp only [withUses, List.mem_flatMap, List.mem_map]
                  exact ⟨(x, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hx), o, ho, rfl⟩)
                  hc s s' (h6 hc).1 (h6 hc).2 ks hl hab
              · rw [h7 hc]; exact hl)
          have hsig : ∀ (j : Nat) y, caps[j]? = some y → ∃ s', sigs'[j]? = some s' ∧
              KW.Soundness.Ctx.capSig (c ++ B') y = some s' := by
            intro j y hy
            have hj : j < sigs'.length := by
              rw [capSigs_length hs']; exact (List.getElem?_eq_some_iff.mp hy).1
            refine ⟨sigs'[j], List.getElem?_eq_getElem hj, ?_⟩
            rcases unit_capSigs_find hs' hy (List.getElem?_eq_getElem hj) with h' | ⟨i, h', hi⟩
            · rw [ctx_capSig_eq, h']; rfl
            · rw [ctx_capSig_eq, h', ← hi]; rfl
          rw [hce']
          simp only
          split at h
          · rename_i hcond
            rw [ite_eq_left hcond]
            cases hA : chkArgs p C (c ++ B) [] (hd.fields.map (·.ty)) args with
            | none => rw [hA] at h; cases h
            | some r =>
              rw [hA] at h
              obtain ⟨Γ0, aarr, adead, aos⟩ := r
              rw [chkArgs_om hB hP hH args c [] _ _ hA
                (ub_sub (fun u hu => by simp only [uses, List.mem_append]; exact .inl (.inl hu)) hub)
                (ub_sub (fun u hu => by simp only [suses, List.mem_append]; exact .inl (.inl hu)) hsb) hu]
              obtain ⟨⟨d0, hd0, hgd0⟩, -⟩ := chkArgs_sh hB.caps.1 hA
              simp only at h hd0 ⊢
              cases adead
              · simp only [Bool.false_eq_true, ite_false] at h ⊢
                rw [hd0] at h; rw [hd0, sw_app, withEntry_congr hrs hlo hmo, withEntry_om hB]
                cases hwe : withEntry p ce hd caps (d0 ++ B) with
                | none => rw [hwe] at h; cases h
                | some we =>
                  rw [hwe] at h
                  simp only at h ⊢
                  have hbody : ∀ u ∈ uses p C N body,
                      Ctx.find ((cw, we) :: d0) u.1 = none → UseOK B' B u := by
                    intro u hu' hn'
                    have hux : (cw == u.1) = false := by
                      cases hxu : (cw == u.1)
                      · rfl
                      · simp only [Ctx.find, hxu, ite_true] at hn'; cases hn'
                    have hdn : d0.find u.1 = none := by simpa [Ctx.find, hux] using hn'
                    refine hub u ?_ (((PreLe.of_gle hgd0).1 u.1).mp hdn)
                    simp only [uses, List.mem_append, List.mem_filter]
                    refine .inl (.inr ⟨hu', ?_⟩)
                    have hne : cw ≠ u.1 := by simpa using hux
                    simpa using Ne.symm hne
                  cases hb : chk p C (((cw, we) :: d0) ++ B) body with
                  | none => rw [List.cons_append] at hb; rw [hb] at h; cases h
                  | some ob =>
                    have hb0 := hb
                    rw [List.cons_append] at hb0
                    rw [hb0] at h
                    have hsbody := ub_filter (PreLe.of_gle hgd0) cw we (M := suses body)
                      (fun u hu hne => by
                        simp only [suses, List.mem_append, List.mem_filter]
                        exact .inl (.inr ⟨hu, by simpa using hne⟩)) hsb
                    have hb' := chk_om hB hP hH body ((cw, we) :: d0) ob hb hbody hsbody
                      (hu_cons (hu_mono (PreLe.of_gle hgd0) hu) cw (fun s hs => by
                        rw [withEntry_sig hwe] at hs; cases hs
                        exact hH hd (List.mem_of_find?_eq_some hh)))
                    rw [List.cons_append] at hb'
                    rw [hb']
                    obtain ⟨hsh, harr⟩ := chk_sh hB.caps.1 hb
                    obtain ⟨a2, d3, hd3, hg3⟩ := hsh.cons
                    obtain ⟨T, octx, arr, bos⟩ := ob
                    simp only at hd3 harr h ⊢
                    subst hd3
                    rw [List.cons_append] at h
                    have hsw : swO B' B ⟨T, (a2 :: d3) ++ B, arr, bos⟩ =
                        ⟨T, a2 :: (d3 ++ B'), arr.filterMap (swR B' B), bos⟩ := by
                      simp only [swO]; rw [sw_cons, sw_app]
                    rw [hsw]
                    simp only at h ⊢
                    rw [← sw_app B' B d3]
                    exact withRes_sw hB hw he hf ha ⟨d3, rfl, hg3⟩ hgd0 harr
                      (fun r hr hx => swR_own (harr r hr) (unit_arr_chk hesc body hb r hr) hx)
                      hsig h hwsh
              · simp only [ite_true, Option.some.injEq] at h ⊢; subst h; rfl
          · cases h
  | .resume _ k v, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find k with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | loc t own =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        cases own with
        | false => cases t <;> simp at h
        | true =>
          cases t with
          | cont T kk =>
            simp only at h ⊢
            cases hv : chk p C (c ++ B) v with
            | none => rw [hv] at h; cases h
            | some ov =>
              rw [hv] at h
              rw [chk_om hB hP hH v c ov hv (by simpa [uses] using hub) (by simpa [suses] using hsb) hu]
              obtain ⟨⟨d, hd, -⟩, -⟩ := chk_sh hB.caps.1 hv
              dsimp only at h ⊢
              rw [swO_ty ov, swO_ctx ov, swO_arr ov, swO_os ov, hd, sw_app]
              by_cases hn : ov.ty = .never
              · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h
                simp [swO, hd, sw_app]
              · rw [ite_eq_right hn] at h ⊢
                by_cases hT : ov.ty ≠ T
                · rw [ite_eq_left hT] at h; cases h
                · rw [ite_eq_right hT] at h ⊢
                  rw [hd] at h
                  rw [reach_om hB d, handedOk_om hB d]
                  split at h
                  · cases h
                  rename_i hho
                  rw [ite_eq_right hho]
                  rw [disown_append hB.caps.1] at h
                  rw [disown_append hB.caps.2, mdFree_append hB]
                  split at h
                  · rename_i hm
                    rw [ite_eq_left hm]; simp only [Option.some.injEq] at h ⊢; subst h
                    simp [swO, sw_app]
                  · cases h
          | _ => simp at h
      | _ => simp at h
  | .cancel _ k, c, o, h, _, _, _ => by
    simp only [chk] at h ⊢
    cases hf : (c ++ B).find k with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      cases e with
      | loc t own =>
        rw [find_noncap hB hf (fun _ h => nomatch h)]
        cases own with
        | false => cases t <;> simp at h
        | true =>
          cases t with
          | cont T kk =>
            cases kk with
            | once =>
              simp only at h ⊢
              rw [disown_append hB.caps.1] at h
              rw [disown_append hB.caps.2, mdFree_append hB]
              split at h
              · rename_i hm
                rw [ite_eq_left hm]; simp only [Option.some.injEq] at h ⊢; subst h
                simp [swO, sw_app]
              · cases h
            | _ => simp at h
          | _ => simp at h
      | _ => simp at h
  | .queue .., _, _, h, _, _, _ | .push .., _, _, h, _, _, _
  | .pop .., _, _, h, _, _, _ | .dropEmpty .., _, _, h, _, _, _ | .destroyCaps .., _, _, h, _, _, _ => by
    simp [chk] at h
  -- WR stub group S3: `check₂`'s WR arms where `BOm` relates the capabilities
  | .fieldLit l n fs args, c, o, h, hub, hsb, hu => by
    obtain ⟨ts, dead, aos, hts, hA, hty, hos⟩ := chk_fieldLit_eq h
    have hA' := chkArgs_om hB hP hH args c [] ts _ hA
      (ub_sub (fun u hu' => by simp only [uses]; exact hu') hub)
      (ub_sub (fun u hu' => by simp only [suses]; exact hu') hsb) hu
    simp only [chk, hts, hA', Option.map_some]
    obtain ⟨ty, ctx, arr, os⟩ := o
    simp only at hty hos ⊢; subst hty hos; rfl
  | .new l x lit, c, o, h, hub, hsb, hu => by
    obtain ⟨r, ol, hr, hl, rfl⟩ := chk_new_eq h
    have hl' := chk_om hB hP hH lit c ol hl
      (ub_sub (fun u hu' => by simp only [uses]; exact hu') hub)
      (ub_sub (fun u hu' => by simp only [suses]; exact hu') hsb) hu
    simp only [chk, newRegion_om hB c, hr, hl', Option.bind_some, Option.map_some]
    rfl
  | .arena l x, c, o, h, _, _, _ => by
    obtain ⟨ha, rfl⟩ := chk_arena_eq h
    simp only [chk, allocCap_om hB c, ha, ite_true, len_om hB c]
    simp [swO, sw_app]
  | .allocRef l lk q e, c, o, h, hub, hsb, hu => by
    obtain ⟨x, ov, rfl, hv, hr⟩ := chk_allocRef_eq h
    have hv' := chk_om hB hP hH e c ov hv
      (ub_sub (fun u hu' => by simp only [uses]; exact hu') hub)
      (ub_sub (fun u hu' => by simp only [suses]; exact hu') hsb) hu
    simp only [chk, hv', Option.bind_some]
    obtain ⟨⟨d, hd, -⟩, -⟩ := chk_sh hB.caps.1 hv
    unfold refOut at hr ⊢
    simp only [swO_ty, swO_ctx, hd, sw_app, lvl_om hB d, ownerAt_om hB d] at hr ⊢
    split at hr
    · rename_i hn; rw [ite_eq_left hn]; cases hr; simp [swO, hd, sw_app]
    · rename_i hn; rw [ite_eq_right hn]
      split at hr
      · rename_i m hm
        split at hr
        · rename_i hc; rw [ite_eq_left hc]; cases hr; simp [swO, hd, sw_app]
        · cases hr
      · cases hr
  | .activate l x body, c, o, h, hub, hsb, hu => by
    obtain ⟨n, ob, hn, hown, hb, ho⟩ := chk_activate_eq h
    obtain ⟨d, h1, h2, -, hpd⟩ := modAt_app FixCaps.hold hB n c
    rw [h1, ← List.cons_append] at hb
    have hb' := chk_om hB hP hH body (("with", .other) :: d) ob hb
      (ub_cons (ub_mono hpd (ub_sub (fun u hu' => by simp only [uses]; exact hu') hub)) _ _)
      (ub_cons (ub_mono hpd (ub_sub (fun u hu' => by simp only [suses]; exact hu') hsb)) _ _)
      (hu_cons (hu_mono hpd hu) _ (fun s hs => by cases hs))
    have hn' : (c ++ B').lvl x = some n := by rw [lvl_om hB c]; exact hn
    have hown' : (c ++ B').ownedOwner n = true := by rw [ownedOwner_om hB c]; exact hown
    simp only [chk, hn', hown', ite_true, h2, ← List.cons_append, hb', Option.bind_some]
    obtain ⟨y, Γb, hc, rfl⟩ := actOut_eq ho
    obtain ⟨hsh, harr⟩ := chk_sh (c := ("with", .other) :: d) hB.caps.1 hb
    obtain ⟨a', d2, hd2, -, -⟩ := hsh.cons'
    rw [hd2, List.cons_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨e2, m1, m2, -, -⟩ := modAt_app FixCaps.unhold hB n d2
    have hag : ∀ r ∈ ob.arr, swR B' B { r with ctx := Ctx.modAt r.ctx.tail n Entry.unhold } =
        (swR B' B r).map fun r' => { r' with ctx := Ctx.modAt r'.ctx.tail n Entry.unhold } := by
      intro r hr
      obtain ⟨a3, d3, hd3, ha3, -⟩ := (harr r hr).cons'
      obtain ⟨e3, k1, k2, -, -⟩ := modAt_app FixCaps.unhold hB n d3
      have ht : r.ctx.tail = d3 ++ B := by rw [hd3]; rfl
      have hcap := arrCap_pre (P := [("with", .other)]) (X := d ++ B) (unit_arr_chk hesc body hb r hr)
        (by simp [capSig])
      rw [ht, k1, swR_recx]
      · cases hs : swR B' B r with
        | none => rfl
        | some r' =>
          obtain ⟨-, -, -, hctx, -⟩ := swR_some hs
          have hs3 : sw B' B r.ctx = a3 :: (d3 ++ B') := by rw [hd3, sw_app]; rfl
          simp only [Option.map_some, hctx, hs3, List.tail_cons, k2, sw_app]
      · rcases hcap with h0 | h0
        · exact .inl h0
        · right
          rw [sw_app, ← k2, capSig_modAt FixCaps.unhold, hd3, sw_app]
          obtain ⟨y3, f3⟩ := a3
          simp only at ha3; subst ha3
          rw [List.cons_append, capSig_cons_ne]
          intro he; rw [← he] at h0; simp [Ctx.find] at h0
    have hs2 : sw B' B ob.ctx = (y, .other) :: (d2 ++ B') := by rw [hd2, sw_app]; rfl
    have hok : actOk (d2 ++ B) ob = true := by
      unfold actOut at ho; rw [hd2] at ho; simp only [List.cons_append] at ho
      cases hk : actOk (d2 ++ B) ob
      · simp [hk] at ho
      · rfl
    simp only [actOut, swO_ctx, swO_arr, swO_ty, swO_os, hs2, m1, m2, (filterMap_swR_map hag).symm,
      actOk_om hB]
    simp [swO, sw_app]
    simpa only [actOk] using hok
  | .variant l vn bare args, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases hv : Check.variantDecl p vn with
    | none => rw [hv] at h; cases h
    | some ev =>
      obtain ⟨en, vd⟩ := ev
      rw [hv] at h
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hg
        rw [ite_eq_right hg]
        cases hA : chkArgs p C (c ++ B) [] vd.payload args with
        | none => rw [hA] at h; cases h
        | some r =>
          rw [hA] at h
          obtain ⟨Γ', arr, dead, aos⟩ := r
          rw [chkArgs_om hB hP hH args c [] vd.payload _ hA
            (ub_sub (fun u hu' => by simp only [uses]; exact hu') hub)
            (ub_sub (fun u hu' => by simp only [suses]; exact hu') hsb) hu]
          dsimp only at h ⊢
          cases dead
          · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h ⊢
            subst h; rfl
          · simp only [ite_true, Option.some.injEq] at h ⊢
            subst h; rfl
  | .match_ _ none a pats bodies, c, o, h, hub, hsb, hu => by
    simp only [chk] at h ⊢
    cases ha : chk p C (c ++ B) a with
    | none => rw [ha] at h; cases h
    | some oa =>
      rw [ha] at h
      rw [chk_om hB hP hH a c oa ha
        (fun u hu' => hub u (by simp only [uses]; exact List.mem_append_left _ hu'))
        (fun u hu' => hsb u (by simp only [suses]; exact List.mem_append_left _ hu')) hu]
      dsimp only at h ⊢
      rw [swO_ty oa, swO_ctx oa, swO_arr oa]
      obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 ha
      rw [hd] at h
      rw [hd, sw_app]
      by_cases hn : oa.ty = .never
      · rw [ite_eq_left hn] at h ⊢
        simp only [Option.some.injEq] at h
        subst h; simp [swO, sw_app]
      · rw [ite_eq_right hn] at h ⊢
        split at h
        · rename_i n teq
          cases hen : Check.enumDecl p n with
          | none => rw [hen] at h; cases h
          | some en =>
            rw [hen] at h
            dsimp only at h ⊢
            by_cases hcov : (!coverOK en pats) = true
            · rw [ite_eq_left hcov] at h; cases h
            · rw [ite_eq_right hcov] at h ⊢
              cases hao : armOuts p C (d ++ B) en pats bodies with
              | none => rw [hao] at h; cases h
              | some outs =>
                rw [hao] at h
                obtain ⟨hOB, hao'⟩ := armOuts_om hB hP hH en pats bodies d outs hao
                  (ub_mono (PreLe.of_gle hgd)
                    (ub_sub (fun u hu' => by simp only [uses]; exact List.mem_append_right _ hu') hub))
                  (ub_mono (PreLe.of_gle hgd)
                    (ub_sub (fun u hu' => by simp only [suses]; exact List.mem_append_right _ hu') hsb))
                  (hu_mono (PreLe.of_gle hgd) hu)
                rw [hao']
                cases outs with
                | nil =>
                  simp only [List.map_nil, Option.some.injEq] at h ⊢
                  subst h; simp [swO, sw_app]
                | cons o0 os =>
                  have hOB0 : OB B d.length o0 := hOB o0 (by simp)
                  have hOBs : ∀ o' ∈ os, OB B d.length o' := fun o' hm => hOB o' (by simp [hm])
                  simp only [List.map_cons] at h ⊢
                  cases hj : joinArms p o0 os with
                  | none => rw [hj] at h; cases h
                  | some j =>
                    rw [hj] at h
                    rw [joinArms_OB_sw hB os o0 j hOB0 hOBs hj]
                    simp only [Option.some.injEq] at h ⊢
                    subst h
                    simp [swO]
        · cases h
  | .match_ _ (some mt) sc pats bodies, c, o, h, hub, hsb, hu => by
    cases sc with
    | read _ q =>
      simp only [chk] at h ⊢
      rw [matchPlace_om hB p c mt q]
      cases hmp : matchPlace p (c ++ B) mt q with
      | none => rw [hmp] at h; cases h
      | some r =>
        obtain ⟨n, sos, nu⟩ := r
        rw [hmp] at h
        simp only at h ⊢
        cases hen : Check.enumDecl p n with
        | none => rw [hen] at h; cases h
        | some en =>
          rw [hen] at h
          simp only at h ⊢
          split at h
          · cases h
          rename_i hcov
          rw [ite_eq_right hcov]
          split at h
          · cases h
          rename_i hnu
          rw [ite_eq_right hnu]
          cases hao : armRefs p C (c ++ B) en mt sos pats bodies with
          | none => rw [hao] at h; cases h
          | some outs =>
            rw [hao] at h
            obtain ⟨hOB, hao'⟩ := armRefs_om hB hP hH en mt sos pats bodies c outs hao
              (fun u hu' => hub u (by simp only [uses]; exact hu'))
              (fun u hu' => hsb u (by simp only [suses]; exact hu')) hu
            rw [hao']
            cases outs with
            | nil =>
              simp only [List.map_nil, Option.some.injEq] at h ⊢
              subst h; simp [swO, sw_app]
            | cons o0 os =>
              simp only [List.map_cons] at h ⊢
              exact joinArms_OB_sw hB os o0 o (hOB o0 (by simp)) (fun o' hm => hOB o' (by simp [hm])) h
    | _ => simp [chk] at h

theorem armOuts_om (hB : BOm B' B) (hP : PairOm p C N NS U) (hH : ∀ h ∈ p.handlers, U (handlerSig p h)) :
    ∀ (en : EnumDecl) (pats : List Pat) (bodies : List Expr) (c : Ctx) (outs : List Out),
      armOuts p C (c ++ B) en pats bodies = some outs →
      (∀ u ∈ usesArms p C N pats bodies, c.find u.1 = none → UseOK B' B u) →
      (∀ u ∈ susesArms pats bodies, c.find u.1 = none → SUseOK NS B' B u) →
      (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
      (∀ o ∈ outs, OB B c.length o) ∧ armOuts p C (c ++ B') en pats bodies = some (outs.map (swO B' B))
  | _, [], [], _, outs, h, _, _, _ => by
    simp only [armOuts, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hm => nomatch hm), by simp [armOuts]⟩
  | en, pat :: pats, body :: bodies, c, outs, h, hub, hsb, hu => by
    simp only [armOuts] at h ⊢
    cases hbs : armBinds en pat with
    | none => rw [hbs] at h; cases h
    | some bs =>
      rw [hbs] at h
      dsimp only at h ⊢
      rw [pushBinds_app] at h
      rw [pushBinds_app]
      cases hb : chk p C (pushBinds bs c ++ B) body with
      | none => rw [hb] at h; cases h
      | some ob =>
        rw [hb] at h
        have hbom := chk_om hB hP hH body (pushBinds bs c) ob hb
          (fun u hu' hn => by
            obtain ⟨hnb, hnc⟩ := pushBinds_find_none bs c u.1 hn
            refine hub u ?_ hnc
            simp only [usesArms]
            exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu', arm_keep hbs hnb⟩))
          (fun u hu' hn => by
            obtain ⟨hnb, hnc⟩ := pushBinds_find_none bs c u.1 hn
            refine hsb u ?_ hnc
            simp only [susesArms]
            exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu', arm_keep hbs hnb⟩))
          (hu_push bs c hu)
        obtain ⟨⟨d, hd, hgd⟩, harr⟩ := chk_sh hB.caps.1 hb
        have hdl : d.length = bs.length + c.length := by
          have := KW.Soundness.Ctx.GLe.length hgd
          rw [pushBinds_length] at this
          exact this
        have hlen : bs.reverse.length ≤ d.length := by
          rw [List.length_reverse]; omega
        have harr_eq : (ob.arr.filterMap (swR B' B)).map
              (fun r => {r with ctx := r.ctx.drop bs.length}) =
            (ob.arr.map (fun r => {r with ctx := r.ctx.drop bs.length})).filterMap (swR B' B) := by
          refine (filterMap_swR_map fun r hr => ?_).symm
          have hsh := harr r hr
          have hac := unit_arr_chk hesc body hb r hr
          rw [KW.Soundness.pushBinds_eq] at hsh hac
          rw [List.append_assoc] at hac
          have := swR_drop_of (B' := B') (fun z hz => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp hz; rfl) hsh hac
          simpa using this
        dsimp only at h
        rw [hd, popBinds_app p ob.ty bs.reverse d B hlen] at h
        cases hpb : popBinds p ob.ty bs.reverse d with
        | none => rw [hpb] at h; cases h
        | some G =>
          rw [hpb] at h
          simp only [Option.map_some] at h
          have hGl : G.length = c.length := by
            have := popBinds_len p ob.ty bs.reverse d G hpb
            rw [List.length_reverse] at this
            omega
          split at h
          · cases h
          rename_i hrf
          obtain ⟨P, hP1, hP2, hPl⟩ := prune_om hB G
          rw [hP1] at h
          cases hr : armOuts p C (c ++ B) en pats bodies with
          | none => rw [hr] at h; cases h
          | some os =>
            rw [hr] at h
            obtain ⟨hOSr, hrec⟩ := armOuts_om hB hP hH en pats bodies c os hr
              (fun u hu' hn => hub u (by simp only [usesArms]; exact List.mem_append_right _ hu') hn)
              (fun u hu' hn => hsb u (by simp only [susesArms]; exact List.mem_append_right _ hu') hn)
              hu
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨fun o ho => ?_, ?_⟩
            · rcases List.mem_cons.mp ho with rfl | ho'
              · exact ⟨P, rfl, hPl.trans hGl⟩
              · exact hOSr o ho'
            · rw [hbom]
              simp only [swO_ty, swO_ctx, swO_arr, swO_os]
              rw [hd, sw_app, popBinds_app p ob.ty bs.reverse d B' hlen, hpb]
              simp only [Option.map_some]
              rw [reachesFrom_om hB G, len_om hB G]
              simp only [hrf, Bool.false_eq_true, ↓reduceIte]
              rw [hP2, hrec]
              simp only [List.map_cons, swO, sw_app, Option.some.injEq]
              rw [harr_eq]
  | _, [], _ :: _, _, _, h, _, _, _ => by simp [armOuts] at h
  | _, _ :: _, [], _, _, h, _, _, _ => by simp [armOuts] at h

theorem armRefs_om (hB : BOm B' B) (hP : PairOm p C N NS U) (hH : ∀ h ∈ p.handlers, U (handlerSig p h)) :
    ∀ (en : EnumDecl) (mt : Bool) (sos : List Node) (pats : List Pat) (bodies : List Expr) (c : Ctx)
      (outs : List Out),
      armRefs p C (c ++ B) en mt sos pats bodies = some outs →
      (∀ u ∈ usesArms p C N pats bodies, c.find u.1 = none → UseOK B' B u) →
      (∀ u ∈ susesArms pats bodies, c.find u.1 = none → SUseOK NS B' B u) →
      (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
      (∀ o ∈ outs, OB B c.length o) ∧
        armRefs p C (c ++ B') en mt sos pats bodies = some (outs.map (swO B' B))
  | _, _, _, [], [], _, outs, h, _, _, _ => by
    simp only [armRefs, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hm => nomatch hm), by simp [armRefs]⟩
  | en, mt, sos, pat :: pats, body :: bodies, c, outs, h, hub, hsb, hu => by
    simp only [armRefs] at h ⊢
    cases hbs : armBinds en pat with
    | none => rw [hbs] at h; cases h
    | some bs =>
      rw [hbs] at h
      dsimp only at h ⊢
      rw [pushRefs_app] at h
      rw [pushRefs_app]
      cases hb : chk p C (pushRefs mt sos bs c ++ B) body with
      | none => rw [hb] at h; cases h
      | some ob =>
        rw [hb] at h
        have hbom := chk_om hB hP hH body (pushRefs mt sos bs c) ob hb
          (fun u hu' hn => by
            obtain ⟨hnb, hnc⟩ := pushRefs_find_none mt sos bs c u.1 hn
            refine hub u ?_ hnc
            simp only [usesArms]
            exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu', arm_keep hbs hnb⟩))
          (fun u hu' hn => by
            obtain ⟨hnb, hnc⟩ := pushRefs_find_none mt sos bs c u.1 hn
            refine hsb u ?_ hnc
            simp only [susesArms]
            exact List.mem_append_left _ (List.mem_filter.mpr ⟨hu', arm_keep hbs hnb⟩))
          (hu_pushRefs mt sos bs c hu)
        obtain ⟨⟨d, hd, hgd⟩, harr⟩ := chk_sh hB.caps.1 hb
        have hdl : d.length = bs.length + c.length := by
          have := KW.Soundness.Ctx.GLe.length hgd
          rw [pushRefs_length] at this
          exact this
        have hlen : bs.reverse.length ≤ d.length := by
          rw [List.length_reverse]; omega
        have harr_eq : (ob.arr.filterMap (swR B' B)).map
              (fun r => {r with ctx := r.ctx.drop bs.length}) =
            (ob.arr.map (fun r => {r with ctx := r.ctx.drop bs.length})).filterMap (swR B' B) := by
          refine (filterMap_swR_map fun r hr => ?_).symm
          have hsh := harr r hr
          have hac := unit_arr_chk hesc body hb r hr
          rw [KW.Soundness.pushRefs_eq] at hsh hac
          rw [List.append_assoc] at hac
          have := swR_drop_of (B' := B') (fun z hz => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp hz; rfl) hsh hac
          simpa using this
        dsimp only at h
        rw [hd, popRefs_app bs.reverse d B hlen] at h
        cases hpb : popRefs bs.reverse d with
        | none => rw [hpb] at h; cases h
        | some G =>
          rw [hpb] at h
          simp only [Option.map_some] at h
          have hGl : G.length = c.length := by
            have := popRefs_len bs.reverse d G hpb
            rw [List.length_reverse] at this
            omega
          split at h
          · cases h
          rename_i hrf
          obtain ⟨P, hP1, hP2, hPl⟩ := prune_om hB G
          rw [hP1] at h
          cases hr : armRefs p C (c ++ B) en mt sos pats bodies with
          | none => rw [hr] at h; cases h
          | some os =>
            rw [hr] at h
            obtain ⟨hOSr, hrec⟩ := armRefs_om hB hP hH en mt sos pats bodies c os hr
              (fun u hu' hn => hub u (by simp only [usesArms]; exact List.mem_append_right _ hu') hn)
              (fun u hu' hn => hsb u (by simp only [susesArms]; exact List.mem_append_right _ hu') hn)
              hu
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨fun o ho => ?_, ?_⟩
            · rcases List.mem_cons.mp ho with rfl | ho'
              · exact ⟨P, rfl, hPl.trans hGl⟩
              · exact hOSr o ho'
            · rw [hbom]
              simp only [swO_ty, swO_ctx, swO_arr, swO_os]
              rw [hd, sw_app, popRefs_app bs.reverse d B' hlen, hpb]
              simp only [Option.map_some]
              rw [reachesFrom_om hB G, len_om hB G]
              simp only [hrf, Bool.false_eq_true, ↓reduceIte]
              rw [hP2, hrec]
              simp only [List.map_cons, swO, sw_app, Option.some.injEq]
              rw [harr_eq]
  | _, _, _, [], _ :: _, _, _, h, _, _, _ => by simp [armRefs] at h
  | _, _, _, _ :: _, [], _, _, h, _, _, _ => by simp [armRefs] at h

theorem chkArgs_om (hB : BOm B' B) (hP : PairOm p C N NS U) (hH : ∀ h ∈ p.handlers, U (handlerSig p h)) :
    ∀ (es : List Expr) (c : Ctx) (done ts : List Ty) (r : Ctx × List Arr × Bool × List Node),
      chkArgs p C (c ++ B) done ts es = some r →
      (∀ u ∈ usesL p C N es, c.find u.1 = none → UseOK B' B u) →
      (∀ u ∈ susesL es, c.find u.1 = none → SUseOK NS B' B u) →
      (∀ x s', capSig ((c ++ B').find x) = some s' → U s') →
      chkArgs p C (c ++ B') done ts es =
        some (sw B' B r.1, r.2.1.filterMap (swR B' B), r.2.2.1, r.2.2.2)
  | [], c, done, ts, r, h, _, _, _ => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h ⊢; subst h; simp [sw_app]
    | cons => simp [chkArgs] at h
  | e :: es, c, done, ts, r, h, hub, hsb, hu => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h ⊢
      cases he : chk p C (c ++ B) e with
      | none => rw [he] at h; cases h
      | some oe =>
        rw [he] at h
        rw [chk_om hB hP hH e c oe he
          (ub_sub (fun u hu => by simp only [usesL]; exact List.mem_append_left _ hu) hub)
          (ub_sub (fun u hu => by simp only [susesL]; exact List.mem_append_left _ hu) hsb) hu]
        obtain ⟨⟨d, hd, hgd⟩, -⟩ := chk_sh hB.caps.1 he
        dsimp only at h ⊢
        rw [swO_ty oe, swO_ctx oe, swO_arr oe, swO_os oe]
        by_cases hab : (oe.ab && anyMd p done) = true
        · rw [ite_eq_left hab] at h; cases h
        · rw [ite_eq_right hab] at h
          have hab' : ¬ ((swO B' B oe).ab && anyMd p done) = true := by
            intro h'; apply hab
            simp only [Bool.and_eq_true] at h' ⊢
            refine ⟨?_, h'.2⟩
            cases h4 : oe.ab
            · rw [swO_ab_false h4] at h'; exact h'.1
            · rfl
          rw [ite_eq_right hab']
          by_cases hn : oe.ty = .never
          · rw [ite_eq_left hn] at h ⊢; simp only [Option.some.injEq] at h ⊢; subst h; rfl
          · rw [ite_eq_right hn] at h ⊢
            by_cases ht : oe.ty ≠ t
            · rw [ite_eq_left ht] at h; cases h
            · rw [ite_eq_right ht] at h ⊢
              have hub' := ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [usesL]; exact List.mem_append_right _ hu) hub)
              have hsb' := ub_mono (PreLe.of_gle hgd)
                (ub_sub (fun u hu => by simp only [susesL]; exact List.mem_append_right _ hu) hsb)
              rw [hd] at h; rw [hd, sw_app]
              by_cases hrt : isRefTy t = true
              · rw [ite_eq_left hrt] at h ⊢
                have hpre : ∀ X : Ctx, ("", Entry.ref ⟨t, oe.os, false, true⟩) :: (d ++ X) =
                    (("", Entry.ref ⟨t, oe.os, false, true⟩) :: d) ++ X := fun _ => rfl
                rw [hpre] at h; rw [hpre]
                cases hr : chkArgs p C ((("", Entry.ref ⟨t, oe.os, false, true⟩) :: d) ++ B)
                    (done ++ [t]) ts es with
                | none => rw [hr] at h; cases h
                | some r' =>
                  rw [hr] at h
                  rw [chkArgs_om hB hP hH es _ (done ++ [t]) ts r' hr (ub_cons hub' "" _) (ub_cons hsb' "" _)
                    (hu_cons (hu_mono (PreLe.of_gle hgd) hu) "" (fun _ h => by simp [capSig] at h))]
                  obtain ⟨⟨dr, hdr, hgr⟩, harr⟩ := chkArgs_sh hB.caps.1 hr
                  obtain ⟨Γr, arr, dead, os⟩ := r'
                  simp only at h hdr harr ⊢
                  subst hdr
                  cases dr with
                  | nil => exact absurd hgr id
                  | cons a dr' =>
                    obtain ⟨y, ea⟩ := a
                    rw [List.cons_append] at h
                    rw [sw_cons, sw_app]
                    cases ea with
                    | ref rr =>
                      simp only at h ⊢
                      rw [alive_om hB dr' p]
                      split at h
                      · rename_i hc
                        rw [ite_eq_left hc]
                        simp only [Option.some.injEq] at h ⊢; subst h
                        simp only [sw_app, List.filterMap_append, Prod.mk.injEq, true_and]
                        rw [(filterMap_swR_map fun a ha => swR_tail_of (by rfl) (harr a ha)
                          (unit_arr_args hesc es hr a ha)).symm]
                        exact ⟨rfl, trivial⟩
                      · cases h
                    | _ => simp at h
              · rw [ite_eq_right hrt] at h ⊢
                cases hr : chkArgs p C (d ++ B) (done ++ [t]) ts es with
                | none => rw [hr] at h; cases h
                | some r' =>
                  rw [hr] at h
                  rw [chkArgs_om hB hP hH es d (done ++ [t]) ts r' hr hub' hsb'
                    (hu_mono (PreLe.of_gle hgd) hu)]
                  obtain ⟨Γ', arr, dead, os⟩ := r'
                  simp only [Option.some.injEq] at h ⊢; subst h
                  simp [List.filterMap_append]
end

end om
end

end KW.Refine
