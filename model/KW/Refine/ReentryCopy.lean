/-
check₂'s re-entry test in slice B-a (round 3715, decision 3752): a clause names only copy fields
(`DeclW3.clauseCopy`) while `finally`'s ownership list holds only non-copy ones (`FieldsRel`), so
`reentryOk` passes on every related context, whatever the use enters.
-/
module

public import KW.Refine.Rel
public import KW.Refine.FragFacts
public import KW.Refine.ReentrySim

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- In B-a every re-entry check passes on a context refining a related one (`GLe` keeps the
names of a `finally` `self`'s fields). -/
theorem reentryOk_copy {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ Γ' : W2.Ctx}
    {mk : List Bool} (hd : DeclW3 p) (h : CorrN p s f G X ν cm bs Γ mk)
    (hg : Soundness.Ctx.GLe p Γ' Γ) (E : List Nat) : Γ'.reentryOk p E = true := by
  induction h generalizing Γ' with
  | nil =>
    cases Γ' with
    | nil => rfl
    | cons _ _ => exact hg.elim
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih
  | inst _ _ _ _ _ _ _ ih | self _ _ _ ih | ref _ _ _ _ _ ih =>
    match Γ', hg with
    | (_, e') :: _, ⟨_, he, hg'⟩ =>
      have ih' := ih hg'
      cases e' <;> simp only [Soundness.Entry.GLe] at he <;> simpa [W2.Ctx.reentryOk] using ih'
  | @selfS _ _ hn own _ _ _ _ _ h3 _ ih =>
    match Γ', hg with
    | (_, e') :: _, ⟨_, he, hg'⟩ =>
      have ih' := ih hg'
      cases e' with
      | selfS hn' own' =>
        obtain ⟨rfl, hnames, -⟩ := he
        cases own' with
        | none => simpa [W2.Ctx.reentryOk] using ih'
        | some gs =>
          cases own with
          | none => simp at hnames
          | some fs =>
            simp only [Option.map_some, Option.some.injEq] at hnames
            obtain ⟨-, -, ws, -, -, hfr, -, -⟩ := h3
            simp only [W2.Ctx.reentryOk, ih', Bool.and_true, Bool.or_eq_true]
            right
            cases hfh : findHandler p hn' with
            | none => rfl
            | some hd' =>
              simp only [Option.map_some, Option.getD_some, List.all_eq_true, bne_iff_ne, ne_eq]
              intro x hx hlk
              have hxg : x ∈ gs.map (·.1) := mem_of_lookup hlk
              rw [hnames] at hxg
              obtain ⟨b, hb⟩ := lookup_of_mem hxg
              obtain ⟨_, -, t, -, hft, hct, -⟩ := hfr.lookup_fs hb
              obtain ⟨cl, hcl, hxc⟩ := List.mem_flatMap.mp hx
              have hmem : hd' ∈ p.handlers := List.mem_of_find?_eq_some hfh
              have hname : hd'.name = hn' := by
                have := List.find?_some hfh
                simpa using this
              have := hd.clauseCopy hd' hmem cl hcl x hxc t (by rw [hname]; exact hft)
              rw [hct] at this; cases this
      | _ => exact he.elim

end KW.Refine
