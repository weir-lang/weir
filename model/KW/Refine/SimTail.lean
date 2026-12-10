/-
The tail statements (`Tails`) at every fuel: a `linear`/`once` clause's body, by induction on
fuel, dispatching `chkKind`'s cases to the tail case lemmas (`resume`, `cancel`, `let`, `;`, `if`,
`match`, `match &*o`) and W₂ code or deref reads to the expression simulation.
-/
module

public import KW.Refine.SimTailCases
public import KW.Refine.SimTailIf
public import KW.Refine.SimTailMatchRef

@[expose] public section

namespace KW.Refine

section
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem tailK_succ (hf : n < Check.fuel) (h : AllLe p C n) (hT : TailsLe p C n) :
    TailK p C (n + 1) := by
  have hn := h n (Nat.le_refl n)
  have tn := hT n (Nat.le_refl n)
  have hS := simK_succ hf h
  have hCt := ctlK_succ h
  have hG := goodK_succ hf h
  intro e hd
  cases e with
  | resume l k v => exact tailK_resume hn.simE hn.ctlE hn.goodE hn.ctlB l k v hd
  | cancel l k => exact tailK_cancel hn.ctlB l k
  | let_ l x ann a b => exact tailK_let hn.simE hn.ctlE hn.ctlC tn.tailC hn.frE l x ann a b hd
  | seq l a b => exact tailK_seq hn.simE hn.ctlE hn.ctlC tn.tailC hn.frE l a b hd
  | if_ l c t e => exact tailK_if h hT l c t e hd
  | match_ l b x pats bodies =>
    match b with
    | none => exact tailK_match h hT l x pats bodies hd
    | some b => exact tailK_matchSome h hT l b x pats bodies hd
  | _ =>
    exact tail_w2 (hS _ hd) (hCt _) (hG _ hd) (fun _ h => by simpa [tailS] using h)
      (fun _ h => by simpa [contUseS] using h)

theorem tails_succ (hf : n < Check.fuel) (h : AllLe p C n) (hT : TailsLe p C n) :
    Tails p C (n + 1) := by
  have tn := hT n (Nat.le_refl n)
  refine ⟨tailE_succ tn.tailK, tailK_succ hf h hT, tailB_succ tn.tailE, ?_⟩
  cases n with
  | zero => exact fun e _ h => absurd h (by omega)
  | succ m => exact tailC_succ (hT m (by omega)).tailK

end

/-- The tail statements at every fuel up to weir's. -/
theorem tails_fuel {p : Program} {C : W2.Cert} (hA : ∀ m ≤ Check.fuel, All p C m) :
    ∀ n ≤ Check.fuel, Tails p C n := by
  have : ∀ n ≤ Check.fuel, TailsLe p C n := by
    intro n
    induction n with
    | zero => intro _ m hm; rw [Nat.le_zero.mp hm]; exact tails_zero
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact ih (by omega) m (Nat.lt_succ_iff.mp h)
      · rw [Nat.le_antisymm hm h]
        exact tails_succ (by omega) (fun m hm => hA m (by omega)) (ih (by omega))
  exact fun n hn => this n hn n (Nat.le_refl n)

end KW.Refine
