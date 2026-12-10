/-
The refinement's side conditions about weir's model checker run (the integrator discharges or
keeps them as hypotheses of `check_refines_check₂`).
-/
module

public import KW.Refine.Bridge
public import KW.Refine.SimDefs

@[expose] public section

namespace KW.Refine
open KW.Check

/-- Side condition: the answers the converged round's known summaries fix for handlers are
concrete types (no error type inside), as `Inv.answers` needs at every unit's start. -/
def AnswersOKAt (p : Program) : Prop := ∀ K, Converged p K → AnswersOK K

/-- Side condition: no function binds a capability or value parameter named `self` (weir's parser
reserves it; the model's AST does not), so `Inv.noself` holds at a function's entry. -/
def FnNames (p : Program) : Prop :=
  ∀ fd ∈ p.fns, ∀ x ∈ fd.caps.map (·.name) ++ fd.params.map (·.name), x ≠ "self"

end KW.Refine
