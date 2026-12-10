/-
S2b (decision 3522): the simulation of `*b = e`. Decision 6535 takes the write out of S1 code
(`codeS1`): `check₂` kills at it every shared borrow reaching the scrutinee (`Ctx.writtenThrough`,
decision 6511), and weir's state need not hold a dead node among such a borrow's own origins (its
loan of the scrutinee may sit in a borrow it reaches), which `Corr`'s dead-holder exemption reads.
`All p C n` at the fuel below.
-/
module

public import KW.Refine.SimAllDefs

@[expose] public section

namespace KW.Refine

section
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- The simulation of `*b = e`: no S1 code is one (decision 6535). -/
theorem simK_asgDeref (_hn : All p C n) : ∀ (l : Nat) (b : String) (rhs : Expr),
    3 * wd (.assign l (.deref (.var b)) rhs) < n + 2 →
    SimAt p C (Check.chkKind (n + 1)) (.assign l (.deref (.var b)) rhs)
      (n + 1 + 1 - 3 * wd (.assign l (.deref (.var b)) rhs)) := by
  intro l b rhs _ s Γ cm mk hw
  simp [codeS1] at hw

end

end KW.Refine
