/-
The bundle of every simulation, frame, site, no-stale-name and frame-ownership statement at one fuel (`All`), and
up to it (`AllLe`): the hypotheses a `chkKind` case at `n + 1` may use.
-/
module

public import KW.Refine.Stale

@[expose] public section

namespace KW.Refine

/-- Every statement at fuel `n`. -/
structure All (p : Program) (C : W2.Cert) (n : Nat) : Prop where
  simE : SimE p C n
  simK : SimK p C n
  simB : SimB p C n
  simC : SimC p C n
  simA : SimA p C n
  ctlE : CtlE p n
  ctlK : CtlK p n
  ctlB : CtlB p n
  ctlC : CtlC p n
  ctlA : CtlA p n
  goodE : GoodE p C n
  goodK : GoodK p C n
  goodB : GoodB p C n
  goodC : GoodC p C n
  goodA : GoodA p C n
  nstE : NStE p n
  nstK : NStK p n
  nstB : NStB p n
  nstC : NStC p n
  nstA : NStA p n
  /-- Weir's clause frame node stays owned across W₂ code (decision 2482). -/
  frE : FrE p n
  frK : FrK p n
  frB : FrB p n
  frC : FrC p n
  frA : FrA p n

/-- Every statement at every fuel up to `n`. -/
def AllLe (p : Program) (C : W2.Cert) (n : Nat) : Prop := ∀ m ≤ n, All p C m

end KW.Refine
