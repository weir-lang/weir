/-
The soundness claim on Kernel WR (research/s6-kernel-regions.md §5 P4; `KW/WR.lean`), stated and not
yet proved, as `KernelSound` is: a WR program `check₂` accepts under any certificate reaches no
stuck state. Its proof is `frag_sound` once `Frag` admits WR: P2's configuration typing of regions
(`RegReal`) and P3's transitions.
-/
module

public import KW.WR
public import KW.Soundness.Defs

@[expose] public section

namespace KW.Soundness

open W2

/-- Kernel WR is sound for `check₂`: stated, not proved (core.md §9 "Proofs"). -/
def WRSound : Prop :=
  ∀ (p : Program) (C : Cert), check₂ p C = true → WR.inWR p = true → NeverStuck p

end KW.Soundness
