/-
`check_refines_check₂` and `KernelSound` on W₂ and on W₃ (core.md §9 "Proofs"): a W₂ or W₃
program that `KW.check` accepts never reaches a stuck state, under the side conditions below. The checks below
fail the build if any theorem comes to depend on `sorryAx` or an axiom beyond Lean's three.
-/
module

public import KW.Refine.SimAll
public import KW.Refine.SimTail
public import KW.Refine.Main
public import KW.Refine.MutedUnits

@[expose] public section

namespace KW.Refine

/-- The tails of `linear`/`once` clauses, at every fuel up to weir's (`tails_fuel`). -/
theorem tailB_fuel {p : Program} (C : W2.Cert) : ∀ m ≤ Check.fuel, TailB p C m :=
  fun m hm => (tails_fuel (C := C) all_fuel m hm).tailB

/-- `KW.check` refines `check₂` on W₂ ∪ W₃ under W₃'s side conditions (`W3.ContSyn`,
`W3.CancelLive`, each vacuous on W₂): the expression simulation holds at every fuel up to weir's
(`all_fuel`), and so does the simulation of suspending clauses' tails (`tails_fuel`); the
converged answers are concrete (`mut_answersOK`) and not `!` (`mut_answersLive`). `hps`: where
some function never pauses through an op its bounds let suspend, `check₂` still counts the edge
that `KW.check` leaves out, and nothing is claimed. -/
theorem check_refines_check₂_W3 {p : Program} (hfr : FragW3 p) (hcs : W3.ContSyn p)
    (hcl : W3.CancelLive p)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p) (hconv : ∃ K, Converged p K)
    (hlen : (rootsOf p).length ≤ Check.maxInsts) (hps : ∀ K, Converged p K → CallsPause p K)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) :
    ∃ C, W2.check₂ p C = true :=
  let hn := (unit_declsOK (checkProgram_parts (checkProgram_nil hc)).1).names
  check_refines_check₂ (fun _ => all_fuel) tailB_fuel hfr ⟨hcs, hcl⟩ hc hf hs hconv hlen
    (mut_answersOK (.inl hfr) (.of hfr) hn) (mut_answersLive (.inl hfr) (.of hfr) hn) hps hfn hhn
    hroot

/-- `KW.check` refines `check₂` on W₂, under the W₂ side conditions only. -/
theorem check_refines_check₂_W2 {p : Program} (hw : W2.inW2 p = true)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p) (hconv : ∃ K, Converged p K)
    (hlen : (rootsOf p).length ≤ Check.maxInsts) (hps : ∀ K, Converged p K → CallsPause p K)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) :
    ∃ C, W2.check₂ p C = true :=
  check_refines_check₂_W3 (.inl hw) (W3.w3Side_of_inW2 hw).1 (W3.w3Side_of_inW2 hw).2 hc hf hs hconv
    hlen hps hfn hhn hroot

/-- `KernelSound` restricted to W₂, about `KW.check`, under the same side conditions. -/
theorem kw_check_sound {p : Program} (hw : W2.inW2 p = true)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p) (hconv : ∃ K, Converged p K)
    (hlen : (rootsOf p).length ≤ Check.maxInsts) (hps : ∀ K, Converged p K → CallsPause p K)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) :
    Soundness.NeverStuck p :=
  Soundness.w2_sound (check_refines_check₂_W2 hw hc hf hs hconv hlen hps hfn hhn hroot).choose_spec
    hw

/-- `KernelSound` on W₂ ∪ W₃, about `KW.check`, under W₃'s side conditions (`W3.ContSyn`,
`W3.CancelLive`) and W₂'s. -/
theorem kw_check_sound_W3 {p : Program} (hfr : FragW3 p) (hcs : W3.ContSyn p)
    (hcl : W3.CancelLive p)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p) (hconv : ∃ K, Converged p K)
    (hlen : (rootsOf p).length ≤ Check.maxInsts) (hps : ∀ K, Converged p K → CallsPause p K)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) :
    Soundness.NeverStuck p :=
  Soundness.frag_sound
    (check_refines_check₂_W3 hfr hcs hcl hc hf hs hconv hlen hps hfn hhn hroot).choose_spec
    hfr.frag

end KW.Refine

/--
info: 'KW.Refine.check_refines_check₂_W2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.check_refines_check₂_W2

/--
info: 'KW.Refine.kw_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.kw_check_sound

/--
info: 'KW.Refine.check_refines_check₂_W3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.check_refines_check₂_W3

/--
info: 'KW.Refine.kw_check_sound_W3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.kw_check_sound_W3

/--
info: 'KW.Refine.all_fuel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.all_fuel

/--
info: 'KW.Refine.GH.ctl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.GH.ctl

/--
info: 'KW.Refine.GH.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.GH.extend

/--
info: 'KW.Refine.GStack.extend' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.GStack.extend

/--
info: 'KW.Refine.GStack.ctl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.GStack.ctl

/--
info: 'KW.Refine.qs_unwind_ctl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.qs_unwind_ctl

/--
info: 'KW.Refine.qs_edgeCheck_ctl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.qs_edgeCheck_ctl

/--
info: 'KW.Refine.qs_pointCheck_ctl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.qs_pointCheck_ctl

/--
info: 'KW.Refine.CrossRec.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.CrossRec.ext

/--
info: 'KW.Refine.CrossAb.back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.CrossAb.back

/--
info: 'KW.Refine.qs_edgeCheck_sim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.qs_edgeCheck_sim

/--
info: 'KW.Refine.cross_corr_md' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.cross_corr_md

/--
info: 'KW.Refine.crossAb_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.crossAb_edge

/--
info: 'KW.Refine.corr_gle_abortFreeTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.corr_gle_abortFreeTo

/--
info: 'KW.Refine.crossOk_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.crossOk_edge

/--
info: 'KW.Refine.cutB_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.cutB_of

/--
info: 'KW.Refine.GInst.rescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Refine.GInst.rescope

/--
info: 'KW.W4.w4Side_of_inW3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms KW.W4.w4Side_of_inW3

/--
info: 'KW.W4.w4Side_of_inW2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms KW.W4.w4Side_of_inW2
