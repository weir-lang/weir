/-
The kernel model's soundness theorem (core.md §9 "Proofs"). `KW/Soundness/Defs.lean` states it
(`NeverStuck`, `KernelSound`) and the configuration typing `WfState`; `KW/Soundness/Step.lean`
proves `wf_step_abort`, and `frag_sound`/`frag_runPath` for the checker `KW.W2.check₂` under any
certificate on any program in Kernel W₂ or Kernel W₄ with borrows of locals, of handler state,
borrow parameters and borrow results of functions, borrow parameters of ops and clauses, and op
results that borrow the frame or handler state (`W4.inW4o`, containing `W4.inW4oc`, `W4.inW4ocs`, `W4.inW4ob`,
`W4.inW4oa`, `W4.inW4a`, `W4.inW4r`, `W4.inW4p`, `W4.inW4f`, `W4.inW4e`, `W4.inW4b`, `W4.inW4l`,
W₃ and borrow-free W₄, `W4.inW4s`), specialised to `w2_sound`/`w2_runPath` (W₂),
`w3_sound`/`w3_runPath` (W₃),
`w4s_sound`/`w4s_runPath` (borrow-free W₄), `w4l_sound`/`w4l_runPath` (W₄ with borrows of
locals), `w4b_sound`/`w4b_runPath` (W₄ with borrows of `shared` handler state too),
`w4e_sound`/`w4e_runPath` (W₄ with borrows of exclusive handler state in clauses too),
`w4f_sound`/`w4f_runPath` (and in an exclusive handler's `finally` that installs no `with`),
`w4p_sound`/`w4p_runPath` (and one borrow parameter per function, its last),
`w4r_sound`/`w4r_runPath` (and borrow results of functions without capabilities),
`w4a_sound`/`w4a_runPath` (and borrow parameters anywhere, a call's operands after its first
borrow operand atomic), `w4oa_sound`/`w4oa_runPath` (and borrow parameters of ops and clauses),
`w4ob_sound`/`w4ob_runPath` (and op results that borrow the frame, without handler state),
`w4ocs_sound`/`w4ocs_runPath` (and op results that borrow `shared` handler state),
`w4oc_sound`/`w4oc_runPath` (and exclusive handler state, in an `exclOK` program none of whose
functions takes a capability), `w4o_sound`/`w4o_runPath` (and functions that take capabilities),
`w4g_sound`/`w4g_runPath` (and guards over borrows), `w4n_sound`/`w4n_runPath` (and `finally`
beside op results that borrow exclusive handler state), `w4m_sound`/`w4m_runPath` (and
`match &x {…}` of a local where no signature has a borrow, `W4.inW4m`),
`w4mb_sound`/`w4mb_runPath` (and `match &mut x {…}` with `*b = e`, `W4.inW4mb`),
`w4mc_sound`/`w4mc_runPath` (and `match &*o {…}` through a borrow local where no handler has
fields and no parameter may hold a payload borrow, `W4.inW4mc`), `w4md_sound`/`w4md_runPath`
(and `match &self.f {…}` where every handler with fields is `shared` without `finally`,
`W4.inW4md`), `w4me_sound`/`w4me_runPath` (and borrow results of functions beside
capabilities and handler fields, `W4.inW4me`), `w4mf_sound`/`w4mf_runPath` (and
`match &self.f {…}` of an exclusive handler where no handler with fields has a `finally`,
`W4.inW4mf`), `w4mg_sound`/`w4mg_runPath` (and `match &self.f {…}` where a handler with fields
and a `finally` is exclusive, its `finally` may borrow `self` and a clause names the field,
`W4.inW4mg`), `w4mh_sound`/`w4mh_runPath` (and handler fields beside borrow parameters none of
which may hold a borrow of a field's type, `W4.inW4mh`), `w4mi_sound`/`w4mi_runPath` (and
handler fields beside borrow parameters where code takes `&self.f` only of fields of no type a
parameter may hold a borrow of, `W4.inW4mi`), `w4mj_sound`/`w4mj_runPath` (and
`match &*o {…}` beside handler fields of which code takes no `&self.f`, `W4.inW4mj`),
`w4mk_sound`/`w4mk_runPath` (and payload borrows as operands, a parameter that may hold one last,
`W4.inW4mk`) and Kernel W₄ as proved, `W4.inW4` (step 7, decision 798): `wf_step_loan`,
`w4_sound`/`w4_runPath`.
The checks below fail the build if any comes to depend on `sorryAx` or on an axiom beyond Lean's
three.
-/
module

public import KW.Soundness.Step
public import KW.Soundness.Walk

@[expose] public section

/--
info: 'KW.Soundness.wf_step_abort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.wf_step_abort

/--
info: 'KW.Soundness.w2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w2_sound

/--
info: 'KW.Soundness.w2_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w2_runPath

/--
info: 'KW.Soundness.w3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w3_sound

/--
info: 'KW.Soundness.w3_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w3_runPath

/--
info: 'KW.Soundness.w4s_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4s_sound

/--
info: 'KW.Soundness.w4s_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4s_runPath

/--
info: 'KW.Soundness.w4l_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4l_sound

/--
info: 'KW.Soundness.w4l_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4l_runPath

/--
info: 'KW.Soundness.w4b_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4b_sound

/--
info: 'KW.Soundness.w4b_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4b_runPath

/--
info: 'KW.Soundness.w4e_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4e_sound

/--
info: 'KW.Soundness.w4e_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4e_runPath

/--
info: 'KW.Soundness.w4f_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4f_sound

/--
info: 'KW.Soundness.w4f_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4f_runPath

/--
info: 'KW.Soundness.w4p_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4p_sound

/--
info: 'KW.Soundness.w4p_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4p_runPath

/--
info: 'KW.Soundness.w4r_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4r_sound

/--
info: 'KW.Soundness.w4r_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4r_runPath

/--
info: 'KW.Soundness.w4a_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4a_sound

/--
info: 'KW.Soundness.w4a_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4a_runPath

/--
info: 'KW.Soundness.w4oa_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4oa_sound

/--
info: 'KW.Soundness.w4oa_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4oa_runPath

/--
info: 'KW.Soundness.w4ob_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4ob_sound

/--
info: 'KW.Soundness.w4ob_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4ob_runPath

/--
info: 'KW.Soundness.w4ocs_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4ocs_sound

/--
info: 'KW.Soundness.w4ocs_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4ocs_runPath

/--
info: 'KW.Soundness.w4oc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4oc_sound

/--
info: 'KW.Soundness.w4oc_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4oc_runPath

/--
info: 'KW.Soundness.w4o_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4o_sound

/--
info: 'KW.Soundness.w4o_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4o_runPath

/--
info: 'KW.Soundness.w4g_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4g_sound

/--
info: 'KW.Soundness.w4g_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4g_runPath

/--
info: 'KW.Soundness.w4n_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4n_sound

/--
info: 'KW.Soundness.w4n_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4n_runPath

/--
info: 'KW.Soundness.w4m_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4m_sound

/--
info: 'KW.Soundness.w4m_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4m_runPath

/--
info: 'KW.Soundness.w4mb_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mb_sound

/--
info: 'KW.Soundness.w4mb_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mb_runPath

/--
info: 'KW.Soundness.w4mc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mc_sound

/--
info: 'KW.Soundness.w4mc_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mc_runPath

/--
info: 'KW.Soundness.w4md_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4md_sound

/--
info: 'KW.Soundness.w4md_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4md_runPath

/--
info: 'KW.Soundness.w4me_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4me_sound

/--
info: 'KW.Soundness.w4me_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4me_runPath

/--
info: 'KW.Soundness.w4mf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mf_sound

/--
info: 'KW.Soundness.w4mf_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mf_runPath

/--
info: 'KW.Soundness.w4mg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mg_sound

/--
info: 'KW.Soundness.w4mg_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mg_runPath

/--
info: 'KW.Soundness.w4mh_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mh_sound

/--
info: 'KW.Soundness.w4mh_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mh_runPath

/--
info: 'KW.Soundness.w4mi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mi_sound

/--
info: 'KW.Soundness.w4mi_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mi_runPath

/--
info: 'KW.Soundness.w4mj_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mj_sound

/--
info: 'KW.Soundness.w4mj_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mj_runPath

/--
info: 'KW.Soundness.w4mk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mk_sound

/--
info: 'KW.Soundness.w4mk_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4mk_runPath

/--
info: 'KW.Soundness.wf_step_loan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.wf_step_loan

/--
info: 'KW.Soundness.w4_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4_sound

/--
info: 'KW.Soundness.w4_runPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.w4_runPath
