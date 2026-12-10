/-
`certify_sound`: a program `KW.Certify.certify` accepts never gets stuck, by `w2_sound`,
`w3_sound` or `w4_sound` on the fragment `KW.Certify.fragment` names (docs/research/certify.md).
Its only hypothesis is the decided `certify p = true`: no side condition on fuel, rounds, instance
limits or names, and nothing about `KW.check`, whose bounds only build the certificate.
-/
module

public import KW.Certify
public import KW.Soundness.Step

@[expose] public section

namespace KW.Soundness

open KW.Certify

theorem certify_sound {p : Program} (h : certify p = true) : NeverStuck p := by
  simp only [certify, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨r, hr⟩, hck⟩ := h
  unfold fragment at hr
  split at hr
  · exact w2_sound hck ‹_›
  · split at hr
    · exact w3_sound hck ‹_›
    · split at hr
      · exact w4_sound hck ‹_›
      · cases hr

/--
info: 'KW.Soundness.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KW.Soundness.certify_sound

end KW.Soundness
