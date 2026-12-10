/-
Facts on the levels an abort point reaches (`ALv`), shared by the `seq`, `consume` and guard
slices.
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- An abort point by no op (`abort(v)`) reaches only its target. -/
theorem ALv.of_nil {s : St} {n : String} {t : Int} (h : ALv s n [] t) : NameLv s n t := by
  rcases h with h | ⟨_, _, _, o, ho, _⟩
  · exact h
  · cases ho

end KW.Refine
