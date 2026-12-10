/-
`Inert` (the unit is left as it was) for the helpers the `with` case steps over.
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem inert_freshUid : Inert Check.freshUid := by
  intro s; exact ⟨fr_freshUid s, rfl, rfl, rfl⟩
in_register inert_freshUid
theorem inert_sigWhy (h i) : Inert (Check.sigWhy h i) := by unfold Check.sigWhy; in_tac
in_register inert_sigWhy
theorem inert_handlerSig (h ed i) : Inert (Check.handlerSig h ed i) := by unfold Check.handlerSig; in_tac
in_register inert_handlerSig
set_option maxHeartbeats 2000000 in
theorem inert_answerCheck (hi h b l) : Inert (Check.answerCheck hi h b l) := by
  unfold Check.answerCheck; in_tac
in_register inert_answerCheck
theorem inert_resumeCheck (hi h e lv l) : Inert (Check.resumeCheck hi h e lv l) := by
  unfold Check.resumeCheck; in_tac
in_register inert_resumeCheck
theorem inert_frameAllocCancel (h e u lv l) : Inert (Check.frameAllocCancel h e u lv l) := by
  unfold Check.frameAllocCancel; in_tac
in_register inert_frameAllocCancel

end KW.Refine
