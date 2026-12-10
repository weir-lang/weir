/-
Weir's clause frame node stays owned (`FrLive`, decision 2482) across the steps that keep the
context's frame node and touch no ownership but that of a bound, pending or fresh local, none of
which is the frame node (`WInv0.frame`), and across abort records killing only levels above a
`with` of this unit, the frame node sitting at `OUTER` (`FrameNode`).
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow Local Binding)

/-- The frame node is no local the context binds (decision 2482). -/
theorem frame_ne_bound {p : Program} {s : St} {fr id : Nat} (hw : WInv p s)
    (hfr : s.ctx.frame = some fr) (hid : id ∈ locIds (binds s.ctx)) : fr ≠ id :=
  fun e => (hw.frame fr hfr).2.1 (e ▸ hid)

/-- The frame node is no pending operand (decision 2482). -/
theorem frame_ne_pend {p : Program} {s : St} {fr id : Nat} (hw : WInv p s)
    (hfr : s.ctx.frame = some fr) (hid : id ∈ s.ctx.pending) : fr ≠ id :=
  fun e => (hw.frame fr hfr).2.2.1 (e ▸ hid)

/-- The frame node is older than the locals' end (decision 2482). -/
theorem frame_lt {p : Program} {s : St} {fr : Nat} (hw : WInv p s) (hfr : s.ctx.frame = some fr) :
    fr < s.ctx.locals.size :=
  (hw.frame fr hfr).1

/-- The frame node's level is at or below every `with` of the unit (`FrameNode`, decision 2482). -/
theorem frame_lv_le {p : Program} {s : St} {fr : Nat} {t : Int} (hw : WInv p s)
    (hfr : s.ctx.frame = some fr) (ht : t ∈ s.ctx.withs) :
    ∀ l, s.ctx.locals[fr]? = some l → l.level ≤ t := by
  obtain ⟨-, -, -, hfn⟩ := hw.frame fr hfr
  intro l hl
  have e : s.ctx.locals.getD fr default = l := by simp [Array.getD_eq_getD_getElem?, hl]
  rw [← e, hfn.2.1]; exact hfn.2.2.2.2.2.1 t ht

/-- `FrLive` along a step that keeps the context and the abort paths and only grows origins
(decision 2482). -/
theorem FrLive.sameJ {s s' : St} (h : SameJ s s') : FrLive s → FrLive s' :=
  FrLive.of_eq (by rw [h.ctx]) (fun _ _ => h.flow.get _) h.aborted

/-- `FrLive` along a step that changes only what no rule reads back (decision 2482). -/
theorem FrLive.same {s s' : St} (h : Same s s') : FrLive s → FrLive s' :=
  FrLive.sameJ h.sameJ

/-- Unowning a bound local keeps `FrLive` (decision 2482). -/
theorem FrLive.setBound {p : Program} {s : St} {id : Nat} {b : Bool} (hw : WInv p s)
    (hid : id ∈ locIds (binds s.ctx)) : FrLive s → FrLive { s with flow := s.flow.set id b } :=
  FrLive.set fun _ hfr => frame_ne_bound hw hfr hid

/-- What a consuming form leaves (`cons_ctl`'s state) keeps `FrLive` (decision 2482). -/
theorem FrLive.cons {p : Program} {s s' : St} {id : Nat} {x : String} (hw : WInv p s)
    (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hs : SameJ { s with flow := s.flow.set id false } s') : FrLive s → FrLive s' :=
  fun h => FrLive.sameJ hs (FrLive.setBound hw (find_loc_mem hb) h)

end KW.Refine
