/-
Weir's clause frame node stays owned (`FrLive`, decision 2482) across abort points: the path
`unwind` records at a `with` of this unit kills only levels above it, the frame node sitting at
`OUTER` (`FrameNode`), and a crossed guard's block, W₂ code, keeps it by the statement at the
fuel it is checked with (`qs_unwind_fr`); `mergeAborted` joins both sides (`qs_edgeCheck_fr`).
The wrappers `chkExpr`/`chkBlock`/`chkChain` change only bookkeeping (`frE_succ`, …).
-/
module

public import KW.Refine.FrBase
public import KW.Refine.GuardCut
public import KW.Refine.SimSeqWrap

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow CTy Eff GuardFrame Local)

/-- The frame node is none of a guarded expression's block locals: no local the context binds
(decision 2482). -/
theorem frame_not_inner {p : Program} {s : St} {fr : Nat} (hw : WInv p s)
    (hfr : s.ctx.frame = some fr) (g : GuardFrame) : fr ∉ innerIds s.ctx g :=
  fun h => (hw.frame fr hfr).2.1 (innerIds_locIds h)

/-- The state a crossed guard's block is checked from keeps the frame node owned (decision
2482): the abort's flow with bound locals unowned, the abort paths below the guard. -/
theorem FrLive.cut {p : Program} {s : St} {g : GuardFrame} {o : List GuardFrame} (hw : WInv p s)
    (h : FrLive s) : FrLive (cutSt s g o (guardIn s.ctx g s.flow)) := fun fr hfr => by
  change s.ctx.frame = some fr at hfr
  refine ⟨?_, fun u F hF => (h fr hfr).2 u F (lookup_filter_lt hF).1⟩
  show (guardIn s.ctx g s.flow).get fr = true
  have hnp : fr ∉ innerPend s.ctx g := fun h' => (hw.frame fr hfr).2.2.1 (List.mem_of_mem_take h')
  have hnc : fr ∉ crossedNodes s.ctx g := fun h' => by
    have hk := (hw.frame fr hfr).2.2.2.1
    rcases (crossed_spec h').2 with h2 | h2 <;> rw [h2] at hk <;> cases hk
  rw [guardIn_get, ite_eq_right (by simp [frame_not_inner hw hfr g, hnp, hnc])]; exact (h fr hfr).1

set_option maxHeartbeats 8000000 in
/-- A quiet `unwind` to a `with` of this unit records a path owning the frame node where the
flow does (decision 2482): without a crossed guard it keeps every node at or below the target,
across the guard in force its block's run keeps it (`FrB`) and the kill spares it. -/
theorem qs_unwind_fr {p : Program} {n : Nat} {t : Int} {s : St} (hB : CtlB p n) (hF : FrB p n)
    (hw : WInv p s) :
    QS (Check.unwind (Check.chkBlock n) t) s fun r _ => ∀ st e, r = .ok (st, e) → t ∈ s.ctx.withs →
      FrLive s → ∀ fr, s.ctx.frame = some fr → st.get fr = true := by
  by_cases hx : GuardsLe s t
  · refine qs_mono (qs_unwind (fr_chkBlock n) hx) fun r s' ⟨_, hst⟩ st e hr ht hl fr hfr => ?_
    have hu := (hst st e hr).1
    have hnc : ¬ Crossed s.ctx t fr := fun ⟨g, hg, hlt, _⟩ => by have := hx g hg; omega
    rw [hu.2.1 fr hnc (frame_lv_le hw hfr ht)]; exact (hl fr hfr).1
  obtain ⟨g0, hg0, hlt0⟩ : ∃ g ∈ s.ctx.guards, t < g.level :=
    Classical.byContradiction fun hn => hx fun g hg => Int.not_lt.mp fun h => hn ⟨g, hg, h⟩
  rcases hw.stack with hgs | ⟨g, s1, hgs, hw1, hg1, hat, hsy, hex, hph⟩
  · rw [hgs] at hg0; cases hg0
  have hlt : t < g.level := by rw [hgs, List.mem_singleton] at hg0; subst hg0; exact hlt0
  have hf : s.ctx.guards.zipIdx.filter (fun x => decide (x.1.level > t)) = [(g, 0)] := by
    rw [hgs]; simp [hlt]
  have hcut : cutSt s g (s.ctx.guards.drop (0 + 1)) (guardIn s.ctx g s.flow) =
      cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow) := by rw [hgs, hg1]; rfl
  have hwc : WInv p (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) :=
    winv_cutSt ⟨hw1, .inl hg1⟩ hw hat hph
  have hgsc : GSyn (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) g.body :=
    ⟨hsy, .inl (by simp [cutSt, hg1])⟩
  have hb := qs_and (hB g.body _ (codeT_of_code _ hex) hwc hgsc)
    (hF g.body _ hex hwc hgsc)
  rw [← hcut] at hb
  refine qs_mono (qs_unwind_one (fr_chkBlock n) hw.mute hf fun _ => hb)
    fun r s' ⟨_, hok⟩ st e hr hrec hl fr hfr => ?_
  obtain ⟨_, s2, ⟨⟨hc2, -, -⟩, hf2⟩, _, hs', hka, -⟩ := hok st e hr
  rw [ite_eq_left hrec] at hs'; subst hs'
  have h2 := (hf2 (FrLive.cut hw hl) fr (by rw [hc2.frame]; exact hfr)).1
  have hsz : fr < s.ctx.locals.size := frame_lt hw hfr
  have h0 := Array.getElem?_eq_getElem hsz
  rw [hka.2.1 fr fun l hl' => ?_]
  · exact h2
  · change s2.ctx.locals[fr]? = some l at hl'
    rw [hc2.locals.same fr _ h0] at hl'; cases hl'
    exact frame_lv_le hw hfr hrec _ h0

set_option maxHeartbeats 8000000 in
/-- A quiet `edgeCheck` from a `WInv` state keeps the frame node owned (decision 2482): the flow
is the start's, each abort path recorded is `unwind`'s (`qs_unwind_fr`) or its join with one
recorded before. -/
theorem qs_edgeCheck_fr {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hF : FrB p n) (hw : WInv p s) :
    QS (Check.edgeCheck (Check.chkBlock n) here site line) s fun _ s' => FrLive s → FrLive s' := by
  unfold Check.edgeCheck
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_forIn_steps2
    (R := fun _ a => Ctl p s a ∧ WInv p a ∧ a.flow = s.flow ∧ (FrLive s → FrLive a))
    (fun _ _ => by fr_tac) ?_ here.aborts [] s ⟨Ctl.refl p s, hw, rfl, id⟩)
    fun _ a h _ _ => qs_pure h.2.2.2
  intro ⟨t, w⟩ done a ⟨hca, hwa, hfa, hla⟩
  dsimp only
  have hm : a.mute = 0 := hwa.mute
  qs_bindc
  apply qs_getFlow
  intro _ _
  split
  · exact qs_pure ⟨rfl, hca, hwa, hfa, hla⟩
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_and (qs_unwind_ctl hB (winv_landsSt (a.ctx.withs.contains t) hwa))
    (qs_unwind_fr hB hF (winv_landsSt (a.ctx.withs.contains t) hwa)))
    fun r a1 ⟨⟨hm2, hok⟩, hfu⟩ _ _ => ?_
  refine qs_xd (fr_recordCrossing _ (fr_chkBlock n) _ _) (xd_recordCrossing _ _ _) (fun _ => by fr_tac)
    fun X => ?_
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (landsSt (crossSt a1 X) a.ctx.guardLands) _
  have eb : Ctl p a1 (landsSt (crossSt a1 X) a.ctx.guardLands) :=
    (ctl_crossSt a1 X).trans (ctl_landsSt _ _)
  have ewb : WInv p a1 → WInv p (landsSt (crossSt a1 X) a.ctx.guardLands) :=
    fun h => winv_landsSt _ (winv_crossSt X h)
  have efl : (landsSt (crossSt a1 X) a.ctx.guardLands).flow = a1.flow := rfl
  have eab : (landsSt (crossSt a1 X) a.ctx.guardLands).aborted = a1.aborted := rfl
  have elo : (landsSt (crossSt a1 X) a.ctx.guardLands).ctx.locals = a1.ctx.locals := rfl
  generalize landsSt (crossSt a1 X) a.ctx.guardLands = a2 at eb ewb efl eab elo ⊢
  replace hm2 : a2.mute = a.mute := eb.keeps.mute.trans hm2
  rcases r with e | ⟨st, ended⟩
  · cases e <;> exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  obtain ⟨hc2, hw2, hf2, ha2, hfacts⟩ := hok st ended rfl
  replace hc2 : Ctl p a a2 := (ctl_landsSt a _).trans (hc2.trans eb)
  replace hw2 : WInv p a2 := ewb hw2
  replace hf2 : a2.flow = a.flow := efl.trans hf2
  replace ha2 : a2.aborted = a.aborted := eab.trans ha2
  have hst := hfu st ended rfl
  try dsimp only
  -- releasing the unwound owners is S6 R5 only (`unwindRelease_free`)
  have hprog : Check.usesMut a2.prog = false := hw2.prog ▸ hw2.mutFree.prog
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.unwindRelease_free hprog, pure_bind]
  -- each local the path ends owed is reported: quiet, it ends none
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  rcases ended with _ | ⟨x, xs⟩
  rotate_left
  · rw [List.forIn_cons]
    qs_bind0
    · fr_tac
    · intro r; cases r <;> fr_tac
    qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    exact qs_bind (fr_errBlamed _ _ _ _) (fun _ => fr_pure _) (qs_errBlamed (hm2.trans hm))
  rw [List.forIn_nil]
  refine qs_pure fun _ _ => ?_
  qs_bindc
  apply qs_getCtx
  intro _ _
  split
  case isFalse =>
    -- no `&mut` parameter keeps a path leaving the unit (decision 2460)
    qs_bindc; apply qs_getCtx; intro _ _
    simp only [hw2.mutFree.muts, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact qs_pure ⟨rfl, hca.trans hc2, hw2, hf2.trans hfa,
      fun h => FrLive.ctx hc2.frame hf2 ha2 (hla h)⟩
  rename_i hwt
  have ht : t ∈ a.ctx.withs := by rw [← hc2.withs]; simpa using hwt
  obtain ⟨hlg, -, hpd, hsz, -, hori⟩ := hfacts ht
  rw [← elo] at hlg
  rw [← elo] at hsz
  qs_bindc
  refine qs_noop (noop_unwoundHolders _ _ _) ?_
  intro _ _
  qs_bindc
  apply qs_get
  intro _ _
  try dsimp only
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (qs_mergeAborted (hm2.trans hm)) fun out a3 ⟨ha3, hne, hat⟩ _ _ => ?_
  subst a3
  qs_bindc
  apply qs_modify
  intro _ _
  have hout := merge_out hne hat
  have hp2 : a2.prog = p := hw2.prog
  have hext : AbExt p a2 { a2 with aborted := out } := fun u F0 hF0 => by
    obtain ⟨F', h1', k⟩ := merge_ext hne hat u F0 hF0
    refine ⟨F', h1', fun hd0 => ?_⟩
    obtain ⟨hd', h2', h3', h4'⟩ := k hd0
    exact ⟨hd', h2', fun id l hl hmd => h3' id l hl (by rw [hp2]; exact hmd), h4'⟩
  have hor : ∀ fr id, a.ctx.frame = some fr → id < a.ctx.locals.size → Unbound a id →
      fr ∈ a.flow.orig id → OrigOn a { a2 with aborted := out } fr id := fun fr id hfr hid hu h =>
    ⟨by show fr ∈ a2.flow.orig id; rw [hf2]; exact h, fun u F hF hd hn => by
      rcases hout u F hF with ⟨_, h'⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩⟩
      · rw [ha2] at h'; exact absurd h' hd
      · exact hori fr id hfr hid hu h
      · rw [ha2] at hF0; rw [hj.eq_of_dead (hn F0 hF0)]; exact hori fr id hfr hid hu h⟩
  have hc24 : Ctl p a { a2 with aborted := out } :=
    ⟨hc2.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), hc2.scopes, hc2.level, hc2.withs,
      hc2.guards, hc2.pending, hc2.clause, ⟨hc2.locals.1, hc2.locals.2⟩,
      fun id hid => hc2.pend id hid, hc2.ab.trans hext hc2.locals, hc2.frame, hc2.resumeTy, hor, hc2.hdr⟩
  have hw4 : WInv p { a2 with aborted := out } := by
    refine hw2.of_aborted (keeps_triv rfl rfl rfl rfl rfl rfl rfl) rfl rfl
      (fun u F hF => ?_) (fun u F hF id hid hlv => ?_) (fun u F hF => ?_) (fun u F hF j hj hk => ?_)
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact hw2.abKeys u F h
      · rw [hc2.withs]; exact ht
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, h⟩
      · exact hw2.abPend u F h id hid hlv
      · have hid' : id ∈ a.ctx.pending := hc2.pending ▸ hid
        have hlv' : lvlOf a id ≤ u := by
          rw [← LocExt.lvl hc2.locals (hwa.pendSz id hid')]; exact hlv
        have hst' : st.get id = a2.flow.get id := by rw [hpd id hid' hlv', hf2]
        rcases h with ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩
        · exact hst'
        · rw [hj.eq (by rw [hw2.abPend u F0 hF0 id hid hlv, hst']), hst']
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hj⟩⟩
      · exact hw2.abSz u F h
      · exact hsz
      · exact Nat.le_trans hj.size (Nat.max_le.mpr ⟨hw2.abSz _ F0 hF0, hsz⟩)
    · rcases hout u F hF with ⟨_, h⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨F0, hF0, hm'⟩⟩
      · exact (hw2.genU j hj hk).2.2 u F h
      · exact hlg j hj hk
      · exact hm'.unown ((hw2.genU j hj hk).2.2 _ F0 hF0) (hlg j hj hk)
  have hfl : FrLive s → FrLive { a2 with aborted := out } := fun h fr hfr => by
    have ha := hla h
    change a2.ctx.frame = some fr at hfr
    rw [hc2.frame] at hfr
    refine ⟨by show a2.flow.get fr = true; rw [hf2]; exact (ha fr hfr).1, fun u F hF => ?_⟩
    rcases hout u F hF with ⟨_, h'⟩ | ⟨_, ⟨_, hFs⟩ | ⟨F0, hF0, hj⟩⟩
    · rw [ha2] at h'; exact (ha fr hfr).2 u F h'
    · rw [hFs]; exact hst ht ha fr hfr
    · rw [ha2] at hF0; exact hj.and ((ha fr hfr).2 _ F0 hF0) (hst ht ha fr hfr)
  exact qs_pure ⟨rfl, hca.trans hc24, hw4, hf2.trans hfa, hfl⟩

/-- A quiet `pointCheck` from a `WInv` state keeps the frame node owned (decision 2482). -/
theorem qs_pointCheck_fr {p : Program} {n : Nat} {here : Eff} {site : String} {line : Nat}
    {s : St} (hB : CtlB p n) (hF : FrB p n) (hw : WInv p s) :
    QS (Check.pointCheck (Check.chkBlock n) here site line) s fun _ s' => FrLive s → FrLive s' :=
  qs_pointCheck_of hw.ownW (fr_edgeCheck _ (fr_chkBlock n) _ _ _) (qs_edgeCheck_fr hB hF hw)

/-! ## Fuel 0 and the wrappers -/

section
variable {p : Program} {n : Nat}

/-- `SeqEq` keeps `FrLive` (decision 2482). -/
theorem FrLive.seqEq {s s' : St} (h : SeqEq s s') : FrLive s → FrLive s' :=
  FrLive.ctx h.frame h.flow h.aborted

/-- A dead flow keeps its ownership (decision 2482). -/
theorem FrLive.dead {s : St} : FrLive s → FrLive (seqDead s) :=
  FrLive.of_eq rfl (fun _ _ => rfl) rfl

/-- The frame-ownership statements at fuel 0: `chkExpr`, `chkBlock` and `chkChain` report,
`chkKind` and `chkArgs` change nothing (decision 2482). -/
theorem fr_zero (p : Program) :
    FrE p 0 ∧ FrK p 0 ∧ FrB p 0 ∧ FrC p 0 ∧ FrA p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e s _ hw _; simp only [Check.chkExpr]
    exact qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)
  · intro e s _ hw _; simp only [Check.chkKind]; exact qs_pure id
  · intro e s _ hw _; simp only [Check.chkBlock]
    exact qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)
  · intro e blk s _ hw _; simp only [Check.chkChain]
    exact qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)
  · intro ts args extra line s _ hw _; simp only [Check.chkArgs]; exact qs_pure id

/-- `chkExpr (n+1)`: `chkKind n` between bookkeeping steps, then maybe a dead flow
(decision 2482). -/
theorem frE_succ (hK : FrK p n) : FrE p (n + 1) := by
  intro e s hw hwi hgs
  refine seq_qs_chkExpr hwi.kb fun s1 h1 _ => qs_mono (hK e s1 hw (h1.winv hwi) (hgs.mv h1.guards)) ?_
  intro i s2 hf s3 h3 _ _ _ _
  have h : FrLive s → FrLive s3 := fun h0 => FrLive.seqEq h3 (hf (FrLive.seqEq h1 h0))
  exact ⟨h, fun _ h0 => FrLive.dead (h h0)⟩

/-- `chkChain (n+2)`: through `chkKind n`, as `chkChain`'s state between its `modifyCtx` and
`chkExpr`'s prelude keeps the block (`keepBlock`), where no invariant holds (`WInv0.kb`,
decision 2482). -/
theorem frC_succ (hK : FrK p n) : FrC p (n + 2) := by
  intro e blk s hw hwi hgs
  refine seq_qs_chkChain hwi.kb fun s1 h1 _ => qs_mono (hK e s1 hw (h1.winv hwi) (hgs.mv h1.guards)) ?_
  intro i s2 hf s3 h3 _ _ _ _
  have h : FrLive s → FrLive s3 := fun h0 => FrLive.seqEq h3 (hf (FrLive.seqEq h1 h0))
  exact ⟨h, fun _ h0 => FrLive.dead (h h0)⟩

/-- `chkChain 1`: a bookkeeping step, then `chkExpr 0` reports (decision 2482). -/
theorem frC_one : FrC p 1 := by
  intro e blk s _ hw _
  simp only [Check.chkChain, Check.chkExpr]
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact qs_bind (fr_err _ _) (fun _ => fr_pure _) (qs_err hw.mute)

/-- `chkBlock (n+1)`: `chkExpr n`, then maybe a dead flow (decision 2482). -/
theorem frB_succ (hE : FrE p n) : FrB p (n + 1) := by
  intro e s hw hwi hgs
  exact seq_qs_chkBlock (qs_mono (hE e s hw hwi hgs) fun _ _ hf =>
    ⟨hf, fun _ h0 => FrLive.dead (hf h0)⟩)

end

end KW.Refine
