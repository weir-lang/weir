/-
A quiet `with` run past its body, read back at its start (`wm_run`): the states at its two
`pointCheck`s (the held value pushed; after `release` and the clauses) and at its end.
-/
module

public import KW.Refine.SimWithMainBase

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

section
variable {p : Program} {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St}
  {i : Check.Info} {s' : St}

/-- The `with` run's states after the merge, at its two `pointCheck`s and at its end. -/
structure WRun (p : Program) (tr : WithTr m l c hn caps body s i s') : Prop where
  h4 : With4 p tr
  ctx6 : tr.s6.ctx = { tr.s4.ctx with level := tr.s4.ctx.level - 1, withs := tr.s4.ctx.withs.drop 1 }
  ab6 : ∀ u, u ≠ s.ctx.level → tr.s6.aborted.lookup u = tr.s4.aborted.lookup u
  pf6 : ∀ id ∈ s.ctx.pending, tr.s6.flow.get id = s.flow.get id
  /-- the held value pushed, `finally`'s edges checked -/
  b8 : binds tr.s8.ctx = binds s.ctx
  ws8 : tr.s8.ctx.withs = s.ctx.withs
  g8 : tr.s8.ctx.guards = s.ctx.guards
  cl8 : tr.s8.ctx.clause = s.ctx.clause
  l68 : LocExt tr.s6 tr.s8
  l8 : LocExt s tr.s8
  p8 : ∀ id ∈ s.ctx.pending, id ∈ tr.s8.ctx.pending
  f8 : ∀ id, id < s.ctx.locals.size → tr.s8.flow.get id = tr.s6.flow.get id
  /-- the body's locals too keep their ownership (G2 (c): what an abort unwound stays unowned) -/
  f8' : ∀ id, id < tr.s4.ctx.locals.size → tr.s8.flow.get id = tr.s6.flow.get id
  d8 : tr.s8.flow.dead = tr.s6.flow.dead
  a8 : tr.s8.aborted = tr.s6.aborted
  /-- the held value's node is fresh: an older local keeps its origins (decision 2482) -/
  o8 : ∀ id, id < tr.s4.ctx.locals.size → ∀ x, x ∈ tr.s6.flow.orig id → x ∈ tr.s8.flow.orig id
  w8 : WInv p tr.s8
  held8 : tr.withTy.plain = false → ∃ N, N ∈ tr.s8.ctx.pending ∧ tr.s8.flow.get N = true ∧
    (tr.s8.ctx.locals.getD N default).ty = tr.withTy ∧ lvlOf tr.s8 N = s.ctx.level
  /-- from the start, the held value the only operand pushed -/
  lr8 : call_LR p s tr.s8
  pk8 : ∀ id ∈ tr.s8.ctx.pending, id ∉ s.ctx.pending →
    ∃ l, tr.s8.ctx.locals[id]? = some l ∧ l.kind = .pending
  c89 : Ctl p tr.s8 tr.s9
  f9 : tr.s9.flow = tr.s8.flow
  /-- the held value released, the clauses checked, their escaping edges checked -/
  ctx11 : tr.s10.ctx = { tr.s9.ctx with pending := s.ctx.pending }
  f11 : ∀ id, id < s.ctx.locals.size → tr.s10.flow.get id = tr.s9.flow.get id
  f11' : ∀ id, id < tr.s4.ctx.locals.size → tr.s10.flow.get id = tr.s9.flow.get id
  d11 : tr.s10.flow.dead = tr.s9.flow.dead
  a11 : tr.s10.aborted = tr.s9.aborted
  /-- the held value's pending local, made after `tr.s4`, holds nothing more -/
  o11 : ∀ id, id < tr.s4.ctx.locals.size → tr.s10.flow.orig id = tr.s9.flow.orig id
  w11 : WInv p tr.s10
  lr10 : call_LR p s tr.s10
  c1112 : Ctl p tr.s10 tr.s12
  f12 : tr.s12.flow = tr.s10.flow
  /-- the end -/
  ctx' : s'.ctx = tr.s12.ctx
  f' : ∀ id, id < s.ctx.locals.size → s'.flow.get id = tr.s12.flow.get id
  /-- the end only unowns -/
  u' : ∀ id, tr.s12.flow.get id = false → s'.flow.get id = false
  d' : s'.flow.dead = tr.s12.flow.dead
  a' : s'.aborted = tr.s12.aborted
  o' : ∀ id, s'.flow.orig id = tr.s12.flow.orig id

set_option maxHeartbeats 4000000 in
theorem wm_run (tr : WithTr m l c hn caps body s i s') (hw : WInv p s) (hB : CtlB p m)
    (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4) : WRun p tr := by
  have hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size :=
    fun fa hfa => hw4.abSz _ fa hfa
  have h4 := with4_of tr hc4
  obtain ⟨hctx6, hab6, -, hk46, hsz6, hP1, -⟩ := with_merge tr hw4 hsz
  have hw6 := with_winv6 tr hw h4 hw4 hsz
  have hSA : Same tr.sA tr.sA' := by
    have := inert_answerCheck (with_hi s tr.h) hn tr.bi.ty l tr.sA
    rw [tr.ans.2.1] at this; exact this
  have hS67 : Same tr.s6 tr.s7 := tr.ans.1.trans (hSA.trans tr.site_.1)
  have hc7 : tr.s7.ctx = tr.s6.ctx := hS67.ctx
  have hsc7 : tr.s7.ctx.scopes = [(c, .cap tr.info)] :: s.ctx.scopes := by
    rw [hc7, hctx6]; exact h4.scopes
  obtain ⟨s7', hs7'⟩ : ∃ s7' : St, s7' = { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } } :=
    ⟨_, rfl⟩
  have hold := tr.hold_
  rw [← hs7'] at hold
  have hb7' : binds s7'.ctx = binds s.ctx := by rw [hs7']; unfold binds; dsimp only; rw [hsc7]; rfl
  have hw7 : WInv p tr.s7 := WInv.of_same hw6 hS67
  have hw7' : WInv p s7' := by
    rw [hs7']
    refine with_winv_scopes hw7 ?_ ?_ ?_
    have : binds tr.s7.ctx = (c, .cap tr.info) :: binds s.ctx := by unfold binds; rw [hsc7]; simp
    have e1 : binds { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } = binds s.ctx := by
      unfold binds; dsimp only; rw [hsc7]; rfl
    · rw [e1, this]; rfl
    · exact hw.capsLe.of_ctx (by dsimp only; rw [hsc7]; rfl)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega)
    · exact hw.stack.lex (by dsimp only; rw [hc7, hctx6]; exact h4.guards) (by dsimp only; rw [hsc7]; rfl)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.withs]; rfl)
        (by dsimp only; rw [hc7, hctx6]; exact h4.pending)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega)
        (h4.locals.trans ⟨by dsimp only; rw [hc7, hctx6]; exact Nat.le_refl _,
          fun _ _ h => by dsimp only; rw [hc7, hctx6]; exact h⟩)
        (by dsimp only; rw [hc7, hctx6]; exact h4.frame) (by dsimp only; rw [hc7, hctx6]; exact h4.clause)
  obtain ⟨hHsc, hHlv, hHws, hHg, hHcl, hHab, hHk, hHloc, hHflow, hHcase⟩ :=
    with_held_ctx tr.withTy tr.bi.origins l s7'
  have hw8 : WInv p tr.s8 := WInv.of_sameJ (with_winv_held _ _ _ hw7') hold
  have hpc := qs_pointCheck_ctl (here := tr.fin) (site := "finally") (line := l) hB hw8
  unfold QS at hpc; rw [tr.pfin.1] at hpc; dsimp only at hpc
  obtain ⟨hc89, hw9, -, hf89⟩ := hpc tr.pfin.2
  have hp7 : tr.s7.ctx.pending = s.ctx.pending := by rw [hc7, hctx6]; exact h4.pending
  have hp7' : s7'.ctx.pending = s.ctx.pending := by rw [hs7']; exact hp7
  have hsz7' : s7'.ctx.locals.size = tr.s7.ctx.locals.size := by rw [hs7']
  have hN7 : s.ctx.locals.size + 2 ≤ s7'.ctx.locals.size := by
    rw [hsz7', hc7, hctx6]; dsimp only
    have := hc4.locals.size; rw [with_size3 tr] at this; exact this
  have hrel : tr.s10 = { tr.s9 with
      flow := (if tr.withTy.plain then tr.s9.flow else
        (tr.s9.flow.set s7'.ctx.locals.size false).setOrig s7'.ctx.locals.size []),
      ctx := { tr.s9.ctx with pending := s.ctx.pending } } ∧
      WInv p tr.s10 := by
    have hr := tr.release
    rcases hHcase with ⟨hpl, he⟩ | hpend
    · rw [he] at hold
      have hp9 : tr.s9.ctx.pending = tr.s7.ctx.pending := by rw [hc89.pending, hold.ctx, hs7']
      have e : WP (Check.release tr.s9.ctx.pending.length) tr.s9 fun _ t' => t' = tr.s9 :=
        with_release_self tr.s9
      rw [hp9] at e
      unfold WP at e; rw [hr] at e
      dsimp only at e
      rw [e, if_pos hpl]
      refine ⟨?_, hw9⟩
      have : tr.s9.ctx.pending = s.ctx.pending := by rw [hp9, hp7]
      rw [← this]
    · have hp9 : tr.s9.ctx.pending = s7'.ctx.locals.size :: tr.s7.ctx.pending := by
        rw [hc89.pending, hold.ctx, hpend, hs7']
      have e := with_release_cons hp9
      rw [hr] at e
      dsimp only at e
      have hpl : tr.withTy.plain = false := by
        cases hpl : tr.withTy.plain
        · rfl
        · exfalso
          have e0 : with_held tr.withTy tr.bi.origins l s7' = s7' := by unfold with_held; rw [if_pos hpl]
          rw [e0] at hpend
          have := congrArg List.length hpend; simp at this
      rw [e, hpl]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by rw [hp7], ?_⟩
      rw [hp7]
      refine hp7 ▸ with_winv_release hw9 hp9 ?_ ?_
      · intro hm; rw [hp7] at hm
        have := hw.pendSz _ hm; omega
      · exact hw7'.stack.lex (by show tr.s9.ctx.guards = _; rw [hc89.guards, hold.ctx, hHg])
          (by show tr.s9.ctx.scopes = _; rw [hc89.scopes, hold.ctx, hHsc])
          (by show tr.s9.ctx.withs = _; rw [hc89.withs, hold.ctx, hHws])
          (by show tr.s7.ctx.pending = _; rw [hs7'])
          (Int.le_of_eq (by show s7'.ctx.level = tr.s9.ctx.level; rw [hc89.level, hold.ctx, hHlv]))
          (hHloc.trans ((⟨by rw [hold.ctx]; exact Nat.le_refl _, fun _ _ h => by rw [hold.ctx]; exact h⟩ :
            LocExt _ tr.s8).trans ⟨hc89.locals.1, hc89.locals.2⟩))
          (by show tr.s9.ctx.frame = _; rw [hc89.frame, hold.ctx, with_held_frame])
          (by show tr.s9.ctx.clause = _; rw [hc89.clause, hold.ctx, hHcl])
  obtain ⟨hrel10, hw10⟩ := hrel
  have hS1011 : Same tr.s10 tr.s10 := Same.refl _
  have hw11 : WInv p tr.s10 := WInv.of_same hw10 hS1011
  have hpc2 := qs_pointCheck_ctl
    (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
    (site := "clause edges") (line := l) hB hw11
  unfold QS at hpc2; rw [tr.pesc.1] at hpc2; dsimp only at hpc2
  obtain ⟨hc1112, -, -, hf1112⟩ := hpc2 tr.pesc.2
  obtain ⟨hS1213, hS13'⟩ := tr.final
  have hc10 : tr.s10.ctx = { tr.s9.ctx with pending := s.ctx.pending } := by rw [hrel10]
  have hlv7 : tr.s7.ctx.level = s.ctx.level := by rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega
  have hws7 : tr.s7.ctx.withs = s.ctx.withs := by rw [hc7, hctx6]; dsimp only; rw [h4.withs]; rfl
  have hg7 : tr.s7.ctx.guards = s.ctx.guards := by rw [hc7, hctx6]; exact h4.guards
  have hcl7 : tr.s7.ctx.clause = s.ctx.clause := by rw [hc7, hctx6]; exact h4.clause
  have hl46 : LocExt tr.s4 tr.s6 := ⟨by rw [hctx6]; exact Nat.le_refl _, fun id lo h => by rw [hctx6]; exact h⟩
  have hl67 : LocExt tr.s6 tr.s7 := ⟨by rw [hc7]; exact Nat.le_refl _, fun id lo h => by rw [hc7]; exact h⟩
  have hl77' : LocExt tr.s7 s7' := ⟨by rw [hs7']; exact Nat.le_refl _, fun id lo h => by rw [hs7']; exact h⟩
  have hlH8 : LocExt (with_held tr.withTy tr.bi.origins l s7') tr.s8 :=
    ⟨by rw [hold.ctx]; exact Nat.le_refl _, fun id lo h => by rw [hold.ctx]; exact h⟩
  have hl68 : LocExt tr.s6 tr.s8 := hl67.trans (hl77'.trans (hHloc.trans hlH8))
  have hl08 : LocExt s tr.s8 := h4.locals.trans (hl46.trans hl68)
  have hb8 : binds tr.s8.ctx = binds s.ctx := by
    unfold binds; rw [hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; rfl
  have hflow8 : ∀ id, id < s.ctx.locals.size → tr.s8.flow.get id = tr.s6.flow.get id := by
    intro id hid
    rw [hold.flow.get, hHflow id (by omega), hs7', hS67.flow]
  -- the held value
  have hheld : tr.withTy.plain = false → ∃ N, N ∈ tr.s8.ctx.pending ∧ tr.s8.flow.get N = true ∧
      (tr.s8.ctx.locals.getD N default).ty = tr.withTy ∧ lvlOf tr.s8 N = s.ctx.level := by
    intro hpl
    refine ⟨s7'.ctx.locals.size, ?_, ?_, ?_, ?_⟩
    · rw [hold.ctx]; unfold with_held; rw [if_neg (by simp [hpl])]; exact List.mem_cons_self
    · rw [hold.flow.get]; unfold with_held; rw [if_neg (by simp [hpl])]
      dsimp only; rw [Flow.get_setOrig, Flow.get_set, if_pos rfl]
    · rw [hold.ctx]; unfold with_held; rw [if_neg (by simp [hpl])]
      simp [Array.getD_eq_getD_getElem?]
    · unfold lvlOf; rw [hold.ctx]; unfold with_held; rw [if_neg (by simp [hpl])]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_eq, Option.getD_some]
      rw [hs7']; exact hlv7
  -- the pending operands of the start keep their ownership up to the merge
  have hpf6 : ∀ id ∈ s.ctx.pending, tr.s6.flow.get id = s.flow.get id := by
    intro id hid
    have hlt := hw.pendSz id hid
    have hp3 : id ∈ tr.s3.ctx.pending := by rw [tr.ctx3]; exact hid
    have hlv4 : lvlOf tr.s4 id ≤ s.ctx.level := by rw [h4.lvl id hlt]; exact hw.pendLe id hid
    rw [hP1 id (fun fa hfa => hw4.abPend _ fa hfa id (by rw [h4.pending]; exact hid) hlv4),
      hc4.pend id hp3, with_flow3 tr hlt]
  -- from the start to the two `pointCheck`s
  have hk08 : Keeps s tr.s8 := by
    have k2 : Keeps tr.s7 s7' := by rw [hs7']; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
    exact (tr.keeps3.trans (hc4.keeps.trans (hk46.trans hS67.keeps))).trans
      (k2.trans (hHk.trans hold.keeps))
  have hab0 : AbExt p s tr.s6 := by
    have a4 : AbExt p s tr.s4 :=
      (AbExt.of_eq tr.ab3).trans hc4.ab ⟨by rw [with_size3 tr]; omega, with_locals3 tr⟩
    intro t F hF
    obtain ⟨F', hF', k⟩ := a4 t F hF
    have ht : t ≠ s.ctx.level := by have := hw.withsLt t (hw.abKeys t F hF); omega
    exact ⟨F', by rw [hab6 t ht]; exact hF', k⟩
  have hab8 : AbExt p s tr.s8 :=
    hab0.trans (AbExt.of_eq (by rw [hold.aborted, hHab, hs7']; exact hS67.aborted))
      (h4.locals.trans hl46)
  have hpe8 : ∃ news, tr.s8.ctx.pending = news ++ s.ctx.pending ∧ ∀ id ∈ news, s.ctx.locals.size ≤ id := by
    rcases hHcase with ⟨_, he⟩ | hpend
    · exact ⟨[], by rw [hold.ctx, he, hp7']; rfl, by simp⟩
    · exact ⟨[s7'.ctx.locals.size], by rw [hold.ctx, hpend, hp7']; rfl,
        by simp only [List.mem_singleton, forall_eq]; omega⟩
  have hh8 : HdrEq s.ctx tr.s8.ctx := by
    have hh4 : HdrEq s.ctx tr.s4.ctx :=
      HdrEq.trans ⟨by rw [tr.ctx3], by rw [tr.ctx3], by rw [tr.ctx3], by rw [tr.ctx3]⟩ hc4.hdr
    have hH : HdrEq tr.s4.ctx (with_held tr.withTy tr.bi.origins l s7').ctx := by
      unfold with_held; split <;> (rw [hs7']; dsimp only; rw [hc7, hctx6]; exact ⟨rfl, rfl, rfl, rfl⟩)
    exact hh4.trans (by rw [hold.ctx]; exact hH)
  have hlr8 : call_LR p s tr.s8 :=
    ⟨hk08, by rw [hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; rfl,
      by rw [hold.ctx, hHlv, hs7']; exact hlv7, by rw [hold.ctx, hHws, hs7']; exact hws7,
      by rw [hold.ctx, hHg, hs7']; exact hg7, by rw [hold.ctx, hHcl, hs7']; exact hcl7, hpe8, hl08,
      fun id hid => by rw [hflow8 id (hw.pendSz id hid), hpf6 id hid], hab8,
      by
        rw [hold.ctx]
        show (with_held tr.withTy tr.bi.origins l s7').ctx.frame = _
        rw [with_held_frame, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only; rw [hc4.frame, tr.ctx3],
      by
        rw [hold.ctx]
        show (with_held tr.withTy tr.bi.origins l s7').ctx.resumeTy = _
        rw [with_held_resumeTy, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only; rw [hc4.resumeTy, tr.ctx3],
      fun fr id hfr hid hu ho => with_orig8 tr hw hc4 hw4 hfr hid hu ho, hh8⟩
  have hpk8 : ∀ id ∈ tr.s8.ctx.pending, id ∉ s.ctx.pending →
      ∃ l, tr.s8.ctx.locals[id]? = some l ∧ l.kind = .pending := by
    intro id hid hn
    rw [hold.ctx] at hid ⊢
    rcases hHcase with ⟨_, he⟩ | hpend
    · rw [he, hp7'] at hid; exact absurd hid hn
    · rw [hpend, hp7'] at hid
      rcases List.mem_cons.mp hid with rfl | h
      · by_cases hpl : tr.withTy.plain = true
        · exfalso
          have e0 : with_held tr.withTy tr.bi.origins l s7' = s7' := by unfold with_held; rw [if_pos hpl]
          rw [e0] at hpend
          have := congrArg List.length hpend; simp at this
        · unfold with_held; rw [if_neg hpl]
          exact ⟨⟨"pending", .pending, tr.withTy, s7'.ctx.level, l⟩, by simp, rfl⟩
      · exact absurd h hn
  have hf11 : ∀ id, id < s.ctx.locals.size → tr.s10.flow.get id = tr.s9.flow.get id := by
    intro id hid
    rw [hS1011.flow, hrel10]; dsimp only
    split
    · rfl
    · rw [Flow.get_setOrig, Flow.get_set, if_neg (by omega)]
  have hlr10 : call_LR p s tr.s10 := by
    have k3 : Keeps tr.s9 tr.s10 := by rw [hrel10]; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
    have hl910 : LocExt tr.s9 tr.s10 :=
      ⟨by rw [hc10]; exact Nat.le_refl _, fun id lo h => by rw [hc10]; exact h⟩
    refine ⟨hk08.trans (hc89.keeps.trans k3), ?_, ?_, ?_, ?_, ?_, ⟨[], by rw [hc10]; rfl, by simp⟩,
      hl08.trans (hc89.locals.trans hl910), fun id hid => ?_,
      (hab8.trans hc89.ab hl08).trans (AbExt.of_eq (by rw [hrel10])) (hl08.trans hc89.locals), ?_, ?_,
      ?_, hlr8.hdr.trans (hc89.hdr.trans (by rw [hc10]; exact ⟨rfl, rfl, rfl, rfl⟩))⟩
    · rw [hc10]; dsimp only; rw [hc89.scopes]; exact hlr8.scopes
    · rw [hc10]; dsimp only; rw [hc89.level]; exact hlr8.level
    · rw [hc10]; dsimp only; rw [hc89.withs]; exact hlr8.withs
    · rw [hc10]; dsimp only; rw [hc89.guards]; exact hlr8.guards
    · rw [hc10]; dsimp only; rw [hc89.clause]; exact hlr8.clause
    · rw [hf11 id (hw.pendSz id hid), hf89]; exact hlr8.pend id hid
    · rw [hc10]; dsimp only; rw [hc89.frame]; exact hlr8.frame
    · rw [hc10]; dsimp only; rw [hc89.resumeTy]; exact hlr8.resumeTy
    · intro fr id hfr hid hu ho
      have o8 := with_orig8 tr hw hc4 hw4 hfr hid hu ho
      have hfr8 : tr.s8.ctx.frame = some fr := by rw [hlr8.frame]; exact hfr
      have hu8 : Unbound tr.s8 id := by unfold Unbound; rw [hb8]; exact hu
      have o9 := hc89.forig fr id hfr8 (Nat.lt_of_lt_of_le hid hl08.size) hu8 o8.1
      have o10 : OrigOn tr.s9 tr.s10 fr id := by
        refine OrigOn.of_eq ?_ (by rw [hrel10])
        rw [hrel10]; dsimp only; split
        · exact o9.1
        · rw [Flow.orig_setOrig, if_neg (by omega), Flow.orig_set]; exact o9.1
      exact (o8.trans o9 hc89.ab).trans o10 (AbExt.of_eq (p := p) (by rw [hrel10]))
  refine { h4 := h4, ctx6 := hctx6, ab6 := hab6, pf6 := hpf6, b8 := hb8,
           ws8 := by rw [hold.ctx, hHws, hs7']; exact hws7,
           g8 := by rw [hold.ctx, hHg, hs7']; exact hg7,
           cl8 := by rw [hold.ctx, hHcl, hs7']; exact hcl7,
           l68 := hl68, l8 := hl08, p8 := ?_, f8 := hflow8,
           f8' := fun id hid => by
             rw [hold.flow.get, hHflow id (by rw [hsz7', hc7, hctx6]; exact hid), hs7', hS67.flow],
           d8 := ?_, a8 := by rw [hold.aborted, hHab, hs7']; exact hS67.aborted, o8 := ?_, w8 := hw8,
           held8 := hheld, lr8 := hlr8, pk8 := hpk8, c89 := hc89, f9 := hf89,
           ctx11 := by rw [hS1011.ctx, hc10], f11 := hf11, d11 := ?_,
           f11' := fun id hid => by
             rw [hS1011.flow, hrel10]; dsimp only
             split
             · rfl
             · have e : s7'.ctx.locals.size = tr.s4.ctx.locals.size := by rw [hsz7', hc7, hctx6]
               rw [Flow.get_setOrig, Flow.get_set, if_neg (by omega)],
           a11 := by rw [hS1011.aborted, hrel10],
           o11 := fun id hid => by
             rw [hrel10]; dsimp only
             split
             · rfl
             · have e : s7'.ctx.locals.size = tr.s4.ctx.locals.size := by rw [hsz7', hc7, hctx6]
               rw [Flow.orig_setOrig, if_neg (by omega), Flow.orig_set],
           w11 := hw11, lr10 := hlr10, c1112 := hc1112,
           f12 := hf1112,
           ctx' := by rw [hS13'.ctx, hS1213.ctx], f' := ?_, d' := ?_,
           u' := fun id h => by
             rw [hS13'.flow]
             change ((tr.s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false).get id = false
             rw [Flow.get_set, Flow.get_set]
             split
             · rfl
             · split
               · rfl
               · have e : tr.s13.flow.get id = tr.s12.flow.get id := by rw [hS1213.flow]
                 rw [e]; exact h,
           a' := by rw [hS13'.aborted, hS1213.aborted],
           o' := fun id => by rw [hS13'.flow, hS1213.flow]; rfl }
  · intro id hid
    rw [hold.ctx]
    rcases hHcase with ⟨_, he⟩ | hpend
    · rw [he, hp7']; exact hid
    · rw [hpend, hp7']; exact List.mem_cons_of_mem _ hid
  · rw [hold.flow.dead]; unfold with_held; split
    · rw [hs7', hS67.flow]
    · rw [hs7', hS67.flow]; rfl
  · intro id hid x hx
    have h7 : x ∈ s7'.flow.orig id := by rw [hs7']; show x ∈ tr.s7.flow.orig id; rw [hS67.flow]; exact hx
    have hlt : id < s7'.ctx.locals.size := by rw [hsz7', hc7, hctx6]; exact hid
    refine (hold.flow.orig id).subset ?_
    unfold with_held; split
    · exact h7
    · dsimp only; rw [Flow.orig_setOrig, if_neg (by omega)]; exact h7
  · rw [hS1011.flow, hrel10]; dsimp only
    split
    · rfl
    · rfl
  · intro id hid
    rw [hS13'.flow]
    change ((tr.s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false).get id = _
    rw [Flow.get_set, if_neg (by omega), Flow.get_set, if_neg (by omega), hS1213.flow]
  · rw [hS13'.flow, hS1213.flow]; rfl

/-- `finally`'s `pointCheck` as `qs_pointCheck_sim`, the guard in force's run simulated by `hP`. -/
theorem wm_e9 (tr : WithTr m l c hn caps body s i s') {P : St → Check.Info → St → Prop}
    (hB : CtlB p m) (hF : FrB p m) (hw8 : WInv p tr.s8)
    (hP : ∀ a, Ctl p tr.s8 a → WInv p a → a.flow = tr.s8.flow → (FrLive tr.s8 → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock m g.body) (cutSt a g [] (guardIn a.ctx g a.flow)) (P a)) :
    EdgeSim p P tr.s8 (tr.fin.aborts.map (·.1)) tr.s9 := by
  have h := qs_pointCheck_sim (here := tr.fin) (site := "finally") (line := l) hB hF hw8 hP
  unfold QS at h; rw [tr.pfin.1] at h; dsimp only at h
  exact h tr.pfin.2

/-- The clause edges' `pointCheck` as `qs_pointCheck_sim`. -/
theorem wm_e12 (tr : WithTr m l c hn caps body s i s') {P : St → Check.Info → St → Prop}
    (hB : CtlB p m) (hF : FrB p m) (hw11 : WInv p tr.s10)
    (hP : ∀ a, Ctl p tr.s10 a → WInv p a → a.flow = tr.s10.flow → (FrLive tr.s10 → FrLive a) → ∀ g,
      a.ctx.guards = [g] → TouchOK a g (guardIn a.ctx g a.flow) →
      QS (Check.chkBlock m g.body) (cutSt a g [] (guardIn a.ctx g a.flow)) (P a)) :
    EdgeSim p P tr.s10
      ((tr.esc.aborts.filter (fun (a : Int × Option Nat) => a.1 < s.ctx.level)).map (·.1)) tr.s12 := by
  have h := qs_pointCheck_sim (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
    (site := "clause edges") (line := l) hB hF hw11 hP
  unfold QS at h; rw [tr.pesc.1] at h; dsimp only at h
  exact h tr.pesc.2

end

end KW.Refine
