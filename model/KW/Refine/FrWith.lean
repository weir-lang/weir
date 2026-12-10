/-
The frame-ownership statement's `with` case (`FrAt`, decision 2482), read off a quiet run's trace
(`WithTr`): the instance and state nodes are fresh, the body keeps the frame node owned (`FrB` at
its fuel), the join with the paths recorded at the `with`'s level ANDs both sides, the clause and
answer checks leave the flow and records (`Same`), the held value is a fresh pending node,
`finally`'s and the clause edges' points record what `qs_pointCheck_fr` says, and the instance's
end unowns only its two nodes.
-/
module

public import KW.Refine.FrCall
public import KW.Refine.SimWithCtl

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy Flow)

section
variable {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St} {i : Check.Info}
  {s' : St}

set_option maxHeartbeats 8000000 in
/-- A quiet `with` run keeps the frame node owned, from its body's run doing so: at `finally`'s
point (`s8`), at the clause edges' point (`s10`) and at the end (decision 2482). -/
theorem with_fr_coreC {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (hB : CtlB p m) (hF : FrB p m) (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4)
    (hf4 : FrLive tr.s3 → FrLive tr.s4) : FrLive s → FrLive tr.s8 ∧ FrLive tr.s10 ∧ FrLive s' := by
  intro h0
  have hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size :=
    fun fa hfa => hw4.abSz _ fa hfa
  have h4 := with4_ofC tr hc4
  obtain ⟨hctx6, -, -, -, -, -, -⟩ := with_mergeC tr hw4 hsz
  have hw6 := with_winv6C tr hw h4 hw4 hsz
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
  have hpc := qs_and (qs_pointCheck_ctl (here := tr.fin) (site := "finally") (line := l) hB hw8)
    (qs_pointCheck_fr (here := tr.fin) (site := "finally") (line := l) hB hF hw8)
  unfold QS at hpc; rw [tr.pfin.1] at hpc; dsimp only at hpc
  obtain ⟨⟨hc89, hw9, -, -⟩, hf89⟩ := hpc tr.pfin.2
  have hp7 : tr.s7.ctx.pending = s.ctx.pending := by rw [hc7, hctx6]; exact h4.pending
  have hN7 : s.ctx.locals.size + 2 ≤ s7'.ctx.locals.size := by
    rw [hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
    have := hc4.locals.size; rw [with_size3C tr] at this; exact this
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
  have hpc2 := qs_and (qs_pointCheck_ctl
    (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
    (site := "clause edges") (line := l) hB hw10) (qs_pointCheck_fr
    (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
    (site := "clause edges") (line := l) hB hF hw10)
  unfold QS at hpc2; rw [tr.pesc.1] at hpc2; dsimp only at hpc2
  obtain ⟨⟨hc1012, -, -, -⟩, hf1012⟩ := hpc2 tr.pesc.2
  obtain ⟨hS1213, hS13'⟩ := tr.final
  -- the frame node along the way
  have hfr7' : s7'.ctx.frame = s.ctx.frame := by
    rw [hs7']; dsimp only; rw [hc7, hctx6]; dsimp only; rw [hc4.frame, tr.ctx3]
  have hfr9 : tr.s9.ctx.frame = s.ctx.frame := by
    rw [hc89.frame, hold.ctx, with_held_frame, hfr7']
  have hfr13 : tr.s13.ctx.frame = s.ctx.frame := by
    rw [hS1213.ctx, hc1012.frame, hrel10]; exact hfr9
  have hlt : ∀ fr, s.ctx.frame = some fr → fr < s.ctx.locals.size := fun fr h => frame_lt hw h
  have h3 : FrLive tr.s3 :=
    FrLive.of_eq (by rw [tr.ctx3]) (fun fr hfr => with_flow3C tr (hlt fr hfr)) tr.ab3 h0
  have h4' := hf4 h3
  have h6 : FrLive tr.s6 := by
    intro fr hfr
    have hfr4 : tr.s4.ctx.frame = some fr := by rw [hctx6] at hfr; exact hfr
    obtain ⟨ho4, hr4⟩ := h4' fr hfr4
    rcases tr.merge with ⟨_, h2⟩ | ⟨fa, j, h1, h2, h3'⟩
    · rw [h2]; exact ⟨ho4, hr4⟩
    · rw [h3']
      have hj := seq_merge_run h2 hw4.mute
      refine ⟨hj.and ho4 (hr4 _ fa h1), fun u F hF => ?_⟩
      by_cases hu : u = s.ctx.level
      · subst hu; rw [with_lookup_filter_eq] at hF; cases hF
      · rw [with_lookup_filter_ne _ _ _ hu] at hF; exact hr4 u F hF
  have h7' : FrLive s7' := by
    rw [hs7']; exact FrLive.ctx (s := tr.s7) rfl rfl rfl (FrLive.same hS67 h6)
  have hH : FrLive (with_held tr.withTy tr.bi.origins l s7') :=
    FrLive.of_eq (with_held_frame _ _ _ _)
      (fun fr hfr => hHflow fr (by have := hlt fr (hfr7'.symm.trans hfr); omega)) hHab h7'
  have h8 := FrLive.sameJ hold hH
  have h9 := hf89 h8
  have h10 : FrLive tr.s10 := by
    rw [hrel10]
    refine FrLive.of_eq (s := tr.s9) rfl (fun fr hfr => ?_) rfl h9
    have := hlt fr (hfr9.symm.trans hfr)
    dsimp only
    split
    · rfl
    · rw [Flow.get_setOrig, Flow.get_set, if_neg (by omega)]
  have h13 := FrLive.same hS1213 (hf1012 h10)
  refine ⟨h8, h10, FrLive.same hS13' (FrLive.set (s := { tr.s13 with flow := tr.s13.flow.set s.ctx.locals.size false })
    (fun fr hfr => ?_) (FrLive.set (fun fr hfr => ?_) h13))⟩
  · have := hlt fr (hfr13.symm.trans hfr); omega
  · have := hlt fr (hfr13.symm.trans hfr); omega

/-- `with_fr_coreC` on a `WithTr` (SimWithMain's statement). -/
theorem with_fr_core {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (hB : CtlB p m) (hF : FrB p m) (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4)
    (hf4 : FrLive tr.s3 → FrLive tr.s4) : FrLive s → FrLive tr.s8 ∧ FrLive tr.s10 ∧ FrLive s' :=
  with_fr_coreC tr.toC hw hB hF hc4 hw4 hf4

end

/-- Frame ownership of `with`: a quiet run keeps the frame node owned, its arguments and body
doing so at a lower fuel (decision 2482). -/
theorem frK_with {p : Program} {n : Nat} (hCA : ∀ m ≤ n, CtlA p m) (hFA : ∀ m ≤ n, FrA p m)
    (hCB : ∀ m ≤ n, CtlB p m) (hFB : ∀ m ≤ n, FrB p m)
    (l : Nat) (c hn : String) (caps : List String) (args : List Expr) (body : Expr) :
    FrAt p (Check.chkKind (n + 1)) (.with_ l c hn caps args body) := by
  intro s he hw hgs
  cases args with
  | nil =>
    have hbody := (codeS1_with_nil.mp he).1
    simp only [Check.chkKind]
    qs_bindc
    apply qs_prog
    intro _ _
    cases n with
    | zero =>
      rw [Check.chkWith]
      exact qs_pure id
    | succ m =>
      refine fun hq => ?_
      rcases with_trace (m := m) (l := l) (c := c) (hn := hn) (caps := caps) (body := body) hw.mute
          hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) hq with
        ⟨_, hS⟩ | htr
      · exact FrLive.same hS
      · obtain ⟨tr⟩ := htr
        have hw3 := with_winv3 tr hw
        have hb := qs_and (hCB m (by omega) body tr.s3 (w2T hbody) hw3 (with_gsyn3 tr hgs))
          (hFB m (by omega) body tr.s3 hbody hw3 (with_gsyn3 tr hgs))
        unfold QS at hb; rw [tr.body_.1] at hb
        obtain ⟨⟨hc4, hw4, -⟩, hf4⟩ := hb tr.body_.2
        exact fun h => (with_fr_coreC tr.toC hw (hCB m (by omega)) (hFB m (by omega)) hc4 hw4 hf4 h).2.2
  | cons a as =>
    obtain ⟨has, -, -, hbody, -⟩ := codeS1_with.mp he
    simp only [Check.chkKind]
    qs_bindc
    apply qs_prog
    intro _ _
    cases n with
    | zero =>
      rw [Check.chkWith]
      exact qs_pure id
    | succ m =>
      refine fun hq => ?_
      rcases with_traceA (m := m) (l := l) (c := c) (hn := hn) (caps := caps) (a := a) (as := as)
          (body := body) hw.mute (hw.prog ▸ hw.mutFree.prog) hq with
        ⟨_, hS⟩ | htr
      · exact FrLive.same hS
      · obtain ⟨tr⟩ := htr
        have hcB : Ctl p s tr.sB := Ctl.of_same tr.pre
        have hwB := hw.of_same tr.pre
        have hgA : GSynL tr.sB (a :: as) := hgs.subL hcB.guards (by gpart) (by gpart)
        have ha := qs_and (hCA m (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
          (caps ++ Check.exprNames body) l tr.sB has hwB hgA)
          (hFA m (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
          (caps ++ Check.exprNames body) l tr.sB has hwB hgA)
        unfold QS at ha; rw [tr.args.1] at ha
        obtain ⟨⟨hcA, hwY, -⟩, hfA⟩ := ha tr.args.2
        have hgY := hgs.mv (hcB.trans hcA).guards
        have hw3 := with_winv3C tr.core hwY
        have hb := qs_and (hCB m (by omega) body tr.core.s3 (w2T hbody) hw3 (with_gsyn3C tr.core hgY))
          (hFB m (by omega) body tr.core.s3 hbody hw3 (with_gsyn3C tr.core hgY))
        unfold QS at hb; rw [tr.core.body_.1] at hb
        obtain ⟨⟨hc4, hw4, -⟩, hf4⟩ := hb tr.core.body_.2
        exact fun h => (with_fr_coreC tr.core hwY (hCB m (by omega)) (hFB m (by omega)) hc4 hw4 hf4
          (hfA (FrLive.same tr.pre h))).2.2

end KW.Refine
