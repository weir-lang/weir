/-
A quiet run of `chkWith`, step by step (`WithTr`): one walk of its `do` block that the frame
(`ctlK_with`) and the simulation (`simK_with`) read.
-/
module

public import KW.Refine.SimWithBase

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The answer-bound interface a `with` of `h` reads (`handlerSummary`, defaulted). -/
def with_hi (s : St) (h : HandlerDecl) : Check.HandlerIface :=
  (with_ifaceOf s h).handler.getD ⟨.open_ Check.ANSWER_TOP, Check.ResumeEnv.top, {}⟩

/-- The local `newLocal` adds for a `with`'s instance or state node. -/
def with_node (c : String) (k : LKind) (lv : Int) (l : Nat) : Local := ⟨c, k, .unit, lv, l⟩

/-- The state `hold t os l` leaves. -/
def with_held (t : CTy) (os : List Nat) (l : Nat) (s : St) : St :=
  if t.plain then s else
    { s with ctx := { s.ctx with locals := s.ctx.locals.push ⟨"pending", .pending, t, s.ctx.level, l⟩,
                                 pending := s.ctx.locals.size :: s.ctx.pending },
             flow := (s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os }

/-- The site a `with` of `h` at `s` instantiates its handler's facts at (`WithSite`): Δ_inst `inst`,
its own instance `info` at the current level, the handled body's effect `e` past it, and the
answer-bound components its type lacks. -/
def with_site (s : St) (inst : List CapInfo) (info : CapInfo) (e : Check.Eff)
    (lacks : List (Check.IfaceStep × Check.Fact)) : Check.WithSite :=
  { inst, own := info, level := s.ctx.level, body := e.withoutLevel s.ctx.level, answer := lacks }

/-- The effect of a `with` past its glue divergence: the handled body's joined with its
arguments' (`aeff`, `{}` for no arguments), `finally`'s, its loans and cleanup, and the clause
escapes past it. -/
abbrev with_effE (s : St) (bi : Check.Info) (fin esc : Check.Eff) (loans : List (Nat × Nat × Bool))
    (aeff : Check.Eff) : Check.Eff :=
  ((((bi.eff.withoutLevel s.ctx.level).join aeff).joinHere fin).join
    { loans := loans, cleanupOn := if !(bi.eff.withoutLevel s.ctx.level).aborts.isEmpty ||
        !(esc.aborts.filter (·.1 < s.ctx.level)).isEmpty then fin.suspOn else [] }).joinHere
    { esc with aborts := esc.aborts.filter (·.1 < s.ctx.level), susp := esc.susp.filter (·.1 < s.ctx.level) }

/-- What a quiet run of `chkWith (m+1)` that gets past its silent exits did, step by step. -/
structure WithTr (m l : Nat) (c hn : String) (caps : List String) (body : Expr) (s : St)
    (i : Check.Info) (s' : St) where
  h : HandlerDecl
  ed : EffectDecl
  inst : List CapInfo
  sig : CapSig
  info : CapInfo
  sR : St
  sM : St
  sB : St
  sS : St
  s3 : St
  bi : Check.Info
  s4 : St
  s6 : St
  sA : St
  sA' : St
  withTy : CTy
  lacks : List (Check.IfaceStep × Check.Fact)
  escL : List (Nat × Nat × Bool)
  esc : Check.Eff
  fin : Check.Eff
  s7 : St
  s8 : St
  s9 : St
  s10 : St
  s12 : St
  s13 : St
  loans : List (Nat × Nat × Bool)
  hdecl : Check.handlerDecl s.prog hn = some h
  edecl : Check.effectDecl s.prog h.effect = some ed
  resolve : (Check.resolveCaps caps l).run s = (some inst, sR) ∧ Quiet s sR
  match_ : (Check.matchCapParams h.caps inst l).run sR = (true, sM) ∧ Quiet sR sM
  /-- R-Bound: what is supplied satisfies the bounds of the handler's body instance as known. -/
  supply : ∃ w sH, Same sM sH ∧
    (Check.supplyCheck w h.caps inst (with_ifaceOf s h).bounds l).run sH = ((), sB) ∧ Quiet sH sB
  /-- The signature the `with` binds, checked muted (its body instance reports its clauses). -/
  sigRun : Same sB sS ∧ sig = ((Check.handlerSig h ed inst).run { sS with mute := sS.mute + 1 }).1
  info_ : (∃ b, info.sig = { sig with sched := b }) ∧ info.level = s.ctx.level ∧ info.node = some s.ctx.locals.size ∧
    info.state = some (s.ctx.locals.size + 1) ∧
    info.escapes = Check.instEscapes h (with_hi s h).facts inst s.ctx.level
  /-- What the instance reaches: what it was supplied (`instReach`). -/
  reach_ : info.reach = Check.instReach inst
  /-- The arguments' effect (`{}` for no arguments; `WithTrA.toTr` for a `with` with them, re-based
  at the state they leave). -/
  aeff : Check.Eff
  /-- The body starts with the instance and state nodes added, `c` bound one level up. -/
  ctx3 : s3.ctx = { s.ctx with
    locals := (s.ctx.locals.push (with_node c .inst s.ctx.level l)).push (with_node c .state s.ctx.level l),
    scopes := [(c, .cap info)] :: s.ctx.scopes, level := s.ctx.level + 1,
    withs := s.ctx.level :: s.ctx.withs }
  flow3 : ∃ os, s3.flow = (((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os).set
    (s.ctx.locals.size + 1) true).setOrig (s.ctx.locals.size + 1) [s.ctx.locals.size]
  ab3 : s3.aborted = s.aborted
  keeps3 : Keeps s s3
  body_ : (Check.chkBlock m body).run s3 = (bi, s4) ∧ Quiet s3 s4
  /-- Past the body, the abort paths recorded at the `with`'s level are joined. -/
  merge : let s5 : St := { s4 with ctx := { s4.ctx with level := s4.ctx.level - 1, withs := s4.ctx.withs.drop 1 } }
    (s5.aborted.lookup s.ctx.level = none ∧ s6 = s5) ∨
    ∃ fa j, s5.aborted.lookup s.ctx.level = some fa ∧
      (Check.mergePaths s5.flow fa l).run { s5 with aborted := s5.aborted.filter (·.1 != s.ctx.level) } =
        (j, { s5 with aborted := s5.aborted.filter (·.1 != s.ctx.level) }) ∧
      s6 = { s5 with aborted := s5.aborted.filter (·.1 != s.ctx.level), flow := j }
  ans : Same s6 sA ∧ (Check.answerCheck (with_hi s h) hn bi.ty l).run sA = (withTy, sA') ∧ Quiet sA sA'
  /-- The handler's facts at this site: the resume envelope and the answer bound checked, the
  answer-bound components the `with`'s type lacks, the clause and `finally` loans checked. -/
  escE : esc = { Check.siteEff (with_site s inst info bi.eff lacks) (with_hi s h).facts.esc with loans := escL }
  site_ : Same sA' s7 ∧
    (((with_hi s h).facts.fin.isSome = true ∧ h.finBody.isSome = true ∧ ∃ fe L,
      (with_hi s h).facts.fin = some fe ∧ fin = { Check.siteEff (with_site s inst info bi.eff lacks) fe with loans := L }) ∨
    (¬ ((with_hi s h).facts.fin.isSome = true ∧ h.finBody.isSome = true) ∧ fin = {}))
  /-- `c`'s scope ends and the `with`'s value is held while `finally`'s edges are checked. -/
  hold_ : SameJ (with_held withTy bi.origins l { s7 with ctx := { s7.ctx with scopes := s7.ctx.scopes.tail } }) s8
  pfin : (Check.pointCheck (Check.chkBlock m) fin "finally" l).run s8 = ((), s9) ∧ Quiet s8 s9
  release : (Check.release s7.ctx.pending.length).run s9 = ((), s10)
  pesc : (Check.pointCheck (Check.chkBlock m) { esc with aborts := esc.aborts.filter (·.1 < s.ctx.level) } "clause edges" l).run s10 =
    ((), s12) ∧ Quiet s10 s12
  onAbort : ¬ (h.finBody.isSome = true ∧ fin.aborts ≠ [] ∧
    ((bi.eff.withoutLevel s.ctx.level).aborts ≠ [] ∨ (esc.aborts.filter (·.1 < s.ctx.level)) ≠ []))
  /-- The instance and its state end. -/
  final : Same s12 s13 ∧ Same { s13 with flow := (s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false } s'
  /-- The `with`'s value: its effect may take the divergence of glue a quiet answer bound runs
  (`glueDiv`, decision 2581), which adds no edge. -/
  value : i.ty = withTy ∧ (i.eff = with_effE s bi fin esc loans aeff ∨
    i.eff = (with_effE s bi fin esc loans aeff).join { diverge := true, whyDiv := [.fixed] })
  /-- The `with`'s value keeps the body's origins (decision 2482). -/
  origins : ∀ x ∈ bi.origins, x ∈ i.origins

/-- What every join keeps (an edge, a cause of one) holds of the `with`'s effect where it holds
of its effect past the glue divergence (`with_effE`). -/
theorem with_value_mono (tr : WithTr m l c hn caps body s i s') {P : Check.Eff → Check.Eff → Prop}
    (hrefl : ∀ e, P e e) (hjoin : ∀ e o, P e (e.join o)) :
    P (with_effE s tr.bi tr.fin tr.esc tr.loans tr.aeff) i.eff := by
  rcases tr.value.2 with h | h <;> rw [h]
  · exact hrefl _
  · exact hjoin _ _

/-- The body of a `with` keeps `GSyn`: the same guards, its part of the `with`'s conditions. -/
theorem with_gsyn3 (tr : WithTr m l c hn caps body s i s') {args : List Expr}
    (hgs : GSyn s (.with_ l c hn caps args body)) : GSyn tr.s3 body :=
  hgs.sub (by rw [tr.ctx3]) (by gpart) (by gpart)

theorem run_hold (t : CTy) (os : List Nat) (l : Nat) (s : St) :
    ((Check.hold t os l).run s).2 = with_held t os l s := by
  unfold Check.hold with_held
  by_cases h : t.plain = true
  · simp only [h, ite_true]; rfl
  · simp only [h]; rfl

theorem run_popScope (s : St) :
    (Check.popScope.run s).2 = { s with ctx := { s.ctx with scopes := s.ctx.scopes.tail } } := by
  unfold Check.popScope
  obtain ⟨prog, dv, dg, mu, nu, ⟨lo, sc, lv, ws, gs, pe, cl, sf, st, ss, sd, fr, is, oc, ok, rs, re, rt, rn, la, bl, kb⟩, fl, ab, ha, at_, kn, rc, ne, ah, un⟩ := s
  cases sc <;> rfl

theorem run_newLocal_snd (l : Local) (o : Bool) (os : List Nat) (s : St) :
    ((Check.newLocal l o os).run s).2 =
      { s with ctx := { s.ctx with locals := s.ctx.locals.push l }, flow := (s.flow.set s.ctx.locals.size o).setOrig s.ctx.locals.size os } := rfl

theorem run_modifyCtx_snd (f : Check.Ctx → Check.Ctx) (s : St) :
    ((Check.modifyCtx f).run s).2 = { s with ctx := f s.ctx } := rfl

theorem run_pushScope_snd (sc : List (String × Binding)) (s : St) :
    ((Check.pushScope sc).run s).2 = { s with ctx := { s.ctx with scopes := sc :: s.ctx.scopes } } := rfl

theorem run_setOwned_snd (i : Nat) (b : Bool) (s : St) :
    ((Check.setOwned i b).run s).2 = { s with flow := s.flow.set i b } := rfl

theorem with_ifaceOf_congr {s s' : St} (h : HandlerDecl) (hk : s'.known = s.known)
    (hp : s'.prog = s.prog) : with_ifaceOf s' h = with_ifaceOf s h := by
  unfold with_ifaceOf; rw [hk, hp]

theorem with_onAbort_bool {α β : Type} (a : Bool) (L1 : List α) (L2 L3 : List β)
    (h : ¬((a && !L1.isEmpty) = true ∧ (!L2.isEmpty || !L3.isEmpty) = true)) :
    ¬(a = true ∧ L1 ≠ [] ∧ (L2 ≠ [] ∨ L3 ≠ [])) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  cases L1 with
  | nil => exact absurd rfl h2
  | cons _ _ =>
    refine ⟨by simp [h1], ?_⟩
    rcases h3 with h3 | h3
    · cases L2 with
      | nil => exact absurd rfl h3
      | cons _ _ => simp
    · cases L3 with
      | nil => exact absurd rfl h3
      | cons _ _ => simp

theorem with_release_self (s : St) : WP (Check.release s.ctx.pending.length) s fun _ s' => s' = s := by
  unfold Check.release
  apply wp_getCtx
  simp only [Nat.sub_self, List.take_zero, List.drop_zero]
  apply wp_forIn_nil_bind
  exact rfl

/-- With no call marking its arguments (`MutFree`), `takeFooting` takes nothing. -/
theorem wp_takeFooting {β : Type} {f : Bool → Check.M β} {s : St} {Q : β → St → Prop}
    (hf : s.ctx.footing = false) (h : WP (f false) s Q) : WP (Check.takeFooting >>= f) s Q := by
  have e : Check.takeFooting.run s = (false, s) := by
    simp [Check.takeFooting, Check.getCtx, hf, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure]
  unfold WP at h ⊢
  simp only [StateT.run] at e h ⊢
  simp only [bind, StateT.bind, e]
  exact h

theorem with_chkArgs_args_nil (m : Nat) (pts : List CTy) (extra : List String) (l : Nat) (s : St)
    (hf : s.ctx.footing = false) :
    WP (Check.chkArgs m pts [] extra l) s fun r s' => r = ({}, [], [], []) ∧ Same s s' := by
  cases m with
  | zero => exact ⟨rfl, Same.refl s⟩
  | succ m =>
    unfold Check.chkArgs
    wp_jpi (fun _ s1 => Same s s1)
    · intro _ s1 hs1
      apply wp_takeFooting (by rw [hs1.ctx]; exact hf)
      apply wp_getCtx
      wp_let; wp_let; wp_let; wp_let; wp_let; wp_let
      apply wp_forIn_nil_bind
      wp_let; wp_let; wp_let; wp_let; wp_let; wp_let
      apply wp_getCtx; apply wp_prog; apply wp_getFlow
      try wp_let
      simp only [Check.heldOrigins]
      apply wp_bind
      refine wp_mono (with_release_self s1) fun _ s2 e2 => ?_
      subst e2
      apply wp_forIn_nil_bind
      exact ⟨rfl, hs1⟩
    · intro jp hjp
      refine wp_ite (fun _ => ?_) (fun _ => ?_)
      · apply wpi_bind (inert_err _ _)
        intro _ s1 _ hs1
        exact hjp () s1 hs1
      · exact hjp () s (Same.refl s)

/-- `with_chkArgs_args_nil`, and a `with` of no arguments given a handler with fields reports
(`W-Arity`). -/
theorem with_chkArgs_args_nil' (m : Nat) (pts : List CTy) (extra : List String) (l : Nat) (s : St)
    (hf : s.ctx.footing = false) :
    WP (Check.chkArgs m pts [] extra l) s fun r s' => r = ({}, [], [], []) ∧ Same s s' ∧
      (m ≠ 0 → pts ≠ [] → s.mute = 0 → s.diags.length < s'.diags.length) := by
  cases m with
  | zero => exact ⟨rfl, Same.refl s, fun h => absurd rfl h⟩
  | succ m =>
    unfold Check.chkArgs
    wp_jpi (fun _ s1 => Same s s1 ∧ (pts ≠ [] → s.mute = 0 → s.diags.length < s1.diags.length))
    · intro _ s1 ⟨hs1, hl1⟩
      apply wp_takeFooting (by rw [hs1.ctx]; exact hf)
      apply wp_getCtx
      wp_let; wp_let; wp_let; wp_let; wp_let; wp_let
      apply wp_forIn_nil_bind
      wp_let; wp_let; wp_let; wp_let; wp_let; wp_let
      apply wp_getCtx; apply wp_prog; apply wp_getFlow
      try wp_let
      simp only [Check.heldOrigins]
      apply wp_bind
      refine wp_mono (with_release_self s1) fun _ s2 e2 => ?_
      subst e2
      apply wp_forIn_nil_bind
      exact ⟨rfl, hs1, fun _ => hl1⟩
    · intro jp hjp
      refine wp_ite (fun _ => ?_) (fun hc => ?_)
      · apply wpi_bind (inert_err _ _)
        intro _ s1 e1 hs1
        refine hjp () s1 ⟨hs1, fun _ hm => ?_⟩
        have h1 := err_len (r := "W-Arity") (l := l) hm
        rw [e1] at h1; dsimp only at h1
        omega
      · exact hjp () s ⟨Same.refl s, fun hne _ => absurd (by simpa using hc) hne⟩

/-- Early exits of `chkWith`: nothing changed but reports. -/
def WithOut (s : St) (i : Check.Info) (s' : St) : Prop := i = .of .err ∧ Same s s'

set_option maxHeartbeats 16000000 in
theorem with_trace {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St}
    (hm : s.mute = 0) (hft : s.ctx.footing = false) (hum : Check.usesMut s.prog = false) :
    QS (Check.chkWith (m+1) l c hn caps [] body) s fun i s' =>
      WithOut s i s' ∨ Nonempty (WithTr m l c hn caps body s i s') := by
  apply wp_qs
  rw [Check.chkWith]
  apply wp_prog
  split
  next h hh =>
    split
    next ed hed =>
      apply wp_lookup
      refine wp_ite (fun hc => ?_) (fun hc => ?_)
      · apply wpk_bind (fr_err _ _); intro _ s1 he hk1
        apply wp_pure; intro hq; exfalso
        have h1 := err_len (r := "R-NoReentry") (l := l) hm
        rw [he] at h1; dsimp only at h1
        len_facts; omega
      · rw [Check.resolveCapsG_free hum]
        apply wpi_bind (inert_resolveCaps _ _)
        intro r s1 hr hs1
        split
        next inst =>
          apply wpi_bind (inert_matchCapParams _ _ _)
          intro b s2 hb hs2
          refine wp_ite (fun hb' => ?_) (fun hb' => ?_)
          · apply wp_pure; intro _; exact .inl ⟨rfl, hs1.trans hs2⟩
          · apply wp_bind
            refine wp_mono (with_handlerSummary h s2) fun iface s3 ⟨hif, hs3⟩ => ?_
            wp_leq; intro hi hhi
            wp_leq; intro facts hfacts
            apply wpi_bind (inert_supplyCheck _ _ _ _ _)
            intro _ s4 hsup hs4
            rw [Check.withFieldTys_free hum, pure_bind, Check.withHomeEnter_free hum, pure_bind, Check.opsFooting_free hum, pure_bind]
            apply wp_bind
            refine wp_mono (with_chkArgs_args_nil' m _ _ l s4
              (by rw [hs4.ctx, hs3.ctx, hs2.ctx, hs1.ctx]; exact hft)) fun r s4' ⟨hr5, hs4', har5⟩ => ?_
            subst hr5
            dsimp -zeta only
            simp -zeta only [List.zip_nil_right, Check.withOperands_free hum, Check.withHomeExit_free hum, Check.noteInstance_free hum, Check.withFieldFix_free hum, Check.recheckCapsG_free hum, Check.withRegion_free hum, Check.withRegionEnd_free hum, Check.exitEnds_free hum, Check.entryEnds_free hum, Check.heldAfter_free hum, hum, List.any_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
            apply wp_forIn_nil_bind
            apply wpi_bind (inert_forIn fun _ _ => by in_tac)
            intro _ s5 hcu hs5
            apply wp_forIn_nil_bind
            apply wpi_bind (inert_withMute (inert_handlerSig h ed inst))
            intro sig s6 hsig hs6
            apply wp_getCtx
            wp_leq; intro lv hlv
            apply wpk_bind (fr_newLocal _ _ _)
            intro node s7a hn1 hk7a
            apply wpk_bind (fr_newLocal _ _ _)
            intro state s7b hn2 hk7b
            apply wpi_bind inert_freshUid
            intro uid s8 huid hs8
            apply wpi_bind (inert_sigWhy _ _)
            intro why s9 hwhy hs9
            wp_leq; intro info hinfo
            apply wpk_bind (fr_pushScope _)
            intro _ s9a hps hk9a
            apply wpk_bind (fr_modifyCtx _)
            intro _ s9b hmc hk9b
            -- the paths stopped at `with`s before this one are set aside (decision 3751)
            apply wp_get
            wp_let
            refine wpk_bind (by fr_tac) ?_
            intro _ s9c hmx hk9c
            apply wpk_bind ((fr_chk m).2.2.1 body)
            intro bi s10 hbody hk10
            apply wpk_bind (fr_modifyCtx _)
            intro _ s11 h11 hk11
            apply wp_get
            wp_let
            wp_jpi (fun _ s12 => Keeps s11 s12 ∧
              ((s11.aborted.lookup lv = none ∧ s12 = s11) ∨
               ∃ fa j sM, s11.aborted.lookup lv = some fa ∧
                 (Check.mergePaths s11.flow fa l).run
                   { s11 with aborted := s11.aborted.filter (fun x => x.fst != lv) } = (j, sM) ∧
                 Keeps { s11 with aborted := s11.aborted.filter (fun x => x.fst != lv) } sM ∧
                 s12 = { sM with flow := j }))
            · intro _ s12 ⟨hk12, hmerge⟩
              wp_leq; intro handled hhandled
              apply wpi_bind (inert_answerCheck _ _ _ _)
              intro withTy s14 hans hs14
              apply wpi_bind (inert_resumeCheck _ _ _ _ _)
              intro _ s15r _ hs15r
              apply wpi_bind (inert_cancelCheck _ _ _ _ _ _)
              intro _ s15 _ hs15f
              have hs15 := hs15r.trans hs15f
              wp_leq; intro hty hhty
              apply wpi_bind (inert_answerLacks _)
              intro lacks s15a hlk hs15a
              wp_leq; intro site hsite
              wp_leq; intro got hgot
              apply wpi_bind (inert_siteLoans _ _ _)
              intro escL s15b hsl hs15b
              wp_leq; intro esc hescv
              wp_leq; intro fin0 hfin0
              wp_jpi (fun _ fin? s16 => Same s15b s16 ∧
                ((∃ fe L, facts.fin = some fe ∧ h.finBody.isSome = true ∧
                    fin? = some ({ Check.siteEff site fe with loans := L }, h.finLine)) ∨
                 (¬ (facts.fin.isSome = true ∧ h.finBody.isSome = true) ∧ fin? = none)))
              · intro _ fin? s16 ⟨hs16, hfin⟩
                wp_jpi (fun _ s16' => Same s16 s16')
                · intro _ s16' hs16'
                  apply wpk_bind (fr_discard fr_popScope)
                  intro _ s17 hpop hk17
                  apply wp_getCtx
                  wp_leq; intro mark hmark
                  apply wpk_bind (fr_hold _ _ _)
                  intro _ s18 hhold hk18
                  apply wps_bind (sameJ_entryCheck _ _ _ _)
                  intro loans s19 hent hs19
                  apply wpk_bind (fr_pointCheck _ (fr_chkBlock m) _ _ _)
                  intro _ s20 hpf hk20
                  apply wpk_bind (fr_release _)
                  intro _ s21 hrel hk21
                  wp_leq; intro escA hescA
                  apply wpk_bind (fr_pointCheck _ (fr_chkBlock m) _ _ _)
                  intro _ s24 hpe hk24
                  wp_leq; intro esc' hesc'
                  wp_jpi (fun _ s25 => (s25 = s24 ∧
                      ¬ ((h.finBody.isSome && !(fin?.getD ({}, l)).fst.aborts.isEmpty) = true ∧
                        (!handled.aborts.isEmpty || !esc'.aborts.isEmpty) = true)) ∨
                    (Keeps s24 s25 ∧ s24.diags.length < s25.diags.length))
                  · intro _ s25 hoa
                    have hk25 : Keeps s24 s25 := by
                      rcases hoa with ⟨rfl, _⟩ | ⟨hk, _⟩
                      · exact Keeps.refl _
                      · exact hk
                    -- `finally` on each crossing path reports only (decision 3751)
                    apply wpi_bind (inert_crossFinally _ (fr_chkBlock m) _ _ _ _ _)
                    intro _ s25x _ hs25x
                    wp_leq; intro eff heff
                    wp_leq; intro quiet hquiet
                    wp_leq; intro held hheld
                    wp_let
                    wp_jpi (fun _ _ sg => Same s25x sg)
                    rotate_left
                    · intro jpG hjpG
                      refine wp_ite (fun _ => ?_) (fun _ => ?_)
                      · apply wpi_bind (inert_forIn fun _ _ => by in_tac); intro _ sg _ hsg
                        wp_let
                        rw [Check.noteParam_free hum, pure_bind]
                        exact hjpG () _ sg hsg
                      · exact hjpG () _ s25x (Same.refl _)
                    intro _ glue sg hsg
                    wp_leq; intro eff2 heff2
                    wp_leq; intro os0 hos0
                    wp_jpi (fun _ os1 s26 => Same sg s26 ∧ ∀ x ∈ os0, x ∈ os1)
                    · intro _ os1 s26 ⟨hs26, ho1⟩
                      wp_jpi (fun _ os2 s27 => Same s26 s27 ∧ ∀ x ∈ os1, x ∈ os2)
                      · intro _ os2 s27 ⟨hs27, ho2⟩
                        apply wpk_bind (fr_setOwned _ _)
                        intro _ s28a hso1 hk28a
                        apply wpk_bind (fr_setOwned _ _)
                        intro _ s28b hso2 hk28b
                        wp_jpi (fun _ s29 => s29 = s28b ∨ (Keeps s28b s29 ∧ s28b.diags.length < s29.diags.length))
                        · intro _ s29 hesc
                          apply wpi_bind inert_inScope
                          intro ids s30 hin hs30
                          apply wpi_bind (inert_forIn fun _ _ => by in_tac)
                          intro _ s31 hloop hs31
                          -- the `&mut` parameters' referents at the `with`'s end (decision 3664)
                          apply wpi_bind inert_getCtx
                          intro _ s31c _ hs31c
                          apply wpi_bind inert_getFlow
                          intro _ s31a _ hs31a
                          apply wpi_bind (inert_referentEnd _ _ _ _ _)
                          intro _ s31b _ hs31b
                          replace hs31 := hs31.trans (hs31c.trans (hs31a.trans hs31b))
                          clear hs31a hs31b hs31c
                          apply wp_pure
                          intro hq
                          have hk29 : Keeps s28b s29 := by
                            rcases hesc with rfl | ⟨hk, _⟩
                            · exact Keeps.refl _
                            · exact hk
                          len_facts
                          have e29 : s29 = s28b := by
                            rcases hesc with h | ⟨_, hlt⟩
                            · exact h
                            · exfalso; omega
                          obtain ⟨e25, hoa'⟩ := (show s25 = s24 ∧ _ by
                            rcases hoa with h | ⟨_, hlt⟩
                            · exact h
                            · exfalso; omega)
                          have hS2 : Same s s2 := hs1.trans hs2
                          have hS4 : Same s s3 := hS2.trans hs3
                          have hS7 : Same s s6 := hS4.trans (hs4.trans (hs4'.trans (hs5.trans hs6)))
                          have e7a : s7a = _ := (congrArg Prod.snd hn1).symm
                          have enode : node = s6.ctx.locals.size := (congrArg Prod.fst hn1).symm
                          have e7b : s7b = _ := (congrArg Prod.snd hn2).symm
                          have estate : state = s7a.ctx.locals.size := (congrArg Prod.fst hn2).symm
                          have e9a : s9a = _ := (congrArg Prod.snd hps).symm
                          have e9b : s9b = _ := (congrArg Prod.snd hmc).symm
                          have e9c : s9c = { s9b with crossing := [] } := (congrArg Prod.snd hmx).symm
                          have e11 : s11 = _ := (congrArg Prod.snd h11).symm
                          have h9 : Same s7b s9 := hs8.trans hs9
                          have hlv' : lv = s.ctx.level := by rw [hlv, hS7.ctx]
                          have ehi : hi = with_hi s h := by
                            rw [hhi, hif, with_ifaceOf_congr h hS2.keeps.known hS2.keeps.prog]; rfl
                          subst e29
                          refine .inr ⟨{
                            h := h, ed := ed, inst := inst, sig := sig, info := info
                            sR := s1, sM := s2, sB := s4, sS := s5
                            s3 := s9c, bi := bi, s4 := s10, s6 := s12, sA := s12, sA' := s14
                            withTy := withTy, lacks := lacks, escL := escL, esc := esc
                            fin := (fin?.getD ({}, l)).fst, s7 := s16', s8 := s19
                            s9 := s20, s10 := s21, s12 := s24, s13 := s27, loans := loans
                            hdecl := hh, edecl := hed, resolve := ?resolve, match_ := ?match_
                            supply := ?supply, sigRun := ?sigRun
                            info_ := ?info_, reach_ := ?reach_, aeff := {}, ctx3 := ?ctx3, flow3 := ?flow3, ab3 := ?ab3, keeps3 := ?keeps3
                            body_ := ?body_, merge := ?merge, ans := ?ans, escE := ?escE, site_ := ?site_
                            hold_ := ?hold_, pfin := ?pfin, release := ?release, pesc := ?pesc
                            onAbort := ?onAbort, final := ?final, value := ?value, origins := ?origins }⟩
                          case resolve => exact ⟨hr, quiet_of_len hs1.keeps (by omega)⟩
                          case match_ =>
                            refine ⟨?_, quiet_of_len hs2.keeps (by omega)⟩
                            rw [hb]; cases b
                            · exact absurd rfl hb'
                            · rfl
                          case supply =>
                            have hsup' := hsup
                            rw [hif, with_ifaceOf_congr h hS2.keeps.known hS2.keeps.prog] at hsup'
                            exact ⟨_, s3, hs3, hsup', quiet_of_len hs4.keeps (by omega)⟩
                          case sigRun =>
                            refine ⟨hs4'.trans hs5, ?_⟩
                            exact (congrArg Prod.fst hsig).symm
                          case reach_ => subst hinfo; rfl
                          case info_ =>
                            subst hinfo
                            refine ⟨⟨_, rfl⟩, hlv', by rw [enode, hS7.ctx], ?_, ?_⟩
                            · rw [estate, e7a, run_newLocal_snd]; simp [hS7.ctx]
                            · show Check.instEscapes h facts inst lv = _
                              rw [hfacts, ehi, hlv']
                          case ctx3 =>
                            rw [e9c, e9b, run_modifyCtx_snd, e9a, run_pushScope_snd]
                            dsimp only
                            rw [h9.ctx, e7b, run_newLocal_snd, e7a, run_newLocal_snd]
                            dsimp only
                            rw [hS7.ctx, hlv']
                            rfl
                          case flow3 =>
                            refine ⟨Check.uniq ([].flatten ++ inst.filterMap (·.node)), ?_⟩
                            rw [e9c, e9b, run_modifyCtx_snd, e9a, run_pushScope_snd]
                            dsimp only
                            rw [h9.flow, e7b, run_newLocal_snd, e7a, run_newLocal_snd]
                            dsimp only
                            rw [hS7.flow, enode, hS7.ctx, Array.size_push]
                          case ab3 =>
                            rw [e9c, e9b, run_modifyCtx_snd, e9a, run_pushScope_snd]
                            dsimp only
                            rw [h9.aborted, e7b, run_newLocal_snd, e7a, run_newLocal_snd]
                            exact hS7.aborted
                          case keeps3 =>
                            exact hS7.keeps.trans (hk7a.trans (hk7b.trans (h9.keeps.trans (hk9a.trans (hk9b.trans hk9c)))))
                          case body_ => exact ⟨hbody, quiet_of_len hk10 (by omega)⟩
                          case merge =>
                            rw [hlv'] at hmerge
                            rcases hmerge with ⟨h1, h2⟩ | ⟨fa, j, sM, h1, h2, h3, h4⟩
                            · subst e11; exact .inl ⟨h1, h2⟩
                            · have h3l := h3.len
                              have e1 := congrArg (fun t : St => t.diags.length) h4
                              dsimp only at e1 h3l
                              have hq' := quiet_of_len h3 (by dsimp only; omega)
                              have hn := (noop_mergePaths _ _ l _).2 (by rw [h2]; exact hq')
                              rw [h2] at hn; dsimp only at hn
                              subst hn e11
                              exact .inr ⟨fa, j, h1, h2, h4⟩
                          case ans =>
                            rw [ehi] at hans
                            exact ⟨Same.refl _, hans, quiet_of_len hs14.keeps (by omega)⟩
                          case escE =>
                            rw [hescv, hsite, hfacts, ehi, hhandled, hlv']
                            rfl
                          case site_ =>
                            refine ⟨hs15.trans (hs15a.trans (hs15b.trans (hs16.trans hs16'))), ?_⟩
                            rw [← ehi, ← hfacts]
                            rcases hfin with ⟨fe, L, hfe, hfb, hf⟩ | ⟨hn, hf⟩
                            · refine .inl ⟨by rw [hfe]; rfl, hfb, fe, L, hfe, ?_⟩
                              rw [hf, hsite, hhandled, hlv']; rfl
                            · exact .inr ⟨hn, by rw [hf]; rfl⟩
                          case hold_ =>
                            have e17 : s17 = { s16' with ctx := { s16'.ctx with scopes := s16'.ctx.scopes.tail } } := by
                              rw [← run_popScope]; exact (congrArg Prod.snd hpop).symm
                            have e18 : s18 = with_held withTy bi.origins l s17 := by
                              rw [← run_hold]; exact (congrArg Prod.snd hhold).symm
                            rw [e18, e17] at hs19
                            exact hs19
                          case pfin => exact ⟨hpf, quiet_of_len hk20 (by omega)⟩
                          case release =>
                            have e17 : s17 = { s16' with ctx := { s16'.ctx with scopes := s16'.ctx.scopes.tail } } := by
                              rw [← run_popScope]; exact (congrArg Prod.snd hpop).symm
                            rw [hmark, e17] at hrel
                            exact hrel
                          case pesc =>
                            rw [hlv'] at hescA
                            subst hescA
                            exact ⟨hpe, quiet_of_len hk24 (by omega)⟩
                          case onAbort =>
                            rw [hhandled, hesc', hescA, hlv'] at hoa'
                            exact with_onAbort_bool _ _ _ _ hoa'
                          case final =>
                            subst e25
                            refine ⟨hs25x.trans (hsg.trans (hs26.trans hs27)), ?_⟩
                            have e28a : s28a = _ := (congrArg Prod.snd hso1).symm
                            have e28b : s29 = _ := (congrArg Prod.snd hso2).symm
                            rw [run_setOwned_snd] at e28a e28b
                            have h28 := hs30.trans hs31
                            rw [e28b, e28a] at h28
                            rw [enode, estate, e7a, run_newLocal_snd, hS7.ctx] at h28
                            simp only [Array.size_push] at h28
                            exact h28
                          case value =>
                            refine ⟨rfl, ?_⟩
                            dsimp only
                            rw [heff2, heff, hhandled, hesc', hescA, hlv']
                            cases glue
                            · exact .inl rfl
                            · exact .inr rfl
                          case origins =>
                            intro x hx
                            exact ho2 x (ho1 x (by rw [hos0]; exact hx))
                        · intro jp7 hjp7
                          refine wp_ite (fun hc7 => ?_) (fun hc7 => ?_)
                          · apply wpk_bind (fr_err _ _); intro _ s29 he29 hk29
                            refine hjp7 () s29 (.inr ⟨hk29, ?_⟩)
                            have h1 := err_len (r := "R-Escape") (l := l) (s := s28b) (by len_facts; omega)
                            rw [he29] at h1; dsimp only at h1; omega
                          · exact hjp7 () s28b (.inl rfl)
                      · intro jpI hjpI
                        refine wp_ite (fun hc => ?_) (fun hc => ?_)
                        · apply wpi_bind (inert_statesOf _); intro st s27 h27 hs27
                          wp_let
                          exact hjpI () _ s27 ⟨hs27, fun x hx => List.mem_eraseDups.mpr (List.mem_append_left _ hx)⟩
                        · exact hjpI () _ s26 ⟨Same.refl _, fun _ h => h⟩
                    · intro jpD hjpD
                      refine wp_ite (fun hc => ?_) (fun hc => ?_)
                      · apply wpi_bind (inert_origins _); intro o s26 h26 hs26
                        wp_let
                        exact hjpD () _ s26 ⟨hs26, fun x hx => List.mem_eraseDups.mpr (List.mem_append_left _ hx)⟩
                      · exact hjpD () _ sg ⟨Same.refl _, fun _ h => h⟩
                  · intro jp4 hjp4
                    refine wp_ite (fun hc1 => ?_) (fun hc1 => ?_)
                    · refine wp_ite (fun hc2 => ?_) (fun hc2 => ?_)
                      · wp_let
                        apply wpk_bind (fr_errBlamed _ _ _ _); intro _ s25 he25 hk25
                        refine hjp4 () s25 (.inr ⟨hk25, ?_⟩)
                        have h1 := errBlamed_len (r := "R-OnAbort") (l := ((fin?.getD ({}, l)).fst.edgeSite Check.ONLY_A).getD (fin?.getD ({}, l)).snd)
                          (m := toString "`finally` of `" ++ toString hn ++ toString "` aborts")
                          (b := [(fin?.getD ({}, l)).fst.abortsWhy fun x => true, Check.uniq ((handled.abortsWhy fun x => true) ++ esc'.abortsWhy fun x => true)])
                          (s := s24) (by len_facts; omega)
                        rw [he25] at h1; dsimp only at h1; omega
                      · exact hjp4 () s24 (.inl ⟨rfl, fun h => hc2 h.2⟩)
                    · exact hjp4 () s24 (.inl ⟨rfl, fun h => hc1 h.1⟩)
                · intro jpC hjpC
                  refine wp_ite (fun hc => ?_) (fun hc => ?_)
                  · apply wpi_bind (inert_capUse _ _)
                    intro _ s16' _ hs16'
                    exact hjpC () s16' hs16'
                  · exact hjpC () s16 (Same.refl _)
              · intro jp2 hjp2
                split
                next fe x hp =>
                  apply wpi_bind (inert_siteLoans _ _ _)
                  intro L s16 hL hs16
                  wp_let
                  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
                  exact hjp2 () _ s16 ⟨hs16, .inl ⟨fe, L, hp1, by rw [hp2]; rfl, rfl⟩⟩
                next hnone =>
                  refine hjp2 () _ s15b ⟨Same.refl _, .inr ⟨fun ⟨h1, h2⟩ => ?_, hfin0⟩⟩
                  obtain ⟨fe, hfe⟩ := Option.isSome_iff_exists.mp h1
                  obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp h2
                  exact hnone fe fb (by rw [hfe, hfb])
            · intro jp1 hjp1
              split
              next fa hfa =>
                refine wpk_bind (by fr_tac) ?_
                intro _ s12 h12 hk12
                apply wp_getFlow
                apply wpk_bind (fr_mergePaths _ _ _)
                intro j sM hj hkM
                apply wpk_bind (fr_modifyFlow _)
                intro _ s13 h13 hk13
                cases h12; cases h13
                exact hjp1 () _ ⟨hk12.trans (hkM.trans hk13), .inr ⟨fa, j, sM, hfa, hj, hkM, rfl⟩⟩
              next hnone =>
                refine hjp1 () s11 ⟨Keeps.refl _, .inl ⟨?_, rfl⟩⟩
                cases e : s11.aborted.lookup lv
                · rfl
                · exact absurd e (hnone _)
        next => apply wp_pure; intro _; exact .inl ⟨rfl, hs1⟩
    next => apply wp_pure; intro _; exact .inl ⟨rfl, Same.refl s⟩
  next =>
    apply wpk_bind (fr_err _ _); intro _ s1 he hk1
    apply wp_pure; intro hq; exfalso
    have h1 := err_len (r := "W-Name") (l := l) hm
    rw [he] at h1; dsimp only at h1
    len_facts; omega

end KW.Refine
