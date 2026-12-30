/-
A quiet run of `chkWith` with arguments (`a :: as`, slice B): the prefix `WithTr` reads (the
capabilities resolved, matched, the bound supplied) from the start state, then weir's argument
pass (`chkArgs` on the fields' types; `withOperands`, the type and `R-ContCapture` loops and the
capabilities' re-check report only in a refined program), then the install, body and exit as for
`[]`, from the state the arguments leave (`WithTrC`, `WithTr`'s fields past the prefix). The
`with`'s effect joins the arguments' (`with_effA`).
-/
module

public import KW.Refine.SimWithTrace
public import KW.Refine.SimCallSpecs

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The install, body and exit of a quiet `chkWith (m+1)` run from `s`, the state its arguments
leave: `WithTr`'s fields past the capabilities' resolution and the signature's run, and past its
value's effect (`WithTrA.value`, `WithTr.value`). -/
structure WithTrC (m l : Nat) (c hn : String) (caps : List String) (body : Expr) (s : St)
    (i : Check.Info) (s' : St) where
  h : HandlerDecl
  ed : EffectDecl
  inst : List CapInfo
  sig : CapSig
  info : CapInfo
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
  info_ : (∃ b, info.sig = { sig with sched := b }) ∧ info.level = s.ctx.level ∧ info.node = some s.ctx.locals.size ∧
    info.state = some (s.ctx.locals.size + 1) ∧
    info.escapes = Check.instEscapes h (with_hi s h).facts inst s.ctx.level
  /-- What the instance reaches: what it was supplied (`instReach`). -/
  reach_ : info.reach = Check.instReach inst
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
  /-- The `with`'s value keeps the body's origins (decision 2482). -/
  origins : ∀ x ∈ bi.origins, x ∈ i.origins

/-- A `[]` trace's install, body and exit. -/
def WithTr.toC {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St}
    {i : Check.Info} {s' : St} (tr : WithTr m l c hn caps body s i s') :
    WithTrC m l c hn caps body s i s' :=
  { h := tr.h,
    ed := tr.ed,
    inst := tr.inst,
    sig := tr.sig,
    info := tr.info,
    s3 := tr.s3,
    bi := tr.bi,
    s4 := tr.s4,
    s6 := tr.s6,
    sA := tr.sA,
    sA' := tr.sA',
    withTy := tr.withTy,
    lacks := tr.lacks,
    escL := tr.escL,
    esc := tr.esc,
    fin := tr.fin,
    s7 := tr.s7,
    s8 := tr.s8,
    s9 := tr.s9,
    s10 := tr.s10,
    s12 := tr.s12,
    s13 := tr.s13,
    loans := tr.loans,
    hdecl := tr.hdecl,
    edecl := tr.edecl,
    info_ := tr.info_,
    reach_ := tr.reach_,
    ctx3 := tr.ctx3,
    flow3 := tr.flow3,
    ab3 := tr.ab3,
    keeps3 := tr.keeps3,
    body_ := tr.body_,
    merge := tr.merge,
    ans := tr.ans,
    escE := tr.escE,
    site_ := tr.site_,
    hold_ := tr.hold_,
    pfin := tr.pfin,
    release := tr.release,
    pesc := tr.pesc,
    onAbort := tr.onAbort,
    final := tr.final,
    origins := tr.origins }

/-- The body of a `with` keeps `GSyn`: the same guards, its part of the `with`'s conditions. -/
theorem with_gsyn3C {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St}
    {i : Check.Info} {s' : St} (tr : WithTrC m l c hn caps body s i s') {args : List Expr}
    (hgs : GSyn s (.with_ l c hn caps args body)) : GSyn tr.s3 body :=
  hgs.sub (by rw [tr.ctx3]) (by gpart) (by gpart)

/-- The effect of a `with` with arguments past its glue divergence: `with_effE` with the
arguments' effect `aeff` joined to the handled body's. -/
abbrev with_effA (s : St) (bi : Check.Info) (fin esc : Check.Eff) (loans : List (Nat × Nat × Bool))
    (aeff : Check.Eff) : Check.Eff :=
  ((((bi.eff.withoutLevel s.ctx.level).join aeff).joinHere fin).join
    { loans := loans, cleanupOn := if !(bi.eff.withoutLevel s.ctx.level).aborts.isEmpty ||
        !(esc.aborts.filter (·.1 < s.ctx.level)).isEmpty then fin.suspOn else [] }).joinHere
    { esc with aborts := esc.aborts.filter (·.1 < s.ctx.level), susp := esc.susp.filter (·.1 < s.ctx.level) }

/-- What a quiet `expectTy want got` leaves of the two types (`call_qs_expectTy`). -/
def ExpectOk (want got : CTy) : Prop :=
  (∀ t k, want ≠ .queue t k) → want.hasErr = false →
    got = .never ∨ got.hasErr = true ∨ want.same got = true

/-- What a quiet run of `chkWith (m+1)` with arguments `a :: as` that gets past its silent exits
did: the prefix from `s` (as `WithTr`'s), the argument pass from `sB` to `sY`, and the install,
body and exit from `sY` (`core`). -/
structure WithTrA (m l : Nat) (c hn : String) (caps : List String) (a : Expr) (as : List Expr)
    (body : Expr) (s : St) (i : Check.Info) (s' : St) where
  h : HandlerDecl
  inst : List CapInfo
  sR : St
  sM : St
  sB : St
  sY : St
  aeff : Check.Eff
  tys : List CTy
  oss : List (List Nat)
  ows : List Check.Owner
  hdecl : Check.handlerDecl s.prog hn = some h
  resolve : (Check.resolveCaps caps l).run s = (some inst, sR) ∧ Quiet s sR
  match_ : (Check.matchCapParams h.caps inst l).run sR = (true, sM) ∧ Quiet sR sM
  /-- R-Bound: what is supplied satisfies the bounds of the handler's body instance as known. -/
  supply : ∃ w sH, Same sM sH ∧
    (Check.supplyCheck w h.caps inst (with_ifaceOf s h).bounds l).run sH = ((), sB) ∧ Quiet sH sB
  pre : Same s sB
  /-- The arguments, checked against the fields' types. -/
  args : (Check.chkArgs m (h.fields.map fun fp => CTy.of fp.ty) (a :: as) (caps ++ Check.exprNames body) l).run sB =
    ((aeff, tys, oss, ows), sY) ∧ Quiet sB sY
  /-- Each argument's type is its field's (weir's `expectTy`, quiet). -/
  expect : ∀ q ∈ ((h.fields.map fun fp => CTy.of fp.ty).zip tys).zip (a :: as), ExpectOk q.1.1 q.1.2
  core : WithTrC m l c hn caps body sY i s'
  hcore : core.h = h ∧ core.inst = inst
  /-- The signature the `with` binds, checked muted. -/
  sigRun : ∃ sS, Same sY sS ∧ core.sig = ((Check.handlerSig h core.ed inst).run { sS with mute := sS.mute + 1 }).1
  /-- The `with`'s value: the arguments' effect joins the handled body's. -/
  value : i.ty = core.withTy ∧ (i.eff = with_effA sY core.bi core.fin core.esc core.loans aeff ∨
    i.eff = (with_effA sY core.bi core.fin core.esc core.loans aeff).join { diverge := true, whyDiv := [.fixed] })

/-- A loop of steps each of which, run quietly, yields, changes nothing and gives `Q` of its
element changes nothing and gives `Q` of each. -/
theorem qs_forIn_yield {γ : Type} {xs : List γ} {f : γ → PUnit → Check.M (ForInStep PUnit)} {s : St}
    (Q : γ → Prop) (hfr : ∀ a b, Fr (f a b))
    (h : ∀ a ∈ xs, QS (f a ⟨⟩) s fun r s' => r = .yield ⟨⟩ ∧ s' = s ∧ Q a) :
    QS (forIn xs ⟨⟩ f) s fun _ s' => s' = s ∧ ∀ a ∈ xs, Q a := by
  induction xs with
  | nil => exact qs_pure ⟨rfl, fun _ h => nomatch h⟩
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine qs_bind (hfr a ⟨⟩) (fun r => ?_) (qs_mono (h a List.mem_cons_self) fun r s1 ⟨hr, hs, hq⟩ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn hfr
    · subst hr hs
      exact qs_mono (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ s' ⟨h1, h2⟩ =>
        ⟨h1, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hq) (h2 c)⟩

/-- `chkWith`'s loop comparing the arguments' types with the fields': quiet, it changes nothing,
and each pair is `ExpectOk`. -/
theorem qs_with_expectLoop {s : St} (hm : s.mute = 0) (xs : List ((CTy × CTy) × Expr)) :
    QS (forIn xs ⟨⟩ fun (x : (CTy × CTy) × Expr) (_ : PUnit) => do
      Check.expectTy x.1.1 x.1.2 x.2.line
      pure (ForInStep.yield ⟨⟩)) s fun _ s' => s' = s ∧ ∀ x ∈ xs, ExpectOk x.1.1 x.1.2 :=
  qs_forIn_yield (fun (x : (CTy × CTy) × Expr) => ExpectOk x.1.1 x.1.2) (fun _ _ => by fr_tac) fun _ _ =>
    qs_bind' (fr_expectTy _ _ _) (fun _ => fr_pure _)
      (qs_mono (call_qs_expectTy hm) fun _ s2 ⟨hs2, hok⟩ _ _ => qs_pure ⟨rfl, hs2, hok⟩)

set_option maxHeartbeats 16000000 in
/-- A quiet run of `chkWith (m+1)` with arguments `a :: as`: an early exit, or its trace
(`WithTrA`). -/
theorem with_traceA {m l : Nat} {c hn : String} {caps : List String} {a : Expr} {as : List Expr}
    {body : Expr} {s : St} (hm : s.mute = 0) (hum : Check.usesMut s.prog = false) :
    QS (Check.chkWith (m+1) l c hn caps (a :: as) body) s fun i s' =>
      WithOut s i s' ∨ Nonempty (WithTrA m l c hn caps a as body s i s') := by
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
            apply wpk_bind (fr_chkArgs' m _ _ _ _)
            intro r s4' hr4 hk4'
            obtain ⟨aeff, tys, oss, ows⟩ := r
            dsimp -zeta only
            simp -zeta only [Check.withOperands_free hum, Check.withHomeExit_free hum, Check.noteInstance_free hum, Check.withFieldFix_free hum, Check.recheckCapsG_free hum, Check.withRegion_free hum, Check.withRegionEnd_free hum, Check.exitEnds_free hum, Check.entryEnds_free hum, Check.heldAfter_free hum, hum, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
            apply wpk_bind (fr_forIn fun _ _ => by fr_tac)
            intro _ s5e hex5 hk5e
            apply wpi_bind (inert_forIn fun _ _ => by in_tac)
            intro _ s5c hcu hs5c
            apply wpi_bind (inert_forIn fun _ _ => by in_tac)
            intro _ s5 _ hs5o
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
                          have hSB : Same s s4 := hS4.trans hs4
                          have e5e : s5e = s4' ∧ ∀ x ∈ ((List.map (fun fp => CTy.of fp.ty) h.fields).zip tys).zip (a :: as),
                              ExpectOk x.1.1 x.1.2 := by
                            have hx := qs_with_expectLoop (s := s4')
                              (by rw [hk4'.mute, hSB.keeps.mute]; exact hm)
                              (((List.map (fun fp => CTy.of fp.ty) h.fields).zip tys).zip (a :: as))
                            unfold QS at hx
                            rw [hex5] at hx
                            dsimp only at hx
                            exact hx (quiet_of_len hk5e (by omega))
                          have hs5 : Same s4' s5 := by rw [← e5e.1]; exact hs5c.trans hs5o
                          have hS7 : Same s4' s6 := hs5.trans hs6
                          have hK : Keeps s s4' := hSB.keeps.trans hk4'
                          have hK2 : Keeps s2 s4' := hs3.keeps.trans (hs4.keeps.trans hk4')
                          have e7a : s7a = _ := (congrArg Prod.snd hn1).symm
                          have enode : node = s6.ctx.locals.size := (congrArg Prod.fst hn1).symm
                          have e7b : s7b = _ := (congrArg Prod.snd hn2).symm
                          have estate : state = s7a.ctx.locals.size := (congrArg Prod.fst hn2).symm
                          have e9a : s9a = _ := (congrArg Prod.snd hps).symm
                          have e9b : s9b = _ := (congrArg Prod.snd hmc).symm
                          have e9c : s9c = { s9b with crossing := [] } := (congrArg Prod.snd hmx).symm
                          have e11 : s11 = _ := (congrArg Prod.snd h11).symm
                          have h9 : Same s7b s9 := hs8.trans hs9
                          have hlv' : lv = s4'.ctx.level := by rw [hlv, hS7.ctx]
                          have ehi : hi = with_hi s4' h := by
                            rw [hhi, hif, ← with_ifaceOf_congr h hK2.known hK2.prog]; rfl
                          subst e29
                          refine .inr ⟨{
                            h := h, inst := inst, sR := s1, sM := s2, sB := s4, sY := s4'
                            aeff := aeff, tys := tys, oss := oss, ows := ows
                            hdecl := hh, resolve := ?resolve, match_ := ?match_
                            supply := ?supply, pre := hSB, args := ⟨hr4, quiet_of_len hk4' (by omega)⟩
                            sigRun := ⟨s5, hs5, (congrArg Prod.fst hsig).symm⟩
                            hcore := ⟨rfl, rfl⟩, value := ?value, expect := e5e.2
                            core := {
                            h := h, ed := ed, inst := inst, sig := sig, info := info
                            s3 := s9c, bi := bi, s4 := s10, s6 := s12, sA := s12, sA' := s14
                            withTy := withTy, lacks := lacks, escL := escL, esc := esc
                            fin := (fin?.getD ({}, l)).fst, s7 := s16', s8 := s19
                            s9 := s20, s10 := s21, s12 := s24, s13 := s27, loans := loans
                            hdecl := by rw [hK.prog]; exact hh, edecl := by rw [hK.prog]; exact hed
                            info_ := ?info_, reach_ := ?reach_, ctx3 := ?ctx3, flow3 := ?flow3, ab3 := ?ab3, keeps3 := ?keeps3
                            body_ := ?body_, merge := ?merge, ans := ?ans, escE := ?escE, site_ := ?site_
                            hold_ := ?hold_, pfin := ?pfin, release := ?release, pesc := ?pesc
                            onAbort := ?onAbort, final := ?final, origins := ?origins }}⟩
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
                            refine ⟨Check.uniq (oss.flatten ++ inst.filterMap (·.node)), ?_⟩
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
