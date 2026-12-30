/-
A quiet run of `chkWith` with arguments past its silent exits (`wa_traceA`): `with_traceA` where a
declared effect and quiet capability resolution rule out the exits that return the error type.
-/
module

public import KW.Refine.BWConsWithTr
public import KW.Refine.SimCallSpecs

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

set_option maxHeartbeats 16000000 in
/-- A quiet run of `chkWith (m+1)` with arguments `a :: as` in a program whose handlers' effects
are declared: its trace (`WithTrA`); every early exit reports or is ruled out. -/
theorem wa_traceA {m l : Nat} {c hn : String} {caps : List String} {a : Expr} {as : List Expr}
    {body : Expr} {s : St} (hm : s.mute = 0) (hum : Check.usesMut s.prog = false)
    (heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true) :
    QS (Check.chkWith (m+1) l c hn caps (a :: as) body) s fun i s' =>
      Nonempty (WithTrA m l c hn caps a as body s i s') := by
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
          · apply wp_pure; intro hq; exfalso
            have hm1 : s1.mute = 0 := by rw [hs1.keeps.mute]; exact hm
            have hq2 : Quiet s1 s2 := quiet_of_len hs2.keeps
              (by have := hq.len; have := hs1.keeps.diags.length_le; omega)
            have hc := call_qs_matchCapParams (ps := h.caps) (got := inst) (l := l) hm1
            unfold QS at hc; rw [hb] at hc
            obtain ⟨-, hbt, -⟩ := hc hq2
            subst hbt; simp at hb'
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
                          refine ⟨{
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
        next hnone =>
          apply wp_pure; intro hq; exfalso
          have hc := call_qs_resolveCaps (names := caps) (l := l) hm
          unfold QS at hc; rw [hr] at hc
          obtain ⟨-, got, hgot, -⟩ := hc hq
          simp_all
    next hnone =>
      exfalso
      have := heff h (List.mem_of_find?_eq_some hh)
      obtain ⟨ed, hed⟩ := Option.isSome_iff_exists.mp this
      exact hnone ed hed
  next =>
    apply wpk_bind (fr_err _ _); intro _ s1 he hk1
    apply wp_pure; intro hq; exfalso
    have h1 := err_len (r := "W-Name") (l := l) hm
    rw [he] at h1; dsimp only at h1
    len_facts; omega

end KW.Refine
