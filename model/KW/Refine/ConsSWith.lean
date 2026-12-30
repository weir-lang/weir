/-
The S covering lemma's `with` case, read off a quiet run's trace (`WithTr`): the body's S-uses of
outer capabilities are covered by its effect past the `with` (`withoutLevel` cuts only the
`with`'s own level; theirs are below it), and a capability the `with` supplies at Δ_inst index
`j`, for each op the handler's known facts pause through at `j` (`pausesK`), by the escapes or
`finally` edge the facts give it at that capability's level (`siteEff` keeps a `fixed` cause and
the op);
the capability supplied is of the effect of the handler's bound there, which serves suspending
what it serves suspending (`matchCapParams`, R-Bound: `ConfW`).
-/
module

public import KW.Refine.ConsSCall
public import KW.Refine.SimWithCtl
public import KW.Refine.SimWithFacts
public import KW.Refine.SimWithTraceQuiet
public import KW.Refine.BWConsWithTrQ

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy HandlerIface)

theorem siteEff_level {w : Check.WithSite} {j : Nat} {ci : CapInfo} (hci : w.inst[j]? = some ci) :
    (if (0 ≤ (j : Int) && (j : Int) < (w.inst.length : Int)) = true then
      (w.inst[(j : Int).toNat]?).map (·.level)
      else if ((j : Int) == (w.inst.length : Int)) = true then some w.level
      else if ((j : Int) == Check.OUTER) = true then some Check.OUTER else none) = some ci.level := by
  have hjn : j < w.inst.length := (List.getElem?_eq_some_iff.mp hci).1
  have : (0 ≤ (j : Int) && (j : Int) < (w.inst.length : Int)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [if_pos this, Int.toNat_natCast, hci]; rfl

theorem siteEff_outer (j : Nat) : ((j : Int) == Check.OUTER) = false := by
  simp only [Check.OUTER, beq_eq_false_iff_ne, ne_eq]; omega

/-- Cutting an effect's edges to the levels below `L` keeps the causes of those levels. -/
theorem why_filter_lt {e : Eff} {L t : Int} {c : Cause} (ht : t < L) (h : c ∈ e.abortsWhy (· == t)) :
    c ∈ ({ e with aborts := e.aborts.filter (·.1 < L), susp := e.susp.filter (·.1 < L) } : Eff).abortsWhy (· == t) := by
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  exact mem_abortsWhy.mpr ⟨⟨s, List.mem_filter.mpr ⟨hm, by simpa using ht⟩⟩, hc⟩

/-- A `finally` in the facts a `with` reads is a body instance's. -/
theorem with_hi_fin {s : St} {h : HandlerDecl} (hf : (with_hi s h).facts.fin.isSome = true) :
    ∃ sm hi, s.known.lookup (.handler h.name) = some sm ∧ sm.handler = some hi ∧ with_hi s h = hi := by
  unfold with_hi with_ifaceOf at *
  cases hl : s.known.lookup (.handler h.name) with
  | none => simp [hl] at hf
  | some sm =>
    simp only [hl, Option.isSome_some, ite_true, Option.getD_some] at hf ⊢
    cases hh : sm.handler with
    | none => simp [hh] at hf
    | some hi => exact ⟨sm, hi, rfl, hh, by simp⟩

/-- Cutting an effect's edges to the levels below `L` keeps the S causes of those levels. -/
theorem suspWhy_filter_lt {e : Eff} {L t : Int} {c : Cause} (ht : t < L) (h : c ∈ e.suspWhy (· == t)) :
    c ∈ ({ e with aborts := e.aborts.filter (·.1 < L), susp := e.susp.filter (·.1 < L) } : Eff).suspWhy
      (· == t) :=
  why_filter_lt (e := swapE e) ht h

/-- A `fixed` cause of the facts' S edge through index `j` is one of the site's S edge to the
level of the capability supplied there (the escapes `siteEff` adds are A edges). -/
theorem siteEff_susp {w : Check.WithSite} {e : Eff} {j : Nat} {ci : CapInfo}
    (hci : w.inst[j]? = some ci) (h0 : Cause.fixed ∈ e.suspWhy (· == (j : Int))) :
    Cause.fixed ∈ (Check.siteEff w e).suspWhy (· == ci.level) := by
  rw [siteEff_suspWhy]
  unfold Check.siteRen
  exact rename_suspWhy (level_of_suspWhy h0) (siteEff_outer j) (siteEff_level hci)
    (mem_siteFact h0 (by simp))

/-- An op the facts pause through at index `j` is one the site pauses through of the capability
supplied there. -/
theorem siteEff_pauses {w : Check.WithSite} {e : Eff} {j : Nat} {ci : CapInfo} {o : String}
    (hci : w.inst[j]? = some ci) (h0 : (j, o) ∈ e.pauses) :
    (ci.uid, o) ∈ (Check.siteEff w e).pauses := by
  unfold Check.siteEff
  rw [siteEscapes_pauses]
  unfold Check.siteRen
  exact rename_pauses h0 (by simp [Check.WithSite.cap, hci])

section
variable {p : Program} {K : List (Check.Inst × Summary)}

set_option maxHeartbeats 16000000 in
theorem scovK_with (hP : CovP p K) (n : Nat) (hCA : ∀ m ≤ n, CtlA p m) (hA : ∀ m ≤ n, SCovA p K m)
    (hB : ∀ m ≤ n, SCovB p K m)
    (l : Nat) (c hn : String) (cs : List String) (args : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs args body) < n + 2) :
    SCovAt p K (Check.chkKind (n + 1)) (.with_ l c hn cs args body) := by
  intro s he hw hgs hkn hlt
  cases args with
  | cons a as =>
  obtain ⟨has, -, -, hbody, -⟩ := codeS1_with.mp (by simpa only [codeT] using he)
  have hdb := hd
  simp only [wd, wdL] at hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hP.effs
  obtain ⟨tr⟩ := wa_traceA (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (a := a) (as := as)
    (body := body) hw.mute (hw.prog ▸ hw.mutFree.prog) heff hq
  obtain ⟨hch, hcI⟩ := tr.hcore
  -- the arguments, from the state the prefix leaves
  have hcB : Ctl p s tr.sB := Ctl.of_same tr.pre
  have hwB := hw.of_same tr.pre
  have hgA : GSynL tr.sB (a :: as) := hgs.subL hcB.guards (by gpart) (by gpart)
  have hbB : binds tr.sB.ctx = binds s.ctx := seq_ctl_binds hcB
  have hA' := qs_and (hCA (m + 1) (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
      (cs ++ Check.exprNames body) l tr.sB has hwB hgA)
    (hA (m + 1) (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
      (cs ++ Check.exprNames body) l tr.sB (by simp only [wdL]; omega) has hwB hgA (hcB.keeps.known.trans hkn)
      (by rw [hbB, hcB.level]; exact hlt))
  unfold QS at hA'; rw [tr.args.1] at hA'
  obtain ⟨⟨hcA, hwY, -, -⟩, hsA⟩ := hA' tr.args.2
  rw [hbB] at hsA
  have hcY := hcB.trans hcA
  have hbY : binds tr.sY.ctx = binds s.ctx := seq_ctl_binds hcY
  have hkY : tr.sY.known = K := hcY.keeps.known.trans hkn
  have hlvY : tr.sY.ctx.level = s.ctx.level := hcY.level
  -- the body, from the state the arguments leave
  have hw3 := with_winv3C tr.core hwY
  have hb3 := with_binds3C tr.core
  have hlv3 : tr.core.s3.ctx.level = s.ctx.level + 1 := by rw [tr.core.ctx3, hlvY]
  have hl3 : CapsLt (binds tr.core.s3.ctx) tr.core.s3.ctx.level := by
    rw [hb3, hlv3, hbY]
    intro x ci hx
    by_cases e : x = c
    · subst e
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        Binding.cap.injEq] at hx
      subst hx; rw [tr.core.info_.2.1, hlvY]; omega
    · rw [find_cons_ne e] at hx; have := hlt x ci hx; omega
  have hbB' := hB (m + 1) (by omega) body (by omega) tr.core.s3 (w2T hbody) hw3
    (with_gsyn3C tr.core (hgs.mv hcY.guards)) (tr.core.keeps3.known.trans hkY) hl3
  unfold QS at hbB'; rw [tr.core.body_.1] at hbB'
  have hcb := hbB' tr.core.body_.2
  rw [hb3, hbY] at hcb
  have hcb' := hcb.cons_filter
  dsimp only
  refine SCov.mono (e := with_effA tr.sY tr.core.bi tr.core.fin tr.core.esc tr.core.loans tr.aeff) ?_ ?_
  · rcases tr.value.2 with h | h <;> rw [h]
    · exact SLe.refl _
    · exact sle_join_left _ _
  have hu : suses (.with_ l c hn cs (a :: as) body) =
      susesL (a :: as) ++ (suses body).filter (·.1 != c) ++
        cs.zipIdx.map fun x => (x.1, SK.with_ hn x.2) := by
    simp only [suses]
  rw [hu]
  have hres := call_qs_resolveCaps (names := cs) (l := l) hw.mute
  unfold QS at hres; rw [tr.resolve.1] at hres
  obtain ⟨hsR, got, hgot, hglen, hzip⟩ := hres tr.resolve.2
  dsimp only at hsR
  cases hgot
  have hname : tr.h.name = hn := by
    have := List.find?_some tr.hdecl; simpa using this
  have hhm : tr.h ∈ p.handlers := by rw [← hw.prog]; exact List.mem_of_find?_eq_some tr.hdecl
  refine SCov.append (SCov.append ?_ ?_) ?_
  · -- the arguments' S-uses, covered by their effect
    exact hsA.mono ((sle_join_right _ _).trans ((sle_joinHere_left _ _).trans
      ((sle_join_left _ _).trans (sle_joinHere_left _ _))))
  · intro u hu ci hci
    have hlt' := hlt _ ci hci
    refine SCovC.mono_at (fun o h1 => ?_) (hcb' u hu ci hci)
    exact PauseBy.mono ((sle_join_left _ _).trans ((sle_joinHere_left _ _).trans
      ((sle_join_left _ _).trans (sle_joinHere_left _ _))))
      (h1.without (l := tr.sY.ctx.level) (by omega))
  · intro u hu ci hci
    have hlt' := hlt _ ci hci
    obtain ⟨⟨x, j⟩, hxj, rfl⟩ := List.mem_map.mp hu
    have hxj' : cs[j]? = some x := List.mem_zipIdx_iff_getElem?.mp hxj
    have hjl : j < cs.length := (List.getElem?_eq_some_iff.mp hxj').1
    have hjg : j < tr.inst.length := by omega
    have hfx := hzip x tr.inst[j] (by
      have := call_idx_zip hjl hjg
      rwa [(List.getElem?_eq_some_iff.mp hxj').2] at this)
    simp only at hci
    rw [hfx] at hci
    simp only [Option.some.injEq, Binding.cap.injEq] at hci
    have hinst : (with_site tr.sY tr.core.inst tr.core.info tr.core.bi.eff tr.core.lacks).inst[j]? =
        some ci := by
      show tr.core.inst[j]? = some ci
      rw [hcI, ← hci]; exact List.getElem?_eq_getElem hjg
    refine ⟨fun o ho _ => ?_, ?_⟩
    rotate_left
    · -- R-Bound: `matchCapParams` and `supplyCheck` against the known bounds
      intro bd hbd0
      obtain ⟨sm, hsm, hbd⟩ := boundK_with hbd0
      have hmc := call_qs_matchCapParams (ps := tr.h.caps) (got := tr.inst) (l := l) (s := tr.sR)
        (by rw [hsR]; exact hw.mute)
      unfold QS at hmc; rw [tr.match_.1] at hmc
      obtain ⟨hsM, -, hcl, heff⟩ := hmc tr.match_.2
      have hjc : j < tr.h.caps.length := by omega
      have hinstj : tr.inst[j]? = some ci := by rw [← hci]; exact List.getElem?_eq_getElem hjg
      have hcapj := List.getElem?_eq_getElem hjc
      have hm1 : (tr.h.caps[j], ci) ∈ tr.h.caps.zip tr.inst :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcapj, hinstj⟩)
      have he1 := heff _ _ hm1
      have hsm' : K.lookup (.handler tr.h.name) = some sm := by rw [hname]; exact hsm
      have hm2 : (tr.h.caps[j], bd) ∈ tr.h.caps.zip sm.bounds :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcapj, hbd⟩)
      obtain ⟨he2, -, hall⟩ := hP.bnds tr.h hhm sm hsm' _ hm2
      refine ⟨he2.trans he1, fun od hod => hall od (by rw [← he2]; exact hod),
        fun o k bk hk hks hbk => ?_⟩
      obtain ⟨w, sH, hSame, hrun, hqH⟩ := tr.supply
      have hsup := call_qs_supplyCheck (w := w) (ps := tr.h.caps) (got := tr.inst)
        (bs := (with_ifaceOf s tr.h).bounds) (l := l) (s := sH)
        (by dsimp only at hsM; rw [hSame.keeps.mute, hsM, hsR]; exact hw.mute)
      unfold QS at hsup; rw [hrun] at hsup
      have hifb : (with_ifaceOf s tr.h).bounds = sm.bounds := by
        unfold with_ifaceOf; rw [hkn, hsm']; rfl
      rw [hifb] at hsup
      have hm3 : ((tr.h.caps[j], ci), bd) ∈ (tr.h.caps.zip tr.inst).zip sm.bounds :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_zip_eq_some.mpr ⟨hcapj, hinstj⟩, hbd⟩)
      have hv := (hsup hqH).2 _ hm3
      exact kindS_of_conforms (fx_conforms hv hbk hk) hks
    have hname' : tr.core.h.name = hn := by rw [hch]; exact hname
    have hhm' : tr.core.h ∈ p.handlers := by rw [hch]; exact hhm
    obtain ⟨smH, hiH, hsmH, hhiH, hpa⟩ := ho
    have hhi : with_hi tr.sY tr.core.h = hiH := by
      rw [with_hi_known (sm := smH) (by rw [hkY, hname']; exact hsmH) hhiH]
    obtain ⟨hsa, hpo⟩ := Bool.and_eq_true_iff.mp hpa
    -- `finally`'s facts at the site
    have hfinS : (Cause.fixed ∈ (hiH.facts.fin.getD {}).suspWhy (· == (j : Int)) →
          Cause.fixed ∈ tr.core.fin.suspWhy (· == ci.level)) ∧
        ((j, o) ∈ (hiH.facts.fin.getD {}).pauses → (ci.uid, o) ∈ tr.core.fin.pauses) := by
      cases hfe : hiH.facts.fin with
      | none =>
        refine ⟨fun h0 => ?_, fun h0 => nomatch h0⟩
        have := level_of_suspWhy h0
        simp at this
      | some fe =>
        have hfs : (with_hi tr.sY tr.core.h).facts.fin.isSome = true := by rw [hhi, hfe]; rfl
        have hfb : tr.core.h.finBody.isSome = true :=
          hP.fin tr.core.h hhm' smH hiH (by rw [hname']; exact hsmH) hhiH (by rw [hfe]; rfl)
        rcases tr.core.site_.2 with ⟨-, -, fe', L, hfe', hfin⟩ | ⟨hn', -⟩
        · rw [hhi, hfe] at hfe'; cases hfe'
          rw [hfin]
          exact ⟨fun h0 => siteEff_susp hinst h0, fun h0 => siteEff_pauses hinst h0⟩
        · exact absurd ⟨hfs, hfb⟩ hn'
    have hE : tr.core.esc = _ := tr.core.escE
    rw [hhi] at hE
    refine ⟨?_, ?_⟩
    · unfold suspAt at hsa
      rcases Bool.or_eq_true_iff.mp hsa with h1 | h1
      · -- an escape's S edge, cut to the levels below the `with`'s
        refine (sle_joinHere_right _ _).1 _ _ (suspWhy_filter_lt (by rw [hlvY]; exact hlt') ?_)
        rw [hE]
        exact siteEff_susp hinst (List.contains_iff_mem.mp h1)
      · exact ((sle_joinHere_right _ _).trans ((sle_join_left _ _).trans (sle_joinHere_left _ _))).1 _ _
          (hfinS.1 (List.contains_iff_mem.mp h1))
    · rcases Bool.or_eq_true_iff.mp hpo with h1 | h1
      · refine (sle_joinHere_right _ _).2 _ ?_
        show (ci.uid, o) ∈ tr.core.esc.pauses
        rw [hE]
        exact siteEff_pauses hinst (List.contains_iff_mem.mp h1)
      · exact ((sle_joinHere_right _ _).trans ((sle_join_left _ _).trans (sle_joinHere_left _ _))).2 _
          (hfinS.2 (List.contains_iff_mem.mp h1))
  | nil =>
  have hbody := (codeS1_with_nil.mp (by simpa only [codeT] using he)).1
  have hdb := hd
  simp only [wd, wdL] at hdb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hw.prog]; exact hP.effs
  obtain ⟨tr⟩ := wa_trace (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (body := body)
    hw.mute hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) heff hq
  -- the body
  have hw3 := with_winv3 tr hw
  have hb3 := with_binds3 tr
  have hlv3 : tr.s3.ctx.level = s.ctx.level + 1 := by rw [tr.ctx3]
  have hl3 : CapsLt (binds tr.s3.ctx) tr.s3.ctx.level := by
    rw [hb3, hlv3]
    intro x ci hx
    by_cases e : x = c
    · subst e
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        Binding.cap.injEq] at hx
      subst hx; rw [tr.info_.2.1]; omega
    · rw [find_cons_ne e] at hx; have := hlt x ci hx; omega
  have hbB := hB (m + 1) (by omega) body (by omega) tr.s3 (w2T hbody) hw3 (with_gsyn3 tr hgs)
    (tr.keeps3.known.trans hkn) hl3
  unfold QS at hbB; rw [tr.body_.1] at hbB
  have hcb := hbB tr.body_.2
  rw [hb3] at hcb
  have hcb' := hcb.cons_filter
  dsimp only
  refine SCov.mono (with_value_mono tr (P := SLe) SLe.refl sle_join_left) ?_
  have hu : suses (.with_ l c hn cs [] body) =
      (suses body).filter (·.1 != c) ++ cs.zipIdx.map fun x => (x.1, SK.with_ hn x.2) := by
    simp [suses, susesL]
  rw [hu]
  have hres := call_qs_resolveCaps (names := cs) (l := l) hw.mute
  unfold QS at hres; rw [tr.resolve.1] at hres
  obtain ⟨hsR, got, hgot, hglen, hzip⟩ := hres tr.resolve.2
  dsimp only at hsR
  cases hgot
  have hname : tr.h.name = hn := by
    have := List.find?_some tr.hdecl; simpa using this
  have hhm : tr.h ∈ p.handlers := by rw [← hw.prog]; exact List.mem_of_find?_eq_some tr.hdecl
  refine SCov.append ?_ ?_
  · intro u hu ci hci
    have hlt' := hlt _ ci hci
    refine SCovC.mono_at (fun o h1 => ?_) (hcb' u hu ci hci)
    exact PauseBy.mono ((sle_join_left _ _).trans ((sle_joinHere_left _ _).trans
      ((sle_join_left _ _).trans (sle_joinHere_left _ _))))
      (h1.without (l := s.ctx.level) (by omega))
  · intro u hu ci hci
    have hlt' := hlt _ ci hci
    obtain ⟨⟨x, j⟩, hxj, rfl⟩ := List.mem_map.mp hu
    have hxj' : cs[j]? = some x := List.mem_zipIdx_iff_getElem?.mp hxj
    have hjl : j < cs.length := (List.getElem?_eq_some_iff.mp hxj').1
    have hjg : j < tr.inst.length := by omega
    have hfx := hzip x tr.inst[j] (by
      have := call_idx_zip hjl hjg
      rwa [(List.getElem?_eq_some_iff.mp hxj').2] at this)
    simp only at hci
    rw [hfx] at hci
    simp only [Option.some.injEq, Binding.cap.injEq] at hci
    have hinst : (with_site s tr.inst tr.info tr.bi.eff tr.lacks).inst[j]? = some ci := by
      show tr.inst[j]? = some ci
      rw [← hci]; exact List.getElem?_eq_getElem hjg
    refine ⟨fun o ho _ => ?_, ?_⟩
    rotate_left
    · -- R-Bound: `matchCapParams` and `supplyCheck` against the known bounds
      intro bd hbd0
      obtain ⟨sm, hsm, hbd⟩ := boundK_with hbd0
      have hmc := call_qs_matchCapParams (ps := tr.h.caps) (got := tr.inst) (l := l) (s := tr.sR)
        (by rw [hsR]; exact hw.mute)
      unfold QS at hmc; rw [tr.match_.1] at hmc
      obtain ⟨hsM, -, hcl, heff⟩ := hmc tr.match_.2
      have hjc : j < tr.h.caps.length := by omega
      have hinstj : tr.inst[j]? = some ci := hinst
      have hcapj := List.getElem?_eq_getElem hjc
      have hm1 : (tr.h.caps[j], ci) ∈ tr.h.caps.zip tr.inst :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcapj, hinstj⟩)
      have he1 := heff _ _ hm1
      have hsm' : K.lookup (.handler tr.h.name) = some sm := by rw [hname]; exact hsm
      have hm2 : (tr.h.caps[j], bd) ∈ tr.h.caps.zip sm.bounds :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcapj, hbd⟩)
      obtain ⟨he2, -, hall⟩ := hP.bnds tr.h hhm sm hsm' _ hm2
      refine ⟨he2.trans he1, fun od hod => hall od (by rw [← he2]; exact hod),
        fun o k bk hk hks hbk => ?_⟩
      obtain ⟨w, sH, hSame, hrun, hqH⟩ := tr.supply
      have hsup := call_qs_supplyCheck (w := w) (ps := tr.h.caps) (got := tr.inst)
        (bs := (with_ifaceOf s tr.h).bounds) (l := l) (s := sH)
        (by dsimp only at hsM; rw [hSame.keeps.mute, hsM, hsR]; exact hw.mute)
      unfold QS at hsup; rw [hrun] at hsup
      have hifb : (with_ifaceOf s tr.h).bounds = sm.bounds := by
        unfold with_ifaceOf; rw [hkn, hsm']; rfl
      rw [hifb] at hsup
      have hm3 : ((tr.h.caps[j], ci), bd) ∈ (tr.h.caps.zip tr.inst).zip sm.bounds :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
          ⟨List.getElem?_zip_eq_some.mpr ⟨hcapj, hinstj⟩, hbd⟩)
      have hv := (hsup hqH).2 _ hm3
      exact kindS_of_conforms (fx_conforms hv hbk hk) hks
    obtain ⟨smH, hiH, hsmH, hhiH, hpa⟩ := ho
    have hhi : with_hi s tr.h = hiH := by
      rw [with_hi_known (sm := smH) (by rw [hkn, hname]; exact hsmH) hhiH]
    obtain ⟨hsa, hpo⟩ := Bool.and_eq_true_iff.mp hpa
    -- `finally`'s facts at the site
    have hfinS : (Cause.fixed ∈ (hiH.facts.fin.getD {}).suspWhy (· == (j : Int)) →
          Cause.fixed ∈ tr.fin.suspWhy (· == ci.level)) ∧
        ((j, o) ∈ (hiH.facts.fin.getD {}).pauses → (ci.uid, o) ∈ tr.fin.pauses) := by
      cases hfe : hiH.facts.fin with
      | none =>
        refine ⟨fun h0 => ?_, fun h0 => nomatch h0⟩
        have := level_of_suspWhy h0
        simp at this
      | some fe =>
        have hfs : (with_hi s tr.h).facts.fin.isSome = true := by rw [hhi, hfe]; rfl
        have hfb : tr.h.finBody.isSome = true :=
          hP.fin tr.h hhm smH hiH (by rw [hname]; exact hsmH) hhiH (by rw [hfe]; rfl)
        rcases tr.site_.2 with ⟨-, -, fe', L, hfe', hfin⟩ | ⟨hn', -⟩
        · rw [hhi, hfe] at hfe'; cases hfe'
          rw [hfin]
          exact ⟨fun h0 => siteEff_susp hinst h0, fun h0 => siteEff_pauses hinst h0⟩
        · exact absurd ⟨hfs, hfb⟩ hn'
    have hE : tr.esc = _ := tr.escE
    rw [hhi] at hE
    refine ⟨?_, ?_⟩
    · unfold suspAt at hsa
      rcases Bool.or_eq_true_iff.mp hsa with h1 | h1
      · -- an escape's S edge, cut to the levels below the `with`'s
        refine (sle_joinHere_right _ _).1 _ _ (suspWhy_filter_lt hlt' ?_)
        rw [hE]
        exact siteEff_susp hinst (List.contains_iff_mem.mp h1)
      · exact ((sle_joinHere_right _ _).trans ((sle_join_left _ _).trans (sle_joinHere_left _ _))).1 _ _
          (hfinS.1 (List.contains_iff_mem.mp h1))
    · rcases Bool.or_eq_true_iff.mp hpo with h1 | h1
      · refine (sle_joinHere_right _ _).2 _ ?_
        show (ci.uid, o) ∈ tr.esc.pauses
        rw [hE]
        exact siteEff_pauses hinst (List.contains_iff_mem.mp h1)
      · exact ((sle_joinHere_right _ _).trans ((sle_join_left _ _).trans (sle_joinHere_left _ _))).2 _
          (hfinS.2 (List.contains_iff_mem.mp h1))

end

end KW.Refine
