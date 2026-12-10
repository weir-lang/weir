/-
The `with` case of the expression simulation for a `with` with arguments (slice B-a: a handler's
fields are its `with` arguments; `chkArgs` of the fields' types, then the install as for `[]`).
-/
module

public import KW.Refine.BWSupWithCore
public import KW.Refine.BWSupWithTrArgs
public import KW.Refine.BWConsWithTrQ

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `capSigs` of a list of names, name by name (`capSig`). -/
theorem wa_capSigs_cons (Γ : W2.Ctx) (x : String) (xs : List String) :
    W2.capSigs Γ (x :: xs) = (capSig (Γ.find x)).bind fun sg => (W2.capSigs Γ xs).map (sg :: ·) := by
  simp only [W2.capSigs]
  cases Γ.find x with
  | none => rfl
  | some e => cases e <;> cases W2.capSigs Γ xs <;> rfl

/-- A refinement (`chkArgs` leaves one) binds the capabilities at the same signatures. -/
theorem wa_capSigs_gle {p : Program} {Δ Γ : W2.Ctx} (hg : KW.Soundness.Ctx.GLe p Δ Γ) :
    ∀ cs, W2.capSigs Δ cs = W2.capSigs Γ cs
  | [] => rfl
  | x :: xs => by rw [wa_capSigs_cons, wa_capSigs_cons, capSig_gle_eq x hg, wa_capSigs_gle hg xs]

/-- A step that changes no context, flow or record (`Same`) is a `SeqEq` one. -/
theorem wa_seqEq_same {s s' : St} (h : Same s s') : SeqEq s s' := by
  have hc := h.ctx
  exact ⟨h.keeps, by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc],
    h.flow, h.aborted, by rw [hc], by rw [hc], by rw [hc], fun _ hm => by rw [hc]; exact hm, by rw [hc],
    by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc],
    by rw [hc]; exact HdrEq.refl _⟩

/-- The arguments' effect is in a `with`'s. -/
theorem wa_aeff_le {m l : Nat} {c hn : String} {caps : List String} {a : Expr} {as : List Expr}
    {body : Expr} {s : St} {i : Check.Info} {s' : St} (tr : WithTrA m l c hn caps a as body s i s') :
    EffLe tr.aeff i.eff := by
  have h0 : EffLe tr.aeff (with_effA tr.sY tr.core.bi tr.core.fin tr.core.esc tr.core.loans tr.aeff) :=
    (effLe_join_right _ _).trans ((effLe_joinHere_left _ _).trans
      ((effLe_join_left _ _).trans (effLe_joinHere_left _ _)))
  rcases tr.value.2 with h | h <;> rw [h]
  · exact h0
  · exact h0.trans (effLe_join_left _ _)

/-- The pair a `with` with arguments is checked under, from its capabilities' resolution, match and
bound check at its start (`wm_coreT`'s, read off the prefix): check₂'s signatures of the capability
arguments and the certificate's entry at them. -/
theorem wa_cert_pre {p : Program} {C : W2.Cert} {m l : Nat} {c hn : String} {cs : List String}
    {a : Expr} {as : List Expr} {body : Expr} {s : St} {i : Check.Info} {s' : St} {Γ : W2.Ctx}
    {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) (tr : WithTrA m l c hn cs a as body s i s')
    (hfind : findHandler p hn = some tr.h) (hmem : tr.h ∈ p.handlers) (hself : ∀ x ∈ cs, x ≠ "self") :
    ∃ sigs ce, W2.capSigs Γ cs = some sigs ∧ W2.findCert C hn sigs = some ce ∧
      tr.h.caps.length = cs.length := by
  have hw := hi.winv
  have hname : tr.h.name = hn := by have := List.find?_some hfind; simpa using this
  have r1 := call_qs_resolveCaps (names := cs) (l := l) hw.mute
  unfold QS at r1; rw [tr.resolve.1] at r1
  obtain ⟨hsR, got, hgot, hlen1, hbnd⟩ := r1 tr.resolve.2
  have e1 := Option.some.inj hgot; subst e1
  have hsR' : tr.sR = s := hsR
  have hm1 : tr.sR.mute = 0 := by rw [hsR']; exact hw.mute
  have r2 := call_qs_matchCapParams (ps := tr.h.caps) (got := tr.inst) (l := l) hm1
  unfold QS at r2; rw [tr.match_.1] at r2
  obtain ⟨hsM, -, hlen2, heffs⟩ := r2 tr.match_.2
  obtain ⟨w, sH, hSH, hsup, hqH⟩ := tr.supply
  have hsM' : tr.sM = tr.sR := hsM
  have hmH : sH.mute = 0 := by rw [hSH.keeps.mute, hsM']; exact hm1
  have r3 := call_qs_supplyCheck (w := w) (ps := tr.h.caps) (got := tr.inst)
    (bs := (with_ifaceOf s tr.h).bounds) (l := l) hmH
  unfold QS at r3; rw [hsup] at r3
  obtain ⟨-, hviol⟩ := r3 hqH
  obtain ⟨sigs, hcs, hslen, hsrel⟩ := corr_capSigs hi.corr cs tr.inst hlen1.symm hbnd hself
  obtain ⟨sm, hih, hsm, hhi, hblen, hbf⟩ := hi.cert.known tr.h hmem
  have hiface : with_ifaceOf s tr.h = sm := with_ifaceOf_known hsm
  have hU : ∀ sg ∈ sigs, sg ∈ SigU p C := by
    intro sg hsg
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsg
    have hjl : j < tr.inst.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, x, -, hx⟩ := hsrel j sg tr.inst[j] hj (List.getElem?_eq_getElem hjl)
    exact hi.capsU x sg hx
  have hsle : SigsLe sigs sm.bounds := by
    refine sigsLe_of_supply (caps := tr.h.caps) (inst := tr.inst) hslen hlen2 hblen ?_ heffs hbf
      (by rw [← hiface]; exact hviol)
    intro j sg ci hsg hci
    obtain ⟨hr, x, -, hx⟩ := hsrel j sg ci hsg hci
    exact ⟨hr, sigU_ops hi.known (hi.capsU x sg hx)⟩
  have hfc := hi.cert.find tr.h hmem sm hih hsm hhi sigs hU hsle
  rw [hname] at hfc
  exact ⟨sigs, _, hcs, hfc, hlen2.trans hlen1⟩

set_option maxHeartbeats 4000000 in
/-- `with`'s simulation for a `with` with arguments: `chkArgs` of the fields' types (`SimA`), then
the core (`wm_coreT`) from the state and context the arguments leave; arguments typed `!` end the
path, the rest checked by a frame-only run (`with_ctl_coreC`). -/
theorem simK_with_cons {p : Program} {C : W2.Cert} (n : Nat) (hnf : n < Check.fuel) (hall : AllLe p C n)
    (l : Nat) (c hn : String) (cs : List String) (a : Expr) (as : List Expr) (body : Expr)
    (hd : 3 * wd (.with_ l c hn cs (a :: as) body) < n + 2) :
    SimAt p C (Check.chkKind (n + 1)) (.with_ l c hn cs (a :: as) body)
      (n + 1 + 1 - 3 * wd (.with_ l c hn cs (a :: as) body)) := by
  intro s Γ cm mk he hse hai hv hasg hgi hi hgh
  obtain ⟨hcA, hasgA, hdA, hbody, hdisj⟩ := codeS1_with.mp he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp only [wd] at hd; omega⟩
  have hwd : wd (.with_ l c hn cs (a :: as) body) = max (wdL (a :: as)) (wd body) + 2 := by
    simp only [wd]
  have hwd0 : wd (.with_ l c hn cs [] body) = wd body + 2 := by simp [wd, wdL]
  have hw := hi.winv
  have hp := hw.prog
  have hm := hi.mute
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  refine fun hq => ?_
  have heff : ∀ h ∈ s.prog.handlers, (Check.effectDecl s.prog h.effect).isSome = true := by
    rw [hp]; exact hi.effs
  obtain ⟨tr⟩ := wa_traceA (m := m + 1) (l := l) (c := c) (hn := hn) (caps := cs) (a := a) (as := as)
    (body := body) hm (hp ▸ hw.mutFree.prog) heff hq
  -- the syntax
  have hsy := hse
  simp only [synOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hsy
  obtain ⟨⟨⟨hc, hsynA⟩, hsynb⟩, hself⟩ := hsy
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  obtain ⟨haiA, haib⟩ := hai
  have hse0 : synOK (.with_ l c hn cs [] body) = true := by
    simp only [synOK, synOKL, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, and_true]
    exact ⟨⟨hc, hsynb⟩, hself⟩
  -- the handler
  have hdecl : Check.handlerDecl p hn = some tr.h := hp ▸ tr.hdecl
  have hfind : findHandler p hn = some tr.h := hdecl
  have hmem : tr.h ∈ p.handlers := List.mem_of_find?_eq_some hdecl
  have hft : ∀ q ∈ tr.h.fields, W2.tyW2 q.ty = true := fragR_fields hi.frag hmem
  have htw : (tr.h.fields.map (·.ty)).all W4.tyW4 = true := by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨q, hq, rfl⟩; exact W4.tyW4_of_tyW2 (hft q hq)
  have hokT : W4.argsOkTs (tr.h.fields.map (·.ty)) (a :: as) = true :=
    KW.Soundness.argsOkTs_noRef _ fun t ht => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht; exact W2.isRefTy_of_tyW2 (hft q hq)
  have hts : (tr.h.fields.map (·.ty)).map CTy.of = tr.h.fields.map fun fp => CTy.of fp.ty := by
    simp
  -- the prefix changes nothing
  have hseB : SeqEq s tr.sB := wa_seqEq_same tr.pre
  have hiB : Inv p C tr.sB Γ cm mk := SeqEq.inv hi hseB
  have hcB : Ctl p s tr.sB := hseB.ctl
  -- the arguments
  have hall1 := hall (m + 1) (by omega)
  have hdA' : 3 * wdL (a :: as) + 1 < m + 1 := by rw [hwd] at hd; omega
  have hvisA : ∀ x ∈ a :: as, Vis Γ mk x := fun x hx => hv.sub
    (fun y hy => by
      simp only [W2.fv, List.mem_append]
      exact .inl (call_mem_fv hx y hy))
    (fun y hy => by
      simp only [Check.nonDerefNames, List.mem_append]
      exact .inl (.inl (nd_mem hx y hy)))
  have hgiA : GImm tr.sB Γ mk (hasGuardL (a :: as)) (bfreeL (a :: as)) ((a :: as).any Check.takesPayload) :=
    (hgi.sub (fun h => by simp [hasGuard, h]) (fun h => by simp only [bfree, Bool.and_eq_true] at h; exact h.1)
      (fun h => by
        rw [← takesPayload_goList]
        simp only [Check.takesPayload, Check.takesPayload.go, Bool.or_eq_false_iff] at h
        exact h.1)).st hcB.guards hcB.clause
  have hghA : GH p C tr.sB Γ mk (noGuardL (a :: as)) (m + 1 - 1 - 3 * wdL (a :: as)) :=
    hgh.ctl hcB (KW.Soundness.Ctx.GLe.refl _) (by rw [hwd]; omega)
      (fun h => by simp only [noGuard, Bool.and_eq_true] at h; exact h.1.1)
  have hA := hall1.simA (tr.h.fields.map (·.ty)) (a :: as) (cs ++ Check.exprNames body) l tr.sB Γ cm mk
    hdA' hcA hasgA hsynA haiA hvisA htw hokT hgiA hiB hghA
  have hcA' := hall1.ctlA ((tr.h.fields.map (·.ty)).map CTy.of) (a :: as) (cs ++ Check.exprNames body) l
    tr.sB hcA hiB.winv
    ⟨hsynA, hghA.nt (b := noGuardL (a :: as)) id⟩
  have hfA := hall1.frA ((tr.h.fields.map (·.ty)).map CTy.of) (a :: as) (cs ++ Check.exprNames body) l
    tr.sB hcA hiB.winv
    ⟨hsynA, hghA.nt (b := noGuardL (a :: as)) id⟩
  unfold QS at hA hcA' hfA
  have hrun := tr.args.1
  rw [← hts] at hrun
  rw [hrun] at hA hcA' hfA
  obtain ⟨hlen, hW⟩ := hA tr.args.2
  obtain ⟨-, hwY0, -, -⟩ := hcA' tr.args.2
  have hfrY := hfA tr.args.2
  have hexp : ∀ x ∈ (((tr.h.fields.map (·.ty)).map CTy.of).zip tr.tys).zip (a :: as),
      (∀ u k, x.1.1 ≠ .queue u k) → x.1.1.hasErr = false →
        x.1.2 = .never ∨ x.1.2.hasErr = true ∨ x.1.1.same x.1.2 = true := by
    rw [hts]; exact tr.expect
  obtain ⟨Γ0, aarr, dead, aos, hch, hctlA, hwY, hdead, heffA, habA, hpendA, harrOkA, hcrossA, hselfA,
    hcauseA, hescA, hafTA, habXA⟩ := hW (call_tymatch htw hlen hexp)
  have hgle : KW.Soundness.Ctx.GLe p Γ0 Γ := KW.Soundness.chkArgs_gle (a :: as) hch
  -- the arguments as an outcome of type `()`, or `!` where they end the path
  have hpA0 : Post p C tr.sB Γ cm mk ⟨if dead then .never else .unit, Γ0, aarr, []⟩
      (Check.Info.mk .unit tr.aeff [] .foreign) tr.sY := by
    refine { ctl := hctlA, winv := hwY, ok := fun hn => ?_, eff := heffA, ab := habA,
             pend := hpendA, crossOk := hcrossA, selfOk := hselfA, cause := hcauseA,
             escEff := hescA, afT := hafTA, abX := habXA }
    have hd0 : dead = false := by cases dead <;> simp_all
    obtain ⟨c1, c2, -, -, -⟩ := hdead hd0
    simp only [hd0, Bool.false_eq_true, ite_false]
    exact ⟨c1.X_mono fun _ h => .inr h, c2, rfl, ⟨rfl, by simp⟩, PhiVal.of_notRef rfl⟩
  have hpA := PostE.pre hseB hpA0
  have hcY : Ctl p s tr.sY := hcB.trans hctlA
  have hbY : binds tr.sY.ctx = binds s.ctx := seq_ctl_binds hcY
  -- the arguments' effect is in the `with`'s
  have hea : EffLe tr.aeff _ := wa_aeff_le tr
  -- the arguments' abort points owe nothing outside the unit's `with`s unguarded
  have harrA : noGuard (.with_ l c hn cs (a :: as) body) = true → SeqArrOk p s aarr := fun h =>
    seq_arrOk_pre hcB (harrOkA (by simp only [noGuard, Bool.and_eq_true] at h; exact h.1.1))
  -- the pair the `with` is checked under, from its capabilities' resolution at the start
  obtain ⟨sigs, ce, hcs, hfc, hlenC⟩ := wa_cert_pre hi tr hfind hmem hself
  cases dead
  · -- the arguments complete: the core from where they leave
    obtain ⟨hcorr, hlive, -, -, -⟩ := hdead rfl
    have hpk : ∀ id ∈ tr.sY.ctx.pending, ∃ l, tr.sY.ctx.locals[id]? = some l ∧ l.kind = .pending := by
      intro id hid
      rw [hctlA.pending] at hid
      obtain ⟨l', hl, hk'⟩ := hiB.pendK id hid
      exact ⟨l', hctlA.locals.same id l' hl, hk'⟩
    have hiY : Inv p C tr.sY Γ0 cm mk :=
      call_inv_step hiB (call_LR.of_ctl hctlA) hwY hcorr hlive hgle hpk hfrY
    have hgY : tr.sY.ctx.guards = s.ctx.guards := hcY.guards
    have hclY : tr.sY.ctx.clause = s.ctx.clause := hcY.clause
    -- the core's premises, from the start's
    have hd0 : 3 * wd (.with_ l c hn cs [] body) < m + 2 + 2 := by rw [hwd0]; rw [hwd] at hd; omega
    have hv0 : Vis Γ0 mk (.with_ l c hn cs [] body) :=
      seq_vis_gle hgle hv
        (fun y hy => by
          simp only [W2.fv, W2.fvs, List.nil_append, List.mem_append] at hy ⊢; exact .inr hy)
        (fun y hy => by
          simp only [Check.nonDerefNames, Check.nonDerefNamesList, List.nil_append,
            List.mem_append] at hy ⊢
          rcases hy with hy | hy
          · exact .inl (.inr hy)
          · exact .inr hy)
    have hhg : hasGuard (.with_ l c hn cs [] body) = true →
        hasGuard (.with_ l c hn cs (a :: as) body) = true := fun h => by
      simp only [hasGuard, hasGuardL, Bool.false_or] at h ⊢; simp [h]
    have hbf0 : bfree (.with_ l c hn cs (a :: as) body) = true →
        bfreeL (a :: as) = true ∧ bfree (.with_ l c hn cs [] body) = true := fun h => by
      simp only [bfree, bfreeL, Bool.and_eq_true, Bool.true_and] at h ⊢; exact h
    have hgi0 : GImm tr.sY Γ0 mk (hasGuard (.with_ l c hn cs [] body)) (bfree (.with_ l c hn cs [] body))
        (Check.takesPayload (.with_ l c hn cs [] body)) := by
      refine ⟨(chkArgs_maskCl hi.frag.frag (a :: as) hcA (CorrN.len hi.corr) hvisA hgi.1 hch).1,
        fun t => ?_, fun g => ?_, fun t => ?_⟩
      · rw [hgY, hclY] at t
        obtain ⟨h1, h2⟩ := hgi.2.1 (t.imp_left (Or.imp hhg id))
        obtain ⟨h3, h4⟩ := hbf0 h1
        exact ⟨h4, (chkArgs_imm (P := ImmNode) hi.decl.inert hi.cert.borrows (a :: as) hcA h3 h2
          hi.corr.instIn hch).1⟩
      · rw [hgY] at g
        have h := hgi.2.2.1 g
        simp only [Check.takesPayload, Check.takesPayload.go, Check.takesPayload.goList,
          Bool.or_eq_false_iff, Bool.false_or] at h ⊢
        exact h.2
      · rw [hgY] at t
        exact (hgi.2.2.2 (t.imp_left hhg)).gle hgle
    have hasg0 : AsgOK Γ0 (.with_ l c hn cs [] body) := by
      intro x hx
      have hx' : x ∈ asgs body := by simpa [asgs, asgsL] using hx
      obtain ⟨h1, h2⟩ := hasg x (by simp only [asgs, hasgA, List.nil_append]; exact hx')
      have hd' := List.all_eq_true.mp hdA x hx'
      simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at hd'
      exact ⟨chkArgs_noMv (a :: as) hcA hd'.1 h1 hch,
        (chkArgs_noBrO hi.frag.frag (a :: as) hcA haiA hd'.2 hi.corr.bnd h2 hch).1⟩
    have hng : noGuard (.with_ l c hn cs (a :: as) body) = true →
        noGuard (.with_ l c hn cs [] body) = true := fun h => by
      simp only [noGuard, noGuardL, Bool.and_eq_true, Bool.true_and] at h ⊢; exact ⟨h.1.2, h.2⟩
    have hgh0 : GH p C tr.sY Γ0 mk (noGuard (.with_ l c hn cs [] body)) (m - 3 * wd body) :=
      hgh.ctl hcY hgle (by rw [hwd]; omega) hng
    -- the core, its trace re-based where the arguments end
    obtain ⟨sigs', ce', o, hf', hcs', hfc', hlen', ht, hpC, haC⟩ :=
      wm_coreT (m := m) hall hnf hd0 hbody hse0 haib hv0 hgi0 hasg0 hdisj hiY (tr.toTr hm hbY hcY.keeps)
        hgh0 (Nat.le_refl _)
    have hcH : tr.core.h = tr.h := tr.hcore.1
    have ht' : wmTail p C tr.h ce' cs c body Γ0 = some o := by rw [← hcH]; exact ht
    have hlen'' : tr.h.caps.length = cs.length := by rw [← hcH]; exact hlen'
    rw [wa_capSigs_gle hgle] at hcs'
    have hchk : W2.chk p C Γ (.with_ l c hn cs (a :: as) body) = some { o with arr := aarr ++ o.arr } := by
      rw [wm_chk_args hfind hcs' hfc' hlen'' hch, ht']; rfl
    refine ⟨_, hchk, PostE.cat hi hpA (SeqEq.refl _) hpC hgle rfl rfl (fun hn => ?_) hea (EffLe.refl _),
      fun h => seq_arrOk_cat (harrA h) hcY (haC (hng h))⟩
    obtain ⟨-, -, h3, h4, h5⟩ := hpC.ok hn
    rw [hbY] at h5
    exact ⟨hn, h3, h4, h5⟩
  · -- the arguments end the path: `!`, the rest a frame-only run
    have hchk := wm_chk_args_dead (l := l) (c := c) (body := body) hfind hcs hfc hlenC hch
    have hgsY : GSyn tr.sY (.with_ l c hn cs (a :: as) body) :=
      ⟨hse, by rw [hcY.guards]; exact hgh.nest⟩
    have hb := hall1.ctlB body tr.core.s3 (w2T hbody) (with_winv3C tr.core hwY)
      (with_gsyn3C tr.core hgsY)
    unfold QS at hb; rw [tr.core.body_.1] at hb
    obtain ⟨hc', hw', -, -⟩ := with_ctl_coreC tr.core hwY hall1.ctlB (hb tr.core.body_.2)
    refine ⟨_, hchk, PostE.first hpA hc' hw' rfl rfl hea, fun h r hr => harrA h r hr⟩

end KW.Refine
