/-
The simulation invariant at the start of `finally`: weir's handler-local unit against `finCtxH`
(`finally`'s own capability at the handler's signature, as weir binds it).
-/
module

public import KW.Refine.SimWithFinHL
public import KW.Refine.FinConv

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

theorem fin_f2_append_left {α β : Type} {R : α → β → Prop} :
    ∀ {A B : List α} {L : List β}, UnitF2 R (A ++ B) L →
      ∃ L1 L2, L = L1 ++ L2 ∧ UnitF2 R A L1 ∧ UnitF2 R B L2
  | [], _, L, h => ⟨[], L, rfl, .nil, h⟩
  | _ :: A, B, _, .cons h1 h2 => by
    obtain ⟨L1, L2, rfl, h3, h4⟩ := fin_f2_append_left (A := A) (B := B) h2
    exact ⟨_ :: L1, L2, rfl, .cons h1 h3, h4⟩

theorem fin_f2_get {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, UnitF2 R A B → ∀ (i : Nat) (b : β), B[i]? = some b →
      ∃ a, A[i]? = some a ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h1 h2, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, h1⟩
  | _, _, .cons _ h2, i + 1, b, h => by simpa using fin_f2_get h2 i b (by simpa using h)

theorem fin_f2_length {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, UnitF2 R A B → A.length = B.length
  | _, _, .nil => rfl
  | _, _, .cons _ h2 => by simp [fin_f2_length h2]

theorem fin_locIds_caps : ∀ {bs : List (String × Binding)}, (∀ b ∈ bs, ∃ ci, b.2 = .cap ci) →
    locIds bs = []
  | [], _ => rfl
  | (n, b) :: bs, h => by
    obtain ⟨ci, hci⟩ := h _ List.mem_cons_self
    dsimp only at hci; subst hci
    simp only [locIds]
    exact fin_locIds_caps fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- A capability in `finally`'s context as weir binds it: its own (the handler's signature) or
Δ_inst's (by `capSig`, an instance where there is handler state, decision 2483). -/
theorem fin_finCtx_cap {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig} {x : String}
    {sg : W2.Sig} (hx : capSig (W2.Ctx.find (finCtxH p C h sigs) x) = some sg) :
    ((∃ c, h.finallyCap = some c) ∧ sg = W2.handlerSig p h) ∨ sg ∈ sigs := by
  obtain ⟨e, hx, hse⟩ := capSig_some hx
  obtain ⟨y, hy⟩ := unit_find_mem_ctx hx
  simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
    Option.map_eq_some_iff] at hy
  rcases hy with (⟨c, hc, he⟩ | he) | hy
  · simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    refine .inl ⟨⟨c, hc⟩, ?_⟩
    unfold finOwnE at hse
    split at hse <;> simp only [capSig, Option.some.injEq] at hse <;> exact hse.symm
  · simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    rcases selfE_true_cases p h with e | ⟨fs, e⟩ <;> rw [e] at hse <;> cases hse
  · obtain ⟨cp, sg', hz, he⟩ := capsCtxE_mem hy
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [capSig_capE] at hse; cases hse
    exact .inr (List.of_mem_zip hz).2

/-- The invariant at the start of handler-local code with no parameters (`finally`): weir's
capability bindings against `finCtxH`, at the `with`'s level (decision 2483: its own capability
an instance where there is handler state). -/
theorem fin_inv {p : Program} {C : W2.Cert} {t s : St} {h : HandlerDecl} {inst : List CapInfo}
    {info : CapInfo} {cl : Check.ClauseCtx} {sc : List (String × Binding)}
    {sigs : List W2.Sig} (hg : Glob p C t) (hp : t.prog = p) (hm : t.mute = 0)
    (hh : h ∈ p.handlers)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length) (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ t.ctx.level)
    (hinfo : info.level = t.ctx.level) (hisig : toSig info.sig = W2.handlerSig p h)
    (hiok : CapOK p info.sig) (hkind : cl.kind ≠ .fallible) (hbase : cl.base - 1 ≤ t.ctx.level)
    (hk : Keeps t s) (hlv : s.ctx.level = t.ctx.level + 1) (hcl : s.ctx.clause = some cl)
    (hw : s.ctx.withs = []) (hgd : s.ctx.guards = []) (hpd : s.ctx.pending = [])
    (hab : s.aborted = []) (hd : s.flow.dead = false) (hfs : s.flow.owned.size ≤ s.ctx.locals.size)
    (hsc : s.ctx.scopes = [sc]) (hfr : s.ctx.frame = none) (how : s.ctx.ownWrites = false)
    (hmf : MutFree p s.ctx) (hkb : s.ctx.keepBlock = false) (hln : s.ctx.loans = [])
    (hvn : s.ctx.variants = [])
    (hng : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind ≠ .generation)
    (hown : s.ctx.ownCap = some info.uid)
    (hout : Check.OUTER ≤ t.ctx.level)
    (hrel : UnitF2 HLRel ((h.caps.map (·.name)).zip inst ++ (h.finallyCap.map (·, info)).toList) sc)
    (hesc : ∀ ci ∈ inst, ci.escapes = []) (hiesc : info.escapes = [])
    (hsty : s.ctx.selfTy = none) (hcf : cl.fields = h.fields)
    (hsr : ∀ hn own, W2.selfE p h true = .selfS hn own → SelfRel p s s.flow hn own)
    (hwsz : ∀ ws, s.ctx.selfFields = some ws → ∀ x id, (x, id) ∈ ws → id < s.ctx.locals.size) :
    Inv p C s (finCtxH p C h sigs) t.ctx.level ((finCtxH p C h sigs).map fun _ => false) := by
  have hhn := hg.hnames h hh
  have hL : ∀ q ∈ (h.caps.map (·.name)).zip inst ++ (h.finallyCap.map (·, info)).toList,
      q.2.level ≤ t.ctx.level ∧ CapOK p q.2.sig ∧ q.1 ≠ "self" := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h1 := List.of_mem_zip hq
      obtain ⟨c, hc, he⟩ := List.mem_map.mp h1.1
      exact ⟨(hci _ h1.2).2, (hci _ h1.2).1, by rw [← he]; exact hhn.2.1 c hc⟩
    · cases hfc : h.finallyCap with
      | none => rw [hfc] at hq; cases hq
      | some c =>
        rw [hfc] at hq
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
        subst hq
        exact ⟨Int.le_of_eq hinfo, hiok, fun e => hhn.2.2.1 (by rw [hfc]; exact congrArg some e)⟩
  have hbinds : binds s.ctx = sc.reverse := by simp [binds, hsc]
  have hmem : ∀ b ∈ binds s.ctx, ∃ q, (q.2.level ≤ t.ctx.level ∧ CapOK p q.2.sig ∧ q.1 ≠ "self") ∧
      HLRel q b := by
    intro b hb
    rw [hbinds] at hb
    obtain ⟨q, hq, hr⟩ := hrel.mem_right b (List.mem_reverse.mp hb)
    exact ⟨q, hL q hq, hr⟩
  have hids : locIds (binds s.ctx) = [] := fin_locIds_caps fun b hb => by
    obtain ⟨q, -, -, ci, hci, -⟩ := hmem b hb; exact ⟨ci, hci⟩
  have hname : ∀ c u, NameLv s c u → u ≤ t.ctx.level := by
    rintro c u (⟨ci, hci, rfl⟩ | ⟨-, cl', hcl', rfl⟩)
    · obtain ⟨e, he, -, he2⟩ := unit_find_mem hci
      obtain ⟨q, ⟨hq1, -⟩, -, ci', h2, -, h4, -⟩ := hmem e he
      rw [he2] at h2; cases h2; rw [h4]; exact hq1
    · rw [hcl] at hcl'; cases hcl'; exact hbase
  have hnoesc : ∀ c O u fs, ¬ EscLv s c O u fs := by
    rintro c O u fs ⟨ci, hci, o, -, ls, hls, -⟩
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hci
    rw [hbinds] at he
    obtain ⟨q, hq, -, ci', h2, -, -, -, h5⟩ := hrel.mem_right e (List.mem_reverse.mp he)
    rw [he2] at h2; cases h2
    have hq0 : q.2.escapes = [] := by
      rcases List.mem_append.mp hq with hq | hq
      · exact hesc _ (List.of_mem_zip hq).2
      · cases hfc : h.finallyCap with
        | none => rw [hfc] at hq; cases hq
        | some c =>
          rw [hfc] at hq
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
          subst hq; exact hiesc
    rw [h5, hq0] at hls; cases hls
  have hpend : ∀ id, id ∉ s.ctx.pending := by rw [hpd]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s.ctx.guards := by rw [hgd]; exact fun _ h => nomatch h
  have hwith : ∀ u, u ∉ s.ctx.withs := by rw [hw]; exact fun _ h => nomatch h
  have habs : ∀ u F, s.aborted.lookup u ≠ some F := by rw [hab]; exact fun _ _ h => nomatch h
  have hnoid : ∀ id, id ∉ locIds (binds s.ctx) := by rw [hids]; exact fun _ h => nomatch h
  have hwinv : WInv p s :=
    { prog := hk.prog.trans hp, mute := hk.mute.trans hm
      abKeys := fun u F h => absurd h (habs u F)
      withsLt := fun u h => absurd h (hwith u)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (habs u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := hfs
      bindSz := fun id h => absurd h (hnoid id)
      bindLe := fun id h => absurd h (hnoid id)
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (habs u F)
      outer := by rw [hlv]; omega
      capsLe := fun x ci h => by have := hname x ci.level (.inl ⟨ci, h, rfl⟩); rw [hlv]; omega
      frame := fun f h => by rw [hfr] at h; cases h
      selfIds := fun ws hw x id hx => ⟨hwsz ws hw x id hx, (by rw [hids]; exact fun h => nomatch h),
        (by rw [hpd]; exact fun h => nomatch h), (by rw [hfr]; exact fun h => nomatch h)⟩
      ownW := how
      mutFree := hmf
      kb := hkb
      loanK := fun q h => by rw [hln] at h; cases h
      varK := fun q h => by rw [hvn] at h; cases h
      genU := fun j hj hk => absurd hk (hng j hj)
      stack := .inl hgd }
  have hcorr : Corr p s s.flow (Guarded s) t.ctx.level (binds s.ctx) (finCtxH p C h sigs)
      ((finCtxH p C h sigs).map fun _ => false) := by
    unfold Corr
    generalize nuOf (binds s.ctx) (finCtxH p C h sigs) = ν
    obtain ⟨sc1, sc2, rfl, r1, r2⟩ := fin_f2_append_left hrel
    have hc1 := hl_caps_corr (X := DeadH p s s.flow) (ν := ν) (s := s) (f := s.flow) (G := Guarded s) (cm := t.ctx.level) hsigs hlen
      (fun ci h => (hci ci h).2) r1
    have hself : CorrN p s s.flow (Guarded s) (DeadH p s s.flow) ν t.ctx.level sc1.reverse
        (("self", W2.selfE p h true) :: capsCtxE p h.caps sigs)
        (false :: (capsCtxE p h.caps sigs).map fun _ => false) := by
      rcases selfE_true_cases p h with e | ⟨fs, e⟩ <;> rw [e]
      · exact CorrN.self (cm' := t.ctx.level) (Int.le_refl _)
          (fun cl' h' => by rw [hcl] at h'; cases h'; exact hbase) hc1
      · exact CorrN.selfS (cm' := t.ctx.level) (Int.le_refl _)
          (fun cl' h' => by rw [hcl] at h'; cases h'; exact hbase) (hsr _ _ e) hc1
    rw [hbinds, List.reverse_append]
    unfold finCtxH
    cases hfc : h.finallyCap with
    | none =>
      rw [hfc] at r2
      cases r2
      simpa using hself
    | some c =>
      rw [hfc] at r2
      cases r2 with
      | cons hr r3 =>
      cases r3
      rename_i b
      obtain ⟨n, bd⟩ := b
      obtain ⟨h1, ci, h2, h3, h4, huid, -⟩ := hr
      dsimp only at h1 h2
      subst h1 h2
      have hr : SigRel p (W2.handlerSig p h) ci.sig := ⟨h3 ▸ hiok, by rw [h3, ← hisig]; exact SigLe.refl _⟩
      have hlvl : ci.level ≤ t.ctx.level := Int.le_of_eq (h4.trans hinfo)
      have hcl : (capsCtxE p h.caps sigs).length = h.caps.length := by
        simp [capsCtxE, hsigs.1, hlen]
      rcases Bool.eq_false_or_eq_true (W2.stateful p) with hst | hst
      · have := CorrN.inst (cm' := t.ctx.level) (x := n) (i := ⟨W2.handlerSig p h, h.shared,
          some (h.caps.length :: List.range h.caps.length),
          (W2.findCert C h.name sigs).map (·.results), []⟩) (Int.le_refl _) hlvl hr hst
          (fun m hm => by
            simp only [Option.getD_some, List.mem_cons, List.mem_range] at hm
            refine ⟨by simp only [List.length_cons, hcl]; omega, nuOf_noLoc m ?_⟩
            first
              | exact site_locIds_caps (fin_f2_rev r1)
              | exact site_locIds_caps r1)
          (fun _ _ _ => ⟨info.uid, hown, by simp [Check.CapInfo.entered, huid]⟩) hself
        simpa [finOwnE, hst] using this
      · have := CorrN.cap (cm' := t.ctx.level) (x := n) (sg := W2.handlerSig p h) (Int.le_refl _)
          hlvl hr hself
        simpa [finOwnE, hst] using this
  exact
    { prog := hk.prog.trans hp, mute := hk.mute.trans hm
      corr := hcorr
      live := hd
      lvl := by rw [hlv]; omega
      noself := fun b hb => by
        obtain ⟨q, ⟨-, -, hq⟩, h1, -⟩ := hmem b hb; rw [h1]; exact hq
      nodup := by rw [hids]; exact List.nodup_nil
      pendK := fun id h => absurd h (hpend id)
      selfF := fun cl' h' => by
        rw [hcl] at h'; cases h'
        refine ⟨hsty, fun hne => ?_⟩
        rw [hcf] at hne
        have e : W2.selfE p h true = .selfS h.name (some ((h.fields.filter fun q =>
            !W2.copyTy p q.ty).map fun q => (q.name, true))) := by simp [W2.selfE, hne]
        refine ⟨h.name, some ((h.fields.filter fun q => !W2.copyTy p q.ty).map fun q => (q.name, true)),
          ?_⟩
        unfold finCtxH
        cases hfc : h.finallyCap with
        | none => simp [W2.Ctx.find, e]
        | some c =>
          have hc : c ≠ "self" := fun ec => hhn.2.2.1 (by rw [hfc, ec])
          simp [W2.Ctx.find, e, hc]
      self := fun cl' h' hf => by rw [hcl] at h'; cases h'; exact absurd hf hkind
      clFr := fun cl' h' hf => by rw [hcl] at h'; cases h'; exact absurd hf hkind
      known := by rw [hk.known]; exact hg.known
      winv := hwinv, cert := by rw [hk.known]; exact hg.cert, kinds := hg.kinds
      capsU := fun x sg hx => by
        rcases fin_finCtx_cap hx with ⟨-, rfl⟩ | hx
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hh))
        · exact hU sg hx
      selfOut := fun _ _ => hwith _
      guardLv := fun g h => absurd h (hguard g)
      effs := hg.effs
      capLow := fun c u _ _ id hid => absurd hid (hnoid id)
      capLv := fun c u hn _ => by have := hname c u hn; rw [hlv]; omega
      escLow := fun c O u fs h => absurd h (hnoesc c O u fs)
      escLv := fun c O u fs h => absurd h (hnoesc c O u fs)
      outLow := ⟨by rw [hlv]; simp only [Check.OUTER] at hout ⊢; omega, fun id h => absurd h (hnoid id)⟩
      hnames := hg.hnames, frag := hg.frag, decl := hg.decl, cont := hg.cont
      answers := by rw [hk.known]; exact hg.answers, syn := hg.syn, ops := hg.ops,
      withLow := .nil hw
      noHeld := fun _ x u hm => by
        simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
          Option.map_eq_some_iff] at hm
        rcases hm with (⟨c, -, he⟩ | he) | hm
        · simp only [Prod.mk.injEq] at he; unfold finOwnE at he; split at he <;> cases he.2
        · have := (Prod.mk.inj he).2
          rcases selfE_true_cases p h with e | ⟨fs, e⟩ <;> rw [e] at this <;> cases this
        · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hm
          exact (capE_ne p s).2.1 u (Prod.mk.inj he).2.symm
      frLive := fun _ _ _ fr h => by rw [hfr] at h; cases h }


end KW.Refine
