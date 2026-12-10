/-
The simulation invariant a clause body starts from, against `clauseCtxR` (`check₂`'s clause
context of a handler without fields under a pair with no loan pairs or modes, decision 2483).
-/
module

public import KW.Refine.SimWithSiteBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

set_option maxHeartbeats 1000000 in
/-- The relation at a clause's entry: weir's state after the clause preamble against
`clauseCtxR`, capabilities and `self` at `cm`, the parameters `qs` one above (a suspending
clause's `cont k` binder the innermost of them; a borrow parameter an immortal borrow; Δ_inst's
entries `capE`, instances where there is handler state, decision 2483). -/
theorem site_inv {p : Program} {C : W2.Cert} {h : HandlerDecl} {cl : Clause} {inst : List CapInfo}
    {sigs : List W2.Sig} {s : St} {ps sc : List (String × Binding)} {cm : Int}
    {cc : Check.ClauseCtx} (hg : Glob p C s) (hp : s.prog = p) (hm : s.mute = 0)
    (hh : h ∈ p.handlers) (qs : List Param)
    (hctx : clauseCtxR p h sigs cl = qs.reverse.map (fun q => (q.name, W2.paramE q.ty (clauseNode cl))) ++
      ("self", W2.selfE p h false) :: ((h.caps.map (·.name)).zip sigs).reverse.map fun x => (x.1, capE p x.2))
    (hqs : ∀ q ∈ qs, q.name ≠ "self")
    (hsigs : SigsRel p sigs inst)
    (hU : ∀ sg ∈ sigs, sg ∈ SigU p C) (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ cm)
    (hlvl : s.ctx.level = cm + 1) (hclause : s.ctx.clause = some cc) (hbase : cc.base = cm + 1)
    (hw : s.ctx.withs = []) (hgu : s.ctx.guards = []) (hpe : s.ctx.pending = [])
    (hab : s.aborted = []) (hd : s.flow.dead = false)
    (hfs : s.flow.owned.size ≤ s.ctx.locals.size) (hsc : s.ctx.scopes = [ps, sc])
    (hcaps : UnitF2 HLRel ((h.caps.map (·.name)).zip inst) sc)
    (hpars : UnitF2 (SPar s (cm + 1)) qs.reverse ps.reverse) (hnd : (locIds ps).Nodup)
    (hφ : ∀ id ∈ locIds ps, ∀ t, RefLocOK s id t → PhiFr s s.flow id [clauseNode cl])
    (hfr : ∀ f, s.ctx.frame = some f → f < s.ctx.locals.size ∧ f ∉ locIds ps ∧ FrameNode s.ctx f)
    (hfo : ∀ f, s.ctx.frame = some f → cc.kind ≠ .raise → s.flow.get f = true)
    (hfrE : cc.kind = .fallible → ∃ f, s.ctx.frame = some f ∧ ∀ id ∈ locIds ps, f < id)
    (how : s.ctx.ownWrites = false) (hmf : MutFree p s.ctx) (hkb : s.ctx.keepBlock = false)
    (hln : s.ctx.loans = []) (hvn : s.ctx.variants = [])
    (hng : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind ≠ .generation)
    (hout : Check.OUTER ≤ cm) (hesc : ∀ ci ∈ inst, ci.escapes = [])
    (hsty : s.ctx.selfTy = none) (hsfl : s.ctx.selfFields = none) (hcf : cc.fields = h.fields)
    (hfh : findHandler p h.name = some h) :
    Inv p C s (clauseCtxR p h sigs cl) cm ((clauseCtxR p h sigs cl).map fun e => staleBit e.2) := by
  have hbinds : binds s.ctx = ps.reverse ++ sc.reverse := by simp [binds, hsc]
  have hcapsR := fin_f2_rev hcaps
  have hids : locIds (binds s.ctx) = (locIds ps).reverse := by
    rw [hbinds, unit_locIds_append, site_locIds_caps hcapsR, unit_locIds_reverse, List.append_nil]
  have hpar : ∀ id ∈ locIds (binds s.ctx), id < s.ctx.locals.size ∧ lvlOf s id = cm + 1 := by
    intro id hid
    rw [hbinds, unit_locIds_append, site_locIds_caps hcapsR, List.append_nil] at hid
    obtain ⟨x, hx⟩ := unit_mem_locIds hid
    obtain ⟨q, -, -, id', h2, h3, h4⟩ := hpars.mem_right _ hx
    cases h2
    exact ⟨h3.size, h4⟩
  have hL : ∀ x ∈ (h.caps.map (·.name)).zip inst, CapOK p x.2.sig ∧ x.2.level ≤ cm :=
    fun x hx => hci x.2 (List.of_mem_zip hx).2
  have hname : ∀ c t, NameLv s c t → t ≤ cm := by
    rintro c t (⟨ci, hci', rfl⟩ | ⟨-, cl', hcl', rfl⟩)
    · obtain ⟨e, he, -, he2⟩ := unit_find_mem hci'
      rw [hbinds] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
        rw [he2] at h2; cases h2
      · obtain ⟨x, hx, -, ci', h2, -, h4, -⟩ := hcapsR.mem_right _ he
        rw [he2] at h2; cases h2
        rw [h4]; exact (hL x (List.mem_reverse.mp hx)).2
    · rw [hclause] at hcl'; cases hcl'; omega
  have hnoesc : ∀ c O t fs, ¬ EscLv s c O t fs := by
    rintro c O t fs ⟨ci, hci', o, -, ls, hls, -⟩
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hci'
    rw [hbinds] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
      rw [he2] at h2; cases h2
    · obtain ⟨x, hx, -, ci', h2, -, -, -, h5⟩ := hcapsR.mem_right _ he
      rw [he2] at h2; cases h2
      rw [h5, hesc _ (List.of_mem_zip (List.mem_reverse.mp hx)).2] at hls; cases hls
  have hnoG : ∀ id, ¬ Guarded s id := fun id ⟨g, hg', _⟩ => by rw [hgu] at hg'; cases hg'
  have hF2 : UnitF2 (fun q sg => SigRel p sg q.2.sig ∧ q.2.level ≤ cm) ((h.caps.map (·.name)).zip inst) sigs :=
    site_f2_of_idx (by simp [hsigs.1, hlen]) fun j q sg hq hsg => by
      obtain ⟨-, hi⟩ := List.getElem?_zip_eq_some.mp hq
      exact ⟨hsigs.2 j sg q.2 hsg hi, (hci q.2 (List.mem_of_getElem? hi)).2⟩
  have hself : ∀ {X : Nat → Prop} {ν : Nat → Option Nat}, CorrN p s s.flow (Guarded s) X ν cm sc.reverse
      (("self", W2.selfE p h false) :: (((h.caps.map (·.name)).zip inst).reverse.zip sigs.reverse).map
        fun x => (x.1.1, capE p x.2))
      (false :: (((h.caps.map (·.name)).zip inst).reverse.map fun _ => false)) := by
    intro X ν
    have hc0 := hl_corr_capsN (s := s) (f := s.flow) (G := Guarded s) (X := X) (ν := ν) (cm := cm)
      hcapsR (fin_f2_rev hF2)
    rcases selfE_false_cases p h with e | e <;> rw [e]
    · exact CorrN.self (Int.le_refl _) (fun cl' h' => by rw [hclause] at h'; cases h'; omega) hc0
    · exact CorrN.selfS (Int.le_refl _) (fun cl' h' => by rw [hclause] at h'; cases h'; omega)
        ⟨hsty, ⟨h, cc, hfh, hclause, hcf⟩, hsfl⟩ hc0
  have hcorr := site_corr_pars (s := s) (G := Guarded s) (cm := cm) hnoG (clauseNode_imm cl)
    hself hpars (fun q hq => hqs q (List.mem_reverse.mp hq))
    fun id hid => hφ id (by rw [unit_locIds_reverse] at hid; exact List.mem_reverse.mp hid)
  have hzip : (((h.caps.map (·.name)).zip inst).reverse.zip sigs.reverse).map
      (fun x => (x.1.1, capE p x.2)) = ((h.caps.map (·.name)).zip sigs).reverse.map
      (fun x => (x.1, capE p x.2)) := by
    rw [site_zip_reverse (by simp [hsigs.1, hlen]), List.map_reverse, List.map_reverse]
    congr 1
    have := site_zip3 (h.caps.map (·.name)) inst sigs (by rw [hsigs.1]; exact Nat.le_refl _)
    rw [← this, List.map_map]; rfl
  have hn := hg.hnames h hh
  have hpend : ∀ id, id ∉ s.ctx.pending := by rw [hpe]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s.ctx.guards := by rw [hgu]; exact fun _ h => nomatch h
  have hwith : ∀ t, t ∉ s.ctx.withs := by rw [hw]; exact fun _ h => nomatch h
  have habs : ∀ u F, s.aborted.lookup u ≠ some F := by rw [hab]; exact fun _ _ h => nomatch h
  have hwinv : WInv p s :=
    { prog := hp, mute := hm
      abKeys := fun u F h => absurd h (habs u F)
      withsLt := fun t h => absurd h (hwith t)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (habs u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := hfs
      bindSz := fun id h => (hpar id h).1
      bindLe := fun id h => by rw [(hpar id h).2, hlvl]; exact Int.le_refl _
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (habs u F)
      outer := by rw [hlvl]; omega
      capsLe := fun x ci h => by have := hname x ci.level (.inl ⟨ci, h, rfl⟩); rw [hlvl]; omega
      frame := fun f h => ⟨(hfr f h).1, by rw [hids]; exact fun hm => (hfr f h).2.1 (List.mem_reverse.mp hm),
        hpend f, (hfr f h).2.2⟩
      selfIds := fun ws hw => by rw [hsfl] at hw; cases hw
      ownW := how
      mutFree := hmf
      kb := hkb
      loanK := fun q h => by rw [hln] at h; cases h
      varK := fun q h => by rw [hvn] at h; cases h
      genU := fun j hj hk => absurd hk (hng j hj)
      stack := .inl hgu }
  have hnoself : ∀ b ∈ binds s.ctx, b.1 ≠ "self" := by
    intro b hb
    rw [hbinds] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨q, hq, h1, -⟩ := hpars.mem_right _ hb
      rw [h1]
      exact hqs q (List.mem_reverse.mp hq)
    · obtain ⟨x, hx, h1, -⟩ := hcapsR.mem_right _ hb
      rw [h1]
      have hx1 := (List.of_mem_zip (List.mem_reverse.mp hx)).1
      obtain ⟨c, hc, hc1⟩ := List.mem_map.mp hx1
      rw [← hc1]; exact hn.2.1 c hc
  exact
    { prog := hp, mute := hm
      corr := by
        rw [hzip] at hcorr
        rw [hbinds, hctx]
        have hsb : ∀ s, staleBit (capE p s) = false := fun s => by
          rcases capE_cases p s with he | ⟨-, he⟩ <;> rw [he] <;> rfl
        have hl1 : (((h.caps.map (·.name)).zip inst).reverse.map fun _ => false) =
            (((h.caps.map (·.name)).zip sigs).reverse.map fun x => staleBit (capE p x.2)) := by
          simp only [hsb, List.map_const', List.length_reverse, List.length_zip, List.length_map,
            hsigs.1]
        rw [hl1] at hcorr
        have hse : staleBit (W2.selfE p h false) = false := by
          rcases selfE_false_cases p h with e | e <;> rw [e] <;> rfl
        simp only [List.map_append, List.map_cons, hse]
        simpa only [List.map_append, List.map_map, List.map_cons, Function.comp_def, staleBit] using hcorr
      live := hd
      lvl := by rw [hlvl]; omega
      noself := hnoself
      nodup := by rw [hids]; exact (List.reverse_perm _).nodup_iff.mpr hnd
      pendK := fun id h => absurd h (hpend id)
      selfF := fun cl' hcl' => by
        rw [hclause] at hcl'; cases hcl'
        refine ⟨hsty, fun hne => ⟨h.name, none, ?_⟩⟩
        rw [hcf] at hne
        have e : W2.selfE p h false = .selfS h.name none := by simp [W2.selfE, hne]
        rw [hctx, site_find_append_none _ fun q hq => hqs q (List.mem_reverse.mp hq)]
        simp [W2.Ctx.find, e]
      self := fun _ _ _ => by
        rw [hctx, site_find_append_none _ fun q hq => hqs q (List.mem_reverse.mp hq)]
        rcases selfE_false_cases p h with e | e <;> simp [W2.Ctx.find, SelfTgt, e]
      clFr := fun _ hcl' hk => by
        rw [hclause] at hcl'; cases hcl'
        obtain ⟨f, hf, hlt⟩ := hfrE hk
        exact ⟨f, hf, fun id hid => hlt id (by rw [hids] at hid; exact List.mem_reverse.mp hid)⟩
      known := hg.known
      winv := hwinv, cert := hg.cert, kinds := hg.kinds
      capsU := fun x sg hx => hU sg (site_clauseCtx_cap hx)
      selfOut := fun _ _ => hwith _
      guardLv := fun g h => absurd h (hguard g)
      effs := hg.effs
      capLow := fun c t hn' _ id hid => by have := hname c t hn'; rw [(hpar id hid).2]; omega
      capLv := fun c t hn' _ => by have := hname c t hn'; rw [hlvl]; omega
      escLow := fun c O t fs h => absurd h (hnoesc c O t fs)
      escLv := fun c O t fs h => absurd h (hnoesc c O t fs)
      outLow := ⟨by rw [hlvl]; simp only [Check.OUTER] at hout ⊢; omega,
        fun id hid => by rw [(hpar id hid).2]; simp only [Check.OUTER] at hout ⊢; omega⟩
      hnames := hg.hnames, frag := hg.frag, decl := hg.decl, cont := hg.cont
      answers := hg.answers, syn := hg.syn, ops := hg.ops, withLow := .nil hw
      noHeld := fun _ x u hm => by
        rcases clauseCtxR_mem hm with ⟨T, kd, he⟩ | hm | hm | ⟨sg, he⟩
        · cases he
        · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hm <;> cases he
        · have := congrArg Prod.snd hm
          rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
        · exact (capE_ne p sg).2.1 u he.symm
      frLive := fun cl' hcl' hk f hf => ⟨hfo f hf (by rw [hclause] at hcl'; cases hcl'; exact hk),
        fun u F hF => by rw [hab] at hF; cases hF⟩ }


end KW.Refine
