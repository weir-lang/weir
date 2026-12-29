/-
A function's body at the certificate's bounds (decision 16956): `KW.check` checks it with its
capability parameters at their full bounds, `check₂` at those without the suspending ops its
summary never pauses through (`pauseB`). What the body may pause through of its parameters the
summary names (`fn_cov`, from the S covering lemma as `handler_cov` is), so the omission lemma
types it at the narrower bounds (`fnPost_om`).
-/
module

public import KW.Refine.ConsSAll
public import KW.Refine.CoversW2
public import KW.Refine.Units
public import KW.Refine.SimWithCert

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Summary Bound Cause Eff)

/-! ## The certificate's bounds against the known summaries -/

theorem pauseB_at {sm : Summary} {j : Nat} {bd : Bound} (h : sm.bounds[j]? = some bd) :
    (pauseB sm)[j]? = some (sigPause (toSig bd.sig) (pauseOf sm j)) := by
  simp [pauseB, h]

theorem mem_pauses {sm : Summary} {j : Nat} {o : String} : pauseOf sm j o = true ↔ (j, o) ∈ sm.pauses :=
  List.contains_iff_mem

theorem fnNarrow_of_known {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hk : KnownOK p C K) : FnNarrow p C K := by
  intro fd hfd
  obtain ⟨sm, hsm, hsig, hcalls, -, -⟩ := hk.fns fd hfd
  refine ⟨sm, hsm, fun i b hb => ?_⟩
  have key : ∃ bd, sm.bounds[i]? = some bd ∧
      ∀ x ∈ b.kinds, x ∈ (sigPause (toSig bd.sig) (pauseOf sm i)).kinds := by
    rw [hsig, hcalls] at hb
    rcases hb with hb | hb
    · obtain ⟨bd, hbd, rfl⟩ := pauseB_get hb
      exact ⟨bd, hbd, fun _ h => h⟩
    · obtain ⟨bd, hbd, rfl⟩ := narrowB_get hb
      exact ⟨bd, hbd, fun x hx => (mem_sigDrop.mp hx).1⟩
  obtain ⟨bd, hbd, hsub⟩ := key
  refine ⟨bd, hbd, fun o k hx hs => ?_⟩
  have h1 := (mem_sigPause.mp (hsub _ hx)).2
  have hs' : ((toSig bd.sig).kinds.lookup o).any W2.kindS = true := hs
  simp only [hs', Bool.not_true, Bool.false_or] at h1
  exact mem_pauses.mp h1

theorem fnNS_of_known {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hk : KnownOK p C K) : FnNS p C (pausesK K) := by
  refine ⟨fun o => rfl, fun f fd hfd => ?_⟩
  obtain ⟨hm, rfl⟩ := findFn_mem hfd
  obtain ⟨sm, hsm, hsig, hcalls, -, -⟩ := hk.fns fd hm
  rw [hsig, hcalls]
  refine ⟨fun i b hb o kb hl hS => ?_, fun i b hb => ?_⟩
  · obtain ⟨bd, -, rfl⟩ := pauseB_get hb
    rw [sigPause_lookup] at hl
    split at hl
    · rename_i hc
      simp only [hl, Option.any_some, hS, Bool.not_true, Bool.false_or] at hc
      exact ⟨sm, hsm, mem_pauses.mp hc⟩
    · cases hl
  · obtain ⟨bd, hbd, rfl⟩ := narrowB_get hb
    exact ⟨_, pauseB_at hbd, rfl, fun x hx => (mem_sigDrop.mp hx).1⟩

/-- `sigPause` leaves out only ops the signature lets suspend. -/
theorem sigPause_narrow (s : W2.Sig) (keep : String → Bool) : NarrowSig (sigPause s keep) s := by
  have he : sigPause s keep =
      sigOm s (fun _ => true) (fun o => (s.kinds.lookup o).any W2.kindS && !keep o) := by
    unfold sigPause sigOm
    refine congrArg (W2.Sig.mk _) (List.filter_congr fun x _ => ?_)
    dsimp only
    rw [Bool.or_true, Bool.true_and]
    cases (s.kinds.lookup x.1).any W2.kindS <;> cases keep x.1 <;> rfl
  refine ⟨⟨_, _, he, fun o k hl hf => .inl ?_⟩, by rw [he]; exact sigOm_abOf _ _ _⟩
  simp only [hl, Option.any_some, Bool.and_eq_true] at hf
  exact hf.1

/-! ## What a body may pause through of its capability parameters -/

/-- Each op a function's body may pause through of capability parameter `j`, its summary names. -/
def FnBodyCov (K : List (Check.Inst × Summary)) (fd : FnDecl) (sm : Summary) : Prop :=
  ∀ u ∈ suses fd.body, ∀ (j : Nat) cp bd, fd.caps[j]? = some cp → cp.name = u.1 →
    sm.bounds[j]? = some bd → SCovH K (pauseOf sm j) bd u.2

/-- What the S covering lemma says of a body's result: each S-use of a capability parameter is
covered at the parameter's signature and uid. -/
def FnSCov (p : Program) (K : List (Check.Inst × Summary)) (fd : FnDecl) (sigs : List CapSig)
    (i : Check.Info) (uids : List Nat) : Prop :=
  uids.Nodup ∧ ∀ u ∈ suses fd.body, ∀ (j : Nat) cp sg, fd.caps[j]? = some cp → cp.name = u.1 →
    sigs[j]? = some sg → ∃ ci, ci.sig = sg ∧ uids[j]? = some ci.uid ∧ SCovC p K ci u.2 i.eff

theorem fn_claim {p : Program} {K : List (Check.Inst × Summary)} {fd : FnDecl} {sigs : List CapSig}
    (hP : CovP p K) (hd : DeclW3 p) (hfuel : FuelOK p) (hsyn : SynOK p) (hfd : fd ∈ p.fns) :
    BodyClaim p K fd sigs (FnSCov p K fd sigs) := by
  intro s uids hw hk hg hlt hnd hb
  have hmem : fd.body ∈ unitBodies p := by simp [unitBodies]; exact Or.inl ⟨fd, hfd, rfl⟩
  have hdepth : 3 * wd fd.body + 1 < Check.fuel := by have := hfuel fd.body hmem; omega
  refine qs_mono ((scov_fuel hP Check.fuel (Nat.le_refl _)).b fd.body hdepth s (w2T (hd.fnBody fd hfd)) hw
    ⟨hsyn fd.body hmem, .inl hg⟩ hk hlt) fun i _ hc => ⟨hnd, fun u hu j cp sg hcp hn hsg => ?_⟩
  obtain ⟨ci, hf, hs, hu'⟩ := hb j cp sg hcp hsg
  exact ⟨ci, hs, hu', hc u hu ci (by rw [← hn]; exact hf)⟩

theorem fn_cov {p : Program} {K : List (Check.Inst × Summary)} {fd : FnDecl} {sm : Summary}
    {i : Check.Info} {uids : List Nat}
    (hops : ∀ cb ∈ fd.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧
      ∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name))
    (hc : FnSCov p K fd (sm.bounds.map (·.sig)) i uids) (hpa : sm.pauses = Check.pauseOps i.eff uids) :
    FnBodyCov K fd sm := by
  intro u hu j cp bd hcp hn hbd
  obtain ⟨ci, hs, hui, h1, h2⟩ := hc.2 u hu j cp bd.sig hcp hn (by simp [hbd])
  obtain ⟨he, hk⟩ := hops (cp, bd) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hcp, hbd⟩))
  rw [hs] at h1 h2
  refine ⟨fun o hp hS => ?_, h2.confK fun op hop => by rw [he]; exact hk op hop⟩
  have := (h1 o hp hS).2
  refine mem_pauses.mpr ?_
  rw [hpa]
  unfold Check.pauseOps
  exact List.mem_mergeSort.mpr (List.mem_filterMap.mpr ⟨(ci.uid, o), this, by
    simp [cert_idxOf hc.1 hui]⟩)

/-! ## The body at the certificate's bounds -/

/-- **A function's body at the certificate's bounds** checks as at the full ones, its abort points
by no other op: it consults, and pauses through, none of the suspending ops left out. -/
theorem fnPost_om {p : Program} {C : W2.Cert} {U : W2.Sig → Prop} {K : List (Check.Inst × Summary)}
    {fd : FnDecl} {sm : Summary} {keep : Nat → String → Bool}
    (hesc : ∀ hn sigs, EscAb C hn sigs) (hP : PairOm p C (consultN p C) (pausesK K) U)
    (hH : ∀ h ∈ p.handlers, U (W2.handlerSig p h)) (hU : ∀ sg ∈ pauseB sm, U sg)
    (hcov : HandlerCovers p K) (hF : FnNarrow p C K)
    (hkn : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (.handler h.name) = some sm ∧ sm.handler = some hi ∧
      sm.bounds.length = h.caps.length)
    (hnd : (fd.caps.map (·.name)).Nodup) (hbc : FnBodyCov K fd sm)
    (h : FnPostW p C fd (sm.bounds.map fun b => toSig b.sig) keep) :
    FnPostW p C fd (pauseB sm) keep := by
  obtain ⟨o, hchk, hty, hmd, hos, hself, hkeep⟩ := h
  have hlen : (pauseB sm).length = (sm.bounds.map fun b => toSig b.sig).length := by
    rw [pauseB_length, List.length_map]
  have hdrop : ∀ (j : Nat) s s', (sm.bounds.map fun b => toSig b.sig)[j]? = some s →
      (pauseB sm)[j]? = some s' → NarrowSig s' s := by
    intro j s s' h1 h2
    obtain ⟨bd, hbd, rfl⟩ := pauseB_get h2
    simp only [List.getElem?_map, hbd, Option.map_some, Option.some.injEq] at h1
    subst h1
    exact sigPause_narrow _ _
  have hB := BOm.capsCtxE p fd.caps (pauseB sm) (sm.bounds.map fun b => toSig b.sig) hlen hdrop
  have hUB : ∀ x s', capSig ((capsCtxE p fd.caps (pauseB sm)).find x) = some s' → U s' := fun x s' hx => by
    rw [capSig_capsCtxE] at hx
    obtain ⟨e, he0, hse⟩ := capSig_some hx
    obtain ⟨j, cp, s, -, hs, -, he'⟩ := capsCtx_find he0
    subst he'; cases hse; exact hU _ (List.mem_of_getElem? hs)
  -- a name both contexts find is a capability parameter's, at its full bound and at the narrowed one
  have hidx : ∀ x s s', capSig ((capsCtxE p fd.caps (sm.bounds.map fun b => toSig b.sig)).find x) = some s →
      capSig ((capsCtxE p fd.caps (pauseB sm)).find x) = some s' →
      ∃ (j : Nat) (cp : CapParam) (bd : Bound), fd.caps[j]? = some cp ∧ cp.name = x ∧ sm.bounds[j]? = some bd ∧
        s = toSig bd.sig ∧ s' = sigPause (toSig bd.sig) (pauseOf sm j) := by
    intro x s s' h1 h2
    rw [capSig_capsCtxE] at h1 h2
    obtain ⟨e, hBe, hse⟩ := capSig_some h1
    obtain ⟨j, cp, s1, hcp, hs, hname, he⟩ := capsCtx_find hBe
    subst he; cases hse
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hs
    obtain ⟨bd, hbd, rfl⟩ := hs
    have hB2 := capsCtx_find_idx hnd hcp (pauseB_at hbd)
    rw [hname] at hB2
    simp only [hB2, capSig, Option.some.injEq] at h2
    exact ⟨j, cp, bd, hcp, hname, hbd, rfl, h2.symm⟩
  -- an op the summary pauses through is served as at the full bound
  have hkept : ∀ (j : Nat) (bd : Bound) o ks, (toSig bd.sig).kinds.lookup o = some ks →
      (W2.kindS ks = true → pauseOf sm j o = true) →
      (sigPause (toSig bd.sig) (pauseOf sm j)).kinds.lookup o = some ks := by
    intro j bd o ks hl hp
    rw [sigPause_lookup, hl]
    cases hS : W2.kindS ks
    · simp [hS]
    · simp [hp hS]
  have hom := chk_om hesc hB hP hH fd.body (W2.paramsCtx fd.params .ext) o hchk
    (fun u hu _ s s' h1 h2 ks hl hab => by
      obtain ⟨j, cp, bd, hcp, hname, hbd, rfl, rfl⟩ := hidx _ _ _ h1 h2
      refine hkept j bd _ ks hl fun hS => ?_
      have hsS : (bd.sig.kinds.lookup u.2).any W2.kindS = true := by
        have hl' : bd.sig.kinds.lookup u.2 = some ks := hl
        simp [hl', hS]
      obtain ⟨x, oo⟩ := u
      rcases uses_split fd.body hu with hd | ⟨hn', j', hs, hc'⟩
      · rcases uses_suses_op fd.body hd with hm | ⟨f, i, hm, hli⟩
        · exact (hbc _ hm j cp bd hcp hname hbd).1 oo rfl hsS
        · have hsc := hbc _ hm j cp bd hcp hname hbd
          exact hsc.1 oo (callLists_pauses hF hli hsc.2 hsS) hsS
      · obtain ⟨hsk, hconf⟩ := hbc _ hs j cp bd hcp hname hbd
        have hcons := mem_consultN.mp hc'
        obtain ⟨h', hh', hn'e, hj'⟩ := consulted_handler hcons
        obtain ⟨sm', hi', hsm', hhi', hl2⟩ := hkn h' hh'
        rw [hn'e] at hsm'
        have hj'' : j' < sm'.bounds.length := by rw [hl2]; exact hj'
        have hbd' := List.getElem?_eq_getElem hj''
        exact hsk oo ⟨sm', hi', hsm', hhi', consulted_susp hcov hF hkn hcons sm' hi' hsm' hhi' _ hbd'
          (hconf _ (Option.bind_eq_some_iff.mpr ⟨sm', hsm', hbd'⟩) oo hsS)⟩ hsS)
    (fun u hu _ s s' h1 h2 o' k hns hl hS _ => by
      obtain ⟨j, cp, bd, hcp, hname, hbd, rfl, rfl⟩ := hidx _ _ _ h1 h2
      refine hkept j bd _ k hl fun _ => (hbc u hu j cp bd hcp hname hbd).1 o' hns ?_
      have hl' : bd.sig.kinds.lookup o' = some k := hl
      simp [hl', hS])
    (hu_noCaps (params_noCaps _ _) hUB)
  obtain ⟨⟨d, hd, -⟩, -⟩ := chk_sh hB.caps.1 hchk
  refine ⟨_, hom, hty, ?_, hos, fun r' hr' => ?_, fun r' hr' j cp hcp hcn op hop => ?_⟩
  · rcases hmd with hmd | hmd
    · exact .inl hmd
    · refine .inr ?_
      rw [swO_ctx, hd, sw_app, mdFree_append hB, ← hd]
      exact hmd
  · obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
    rw [(swR_some hs).2.1]; exact hself r hr
  · obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hr'
    obtain ⟨-, hc, -, -, hsub⟩ := swR_some hs
    exact hkeep r hr j cp hcp (hcn.trans hc) op (hsub op hop)

end KW.Refine
