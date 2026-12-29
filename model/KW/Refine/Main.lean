/-
The refinement: a program weir's model checker accepts (`check p = []`), under the side
conditions below, has a certificate `W2.check₂` accepts, so it never gets stuck (`w2_sound`).
-/
module

public import KW.Refine.UnitsBounds
public import KW.Refine.UnitsGlue
public import KW.Refine.UnitsArr
public import KW.Refine.SimHandler
public import KW.Refine.ConsHandler
public import KW.Refine.ConsFn
public import KW.Refine.CoversW2
public import KW.Soundness.Step

@[expose] public section

namespace KW.Refine

theorem main_inj {α β} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l →
    f x = f y → x = y
  | [], _, _, _, h, _, _ => nomatch h
  | a :: l, hn, x, y, hx, hy, e => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (by rw [e]; exact List.mem_map_of_mem hy') hn.1
    · exact absurd (by rw [← e]; exact List.mem_map_of_mem hx') hn.1
    · exact main_inj hn.2 hx' hy' e

/-! ## The certificate from the converged summaries -/

/-- Every list of `n` signatures from `U`. -/
def sigLists (U : List W2.Sig) : Nat → List (List W2.Sig)
  | 0 => [[]]
  | n + 1 => U.flatMap fun u => (sigLists U n).map (u :: ·)

theorem mem_sigLists {U : List W2.Sig} : ∀ {n : Nat} {sigs : List W2.Sig}, sigs.length = n →
    (∀ sg ∈ sigs, sg ∈ U) → sigs ∈ sigLists U n
  | 0, [], _, _ => by simp [sigLists]
  | n + 1, sg :: sigs, hl, hU => by
    simp only [sigLists, List.mem_flatMap, List.mem_map]
    exact ⟨sg, hU sg (by simp), sigs, mem_sigLists (by simpa using hl) (fun x hx => hU x (by simp [hx])), rfl⟩

theorem mem_sigLists_inv {U : List W2.Sig} : ∀ {n : Nat} {sigs : List W2.Sig}, sigs ∈ sigLists U n →
    sigs.length = n ∧ ∀ sg ∈ sigs, sg ∈ U
  | 0, sigs, h => by simp [sigLists] at h; subst h; simp
  | n + 1, sigs, h => by
    simp only [sigLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨u, hu, t, ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_sigLists_inv ht
    refine ⟨by simp [h1], fun sg hsg => ?_⟩
    rcases List.mem_cons.mp hsg with rfl | hsg
    · exact hu
    · exact h2 sg hsg

/-! ## Narrowed pairs -/

/-- The ops the handlers consult per capability, by the certificate's functions' bounds and calls
(`consultN` reads nothing else, `consultN_congr`). -/
noncomputable def unitN (p : Program) (K : List (Check.Inst × Check.Summary)) : String → Nat → List String :=
  consultN p { bounds := unitBounds p K, calls := unitCalls p K }

open Classical in
/-- The certificate's pairs: per handler, its known summary's `certEntry` at every list of
signatures W₂ binds that is narrower than its bounds without ops its facts do not name
(decisions 334, 341). -/
noncomputable def certPairs (p : Program) (K : List (Check.Inst × Check.Summary)) (U : List W2.Sig) :
    List W2.HCert :=
  p.handlers.flatMap fun h => match K.lookup (.handler h.name) with
    | some sm => match sm.handler with
      | some hi => ((sigLists U h.caps.length).filter fun sigs => decide (∃ full ∈ sigLists U h.caps.length,
          SigsLe full sm.bounds ∧ NarrowOK (unitN p K) h.name hi sigs full)).map (certEntry h · hi)
      | none => []
    | none => []

/-- The certificate of a converged round: the functions' bounds as their body instances settled
them, without the suspending ops they never pause through (`unitBounds`), those calls take abort points by (`unitCalls`), the handlers' pairs from
their body instances' interfaces. -/
noncomputable def unitCert (p : Program) (K : List (Check.Inst × Check.Summary)) : W2.Cert :=
  { bounds := unitBounds p K, calls := unitCalls p K,
    handlers := certPairs p K (SigU p { bounds := unitBounds p K }) }

theorem certEntry_retW4 (h : HandlerDecl) (sigs : List W2.Sig) (hi : Check.HandlerIface) :
    W4.retW4 (certEntry h sigs hi).wty = true := by
  unfold certEntry; dsimp only; split <;> first | exact retW4_tyOfCTy _ | rfl

open Classical in
theorem mem_certPairs {p : Program} {K : List (Check.Inst × Check.Summary)} {U : List W2.Sig}
    {ce : W2.HCert} (h : ce ∈ certPairs p K U) : ∃ hd ∈ p.handlers, ∃ sm hi,
      K.lookup (.handler hd.name) = some sm ∧ sm.handler = some hi ∧
      (∃ full, (∀ sg ∈ full, sg ∈ U) ∧ SigsLe full sm.bounds ∧ NarrowOK (unitN p K) hd.name hi ce.sigs full) ∧
      (∀ sg ∈ ce.sigs, sg ∈ U) ∧ ce = certEntry hd ce.sigs hi := by
  unfold certPairs at h
  obtain ⟨hd, hhd, hm⟩ := List.mem_flatMap.mp h
  split at hm
  · rename_i sm hsm
    split at hm
    · rename_i hi hhi
      obtain ⟨sigs, hs, rfl⟩ := List.mem_map.mp hm
      have hle := List.mem_filter.mp hs
      have h2 := hle.2
      simp only [decide_eq_true_eq] at h2
      obtain ⟨full, hfm, hsl, hn⟩ := h2
      exact ⟨hd, hhd, sm, hi, hsm, hhi, ⟨full, (mem_sigLists_inv hfm).2, hsl, hn⟩,
        (mem_sigLists_inv hle.1).2, rfl⟩
    · cases hm
  · cases hm

open Classical in
/-- The pair a narrowed list of signatures finds: its handler's `certEntry` at them. -/
theorem certPairs_find {p : Program} {K : List (Check.Inst × Check.Summary)} {U : List W2.Sig}
    (hnames : (p.handlers.map (·.name)).Nodup) {h : HandlerDecl} (hh : h ∈ p.handlers) {sm : Check.Summary}
    {hi : Check.HandlerIface} (hsm : K.lookup (.handler h.name) = some sm) (hhi : sm.handler = some hi)
    {sigs full : List W2.Sig} (hU : ∀ sg ∈ sigs, sg ∈ U) (hfU : ∀ sg ∈ full, sg ∈ U)
    (hlen : sigs.length = h.caps.length) (hle : SigsLe full sm.bounds)
    (hn : NarrowOK (unitN p K) h.name hi sigs full) :
    W2.findCert { bounds := unitBounds p K, calls := unitCalls p K, handlers := certPairs p K U } h.name sigs =
      some (certEntry h sigs hi) := by
  have hfl : full.length = h.caps.length := hn.1.symm.trans hlen
  have hmem : certEntry h sigs hi ∈ certPairs p K U := by
    unfold certPairs
    refine List.mem_flatMap.mpr ⟨h, hh, ?_⟩
    rw [hsm]; dsimp only; rw [hhi]; dsimp only
    exact List.mem_map.mpr ⟨sigs, List.mem_filter.mpr ⟨mem_sigLists hlen hU,
      by simp only [decide_eq_true_eq]; exact ⟨full, mem_sigLists hfl hfU, hle, hn⟩⟩, rfl⟩
  unfold W2.findCert
  cases hf : (certPairs p K U).find? (fun ce => ce.handler == h.name && decide (ce.sigs = sigs)) with
  | none =>
    have := List.find?_eq_none.mp hf _ hmem
    simp [certEntry] at this
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    have hp' := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
    obtain ⟨e1, e2⟩ := hp'
    obtain ⟨hd, hhd, sm2, hi2, hsm2, hhi2, -, -, hye⟩ := mem_certPairs hy
    have e3 : hd.name = h.name := by rw [← e1, hye]; rfl
    have : hd = h := main_inj hnames hhd hh e3
    subst this
    have e4 := hsm.symm.trans hsm2
    simp only [Option.some.injEq] at e4
    subst e4
    have e5 := hhi.symm.trans hhi2
    simp only [Option.some.injEq] at e5
    subst e5
    show some y = some _
    rw [hye, e2]

/-- A handler's interface as the round reports it: the body instance's, its open answer bound and
resume envelope those inference reached. The pair it gives is the body instance's. -/
theorem certEntry_adjust (h : HandlerDecl) (sigs : List W2.Sig) (hi : Check.HandlerIface)
    (a : Check.AnswerKind) (r : Check.ResumeEnv) :
    certEntry h sigs { hi with answer := (match hi.answer with | .open_ _ => .open_ a | x => x), resume := r } =
      certEntry h sigs hi := by
  unfold certEntry
  cases hi.answer <;> rfl

/-- W₂ ∪ W₃ handlers declare no fields (slice B admits them beyond `FragW3` only). -/
theorem fragW3_fields {p : Program} (hf : FragW3 p) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    h.fields = [] := by
  have key : h.fields.isEmpty = true := by
    rcases hf with hw | hw
    · simp only [W2.inW2, Bool.and_eq_true, List.all_eq_true] at hw
      have := hw.1.1.2 h hh
      simp only [W2.handlerInW2, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
    · simp only [W3.inW3, Bool.and_eq_true, List.all_eq_true] at hw
      have := hw.1.1.2 h hh
      simp only [W3.handlerInW3, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
  exact List.isEmpty_iff.mp key

/-- **Refinement.** Side conditions, besides `check p = []`, the simulation `hall` and the tail
simulation `htail` at every fuel up to weir's:
`hfr` the program is in W₂ or W₃ (`FragW3`, which gives the invariants' `FragW4R` and `DeclW3`);
`hside` W₃'s side conditions (`W3Side`: a suspending
clause's `cont` used only by `resume`/`cancel`, a cancelling clause without code of type `!`);
`hf` weir's fuel suffices (`FuelOK`);
`hs` the syntactic conditions (`SynOK`); `hconv` the rounds converge; `hlen` the roots fit in one
round; `hans` the converged answers are concrete (`AnswersOKAt`) and `hlive` not `!`;
`hfn`/`hhn` no binder is named `self` (`FnNames`, `HandlerSelf`); `hroot` the root effects are
the prelude's (`RootStd`). -/
theorem check_refines_check₂ {p : Program} (hall : ∀ C, ∀ m ≤ Check.fuel, All p C m)
    (htail : ∀ C, ∀ m ≤ Check.fuel, TailB p C m) (hfr : FragW3 p) (hside : W3.W3Side p)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p)
    (hconv : ∃ K, Converged p K) (hlen : (rootsOf p).length ≤ Check.maxInsts)
    (hans : AnswersOKAt p)
    (hlive : ∀ K, Converged p K → ∀ hn sm, K.lookup (Check.Inst.handler hn) = some sm →
      ∀ hi, sm.handler = some hi → ∀ t, hi.answer = .fixed t → t ≠ .never)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) : ∃ C, W2.check₂ p C = true := by
  obtain ⟨hdecl, -, -⟩ := checkProgram_parts (checkProgram_nil hc)
  have hdec := unit_declsOK hdecl
  have hnames := unit_handlerNames hdecl hhn
  have hops := unit_clauseOps hdecl
  have hcs := hside.1
  have hfR : FragW4R p := .inl hfr
  have hdW : DeclW3 p := .of hfr
  obtain ⟨K, hK⟩ := hconv
  have hq := check_unitsQuiet hdec.names hdec.hNames hlen hK hc
  have hansK := hans K hK
  have hliveK := hlive K hK
  let C := unitCert p K
  have hCb : C.bounds = unitBounds p K := rfl
  have hknown := unit_knownOK (C := C) hdec.names hq.main hroot hq.fns hCb rfl
  have hkinds : ∀ t, W2.copyTy p t = true → W2.md p t = false := by
    intro t ht
    cases t with
    | struct n =>
      simp only [W2.copyTy, bitcopy, Option.any_eq_true] at ht
      obtain ⟨sd, hsd, hcp⟩ := ht
      obtain ⟨h1, h2⟩ := hdec.kinds sd (List.mem_of_find?_eq_some hsd) hcp
      have hh : Check.heldAny p (Check.ownsOne p) (.struct n) = false :=
        W2.heldAny_struct_nil fun sd hsd => frag_fields hfR hsd
      simp [W2.md, isLinear, needsDrop, hsd, h1, h2, hh]
    | enum n => simp only [W2.md]; exact frag_enum_md hfR n
    | _ => simp_all [W2.copyTy, W2.md]
  -- each handler's body instance, read in the converged round
  have hpost : ∀ h ∈ p.handlers, ∃ sm, K.lookup (.handler h.name) = some sm ∧ ∃ b s,
      MeetOf { caps := Check.startBounds p h.caps } b ∧ StartOK p K s ∧ sm.bounds = b.caps ∧
      ∃ sm', HPost p C h b s sm' ∧ sm.handler = sm'.handler.map fun hi =>
        { hi with answer := (match hi.answer with | .open_ _ => .open_ b.answer | a => a),
                  resume := b.resume } := by
    intro h hh
    obtain ⟨sm, hl, b, hmb, s, hs0, hq0, hb, hhd⟩ := hq.handlers h hh
    have hbo := unit_meetOf hmb
    have hP := handler_qs (C := C) (hall C) (htail C) hside hs0.prog hs0.mute
      (find_name HandlerDecl.name hdec.hNames hh) hbo.1
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact (unit_boundOK_cap (hbo.2 i hi (by rw [← hbo.1]; exact hi))).2.1) hf
    exact ⟨sm, hl, b, s, hmb, hs0, hb, _, hP hq0, hhd⟩
  -- the certificate's invariant
  have hknownH : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (.handler h.name) = some sm ∧
      sm.handler = some hi ∧ sm.bounds.length = h.caps.length ∧
      ∀ cb ∈ h.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧
        (∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
        ∀ od ∈ W2.effOps p cb.1.effect, (cb.2.sig.kinds.lookup od.name).isSome = true := by
    intro h hh
    obtain ⟨sm, hl, b, s, hmb, -, hb, sm', ⟨-, hi', hsm', -, -, -⟩, hhd⟩ := hpost h hh
    have hbo := unit_meetOf hmb
    refine ⟨sm, _, hl, by rw [hhd, hsm']; rfl, by rw [hb]; exact hbo.1, fun cb hcb => ?_⟩
    rw [hb] at hcb
    obtain ⟨i, hi, hcbi⟩ := List.mem_iff_getElem.mp hcb
    simp only [List.length_zip] at hi
    have hi1 : i < h.caps.length := by omega
    have hi2 : i < b.caps.length := by omega
    have hcb' : cb = (h.caps[i], b.caps[i]) := by rw [← hcbi]; simp
    subst hcb'
    obtain ⟨he, hok, hops'⟩ := unit_boundOK_cap (hbo.2 i hi2 hi1)
    exact ⟨he, hops', fun od hod => hok od (by rw [he]; exact hod)⟩
  have hN0 : consultN p C = unitN p K := consultN_congr rfl rfl
  have hcert : CertOK p C K := by
    refine ⟨fun ce hce => ?_, fun h hh sm hi hsm hhi sigs hU hsle => ?_, hknownH, fun h hh => ?_,
      fun h hh sm hi hsm hhi k cl e hcl he hk t c hc => ?_, rfl, rfl, rfl⟩
    · obtain ⟨hd, hhd, sm, hi, hsm, hhi, -, -, hce'⟩ := mem_certPairs hce
      exact ⟨by rw [hce']; exact certEntry_retW4 _ _ _, hd, hhd, sm, hi, hsm, hhi, hce'⟩
    · obtain ⟨sm0, hi0, hl0, -, hlen0, -⟩ := hknownH h hh
      rw [hsm] at hl0; cases hl0
      exact certPairs_find hdec.hNames hh hsm hhi hU hU (hsle.1.trans hlen0) hsle
        (NarrowOK.refl _ _ hi sigs)
    · obtain ⟨-, -, -, -, -, -, -, sm', ⟨hconf, -⟩, -⟩ := hpost h hh
      exact hconf
    · obtain ⟨sm1, hl1, b, s, -, -, -, sm', ⟨-, hi', hsm', -, hat, -⟩, hhd⟩ := hpost h hh
      rw [hsm] at hl1; cases hl1
      rw [hhd, hsm'] at hhi
      simp only [Option.map_some, Option.some.injEq] at hhi
      subst hhi
      exact hat k cl e hcl he hk t c hc
  have hglob : ∀ s, StartOK p K s → Glob p C s := fun s hst =>
    ⟨by rw [hst.known]; exact hknown, hfR, hdW, ContSynS.of_w4 hdW (W4.contSyn_of_w3 hcs), by rw [hst.known]; exact hcert, hkinds, hdec.effs,
      by rw [hst.known]; exact hansK, hnames, hs, hops⟩
  -- what weir's runs say of the ops the units consult
  have hfinK : ∀ h ∈ p.handlers, ∀ sm hi, K.lookup (.handler h.name) = some sm → sm.handler = some hi →
      hi.facts.fin.isSome = true → h.finBody.isSome = true := by
    intro h hh sm hi hsm hhi hfs
    obtain ⟨sm1, hl1, b, -, s, -, -, -, hhd⟩ := hq.handlers h hh
    rw [hsm] at hl1; cases hl1
    rw [hhd] at hhi
    cases hr : ((Check.chkHandlerBody Check.fuel h b).run s).1.handler with
    | none => rw [hr] at hhi; cases hhi
    | some hi0 =>
      rw [hr] at hhi
      simp only [Option.map_some, Option.some.injEq] at hhi
      subst hhi
      exact handler_fin h b s hi0 hr hfs
  have hcovP : CovP p K := ⟨hfinK, hdec.effs, fun h hh sm hsm => by
    obtain ⟨sm0, -, hl0, -, -, hz⟩ := hknownH h hh
    rw [hsm] at hl0; cases hl0
    exact hz, fun fd hfd sm hsm cb hcb => by
    obtain ⟨sm0, hl0, -, -, -, hz⟩ := hknown.fns fd hfd
    rw [hsm] at hl0; cases hl0
    obtain ⟨h1, h2, h3⟩ := hz cb hcb
    exact ⟨h1, h3, fun od hod => h2 od (by rw [h1]; exact hod)⟩⟩
  have hFN : FnNarrow p C K := fnNarrow_of_known hknown
  have hhCov : HandlerCovers p K := by
    intro h hh sm hi hsm hhi
    obtain ⟨sm1, hl1, b, hmb, s, hs0, hq0, hb, hhd⟩ := hq.handlers h hh
    rw [hsm] at hl1; cases hl1
    have hbo := unit_meetOf hmb
    rw [hhd] at hhi
    cases hr : ((Check.chkHandlerBody Check.fuel h b).run s).1.handler with
    | none => rw [hr] at hhi; cases hhi
    | some hi0 =>
      rw [hr] at hhi
      simp only [Option.map_some, Option.some.injEq] at hhi
      subst hhi
      exact handler_cov hcovP hfR hdW hf hops hs hs0.prog hs0.mute hs0.known
        (find_name HandlerDecl.name hdec.hNames hh) hbo.1 (hdec.hCaps h hh) hq0 hi0 hr sm hb hsm
  -- the omission: a pair at narrowed signatures has the full pair's data
  have hPO : PairOm p C (consultN p C) (pausesK K) (· ∈ SigU p C) := by
    refine ⟨fnNS_of_known hknown, ?_⟩
    intro hn sigs sigs' ce hfc hl hk hkl hU' hN
    rw [hN0] at hN
    unfold W2.findCert at hfc
    have hce := List.mem_of_find?_eq_some hfc
    have hpc := List.find?_some hfc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    obtain ⟨hcn, hcs⟩ := hpc
    obtain ⟨hd, hhd, sm, hi, hsm, hhi, ⟨full, hfU, hfle, hnar⟩, hsU, hce'⟩ := mem_certPairs hce
    rw [hcs] at hnar hsU
    have hhn : hd.name = hn := by rw [← hcn, hce']; rfl
    subst hhn
    have hnar' : NarrowOK (unitN p K) hd.name hi sigs' full := hnar.drop hl hk
      (fun j s s' h1 h2 o k hp => hkl j s s' h1 h2 o k ⟨sm, hi, hsm, hhi, hp⟩) hN
    have hlen' : sigs'.length = hd.caps.length := by
      obtain ⟨sm0, hi0, hl0, -, hlen0, -⟩ := hknownH hd hhd
      rw [hsm] at hl0; cases hl0
      rw [hnar'.1, hfle.1, hlen0]
    have hfind := certPairs_find hdec.hNames hhd hsm hhi hU' hfU hlen' hfle hnar'
    refine ⟨certEntry hd sigs' hi, hfind, ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := certEntry_om (h := hd) (hi := hi) hl hk
    rw [hce', hcs]
    exact ⟨e1, e2, e3, e4, rfl, rfl, rfl⟩
  have hHU : ∀ h ∈ p.handlers, W2.handlerSig p h ∈ SigU p C := fun h hh =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hh))
  have hHF : ∀ h ∈ p.handlers, W2.finSig p h ∈ SigU p C := fun h hh =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hh)))
  have hkn : ∀ h ∈ p.handlers, ∃ sm hi, K.lookup (.handler h.name) = some sm ∧ sm.handler = some hi ∧
      sm.bounds.length = h.caps.length := fun h hh => by
    obtain ⟨sm, hi, a, b, c, -⟩ := hknownH h hh
    exact ⟨sm, hi, a, b, c⟩
  have hesc := unit_escAb hcert
  -- each function's body: at its full bounds by the simulation, at the certificate's by omission
  have hfnpost : ∀ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ FnPost p C fd sm := by
    intro fd hfd
    obtain ⟨sm, hl, hbody⟩ := hq.fns fd hfd
    obtain ⟨sm', hl', hsig, -, hlen', hzip⟩ := hknown.fns fd hfd
    rw [hl] at hl'; cases hl'
    obtain ⟨s, hst, hqt, hab, hpa⟩ := hbody.2.2
    have hok' : ∀ sg ∈ sm.bounds.map (·.sig), CapOK p sg := by
      intro sg hsg
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hsg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbm
      exact (hzip (fd.caps[i]'(by omega), sm.bounds[i])
        (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).2.1
    have hU : ∀ sg ∈ (sm.bounds.map (·.sig)).map toSig, sg ∈ SigU p C := by
      intro sg hsg
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(fd.name, sm.bounds.map fun b => toSig b.sig), ?_, by simpa using hsg⟩)))
      rw [hCb]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨fd, hfd, by simp [hl]⟩)
    have hQ := unit_fn_qs ((hall C) Check.fuel (Nat.le_refl _)).simB hfd hfR hdW hcs hf hs hfn hdec hcert
      hknown hansK hnames hops hU hok' hst (fn_claim hcovP hdW hf hs hfd)
    obtain ⟨hfull, i, uids, hcv, hpi⟩ := hQ hqt
    rw [List.map_map, ← unit_keepOf_congr hab] at hfull
    refine ⟨sm, hl, ?_⟩
    unfold FnPost; rw [hsig]
    exact fnPost_om hesc hPO hHU (fun sg hsg => List.mem_append_left _
      (List.mem_flatMap.mpr ⟨fd, hfd, by rw [hsig]; exact hsg⟩)) hhCov hFN hkn
      (List.nodup_append.mp (hdec.fnCaps fd hfd)).1
      (fn_cov (fun cb hcb => ⟨(hzip cb hcb).1, (hzip cb hcb).2.2⟩) hcv (hpa.trans hpi)) hfull
  have hgpost : ∀ sd ∈ p.structs, ∀ b, sd.drop = some b → GluePost p C b := by
    intro sd hsd b hbd
    have hdc : sd.dropCaps = [] := List.isEmpty_iff.mp (frag_dropCaps hfR hsd)
    obtain ⟨s, hst, hqt⟩ := hq.glue sd hsd b hbd hdc
    exact unit_glue_qs ((hall C) Check.fuel (Nat.le_refl _)).simB hsd hbd hfR hdW hcs hf hs hdec hcert
      hknown hansK hnames hops hst hqt
  -- every pair states its handler's permissive op results (`certResults`)
  have hresC : ∀ hd ∈ p.handlers, ∀ sigs, (∃ c ∈ C.handlers, c.handler = hd.name ∧ c.sigs = sigs) →
      (W2.findCert C hd.name sigs).map (·.results) = some (certResults hd) := by
    intro hd hhd sigs hm
    refine certResults_find (fun c hc hcn => ?_) hm
    obtain ⟨hd', hhd', _, _, -, -, -, -, hce'⟩ := mem_certPairs hc
    have hn' : hd'.name = hd.name := by rw [← hcn, hce']; rfl
    have e2 := find_name HandlerDecl.name hdec.hNames hhd'
    rw [hn', find_name HandlerDecl.name hdec.hNames hhd] at e2
    obtain rfl := Option.some.inj e2
    rw [hce']; rfl
  -- every pair checks: the full one from its handler's body instance, a narrowed one by omission
  have hok : ∀ ce ∈ C.handlers, W2.certOk p C ce = true := by
    intro ce hce
    obtain ⟨hd, hhd, sm, hi, hsm, hhi, ⟨full, hfU, hfle, hnar⟩, hU, hce'⟩ := mem_certPairs hce
    rw [← hN0] at hnar
    obtain ⟨sm1, hl1, b, s, -, hs0, hb, sm', ⟨hcon', hi', hsm', -, -, hc'⟩, hhd'⟩ := hpost hd hhd
    have e1 := hsm.symm.trans hl1
    simp only [Option.some.injEq] at e1
    subst e1
    have hhi0 := hhi
    rw [hhd', hsm'] at hhi
    simp only [Option.map_some, Option.some.injEq] at hhi
    have hfx : ∀ t, hi'.answer = .fixed t → t.hasErr = false ∧ t ≠ .never := by
      intro t ht
      have : hi.answer = .fixed t := by rw [← hhi]; simp [ht]
      exact ⟨hansK hd.name sm hsm hi hhi0 t this, hliveK hd.name sm hsm hi hhi0 t this⟩
    obtain ⟨-, hfin⟩ := hhCov hd hhd sm hi hsm hhi0
    have hfF : W2.findCert C hd.name full = some (certEntry hd full hi) :=
      hcert.find hd hhd sm hi hsm hhi0 full hfU hfle
    have hresF : ((W2.findCert C hd.name full).map (·.results)).getD [] = certResults hd := by
      rw [hfF]; rfl
    have h0 : W2.certOk p C (certEntry hd full hi) = true := by
      rw [← hhi]; erw [certEntry_adjust]
      have hopsF : ∀ od ∈ W2.effOps p hd.effect, (hd.clauses.find? (·.op == od.name)).isSome = true := by
        intro od hod
        cases hed : Check.effectDecl p hd.effect with
        | none =>
          unfold W2.effOps W2.findEffect at hod; unfold Check.effectDecl at hed; rw [hed] at hod
          simp at hod
        | some ed =>
          rw [wa_effOps hed] at hod
          obtain ⟨cl, hf, -⟩ := hcon' ed hed od hod
          rw [hf]; rfl
      exact hc' (hglob s hs0) hfx full hfU (by rw [← hb]; exact hfle)
        (fun fb hfb => finConv_of hesc hPO hHU (hHF hd hhd) hfU hopsF hhCov hFN hkn (hfin fb hfb).2
          (fragW3_fields hfr hhd) (hcert.pairLM hd.name full)) hresF
    have hfh : findHandler p (certEntry hd full hi).handler = some hd := find_name HandlerDecl.name hdec.hNames hhd
    have hdrop : ∀ (j : Nat) s s', full[j]? = some s → ce.sigs[j]? = some s' → NarrowSig s' s :=
      fun j s s' h1 h2 => (hnar.2 j s s' h1 h2).1
    obtain ⟨ew, ee, ef, ea⟩ := certEntry_om (h := hd) (hi := hi) hnar.1 hdrop
    have hndh := hdec.hCaps hd hhd
    rw [hce']
    have hresN := hresC hd hhd ce.sigs ⟨ce, hce, by rw [hce']; rfl, rfl⟩
    refine certOk_om (C := C) (U := (· ∈ SigU p C)) hdW
      hesc hPO hHU hHF hfh hndh rfl ew ee ef ea hnar.1 hdrop hU
      (hresN.trans (by show _ = (W2.findCert C hd.name full).map _; rw [hfF]; rfl))
      (hcert.pairLM hd.name ce.sigs) (hcert.pairLM hd.name full)
      (fun cl hclm hk => hops.cont_none hhd hclm hk)
      (fun cl hclm u hu hub => h_useOK hhd hndh hnar (clause_mem_bodies hclm) u hu hub)
      (fun cl hclm u hu hub => h_suseOK hndh hnar hfle
        (hhCov.body hhd hsm hhi0 (clause_mem_bodies hclm)) u hu hub)
      (fun fb hfb u hu hub => h_useOK hhd hndh hnar (fin_mem_bodies hfb) u hu hub)
      (fun fb hfb u hu hub => h_suseOK hndh hnar hfle
        (hhCov.body hhd hsm hhi0 (fin_mem_bodies hfb)) u hu hub) h0
  have hfnok : ∀ fd ∈ p.fns, W2.fnOk p C fd = true := by
    intro fd hfd
    obtain ⟨sm, hl, o, hchk, hty, hmd, hos, hself, hkeep⟩ := hfnpost fd hfd
    obtain ⟨sm', hl', hsig, hcalls, hlen', -⟩ := hknown.fns fd hfd
    rw [hl] at hl'; cases hl'
    have hfe : W2.fnCtxW p C fd = fnCtxW p fd (W2.fnSigs p C fd) := fnCtxW_eq hcert.loans hcert.modes
    -- R-Escape: the value borrows only the parameters' referents, which outlive the call
    have hreach : (o.ctx.reach (W2.tyOs o.ty o.os)).all
        (W2.fnOsOk ((C.borrows.lookup fd.name).getD [])) = true := by
      rw [List.all_eq_true]
      intro n hn
      rw [hos n (reachF_imm o.ctx _ (fun n hn => by rw [hos n hn]; trivial) n hn)]
      rfl
    have harr := unit_arr_chk hesc fd.body hchk
    have hnd : (fd.caps.map (·.name)).Nodup := (List.nodup_append.mp (hdec.fnCaps fd hfd)).1
    unfold W2.fnOk
    rw [hfe, hchk]
    simp only [hreach, Bool.and_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by rw [hsig, pauseB_length, hlen'], by rw [hcalls, narrowB_length, hlen']⟩, ⟨hty, hmd⟩,
      fun r hr => ?_⟩
    have hc := harr r hr
    rw [hsig] at hc
    rw [hcalls]
    exact unit_fnArrOk hnd hlen' hc (hself r hr) (hkeep r hr)
  have hglue : ∀ sd ∈ p.structs, W2.glueOk p C sd = true := by
    intro sd hsd
    unfold W2.glueOk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨frag_dropCaps hfR hsd, ?_⟩, ?_⟩
    · cases hcp : sd.copy
      · exact .inl rfl
      · obtain ⟨h1, h2⟩ := hdec.kinds sd hsd hcp
        exact .inr ⟨h1, by simp [h2]⟩
    · cases hbd : sd.drop with
      | none => rfl
      | some b =>
        obtain ⟨o, hchk, hty, harr⟩ := hgpost sd hsd b hbd
        simp [hchk, W2.Out.ab, harr]
        exact hty
  refine ⟨C, ?_⟩
  simp only [W2.check₂, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hfnok, hglue⟩, unit_mainOk hdec.names hq.main hroot hq.fns hCb⟩, hok⟩, hdec.enums⟩, hdec.variants⟩

/-- The refinement on W₂: `Frag` and `W3Side` hold there. -/
theorem check_refines_check₂_inW2 {p : Program} (hall : ∀ C, ∀ m ≤ Check.fuel, All p C m)
    (htail : ∀ C, ∀ m ≤ Check.fuel, TailB p C m) (hw : W2.inW2 p = true)
    (hc : check p = []) (hf : FuelOK p) (hs : SynOK p)
    (hconv : ∃ K, Converged p K) (hlen : (rootsOf p).length ≤ Check.maxInsts)
    (hans : AnswersOKAt p)
    (hlive : ∀ K, Converged p K → ∀ hn sm, K.lookup (Check.Inst.handler hn) = some sm →
      ∀ hi, sm.handler = some hi → ∀ t, hi.answer = .fixed t → t ≠ .never)
    (hfn : FnNames p) (hhn : HandlerSelf p) (hroot : RootStd p) : ∃ C, W2.check₂ p C = true :=
  check_refines_check₂ hall htail (.inl hw) (W3.w3Side_of_inW2 hw) hc hf hs hconv hlen hans hlive
    hfn hhn hroot

end KW.Refine
