/-
The `with` facts a quiet run gives at its site (`wa_site`): its handler and capability arguments,
R-Bound against the handler's bounds, the signature it binds, and its type (the site check
`goodK_with` reads them, BWSupGoodWith.lean).
-/
module

public import KW.Refine.SimWithFacts
public import KW.Refine.SimAllDefs

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem wa_hi_ok {s : St} {h : HandlerDecl} (ha : AnswersOK s.known) :
    ∀ u, (with_hi s h).answer = .fixed u → u.hasErr = false := by
  intro u hu
  unfold with_hi with_ifaceOf at hu
  split at hu
  · rename_i hs
    obtain ⟨sm, hsm⟩ := Option.isSome_iff_exists.mp hs
    rw [hsm] at hu
    simp only [Option.getD_some] at hu
    cases hh : sm.handler with
    | none => rw [hh] at hu; simp at hu
    | some hi => rw [hh] at hu; exact ha _ sm hsm hi hh u hu
  · simp at hu

theorem wa_glob {p : Program} {C : W2.Cert} {s t : St} (hg : Glob p C s) (hk : t.known = s.known) :
    Glob p C t :=
  { hg with known := by rw [hk]; exact hg.known, answers := by rw [hk]; exact hg.answers,
             cert := by rw [hk]; exact hg.cert }

theorem wa_lookup_mem : ∀ (xs : List (String × Kind)) (a : String) (k : Kind),
    xs.lookup a = some k → (a, k) ∈ xs
  | [], _, _, h => by simp at h
  | (b, v) :: xs, a, k, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; rename_i hab; simp at hab; subst hab; simp
    · exact List.mem_cons_of_mem _ (wa_lookup_mem xs a k h)

theorem wa_lookup_isSome (h : HandlerDecl) : ∀ (ops : List OpDecl) (o : OpDecl), o ∈ ops →
    ((ops.map (wa_kindOf h)).lookup o.name).isSome = true
  | [], _, h => by cases h
  | o' :: ops, o, hm => by
    simp only [List.map_cons, wa_kindOf, List.lookup]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm
      · simp at hne
      · exact wa_lookup_isSome h ops o hm

theorem wa_effOps {p : Program} {h : HandlerDecl} {ed : EffectDecl}
    (hed : Check.effectDecl p h.effect = some ed) : W2.effOps p h.effect = ed.ops := by
  unfold W2.effOps W2.findEffect; unfold Check.effectDecl at hed; rw [hed]; rfl

/-- The signature `handlerSig` gives a `with`'s capability is W₂'s, and conforms. -/
theorem wa_sig {p : Program} {h : HandlerDecl} {ed : EffectDecl} {sig : CapSig}
    (hed : Check.effectDecl p h.effect = some ed)
    (hse : sig.effect = h.effect) (hsk : sig.kinds = ed.ops.map (wa_kindOf h)) :
    CapOK p sig ∧ toSig sig = W2.handlerSig p h := by
  have hops := wa_effOps hed
  refine ⟨fun od hod => ?_, ?_⟩
  · rw [hse, hops] at hod; rw [hsk]; exact wa_lookup_isSome h ed.ops od hod
  · cases sig; simp only at hse hsk
    simp only [toSig, W2.handlerSig, hse, hsk, hops]; rfl

theorem wa_nodup_eq {α β : Type} (f : α → β) {a b : α} :
    ∀ {l : List α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, ha, _, _ => by cases ha
  | x :: l, hn, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · rw [ea, eb]
    · subst ea; exact absurd (he ▸ List.mem_map_of_mem hb') hn.1
    · subst eb; exact absurd (he.symm ▸ List.mem_map_of_mem ha') hn.1
    · exact wa_nodup_eq f hn.2 ha' hb' he

theorem wa_kind {p : Program} {h : HandlerDecl} {ed : EffectDecl}
    (hed : Check.effectDecl p h.effect = some ed) (hnd : (h.clauses.map (·.op)).Nodup)
    (hcon : ∀ o ∈ ed.ops, ∃ cl, h.clauses.find? (·.op == o.name) = some cl ∧
      Check.kindConforms o.kind cl.kind = true) :
    ∀ cl ∈ h.clauses, ∀ od, W2.findOp p h.effect cl.op = some od → W2.kindLe od.kind cl.kind = true := by
  intro cl hcl od hod
  unfold W2.findOp W2.findEffect at hod; unfold Check.effectDecl at hed; rw [hed] at hod
  simp only [Option.bind_some] at hod
  have hom := List.mem_of_find?_eq_some hod
  have hname : od.name = cl.op := by have := List.find?_some hod; simpa using this
  obtain ⟨cl', hf, hk⟩ := hcon od hom
  have hcl' := List.mem_of_find?_eq_some hf
  have hop' : cl'.op = od.name := by have := List.find?_some hf; simpa using this
  have e : cl' = cl := wa_nodup_eq _ hnd hcl' hcl (by rw [hop', hname])
  subst e; exact hk

theorem wa_syn_cl {p : Program} {h : HandlerDecl} {cl : Clause} (hs : SynOK p) (hh : h ∈ p.handlers)
    (hc : cl ∈ h.clauses) : synOK cl.body = true :=
  hs _ (by
    unfold unitBodies
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_append_left _ (List.mem_map.mpr ⟨cl, hc, rfl⟩)⟩))

theorem wa_syn_fin {p : Program} {h : HandlerDecl} {fb : Expr} (hs : SynOK p) (hh : h ∈ p.handlers)
    (hfb : h.finBody = some fb) : synOK fb = true :=
  hs _ (by
    unfold unitBodies
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, hh, List.mem_append_right _ (by simp [hfb])⟩))

section
variable {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St} {i : Check.Info}
  {s' : St}

theorem wa_bindTy3 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (hb : BindTy s) : BindTy tr.s3 := by
  intro id hid
  rw [with_locIds3 tr] at hid
  have := hb id hid
  have hsz := hw.bindSz id hid
  obtain ⟨l0, hl⟩ : ∃ l0, s.ctx.locals[id]? = some l0 := ⟨_, Array.getElem?_eq_getElem hsz⟩
  have hl' := with_locals3 tr id l0 hl
  simp only [Array.getD_eq_getD_getElem?, hl, hl', Option.getD_some] at this ⊢
  exact this

theorem wa_find3 (tr : WithTr m l c hn caps body s i s') (x : String) :
    ((binds tr.s3.ctx).find? (·.1 == x)).map (·.2) =
      if c = x then some (.cap tr.info) else ((binds s.ctx).find? (·.1 == x)).map (·.2) := by
  rw [with_binds3 tr]
  by_cases e : c = x
  · subst e; simp
  · have : (c == x) = false := by simpa using e
    simp only [List.find?_cons, this, if_neg e]

theorem wa_capScope3 {p : Program} {sc : W2.Scope} (tr : WithTr m l c hn caps body s i s')
    (hc : CapScope p s sc) (_hsig : toSig tr.info.sig = W2.handlerSig p tr.h) (hok : CapOK p tr.info.sig) :
    CapScope p tr.s3 ((c, some (W2.handlerSig p tr.h)) :: sc) := by
  intro x hx
  rw [wa_find3 tr x]
  by_cases e : c = x
  · subst e; simp [List.lookup, hok]
  · have hxc : (x == c) = false := by simpa using fun h => e h.symm
    simp only [if_neg e, List.lookup, hxc]
    exact hc x hx

/-- The signature a `with` binds (checked muted): its handler's clause kinds, which conform since
the handler's body instance checked them (`CertOK.sigs`). -/
theorem wa_sigOf {p : Program} {C : W2.Cert} {K : List (Check.Inst × Check.Summary)}
    (tr : WithTr m l c hn caps body s i s') (hp : s.prog = p)
    (hc : CertOK p C K) (hmem : tr.h ∈ p.handlers) :
    toSig tr.info.sig = W2.handlerSig p tr.h ∧ CapOK p tr.info.sig := by
  have hed : Check.effectDecl p tr.h.effect = some tr.ed := hp ▸ tr.edecl
  have hcl : ∀ o ∈ tr.ed.ops, (tr.h.clauses.find? (·.op == o.name)).isSome = true := by
    intro o ho
    obtain ⟨cl, hf, -⟩ := hc.sigs tr.h hmem tr.ed hed o ho
    rw [hf]; rfl
  have hv := wa_handlerSig_val (h := tr.h) (ed := tr.ed) (inst := tr.inst)
    { tr.sS with mute := tr.sS.mute + 1 } hcl
  unfold WP at hv
  rw [← tr.sigRun.2] at hv
  obtain ⟨hse, hsk⟩ := hv
  obtain ⟨hok, hsig⟩ := wa_sig hed hse hsk
  obtain ⟨_, hb⟩ := tr.info_.1
  rw [hb]; exact ⟨hsig, hok⟩

end

/-- What a quiet `with` run establishes at its site: its handler and capability arguments, R-Bound
against the handler's bounds as known, the signature it binds, and its type. -/
structure WSite (p : Program) {m l : Nat} {c hn : String} {cs : List String}
    {body : Expr} {s : St} {i : Check.Info} {s' : St} (tr : WithTr m l c hn cs body s i s') : Prop where
  find : findHandler p hn = some tr.h
  mem : tr.h ∈ p.handlers
  name : tr.h.name = hn
  len : tr.inst.length = cs.length
  bnd : ∀ x ci, (x, ci) ∈ cs.zip tr.inst → ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci)
  hlen : tr.h.caps.length = tr.inst.length
  self : ∀ x ∈ cs, x ≠ "self"
  effs : ∀ cp ci, (cp, ci) ∈ tr.h.caps.zip tr.inst → cp.effect = ci.sig.effect
  viol : ∀ x ∈ (tr.h.caps.zip tr.inst).zip (with_ifaceOf s tr.h).bounds, x.2.violations x.1.2.sig true = []
  sig : toSig tr.info.sig = W2.handlerSig p tr.h
  ok : CapOK p tr.info.sig
  wt : tr.withTy.hasErr = false
  wtE : tr.bi.ty ≠ .never → tr.bi.ty ≠ .fresh → tr.withTy = tr.bi.ty
  fixed : ∀ a, (with_hi s tr.h).answer = .fixed (CTy.of a) → W4.tyW4 a = true →
    tr.withTy = CTy.of a ∧ (tr.bi.ty ≠ .never → tr.bi.ty = CTy.of a)

set_option maxHeartbeats 4000000 in
/-- The site facts of a quiet run of `chkWith` past its silent exits. -/
theorem wa_site {p : Program} {C : W2.Cert} {m l : Nat} {c hn : String} {cs : List String}
    {body : Expr} {s : St} {i : Check.Info} {s' : St} {sc : W2.Scope}
    (hB : GoodAt p C (Check.chkBlock m) body) (hbody : codeS1 body = true)
    (hse : synOK (.with_ l c hn cs [] body) = true) (hgs : GSyn s (.with_ l c hn cs [] body))
    (hw : WInv p s) (hg : Glob p C s)
    (hcsc : CapScope p s sc) (hbt : BindTy s)
    (tr : WithTr m l c hn cs body s i s') : WSite p tr := by
  have hp := hw.prog
  have hself : ∀ x ∈ cs, x ≠ "self" := by
    intro x hx
    simp only [synOK, Bool.and_eq_true, List.all_eq_true] at hse
    simpa using hse.2 x hx
  have hdecl : Check.handlerDecl p hn = some tr.h := hp ▸ tr.hdecl
  have hfind : findHandler p hn = some tr.h := hdecl
  have hmem : tr.h ∈ p.handlers := List.mem_of_find?_eq_some hdecl
  have hname : tr.h.name = hn := by have := List.find?_some hdecl; simpa using this
  -- the capability arguments
  have r1 := call_qs_resolveCaps (names := cs) (l := l) hw.mute
  unfold QS at r1; rw [tr.resolve.1] at r1
  obtain ⟨hsR, got, hgot, hlen1, hbnd⟩ := r1 tr.resolve.2
  have e1 := Option.some.inj hgot; subst e1
  have hsR' : tr.sR = s := hsR
  have hm1 : tr.sR.mute = 0 := by rw [hsR']; exact hw.mute
  have r2 := call_qs_matchCapParams (ps := tr.h.caps) (got := tr.inst) (l := l) hm1
  unfold QS at r2; rw [tr.match_.1] at r2
  obtain ⟨hsM, -, hlen2, heffs⟩ := r2 tr.match_.2
  -- R-Bound
  obtain ⟨w, sH, hSH, hsup, hqH⟩ := tr.supply
  have hsM' : tr.sM = tr.sR := hsM
  have hmH : sH.mute = 0 := by rw [hSH.keeps.mute, hsM']; exact hm1
  have r3 := call_qs_supplyCheck (w := w) (ps := tr.h.caps) (got := tr.inst)
    (bs := (with_ifaceOf s tr.h).bounds) (l := l) hmH
  unfold QS at r3; rw [hsup] at r3
  obtain ⟨-, hviol⟩ := r3 hqH
  -- the signature the `with` binds
  obtain ⟨hsig, hok⟩ := wa_sigOf tr hp hg.cert hmem
  -- the body
  have hsynb : synOK body = true := by
    revert hse; simp only [synOK, synOKL]; cases synOK body <;> simp
  have hw3 := with_winv3 tr hw
  have hg3 : Glob p C tr.s3 := wa_glob hg tr.keeps3.known
  have hb := hB tr.s3 _ hbody hsynb hw3 (with_gsyn3 tr hgs) hg3 (wa_capScope3 tr hcsc hsig hok)
    (wa_bindTy3 tr hw hbt)
  unfold QS at hb; rw [tr.body_.1] at hb
  have hbty := hb tr.body_.2
  -- the value
  have hk34 : Keeps tr.s3 tr.s4 := by
    have := (fr_chk m).2.2.1 body tr.s3; rw [tr.body_.1] at this; exact this
  have h46 : Keeps tr.s4 tr.s6 := by
    rcases tr.merge with ⟨_, h⟩ | ⟨fa, j, _, _, h⟩ <;> rw [h] <;>
      exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
  have hmA : tr.sA.mute = 0 := by
    rw [tr.ans.1.keeps.mute, h46.mute, hk34.mute, tr.keeps3.mute]; exact hw.mute
  have r4 := wa_qs_answerCheck (hi := with_hi s tr.h) (hn := hn) (l := l) hmA hbty (wa_hi_ok hg.answers)
  unfold QS at r4; rw [tr.ans.2.1] at r4
  obtain ⟨hwt, hwtE⟩ := r4 tr.ans.2.2
  refine ⟨hfind, hmem, hname, hlen1, hbnd, hlen2, hself, heffs, hviol, hsig, hok, hwt, hwtE,
    fun a hu ha => ?_⟩
  have r5 := wa_qs_answerFixed (hn := hn) (l := l) hu ha hmA hbty
  unfold QS at r5; rw [tr.ans.2.1] at r5
  exact r5 tr.ans.2.2


end KW.Refine
