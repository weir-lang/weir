/-
`finally` in its handler's body instance (R-finally): weir's check of it realises `W2.chk` of it in
`finCtxH` (its own capability at the handler's signature, as weir binds it) at signatures narrower
than Δ_inst's, with no abort to its own `with`, each abort point through a capability of Δ_inst
with a cause that holds at its signature; `FinConv` carries that over to `W2.finCtxW`.
-/
module

public import KW.Refine.SimWithFinInv
public import KW.Refine.SimWithFinArr
public import KW.Refine.SimAllDefs
public import KW.Refine.UnitsArr
public import KW.Refine.SimCallSpecs

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

theorem fin_wp_of_qs {α} {m : Check.M α} {s : St} {P : α → St → Prop} (h : QS m s P) :
    WP m s fun a s' => Quiet s s' → P a s' := h

theorem fin_qs_modifyHanded {β : Type} {g : List Check.Handed → List Check.Handed} {k : Unit → Check.M β}
    {s1 st : St} {P : β → St → Prop} (hk : ∀ a, Fr (k a)) (hg : HLG s1 st)
    (h : ∀ st', HLG s1 st' → QS (k ()) st' P) :
    QS (modify (fun s : St => { s with handed := g s.handed }) >>= k) st P := by
  refine qs_bind' (by fr_tac) hk (qs_modify fun _ _ => h _ ?_)
  exact ⟨hg.1.trans ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩,
    rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩, hg.2⟩

theorem fin_qs_getFlow_bind {β : Type} {f : Flow → Check.M β} {s : St} {P : β → St → Prop}
    (h : QS (f s.flow) s P) : QS (Check.getFlow >>= f) s P := h

theorem fin_qs_restore_pure {β : Type} {v : Check.Saved} {b : β} {s : St} {P : β → St → Prop}
    (h : P b { s with ctx := v.ctx, flow := v.flow, aborted := v.aborted }) :
    QS (Check.restoreUnit v >>= fun _ => pure b) s P := fun _ => h

theorem fin_zip_nodup {names : List String} {is : List CapInfo} (hnd : names.Nodup)
    {q : String × CapInfo} (hq : q ∈ names.zip is) {j : Nat} (hj : names[j]? = some q.1) :
    is[j]? = some q.2 := by
  obtain ⟨i', hi', he⟩ := List.getElem_of_mem hq
  rw [List.getElem_zip] at he
  have hi1 : i' < names.length := by simp at hi'; omega
  have hi2 : i' < is.length := by simp at hi'; omega
  have hjl : j < names.length := (List.getElem?_eq_some_iff.mp hj).1
  have hnj : names[j] = q.1 := (List.getElem?_eq_some_iff.mp hj).2
  have : i' = j := hnd.eq_of_getElem_eq hi1 hjl (by rw [hnj, ← he])
  subst this
  rw [List.getElem?_eq_getElem hi2, ← he]

/-- A capability found past entries that bind another name or no capability is found in the rest
(by `capSig`, decision 2483). -/
theorem fin_capSig_append {A B : W2.Ctx} {x : String} {s : W2.Sig}
    (hA : ∀ e ∈ A, e.1 ≠ x ∨ capSig (some e.2) = none) (h : capSig ((A ++ B).find x) = some s) :
    capSig (B.find x) = some s := by
  induction A with
  | nil => simpa using h
  | cons a A ih =>
    obtain ⟨y, e⟩ := a
    simp only [List.cons_append, W2.Ctx.find] at h
    split at h
    · rename_i hy
      rcases hA (y, e) List.mem_cons_self with hne | hn
      · exact absurd (by simpa using hy) hne
      · simp only at hn; rw [hn] at h; cases h
    · exact ih (fun e he => hA e (List.mem_cons_of_mem _ he)) h

/-- The W₂ signature `finally`'s context binds Δ_inst capability `j`'s name at (names distinct,
the name not `finally`'s own; by `capSig`, decision 2483). -/
theorem fin_finCtx_sig {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    {x : String} {sg : W2.Sig} {j : Nat} {cp : CapParam} (hnd : (h.caps.map (·.name)).Nodup)
    (hfx : capSig (W2.Ctx.find (finCtxH p C h sigs) x) = some sg) (hfc : h.finallyCap ≠ some x)
    (hc : h.caps[j]? = some cp) (hn : cp.name = x) (hj : j < sigs.length) : sigs[j]? = some sg := by
  have h1 : (W2.capsCtx h.caps sigs).find x = some (.cap sg) := by
    refine unit_capsCtx_cap ?_
    rw [← capSig_capsCtxE p]
    refine fin_capSig_append (A := (h.finallyCap.map fun c =>
      (c, finOwnE p h ((W2.findCert C h.name sigs).map (·.results)) (W2.handlerSig p h))).toList ++
      [("self", W2.selfE p h true)]) ?_ hfx
    intro e he
    simp only [List.mem_append, List.mem_singleton, Option.mem_toList, Option.map_eq_some_iff] at he
    rcases he with ⟨c, hc', rfl⟩ | rfl
    · left; intro e'; exact hfc (by rw [hc']; simp only at e'; rw [e'])
    · right; rcases selfE_true_cases p h with e | ⟨fs, e⟩ <;> simp only [e] <;> rfl
  have h2 := unit_find_capsCtx hnd hc (List.getElem?_eq_getElem hj)
  rw [hn, h1] at h2
  cases h2
  exact List.getElem?_eq_getElem hj

/-- `FieldsRel` reads the field locals and their ownership only. -/
theorem fin_fieldsRel_mono {p : Program} {s s' : St} {f f' : Flow} {hn : String}
    (hl : ∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → s'.ctx.locals[id]? = some l)
    (hf : ∀ id, id < s.ctx.locals.size → f'.get id = f.get id) :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s f hn fs ws →
      FieldsRel p s' f' hn fs ws
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨e, ⟨t, l, h1, h2, h3, h4, h5, h6, h7⟩, r⟩ => by
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp h4
    exact ⟨e, ⟨t, l, h1, h2, h3, hl _ _ h4, h5, h6, by rw [hf _ hlt]; exact h7⟩,
      fin_fieldsRel_mono hl hf r⟩

theorem fin_fieldsRel_snoc {p : Program} {s : St} {f : Flow} {hn : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)} {a : String × Bool} {w : String × Nat},
      FieldsRel p s f hn fs ws → a.1 = w.1 → FieldLoc p s f hn a.1 a.2 w.2 →
      FieldsRel p s f hn (fs ++ [a]) (ws ++ [w])
  | [], [], _, _, _, h1, h2 => ⟨h1, h2, trivial⟩
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, _, _, ⟨e, l, r⟩, h1, h2 => ⟨e, l, fin_fieldsRel_snoc r h1 h2⟩

theorem fin_fieldsRel_lt {p : Program} {s : St} {f : Flow} {hn : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s f hn fs ws →
      ∀ x id, (x, id) ∈ ws → id < s.ctx.locals.size
  | [], [], _, _, _, h => nomatch h
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, _ :: _, ⟨_, ⟨_, _, _, _, _, h4, _⟩, r⟩, x, id, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Array.getElem?_eq_some_iff.mp h4).1
    · exact fin_fieldsRel_lt r x id hm

/-- In a list with distinct names, a member is found by its name. -/
theorem fin_find_nodup {α : Type} (nm : α → String) :
    ∀ {l : List α} {a : α}, (l.map nm).Nodup → a ∈ l → l.find? (fun q => nm q == nm a) = some a
  | b :: l, a, hn, ha => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have hne : nm b ≠ nm a := fun e => hn.1 (e ▸ List.mem_map_of_mem ha)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact fin_find_nodup nm hn.2 ha

theorem fin_qs_local {i : Nat} {s : St} {P : Local → St → Prop}
    (h : P (s.ctx.locals.getD i default) s) : QS (Check.local_ i) s P := fun _ => h

theorem fin_qs_owes {l : Local} {s : St} {P : Bool → St → Prop}
    (h : P (Check.mustDestroy s.prog l.ty) s) : QS (Check.owes l) s P := fun _ => h

set_option maxHeartbeats 1000000 in
theorem fin_site {p : Program} {C : W2.Cert} {m : Nat} {t : St} {h : HandlerDecl} {fb : Expr}
    {inst : List CapInfo} {info : CapInfo} {withTy : CTy} {rE : Check.Eff} {sigs : List W2.Sig}
    (hall : All p C m) (hg : Glob p C t) (hp : t.prog = p) (hm : t.mute = 0)
    (hdecl : Check.handlerDecl p h.name = some h) (hfb : h.finBody = some fb)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ t.ctx.level) (hinfo : info.level = t.ctx.level)
    (hisig : toSig info.sig = W2.handlerSig p h) (hiok : CapOK p info.sig)
    (hconv : FinConv p C h fb sigs)
    (hfuel : 3 * wd fb + 1 < m) (hsyn : synOK fb = true)
    (hlv : Check.OUTER ≤ t.ctx.level) (hesc : ∀ ci ∈ inst, ci.escapes = [])
    (hiesc : info.escapes = []) :
    QS (Check.chkFinally (m + 1) h fb info ((h.caps.map (fun c : CapParam => c.name)).zip inst) withTy rE) t
      fun r _ => ∃ o, W2.chk p C (W2.finCtxW p C h sigs) fb = some o ∧
        (o.ty = .never ∨ W2.md p o.ty = false) ∧
        (∀ a ∈ o.arr, a.cap ≠ "self" ∧ a.val = .never ∧ h.finallyCap ≠ some a.cap ∧
          (∃ (j : Nat) (x : CapParam), h.caps[j]? = some x ∧ x.name = a.cap) ∧
          ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
            ∃ ci sg, inst[j]? = some ci ∧ sigs[j]? = some sg ∧
              ∃ O, (∀ op ∈ a.ops, op ∈ O) ∧ CauseOps r.1 ci sg O) := by
  have hh : h ∈ p.handlers := by
    unfold Check.handlerDecl at hdecl; exact List.mem_of_find?_eq_some hdecl
  have hfbw : codeS1 fb = true := hg.decl.finBody h hh fb hfb
  have hmw := hg.decl.mutFree h hh
  have hum : Check.usesMut t.prog = false := hp ▸ usesMut_false hg.frag hg.decl
  simp only [Check.chkFinally]
  apply wp_qs; apply wp_prog; apply wp_save; apply fin_wp_of_qs
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_and (fin_qs_enterHL _ _ _ _ _ t)
    (qs_and (qs_and (fin_qs_enterHL_kb _ _ _ _ _ t) (fin_qs_enterHL_ng _ _ _ _ _ t))
      (fin_qs_enterHL_hdr _ _ _ _ _ t)))
    fun _ s1 ⟨H, ⟨⟨hkb1, hln1, hvn1⟩, ng1⟩, hy1⟩ _ _ => ?_)
  obtain ⟨hk1, hl1, hc1, hw1, hg1, hp1, ha1, hd1, hz1, hf1, ho1, hmf1, -, sc, hsc1, hr1⟩ := H
  -- the own capability, `resume`'s type, the re-entry fields; no `mut` field (`DeclW3.mutFree`)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  unfold Check.modifyCtx
  refine qs_modify fun _ _ => ?_
  generalize hs2 : ({ s1 with ctx := _ } : St) = s2
  have g2 : HLG s1 s2 := by
    subst hs2
    exact HLG.ctx ⟨UnitGrow.refl s1, rfl⟩ _ rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [ho1]; exact hmw) rfl rfl rfl
  have oc2 : s2.ctx.ownCap = some info.uid := by subst hs2; rfl
  have re2 : s2.ctx.reentry = h.clauses.flatMap fun cl => Check.selfFieldsOf cl.body := by
    subst hs2; rfl
  -- `self`'s field locals, one per non-copy field, owned (`FieldsRel`)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn h.fields
    (fun done b st => HLG s1 st ∧ st.ctx.ownCap = s2.ctx.ownCap ∧ st.ctx.reentry = s2.ctx.reentry ∧
      FieldsRel p st st.flow h.name ((done.filter fun q => !W2.copyTy p q.ty).map
        fun q => (q.name, true)) b) (fun _ _ => by split <;> fr_tac) ?_
    h.fields [] rfl [] s2 ⟨g2, rfl, rfl, trivial⟩) fun fs s3 h3 _ _ => ?_)
  · intro done a _ b st hL ⟨hg', ho', hre', hF⟩
    have ha : a ∈ h.fields := by rw [← hL]; simp
    have hcp := copy_of p a.ty (.inl (fragR_fields hg.frag hh a ha))
    split
    · rename_i hc
      have hcf : W2.copyTy p a.ty = false := by
        rw [hcp]; first | simpa using hc | (rw [← hp]; simpa using hc)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      refine qs_pure ⟨_, rfl, hg'.push _ _ _, ho', hre', ?_⟩
      rw [List.filter_append, List.map_append]
      simp only [List.filter_cons, List.filter_nil, hcf, Bool.not_false, ↓reduceIte, List.map_cons,
        List.map_nil]
      refine fin_fieldsRel_snoc (fin_fieldsRel_mono (fun id l hl => ?_) (fun id hid => ?_) hF) rfl ?_
      · simp only [unitPush, Array.getElem?_push]
        rw [ite_eq_right (by have := (Array.getElem?_eq_some_iff.mp hl).1; omega)]; exact hl
      · simp only [unitPush, Flow.get_setOrig, Flow.get_set, ite_eq_right (Nat.ne_of_lt hid)]
      · refine ⟨a.ty, ⟨a.name, .selfField, CTy.of a.ty, t.ctx.level + 1, h.line⟩, ?_, hcf,
          hg.decl.fieldsMd h hh a ha, by simp [unitPush], rfl, rfl, ?_⟩
        · show W2.fieldTy p h.name a.name = some a.ty
          simp only [W2.fieldTy, show findHandler p h.name = some h from hdecl, Option.bind_some,
            fin_find_nodup (·.name) (hg.decl.fieldsNd h hh) ha, Option.map_some]
        · simp only [unitPush, Flow.get_setOrig, Flow.get_set]
          exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · rename_i hc
      have hct : W2.copyTy p a.ty = true := by
        rw [hcp]; first | simpa using hc | (rw [← hp]; simpa using hc)
      refine qs_pure ⟨_, rfl, hg', ho', hre', ?_⟩
      rw [List.filter_append, List.map_append]
      simpa [hct] using hF
  obtain ⟨g3, oc3, re3, hF3⟩ := h3
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  refine qs_modify fun _ _ => ?_
  have g3' := g3.map (fun c => { c with selfFields := some fs })
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) g3.1.selfDeps g3.1.instStates
    g3.1.selfState g3.1.answer (hsty := g3.1.selfTy) (hsfl := rfl)
  -- `self`'s fields received in `*self`: nothing without `&mut` (`receiveSelf_free`)
  simp -zeta only [Check.receiveSelf_free hum, pure_bind]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  generalize hs4 : ({ ({ s3 with ctx := _ } : St) with handed := _ } : St) = s4
  have g4 : HLG { s1 with ctx := { s1.ctx with selfFields := some fs } } s4 := by
    subst hs4
    exact ⟨g3'.1.trans ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩,
      rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
      fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩, g3'.2⟩
  have oc4 : s4.ctx.ownCap = some info.uid := by subst hs4; exact oc3.trans oc2
  have sf4 : s4.ctx.selfFields = some fs := by subst hs4; rfl
  have re4 : s4.ctx.reentry = h.clauses.flatMap fun cl => Check.selfFieldsOf cl.body := by
    subst hs4; exact re3.trans re2
  have hF4 : FieldsRel p s4 s4.flow h.name ((h.fields.filter fun q => !W2.copyTy p q.ty).map
      fun q => (q.name, true)) fs := by
    subst hs4; refine fin_fieldsRel_mono (s := s3) (f := s3.flow) ?_ ?_ hF3
    · exact fun _ _ h => h
    · exact fun _ _ => rfl
  have sc4 := g4.2
  have g4 := g4.1
  have hinv := fin_inv (s := s4) (cl := ⟨h.shared, Check.BELOW_OUTER, .tail, withTy, h.fields, h.mutFields⟩) hg hp hm hh
    hsigs hU hlen hci hinfo hisig hiok (by intro e; cases e) (by simp only [Check.BELOW_OUTER, Check.OUTER] at hlv ⊢; omega)
    (hk1.trans ((keeps_triv rfl rfl rfl rfl rfl rfl rfl :
      Keeps s1 { s1 with ctx := { s1.ctx with selfFields := some fs } }).trans g4.keeps)) (g4.level.trans hl1) (g4.clause.trans hc1) (g4.withs.trans hw1)
    (g4.guards.trans hg1) (g4.pending.trans hp1) (g4.aborted.trans ha1) (g4.dead.trans hd1)
    (g4.flowSz hz1) (sc4.trans hsc1) (g4.frame.trans hf1) (g4.ownWrites.trans ho1)
    (g4.mutFree p (MutFree.of_ctx (hmf1 p (usesMut_false hg.frag hg.decl)))) (g4.keepBlock.trans hkb1)
    (g4.loans.trans hln1) (g4.variants.trans hvn1)
    (fun j hj hk => if h : j < s1.ctx.locals.size then
      ng1 j h ((congrArg (·.kind) (g4.locals.getD h)).symm.trans hk)
      else g4.newK j (Nat.not_lt.mp h) hj hk) oc4
    hlv hr1 hesc hiesc (g4.selfTy.trans hy1.1) rfl
    (fun hn own e => by
      simp only [W2.selfE] at e
      split at e
      · cases e
      cases e
      refine ⟨g4.selfTy.trans hy1.1, ⟨h, _, hdecl, g4.clause.trans hc1, rfl⟩, fs, sf4, ?_, hF4, ?_, ?_⟩
      · rw [re4, show findHandler p h.name = some h from hdecl]; rfl
      · rw [List.map_map]
        exact (hg.decl.fieldsNd h hh).sublist (List.Sublist.map _ List.filter_sublist)
      · intro x ty hx hc
        simp only [W2.fieldTy, show findHandler p h.name = some h from hdecl, Option.bind_some,
          Option.map_eq_some_iff] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        have hqn : q.name = x := by simpa using List.find?_some hq
        simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_def]
        exact ⟨q, ⟨List.mem_of_find?_eq_some hq, by simp [hc]⟩, hqn⟩)
    (fun ws hw x id hx => by rw [sf4] at hw; cases hw; exact fin_fieldsRel_lt hF4 x id hx)
  have hnot : ∀ y e, (y, e) ∈ finCtxH p C h sigs →
      (∀ t, e ≠ .held t) ∧ (∀ t o, e ≠ .loc t o) ∧ ∀ r, e ≠ .ref r := by
    intro y e hy
    simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
      Option.map_eq_some_iff] at hy
    rcases hy with (⟨c, -, he⟩ | he) | hy
    · simp only [Prod.mk.injEq] at he; rw [← he.2]
      unfold finOwnE; split <;>
        exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
    · simp only [Prod.mk.injEq] at he; rw [he.2]
      rcases selfE_true_cases p h with e | ⟨fs', e⟩ <;> rw [e] <;>
        exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
    · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
      rw [(Prod.mk.inj he).2]
      exact ⟨fun t => (capE_ne p s).2.1 t, fun t o => (capE_ne p s).1 t o, (capE_ne p s).2.2.1⟩
  have hvis : Vis (finCtxH p C h sigs) ((finCtxH p C h sigs).map fun _ => false) fb := by
    intro x _
    refine ⟨unit_maskOf_false _ x, fun u e => ?_, fun T kd o e => ?_, fun _ r e => ?_⟩
    · obtain ⟨y, hy⟩ := unit_find_mem_ctx e
      exact (hnot _ _ hy).1 u rfl
    · obtain ⟨y, hy⟩ := unit_find_mem_ctx e
      exact (hnot _ _ hy).2.1 _ o rfl
    · obtain ⟨y, hy⟩ := unit_find_mem_ctx e
      exact absurd rfl ((hnot _ _ hy).2.2 r)
  have himm : ImmCtx (finCtxH p C h sigs) := by
    intro e he
    simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
      Option.map_eq_some_iff] at he
    rcases he with (⟨c, -, rfl⟩ | rfl) | he
    · unfold finOwnE; split
      · exact .inr (.inr (.inl ⟨_, rfl⟩))
      · exact .inl rfl
    · rcases selfE_true_cases p h with e | ⟨fs', e⟩ <;> simp only [e]
      · exact .inl rfl
      · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
    · exact capsCtxE_imm p h.caps sigs e he
  have hsim := hall.simB fb (by omega) s4 _ _ _ hfbw hsyn
    (Soundness.frag_fin_argsIn hg.frag.frag hh hfb) hvis
    (asgOK_owned (fun y hy t => (hnot y.1 y.2 hy).2.1 t false) fun y r hy => by
      simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
        Option.map_eq_some_iff] at hy
      rcases hy with (⟨c, -, he⟩ | he) | hy
      · have he2 := (Prod.mk.inj he).2
        unfold finOwnE at he2; split at he2 <;> cases he2
      · have := (Prod.mk.inj he).2
        rcases selfE_true_cases p h with e | ⟨fs', e⟩ <;> rw [e] at this <;> cases this
      · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
        exact absurd (Prod.mk.inj he).2.symm ((capE_ne p s).2.2.1 r))
    ⟨MaskCl.of_false fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl,
      fun _ => ⟨hg.decl.finFree h hh fb hfb, himm⟩, fun hg' => absurd (g4.guards.trans hg1) hg', fun hG y hn fs' hy => by
      simp only [finCtxH, List.mem_append, List.mem_singleton, Option.mem_toList,
        Option.map_eq_some_iff] at hy
      rcases hy with (⟨c, -, he⟩ | he) | hy
      · have he2 := (Prod.mk.inj he).2
        unfold finOwnE at he2; split at he2 <;> cases he2
      · have := (Prod.mk.inj he).2
        rcases selfE_true_cases p h with e | ⟨fs'', e⟩
        · rw [e] at this; cases this
        · have hne : h.fields ≠ [] := fun hf => by rw [W2.selfE_eq hf] at e; cases e
          rcases hG with hG | hG
          · rw [hg.decl.finGuard h hh hne fb hfb] at hG; cases hG
          · exact hG (g4.guards.trans hg1)
      · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
        rcases capE_cases p s with h' | ⟨-, h'⟩ <;> rw [h'] at he <;> cases (Prod.mk.inj he).2⟩
    hinv
    (GH.nil (g4.guards.trans hg1))
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono hsim fun i s5 H5 hm5 hk5 => ?_)
  obtain ⟨o, ho, hpost, -⟩ := H5
  have hm0 : s5.mute = 0 := hpost.winv.mute
  have hsc4 : binds s4.ctx = sc.reverse := by simp [binds, sc4.trans hsc1]
  have hcl4 : s4.ctx.clause = some ⟨h.shared, Check.BELOW_OUTER, .tail, withTy, h.fields, h.mutFields⟩ :=
    g4.clause.trans hc1
  have hnd := (hg.hnames h hh).1
  have key : ¬ ((i.eff.aborts.any fun x => x.fst == info.level) ||
        i.eff.susp.any fun x => x.fst == info.level) = true →
      ¬ Check.mustDestroy t.prog i.ty = true →
      ∃ o, W2.chk p C (W2.finCtxW p C h sigs) fb = some o ∧
        (o.ty = .never ∨ W2.md p o.ty = false) ∧
        (∀ a ∈ o.arr, a.cap ≠ "self" ∧ a.val = .never ∧ h.finallyCap ≠ some a.cap ∧
          (∃ (j : Nat) (x : CapParam), h.caps[j]? = some x ∧ x.name = a.cap) ∧
          ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
            ∃ ci sg, inst[j]? = some ci ∧ sigs[j]? = some sg ∧
              ∃ O, (∀ op ∈ a.ops, op ∈ O) ∧ CauseOps (i.eff.withoutLevel info.level) ci sg O) := by
    intro hc hmd
    have hab : ∀ pr ∈ i.eff.aborts, pr.1 ≠ info.level := by
      intro pr hpr e
      exact hc (by simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]; exact .inl ⟨pr, hpr, e⟩)
    obtain ⟨o', ho', hty', harr'⟩ := hconv o ho
    refine ⟨o', ho', ?_, fun a' ha' => ?_⟩
    · rw [hty']
      by_cases hn : o.ty = .never
      · exact .inl hn
      · obtain ⟨-, -, hty, htw, -⟩ := hpost.ok hn
        refine .inr ?_
        rw [md_of4 p htw.1, ← hty, ← hp]
        simpa using hmd
    obtain ⟨a, ha, hc', hv', hops'⟩ := harr' a' ha'
    rw [hc', hv']
    have hself : a.cap ≠ "self" := fun e => by
      obtain ⟨cl, hcl, hf, -⟩ := hpost.selfOk a ha e
      rw [hcl4] at hcl; cases hcl; cases hf
    obtain ⟨u, hn, hu⟩ := hpost.eff a ha
    obtain ⟨ci, hfind0, rfl⟩ := hn.resolve_right fun ⟨e, _⟩ => hself e
    have hfind := hfind0
    rw [hsc4] at hfind
    have hfc : h.finallyCap ≠ some a.cap := by
      intro hfc
      obtain ⟨sc1, sc2, hsc, -, r2⟩ := fin_f2_append_left hr1
      rw [hfc] at r2
      cases r2 with
      | cons hr r3 =>
      cases r3
      rename_i b
      obtain ⟨h1, ci', h2, -, h4, -⟩ := hr
      rw [hsc, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.find?_cons, show (b.1 == a.cap) = true by simp [h1]] at hfind
      simp only [Option.map_some, Option.some.injEq] at hfind
      rw [h2] at hfind; cases hfind
      obtain ⟨pr, hpr, hpe⟩ := List.mem_map.mp hu
      exact hab pr hpr (hpe.trans h4)
    obtain ⟨e, he, he1, he2⟩ := unit_find_mem hfind
    obtain ⟨q, hq, hq1, ci', hq2, -, hq4, hq5, -⟩ := hr1.mem_right e (List.mem_reverse.mp he)
    rw [he2] at hq2; cases hq2
    have hne : ci.level ≠ info.level := by
      obtain ⟨pr, hpr, hpe⟩ := List.mem_map.mp hu
      exact fun e' => hab pr hpr (hpe.trans e')
    obtain ⟨sg, hfx', -⟩ := call_corr_find_cap hinv.corr hself hfind0
    have hco := hpost.cause a ha ci hfind0 sg hfx'
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp hq
      obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi0
      rw [List.getElem?_map] at hi1
      obtain ⟨x0, hx0, hx0n⟩ := Option.map_eq_some_iff.mp hi1
      refine ⟨hself, fin_arr_chk fb ho a ha |>.resolve_left hself, hfc,
        ⟨i0, x0, hx0, by rw [hx0n, ← hq1, he1]⟩, fun j x hx hxn => ?_⟩
      have hj2 : inst[j]? = some q.2 :=
        fin_zip_nodup hnd hq (by rw [List.getElem?_map, hx]; simp [hxn, ← he1, hq1])
      have hjn : j < sigs.length := by rw [hsigs.1]; exact (List.getElem?_eq_some_iff.mp hj2).1
      refine ⟨q.2, sg, hj2, fin_finCtx_sig hnd hfx' hfc hx hxn hjn, a.ops, hops', hco.1,
        fun op hop => ?_⟩
      obtain ⟨c, hc, hh⟩ := hco.2 op hop
      refine ⟨c, ?_, by rw [← hq5]; exact hh⟩
      rw [← hq4]
      exact withoutLevel_why hne hc
    · exfalso
      cases hfc' : h.finallyCap with
      | none => rw [hfc'] at hq; cases hq
      | some c =>
        rw [hfc'] at hq
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
        subst hq
        exact absurd (by rw [hfc', ← he1, hq1]) hfc
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_get fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  split
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_errBlamed hm0)
  next hlin =>
  split
  · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_errBlamed hm0)
  next hmd =>
  rw [Check.finRelease_free (hp ▸ usesMut_false hg.frag hg.decl), pure_bind,
    Check.noteWithin_free (hp ▸ usesMut_false hg.frag hg.decl), pure_bind]
  refine fin_qs_getFlow_bind ?_
  split
  · -- `self`'s field locals: read, an error where one is owed (none here: quiet)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn fs
      (fun _ _ st => st = { s5 with handed := s5.handed.drop 1 }) (fun _ _ => by fr_tac) ?_
      fs [] rfl PUnit.unit _ rfl) fun _ st heq _ _ => ?_)
    · intro done a _ b st _ hst
      subst hst
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (fin_qs_local fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_owned fun _ _ => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (fin_qs_owes fun _ _ => ?_)
      split
      · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
      · exact qs_pure ⟨_, rfl, rfl⟩
    subst heq
    split
    · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
    next hc => exact fin_qs_restore_pure (key hc hmd)
  · split
    · exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_err hm0)
    next hc => exact fin_qs_restore_pure (key hc hmd)


end KW.Refine
