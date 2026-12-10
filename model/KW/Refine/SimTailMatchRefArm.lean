/-
One arm of `match &*o` in tail position (S3, decision 3521): weir declares the binders as borrows
of the payloads (`qs_matchBindersR`); the arm body is a tail (`TailB`) in the context whose borrow
binders have no origins (`W2.pushRefs false []`: the invariant holds of it, `declsR_inv` over no
origins, and it borrows only the frame), and `chk_armRel` carries its `!` outcome over to the
binders over the scrutinee's origins `sos` (`W2.armRefs`). An arm has no abort point.
-/
module

public import KW.Refine.SimTailMatch
public import KW.Refine.SimMatchRefSim
public import KW.Refine.SimTailMatchRefRel

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

section tmref
variable {p : Program} {C : W2.Cert} {n : Nat}

/-! ## Small facts -/

theorem tmr_find_pre {Γ : W2.Ctx} {x : String} {e : W2.Entry} {os : List W2.Node} :
    ∀ (L : List (String × Ty)),
    W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, os, false, false⟩)) ++ Γ) x = some e →
    (∃ b ∈ L, e = .ref ⟨.ref b.2, os, false, false⟩) ∨ ((∀ b ∈ L, b.1 ≠ x) ∧ W2.Ctx.find Γ x = some e)
  | [], h => Or.inr ⟨(fun _ h => nomatch h), h⟩
  | b :: L, h => by
    simp only [List.map_cons, List.cons_append, W2.Ctx.find] at h
    split at h
    · cases h; exact Or.inl ⟨b, List.mem_cons_self, rfl⟩
    · rename_i hb
      rcases tmr_find_pre L h with ⟨b', hb', he⟩ | ⟨hn, hf⟩
      · exact Or.inl ⟨b', List.mem_cons_of_mem _ hb', he⟩
      · refine Or.inr ⟨fun b' hb' => ?_, hf⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · simpa using hb
        · exact hn b' hb'

theorem tmr_find_pre_none {Γ : W2.Ctx} {x : String} {os : List W2.Node} :
    ∀ (L : List (String × Ty)), (∀ b ∈ L, b.1 ≠ x) →
    W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, os, false, false⟩)) ++ Γ) x =
      W2.Ctx.find Γ x
  | [], _ => rfl
  | b :: L, h => by
    have hb : (b.1 == x) = false := by simpa using h b List.mem_cons_self
    simp only [List.map_cons, List.cons_append, W2.Ctx.find, hb, Bool.false_eq_true, ite_false]
    exact tmr_find_pre_none L fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-- An arm of `match &*o` in tail position is a tail. -/
theorem tailS_of_armS (k : String) (bs : List String) : ∀ e : Expr, armS k bs e = true →
    tailS k e = true
  | .resume _ _ v, h => by
    simp only [armS, Bool.and_eq_true] at h
    obtain ⟨h1, hv⟩ := h
    simp only [tailS, h1, Bool.true_and]
    cases v with
    | read l q => cases q <;> simp_all [valS, W2.exprInW2]
    | _ => simp_all [valS, W2.exprInW2]
  | .cancel .., h => by simpa [armS, tailS] using h
  | .let_ _ _ ann a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    simp only [tailS, h.1.1.1, h.1.1.2, tailNT, h.1.2, Bool.or_true, tailS_of_armS k bs b h.2,
      Bool.and_self]
  | .seq _ a b, h => by
    simp only [armS, Bool.and_eq_true] at h
    simp only [tailS, armNT_tailNT h.1, tailS_of_armS k bs b h.2, Bool.and_self]
  | .unit _, h | .int .., h | .bool .., h | .str .., h | .read .., h | .bin .., h
  | .structLit .., h | .destroy .., h | .destroyCaps .., h | .discard .., h | .forget .., h
  | .borrow .., h | .borrowMut .., h | .assign .., h | .call .., h | .perform .., h | .with_ .., h
  | .variant .., h | .onAbort .., h | .abort .., h | .coin _, h | .event .., h | .queue _, h
  | .push .., h | .pop .., h | .dropEmpty .., h | .project .., h | .fieldLit .., h
  | .new .., h | .if_ .., h | .match_ .., h => by simp [armS] at h

/-- A suspending clause's context borrows only the frame or dead nodes. -/
theorem ArmFr.of_imm {Γ : W2.Ctx} (h : ImmCtxP (SideNode .frame) Γ) : ∀ e ∈ Γ, ArmFr e.2 := by
  intro e he r hr n hn
  rcases h e he with ho | ⟨r', he', hr'⟩ | ⟨i, hi⟩ | ⟨_, _, hs⟩
  · rw [hr] at ho; simp [W2.Entry.old] at ho
  · rw [hr] at he'; cases he'; exact hr' n hn
  · rw [hr] at hi; cases hi
  · rw [hr] at hs; cases hs

theorem ArmRel.refl' {sos : List W2.Node} {bs : List String} :
    ∀ {Γ : W2.Ctx}, (∀ e ∈ Γ, ArmFr e.2) → ArmRel sos bs Γ Γ
  | [], _ => .nil
  | e :: _, h => .cons ⟨rfl, .inl ⟨rfl, h e List.mem_cons_self⟩⟩
      (ArmRel.refl' fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- Borrow binders over `sos` against the same over no origins. -/
theorem ArmRel.pushRefs {sos : List W2.Node} {bs : List String} :
    ∀ (L : List (String × Ty)) {Γ Γ' : W2.Ctx}, (∀ b ∈ L, b.1 ∈ bs ∧ W2.isRefTy b.2 = false) →
    ArmRel sos bs Γ Γ' → ArmRel sos bs (W2.pushRefs false sos L Γ) (W2.pushRefs false [] L Γ')
  | [], _, _, _, h => h
  | b :: L, Γ, Γ', hL, h => by
    rw [pushRefs_cons, pushRefs_cons]
    exact ArmRel.pushRefs L (fun b' hb' => hL b' (List.mem_cons_of_mem _ hb'))
      (.cons ⟨rfl, .inr ⟨(hL b List.mem_cons_self).1, b.2, (hL b List.mem_cons_self).2, rfl, rfl⟩⟩ h)

/-! ## One arm, as a tail -/

set_option maxHeartbeats 4000000 in
/-- One arm of `match &*o` after `matchArmPat` accepted it: its body a tail over borrow binders of
no origins, carried over to binders over `sos` (`chk_armRel`). -/
theorem tmr_arm (hTB : TailB p C n) {cm : Int} {mk : List Bool} {Δ : W2.Ctx}
    {en : EnumDecl} {pat : Pat} {body : Expr} {vd : VariantDecl} {sOs : List Nat}
    {sos : List W2.Node} {sOwner : Check.Owner} {a : St} {k : String} {T : Ty} {kd : Kind}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hK : ∀ bi os, Fr (K bi os)) (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (hkb : 3 * wd body + 1 < n) (hab : armS k (pat.binders.map (·.1)) body = true)
    (hsynb : synOK body = true) (habb : W4.argsIn (W4.sigOf p) body = true)
    (hcub : contUseS k body = true)
    (hws : a.ctx.withs = []) (hgs : a.ctx.guards = []) (hrt : a.ctx.resumeTy = none)
    (hcl : ∀ cl, a.ctx.clause = some cl →
      W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧ cl.withTy ≠ .never)
    (hmask : ∀ x, maskOf Δ mk x = false) (hmk0 : true ∉ mk)
    (hheld : ∀ x t, W2.Ctx.find Δ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)
    (hcont : ∀ x ∈ W2.fv body, x ≠ k → (∀ b ∈ pat.binders, b.1 ≠ "_" → x ≠ b.1) →
      ∀ T' kd' o, W2.Ctx.find Δ x ≠ some (.loc (.cont T' kd') o))
    (hkb' : ∀ b ∈ pat.binders, b.1 ≠ k) (hk : W2.Ctx.find Δ k = some (.loc (.cont T kd) true))
    (hsd : ImmCtxP (SideNode .frame) Δ) (hnsf : NoSelfFin Δ)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hi : Inv p C a Δ cm mk)
    (hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd)
    (hl : pat.binders.length = vd.payload.length)
    (hty : ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hcont' : ∀ bi os sE, sE.mute = 0 → sE.prog = p →
      (∀ (id : Nat) (l : Local), a.ctx.locals[id]? = some l → sE.ctx.locals[id]? = some l) →
      (TmFree p a sE.flow ∨ bi.ty = .never →
        ∃ o', armRef p C Δ en sos pat body = some o' ∧ o'.ty = .never ∧ o'.arr = []) →
      (W3.noDiv body = true → bi.ty.hasErr = false ∧
        (W2.cancels body = true → bi.ty = .unit ∧ sE.flow.dead = false)) →
      QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some false) (some vd) sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hi.mute
  obtain ⟨hrel, hnames⟩ := mbDeclsR_rel vd sOs hty pat.binders 0 (by simpa using hl)
  simp only [List.drop_zero] at hrel
  have hlen := UnitF2.length hrel
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_matchBindersR hm) fun ids s1 ⟨hs1, hids, hnd⟩ _ _ => ?_)
  generalize hds : mbDeclsR (some vd) sOs 0 pat.binders = ds at *
  generalize hbs : (pat.binders.zip vd.payload).filterMap
    (fun ((b, _), t) => if b = "_" then none else some (b, t)) = bs at *
  have hbs' : W2.armBinds en pat = some bs := by
    rw [← hbs]; exact armBinds_of hf hl (hnames ▸ hnd)
  have hx : ∀ d ∈ ds, d.1 ≠ "self" := by
    intro d hd
    have : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
    rw [hnames] at this
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    rw [← he]; exact hself b hb
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  obtain ⟨hsw, hscl, -⟩ := declsSt_same sOwner ds a
  obtain ⟨hsg, hsr, hsl⟩ := tm_declsSt_ctx sOwner ds a
  have hso0 : SosOK a Δ sOs [] :=
    ⟨fun _ h => (nomatch h), List.not_mem_nil, List.not_mem_nil,
      fun _ hk => by rcases hk with hk | hk <;> exact absurd hk List.not_mem_nil,
      fun h => absurd h List.not_mem_nil⟩
  have hiD := (declsR_inv sOwner hrel a Δ mk hx hi hso0).1
  have hi1 : Inv p C s1 (W2.pushRefs false [] bs Δ) cm (List.replicate bs.length false ++ mk) := by
    rw [hs1]; exact inv_withScopes (by rw [← hs1, hb1]) hiD (GStack.arm hi.winv.stack sOwner ds)
  have hbt : ∀ b ∈ bs, W2.tyW2 b.2 = true := by
    rw [← hbs]; intro b hb
    obtain ⟨⟨⟨y, l'⟩, t⟩, hm, he⟩ := List.mem_filterMap.mp hb
    by_cases hy : y = "_"
    · simp [hy] at he
    · simp only [hy, ite_false, Option.some.injEq] at he
      subst he; exact hty t (List.of_mem_zip hm).2
  have hbn : bs.map (·.1) = (pat.binders.map (·.1)).filter (· != "_") := by
    rw [← RDRel.names hrel, hnames]
  have hkn : ∀ b ∈ bs, b.1 ≠ k := by
    intro b hb e
    have : b.1 ∈ bs.map (·.1) := List.mem_map_of_mem hb
    rw [hbn] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    exact hkb' c hc (hce.trans e)
  have hpre := Soundness.pushRefs_eq false ([] : List W2.Node) bs Δ
  have hloc1 : ∀ (id : Nat) (l : Local), a.ctx.locals[id]? = some l → s1.ctx.locals[id]? = some l := by
    intro id l h; rw [hs1]; exact hsl id l h
  have hmask1 : ∀ x, maskOf (W2.pushRefs false [] bs Δ) (List.replicate bs.length false ++ mk) x =
      false := by
    intro x; rw [hpre]; exact tm_maskOf_pre (hmask x) _ _ (by simp)
  have hheld1 : ∀ x t, W2.Ctx.find (W2.pushRefs false [] bs Δ) x ≠ some (.held t) := by
    intro x t h; rw [hpre] at h
    rcases tmr_find_pre _ h with ⟨b, -, he⟩ | ⟨-, hf⟩
    · cases he
    · exact hheld x t hf
  have hmu1 : ∀ x r, W2.Ctx.find (W2.pushRefs false [] bs Δ) x = some (.ref r) → r.mu = false := by
    intro x r h; rw [hpre] at h
    rcases tmr_find_pre _ h with ⟨b, -, he⟩ | ⟨-, hf⟩
    · cases he; rfl
    · exact hmu x r hf
  have hcont1 : ∀ x ∈ W2.fv body, x ≠ k → ∀ T' kd' o,
      W2.Ctx.find (W2.pushRefs false [] bs Δ) x ≠ some (.loc (.cont T' kd') o) := by
    intro x hx' hxk T' kd' o h; rw [hpre] at h
    rcases tmr_find_pre _ h with ⟨b, -, he⟩ | ⟨hn, hf⟩
    · cases he
    · refine hcont x hx' hxk (fun c hc hc_ e => ?_) T' kd' o hf
      have : c.1 ∈ bs.map (·.1) := by
        rw [hbn]; exact List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by simpa using hc_⟩
      obtain ⟨b, hb, hbe⟩ := List.mem_map.mp this
      exact hn b (List.mem_reverse.mpr hb) (hbe.trans e.symm)
  have hk1 : W2.Ctx.find (W2.pushRefs false [] bs Δ) k = some (.loc (.cont T kd) true) := by
    rw [hpre, tmr_find_pre_none _ (fun b hb => hkn b (List.mem_reverse.mp hb))]; exact hk
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (hTB body hkb s1 (W2.pushRefs false [] bs Δ) cm (List.replicate bs.length false ++ mk)
      k T kd (tailS_of_armS k _ body hab) hsynb habb hcub (by rw [hs1]; exact hsw.trans hws)
      (by rw [hs1]; exact hsg.trans hgs)
      (by rw [hs1]; exact hsr.trans hrt) (fun cl h => hcl cl (by rw [hs1] at h; exact hscl ▸ h))
      hmask1 (fun h => by
        rcases List.mem_append.mp h with h | h
        · simp at h
        · exact hmk0 h) hheld1 hmu1 hcont1 hk1
      (ImmCtxP.pushRefs (fun _ h => (nomatch h)) bs hsd) (hnsf.pushRefs bs) hi1)
      fun bi s7 ⟨hc7, hw7, hend, hnd7⟩ _ _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, hpsr⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd hw7.mute hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, hmd⟩ _ _ => ?_)
  subst hsE
  have hp7 : s7.prog = p := hw7.prog
  have hdead : (endFlow s7.flow (declsPs a.ctx.locals.size ds).reverse).dead = s7.flow.dead :=
    endFlow_dead _ _
  have hsz1 : s1.ctx.locals.size = a.ctx.locals.size + ds.length := by
    rw [hs1]; exact declsSt_size sOwner ds a
  refine hcont' bi os _ hw7.mute hp7 (fun id l h => hc7.locals.same id l (hloc1 id l h)) ?_ ?_
  · intro hP
    have hE : EndFree p s1 s7 ∨ bi.ty = .never := by
      rcases hP with hP | hn
      · left
        cases hd7 : s7.flow.dead
        · right
          intro id hid hmdt
          rw [hb1, hbD, seq_locIds_append, unit_locIds_reverse, List.mem_append,
            List.mem_reverse] at hid
          rcases hid with hid | hid
          · have hlt := (hpsr id hid).2
            have hg := tm_getD_of hc7.locals.same (show id < s1.ctx.locals.size by omega)
            cases hgt : s7.flow.get id
            · rfl
            · have := hmd hd7 id hid hgt
              rw [hp7, hg, hmdt] at this; cases this
          · have hlt : id < a.ctx.locals.size := hi.winv.bindSz id hid
            have hga : s1.ctx.locals.getD id default = a.ctx.locals.getD id default :=
              tm_getD_of hloc1 hlt
            rcases hP with hP | hP
            · have : s7.flow.dead = true := hdead ▸ hP
              rw [hd7] at this; cases this
            · have := hP id hid (by rw [← hga]; exact hmdt)
              rwa [endFlow_get id _ _ (fun h => by
                rw [unit_locIds_reverse, List.mem_reverse] at h
                have := (hpsr id h).1; omega)] at this
        · exact Or.inl hd7
      · exact Or.inr hn
    obtain ⟨ob, hob, hobt, -⟩ := hend hE
    -- the binders over `sos`: the same outcome (`chk_armRel`)
    have hR : ArmRel sos (pat.binders.map (·.1)) (W2.pushRefs false sos bs Δ)
        (W2.pushRefs false [] bs Δ) := by
      refine ArmRel.pushRefs bs (fun b hb => ⟨?_, W2.isRefTy_of_tyW2 (hbt b hb)⟩)
        (ArmRel.refl' (ArmFr.of_imm hsd))
      have : b.1 ∈ bs.map (·.1) := List.mem_map_of_mem hb
      rw [hbn] at this
      exact (List.mem_filter.mp this).1
    obtain ⟨o, ho, hoty, -, hoarr, -⟩ := chk_armRel hs k body hab _ _ hR ob hob
    have hto : o.ty = .never := hoty.trans hobt
    obtain ⟨hgo, -⟩ := Soundness.chk_gle' (p := p) (C := C) body ho
    have hgo' : Soundness.Ctx.GLe p o.ctx
        (bs.reverse.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, false, false⟩)) ++ Δ) := by
      rw [← Soundness.pushRefs_eq]; exact hgo
    have hpop : W2.popRefs bs.reverse o.ctx = some (o.ctx.drop bs.length) := by
      have := popR_ok bs.reverse o.ctx hgo'; rwa [List.length_reverse] at this
    refine ⟨⟨o.ty, W2.Ctx.prune (o.ctx.drop bs.length), o.arr.map (adrop bs.length),
      W2.tyOs o.ty o.os⟩, ?_, hto, by simp [hoarr]⟩
    simp only [armRef, hbs', ho, hpop]
    simp only [hto, W2.tyOs_of_not_ref (show W2.isRefTy .never = false from rfl),
      W2.Ctx.reachesFrom_nil, Bool.false_eq_true, ite_false]
  · intro hn
    obtain ⟨h1, h2⟩ := hnd7 hn
    exact ⟨h1, fun hc => ⟨(h2 hc).1, hdead.trans (h2 hc).2⟩⟩

/-! ## The arm loop -/

/-- `match &*o`'s arm loop tail invariant (`TmLoop` over `W2.armRefs`): an arm has no abort
point. -/
def TmrLoop (p : Program) (C : W2.Cert) (en : EnumDecl) (Δ : W2.Ctx) (sos : List W2.Node)
    (s1 : St) (done : List (Pat × Expr))
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) : Prop :=
  (done = [] ∧ r.2.2.1 = none ∧ r.2.1 = none) ∨
  ∃ jf t ow, r.2.2.1 = some jf ∧ r.2.1 = some (t, ow) ∧
    (TmFree p s1 jf ∨ t = .never → ∃ os,
      W2.armRefs p C Δ en false sos (done.map (·.1)) (done.map (·.2)) = some os ∧
      ∀ o ∈ os, o.ty = .never ∧ o.arr = []) ∧
    (W3.noDivs (done.map (·.2)) = true → t.hasErr = false ∧
      (W2.cancelsAny (done.map (·.2)) = true → t = .unit ∧ jf.dead = false))

set_option maxHeartbeats 8000000 in
/-- One step of `match &*o`'s arm loop, as tails. -/
theorem tmr_step (hTB : TailB p C n) {l : Nat} {sty : CTy} {en : EnumDecl}
    {sOs : List Nat} {sos : List W2.Node} {sOwner : Check.Owner} {pat : Pat} {body : Expr}
    {s1 : St} {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {k : String} {T : Ty} {kd : Kind}
    {N : List String} {e0 : Check.Eff} {done : List (Pat × Expr)} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hs : ∀ n ∈ sos, n = .frame ∨ n = .variantOut)
    (hi1 : Inv p C s1 Δ cm mk)
    (hkb : 3 * wd body + 1 < n) (hab : armS k (pat.binders.map (·.1)) body = true)
    (hsynb : synOK body = true) (habb : W4.argsIn (W4.sigOf p) body = true)
    (hcub : contUseS k body = true)
    (hws : s1.ctx.withs = []) (hgs : s1.ctx.guards = []) (hrt : s1.ctx.resumeTy = none)
    (hcl : ∀ cl, s1.ctx.clause = some cl →
      W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧ cl.withTy ≠ .never)
    (hmask : ∀ x, maskOf Δ mk x = false) (hmk0 : true ∉ mk)
    (hheld : ∀ x t, W2.Ctx.find Δ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)
    (hcont : ∀ x ∈ W2.fv body, x ≠ k → (∀ b ∈ pat.binders, b.1 ≠ "_" → x ≠ b.1) →
      ∀ T' kd' o, W2.Ctx.find Δ x ≠ some (.loc (.cont T' kd') o))
    (hkb' : ∀ b ∈ pat.binders, b.1 ≠ k) (hk : W2.Ctx.find Δ k = some (.loc (.cont T kd) true))
    (hsd : ImmCtxP (SideNode .frame) Δ) (hnsf : NoSelfFin Δ)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hty : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hF : LoopF p N False s1 e0 (eff, joined, jflow, jos) st)
    (hT : TmrLoop p C en Δ sos s1 done (eff, joined, jflow, jos)) :
    QS (do
      let vd? ← Check.matchArmPat sty (some en) (some false) false pat
      Check.modifyFlow fun _ => s1.flow
      let ids ← Check.matchBinders (some false) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧ TmrLoop p C en Δ sos s1 (done ++ [(pat, body)]) b' := by
  obtain ⟨-, hF⟩ := hF
  have hpre : st.mute = 0 ∧ Inv p C (seqReset st s1.flow) Δ cm mk ∧
      Ctl p s1 (seqReset st s1.flow) := by
    rcases hF with ⟨-, -, rfl⟩ | ⟨jf, -, hc, hw, -, -⟩
    · exact ⟨hi1.mute, hi1, Ctl.refl p _⟩
    · exact ⟨hw.mute, seq_inv_reset (s4 := seqReset st jf) hi1 hc hw fun h fr hfr =>
          ⟨(h fr (hc.frame.symm.trans hfr)).1, fun u F hF => absurd (hw.abKeys u F hF)
            (by rw [hc.withs, hws]; exact List.not_mem_nil)⟩,
        seq_reset_ctl (s4 := seqReset st jf) hc⟩
  obtain ⟨hmst, hia, hca⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_ref hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome (Or.inl rfl))
  subst hvd'
  have hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd := hvd.symm
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hdone : (done ++ [(pat, body)]).map (·.1) = done.map (·.1) ++ [pat] ∧
      (done ++ [(pat, body)]).map (·.2) = done.map (·.2) ++ [body] := by simp
  refine tmr_arm (a := seqReset st s1.flow) (Δ := Δ) (sos := sos) hTB (fun _ _ => by fr_tac) hs hkb
    hab hsynb habb hcub
    (by rw [hca.withs]; exact hws) (by rw [hca.guards]; exact hgs) (by rw [hca.resumeTy]; exact hrt)
    (fun cl h => hcl cl (by rw [← hca.clause]; exact h))
    hmask hmk0 hheld hmu hcont hkb' hk hsd hnsf hself hia hf (hlen vd rfl)
    (hty vd (List.mem_of_find?_eq_some hf))
    fun bi os sE hmE hpE hlocE hfree hnd => ?_
  have hos1 : ∀ os0 o', W2.armRefs p C Δ en false sos (done.map (·.1)) (done.map (·.2)) = some os0 →
      armRef p C Δ en sos pat body = some o' →
      W2.armRefs p C Δ en false sos ((done ++ [(pat, body)]).map (·.1))
        ((done ++ [(pat, body)]).map (·.2)) = some (os0 ++ [o']) := by
    intro os0 o' h1 h2
    rw [hdone.1, hdone.2, armRefs_snoc _ _ (by simp), h1, Option.bind_some, h2]; rfl
  have hlocs : ∀ (id : Nat) (l : Local), s1.ctx.locals[id]? = some l → sE.ctx.locals[id]? = some l :=
    fun id l h => hlocE id l (hca.locals.same id l h)
  have hfreeA : TmFree p s1 sE.flow → TmFree p (seqReset st s1.flow) sE.flow := by
    rintro (h | h)
    · exact Or.inl h
    · right
      intro id hid hmdt
      rw [seq_ctl_binds hca] at hid
      rw [tm_getD_of hca.locals.same (hi1.winv.bindSz id hid)] at hmdt
      exact h id hid hmdt
  have harm : TmFree p s1 sE.flow ∨ (if sE.flow.dead then CTy.never else bi.ty) = .never →
      ∃ o', armRef p C Δ en sos pat body = some o' ∧ o'.ty = .never ∧ o'.arr = [] := by
    rintro (h | h)
    · exact hfree (Or.inl (hfreeA h))
    · rcases armTy_never h with h | h
      · exact hfree (Or.inl (Or.inl h))
      · exact hfree (Or.inr h)
  qs_bindc; apply qs_getFlow; intro _ _
  rcases hT with ⟨rfl, hj0, hJ0⟩ | ⟨jf, t, ow, hj0, hJ0, hA, hB⟩
  · simp only at hj0 hJ0
    subst hj0 hJ0
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    refine qs_pure ⟨_, rfl, Or.inr ⟨sE.flow, _, bi.owner, rfl, rfl, ?_, ?_⟩⟩
    · intro h
      obtain ⟨o', ho', h1, h2⟩ := harm h
      refine ⟨[o'], hos1 [] o' (by simp [W2.armRefs]) ho', fun o ho => ?_⟩
      simp only [List.mem_singleton] at ho; subst ho; exact ⟨h1, h2⟩
    · intro hnd'
      have hnb : W3.noDiv body = true := by simpa [W3.noDivs] using hnd'
      obtain ⟨h1, h2⟩ := hnd hnb
      refine ⟨armTy_hasErr h1, fun hc => ?_⟩
      obtain ⟨hu, hl⟩ := h2 (by simpa [W2.cancelsAny] using hc)
      exact ⟨by rw [armTy_live hl]; exact hu, hl⟩
  · simp only at hj0 hJ0
    subst hj0 hJ0
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
    subst sE' hr
    refine qs_pure ⟨_, rfl, Or.inr ⟨j, t', ow', rfl, rfl, ?_, ?_⟩⟩
    · intro h
      have h' : (TmFree p s1 jf ∨ t = .never) ∧
          (TmFree p s1 sE.flow ∨ (if sE.flow.dead then CTy.never else bi.ty) = .never) := by
        rcases h with h | h
        · obtain ⟨h1, h2⟩ := tm_free_merge hj hlocs (fun id hid => hi1.winv.bindSz id hid) hpE h
          exact ⟨Or.inl h1, Or.inl h2⟩
        · obtain ⟨h1, h2⟩ := tm_join_never ht' h
          exact ⟨Or.inr h1, Or.inr h2⟩
      obtain ⟨os0, hos0, hall0⟩ := hA h'.1
      obtain ⟨o', ho', h1, h2⟩ := harm h'.2
      refine ⟨os0 ++ [o'], hos1 os0 o' hos0 ho', fun o ho => ?_⟩
      rcases List.mem_append.mp ho with ho | ho
      · exact hall0 o ho
      · simp only [List.mem_singleton] at ho; subst ho; exact ⟨h1, h2⟩
    · intro hnd'
      rw [hdone.2, tm_noDivs_append] at hnd'
      simp only [W3.noDivs, Bool.and_true, Bool.and_eq_true] at hnd'
      obtain ⟨ht0, hc0⟩ := hB hnd'.1
      obtain ⟨hbe, hcb⟩ := hnd hnd'.2
      have hte : t'.hasErr = false := by
        have := CTy.join_hasErr _ _ ht0 (armTy_hasErr (f := sE.flow) hbe)
        rw [ht'] at this; exact this
      refine ⟨hte, fun hc => ?_⟩
      rw [hdone.2, tm_cancelsAny_append] at hc
      simp only [W2.cancelsAny, Bool.or_false, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · obtain ⟨rfl, hl0⟩ := hc0 hc
        exact ⟨tm_join_unit ht' ht0 (armTy_hasErr hbe) (Or.inl rfl), tm_merge_live hj (Or.inl hl0)⟩
      · obtain ⟨hu, hl⟩ := hcb hc
        exact ⟨tm_join_unit ht' ht0 (armTy_hasErr hbe) (Or.inr (by rw [armTy_live hl]; exact hu)),
          tm_merge_live hj (Or.inr hl)⟩

end tmref

end KW.Refine
