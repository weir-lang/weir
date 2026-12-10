/-
A suspending (`linear`/`once`) clause in its handler's body instance (W₃): its `cont k` binder
joins the parameters (`site_clauseCtx_susp`), its body is a tail of `k` (`TailB`), and the quiet
scope end after the body gives `EndFree`, so `chk` types the body `!`, aborting only through Δ_inst
(`site_leaf_susp`), each abort point with a cause in the body's quiet effect, which the clause's
escapes keep (`Check.chkClause`).
-/
module

public import KW.Refine.SimWithSiteLeaf
public import KW.Refine.SimTailDefs

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

theorem site_qs_and {α : Type} {m : Check.M α} {s : St} {P Q : α → St → Prop} (h1 : QS m s P)
    (h2 : QS m s Q) : QS m s fun a s' => P a s' ∧ Q a s' := fun hq => ⟨h1 hq, h2 hq⟩

theorem unitGrow_setOwner (s : St) (i : Nat) (o : Check.Owner) :
    UnitGrow s { s with flow := s.flow.setOwner i o } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl, rfl, rfl, rfl,
    rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl, fun _ h => MutFree.of_ctx h,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem site_qs_modifyCtx_rt {β : Type} {f : Check.Ctx → Check.Ctx} {k : Unit → Check.M β}
    {st : St} {P : β → St → Prop} (hk : ∀ a, Fr (k a))
    (h : QS (k ()) { st with ctx := f st.ctx } P) : QS (Check.modifyCtx f >>= k) st P := by
  refine qs_bind' (by fr_tac) hk ?_
  unfold Check.modifyCtx
  exact qs_modify fun _ _ => h

/-- `enterHandlerLocal` leaves no `resume` type: a clause's `resume` is at its `with` type. -/
theorem site_qs_enterHL_rt (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' => s'.ctx.resumeTy = none := by
  unfold Check.enterHandlerLocal
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  generalize hs1 : ({ s with ctx := _, flow := _, aborted := _ } : St) = s1
  have r1 : s1.ctx.resumeTy = none := by subst hs1; rfl
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
  generalize hs2 : unitPush s1 _ _ _ = s2
  have r2 : s2.ctx.resumeTy = none := by rw [← hs2]; exact r1
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
  generalize hs3 : unitPush s2 _ _ _ = s3
  have r3 : s3.ctx.resumeTy = none := by rw [← hs3]; exact r2
  refine site_qs_modifyCtx_rt (fun _ => by fr_tac) ?_
  simp only []
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn inst
    (fun _ (_ : List (Nat × Nat) × List (String × Binding)) st => st.ctx.resumeTy = none)
    (fun _ _ => by split <;> fr_tac) ?_ inst [] rfl ([], []) _ r3) fun b s5 h5 _ _ => ?_)
  · intro done a _ b st _ hr
    split
    · refine qs_bind' (fr_pure _) (fun _ => by fr_tac) (qs_pure fun _ _ => ?_)
      split
      · exact qs_pure ⟨_, rfl, hr⟩
      · exact qs_pure ⟨_, rfl, hr⟩
    · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      split
      · exact qs_pure ⟨_, rfl, hr⟩
      · exact qs_pure ⟨_, rfl, hr⟩
  · refine site_qs_modifyCtx_rt (fun _ => by fr_tac) ?_
    rcases own with _ | ⟨n, ci⟩
    · unfold Check.pushScope Check.modifyCtx
      exact qs_modify h5
    · simp only []
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      unfold Check.pushScope Check.modifyCtx
      exact qs_modify h5

set_option maxHeartbeats 4000000 in
/-- A suspending clause from the facts its quiet run leaves: the entry state, the parameters
(`SInv`), the declaration of its `cont k` binder, the body's run (a tail of `k`), the scope end
and the kind check (`expectTy withTy body.ty`). -/
theorem site_leaf_susp {p : Program} {C : W2.Cert} {m : Nat} {h : HandlerDecl} {ed : EffectDecl}
    {inst : List CapInfo} {sigs : List W2.Sig} {withTy : CTy} {eff : Check.Eff}
    {cl : Clause} {op : OpDecl} {k : String} {s sE s3 s4 sd s4' s5 s6 s7 : St}
    {sc : List (String × Binding)} {bi : Check.Info} {id : Nat}
    (htail : TailB p C m) (hcanL : W3.CancelLive p) (hg : Glob p C s) (hp : s.prog = p)
    (hm : s.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hed : Check.effectDecl p h.effect = some ed)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ s.ctx.level) (hci0 : ∀ ci ∈ inst, 0 ≤ ci.level)
    (hwt : withTy.hasErr = false)
    (hwn : withTy ≠ .never)
    (hcl : cl ∈ h.clauses) (hkS : W2.kindS cl.kind = true) (hk : cl.cont = some k)
    (hop : ed.ops.find? (·.name == cl.op) = some op)
    (hsyn : synOK cl.body = true) (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level)
    (kE : Keeps s sE) (lE : sE.ctx.level = s.ctx.level + 1)
    (cE : sE.ctx.clause = some ⟨h.shared, s.ctx.level + 1, cl.kind, withTy, h.fields, h.mutFields⟩)
    (wE : sE.ctx.withs = []) (gE : sE.ctx.guards = []) (pE : sE.ctx.pending = [])
    (aE : sE.aborted = []) (dE : sE.flow.dead = false)
    (zE : sE.flow.owned.size ≤ sE.ctx.locals.size)
    (fE : ∀ f, sE.ctx.frame = some f → f < sE.ctx.locals.size ∧ FrameNode sE.ctx f)
    (xE : ∃ f, sE.ctx.frame = some f ∧ (cl.kind ≠ .raise → sE.flow.get f = true))
    (oE : sE.ctx.ownWrites = false) (mE : MutFree p sE.ctx) (bE : sE.ctx.keepBlock = false)
    (lnE : sE.ctx.loans = []) (vnE : sE.ctx.variants = [])
    (rE : sE.ctx.resumeTy = none) (yE : sE.ctx.selfTy = none ∧ sE.ctx.selfFields = none)
    (hcaps : UnitF2 HLRel ((h.caps.map (·.name)).zip inst) sc)
    (g3 : UnitGrow sE s3) (r3 : s3.ctx.resumeTy = sE.ctx.resumeTy)
    (hL : SInv s3 sc (s.ctx.level + 1) (cl.params.zip op.params) s4)
    (har : cl.params.length = op.params.length)
    (hd : (Check.declare k (CTy.cont (CTy.of op.ret) cl.kind) cl.line).run s4 = (id, sd))
    (qd : Quiet s4 sd)
    (g4 : UnitGrow { sd with flow := sd.flow.setOwner id .ownCont } s4')
    (o4 : s4'.flow = sd.flow.setOwner id .ownCont)
    (sc4 : s4'.ctx.scopes = sd.ctx.scopes) (r4 : s4'.ctx.resumeTy = sd.ctx.resumeTy)
    (hB : (Check.chkBlock m cl.body).run s4' = (bi, s5)) (qB : Quiet s4' s5)
    (e6c : s6.ctx = s5.ctx) (e6f : s6.flow = s5.flow) (k6 : Keeps s5 s6)
    (hEnd : Check.endScope.run s6 = ((), s7)) (qEnd : Quiet s6 s7)
    (hKs : bi.ty = .never ∨ bi.ty = .fresh ∨ withTy.hasErr = true ∨ bi.ty.hasErr = true ∨
      withTy.same bi.ty = true)
    (heff : ∀ t x, 0 ≤ t → x ∈ bi.eff.abortsWhy (· == t) → x ∈ eff.abortsWhy (· == t))
    (hesc : ∀ ci ∈ inst, ci.escapes = [])
    (ngE : ∀ j < sE.ctx.locals.size, (sE.ctx.locals.getD j default).kind ≠ .generation) :
    ClauseAt p C h sigs inst withTy eff cl := by
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hh
  have hpq := hg.decl.clauseSig h hhm cl hcl
  obtain ⟨-, hsusp⟩ := hg.decl.clauseBody h hhm cl hcl
  obtain ⟨kn, hkn, hkself, -, htl⟩ := hsusp hkS
  rw [hk] at hkn
  cases hkn
  obtain ⟨-, hret⟩ := site_opSig hg.decl hed hop
  have hod : W2.findOp p h.effect cl.op = some op := by
    have : W2.findEffect p h.effect = some ed := hed
    simp [W2.findOp, this, hop]
  obtain ⟨ps, hsc4, g34, hpars, hrng, hnd, hlv4, htys, hrt4, hso⟩ := hL
  -- the declaration of `k`
  have hdq := unit_qs_declare (x := k) (t := CTy.cont (CTy.of op.ret) cl.kind) (line := cl.line)
    hsc4 (P := fun i st => i = s4.ctx.locals.size ∧
      st = unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc]) ⟨rfl, rfl⟩
  unfold QS at hdq
  rw [hd] at hdq
  obtain ⟨rfl, rfl⟩ := hdq qd
  have gd := unitGrow_decl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc]
  have go := unitGrow_setOwner (unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc])
    s4.ctx.locals.size .ownCont
  have G4 : UnitGrow s4 s4' := gd.trans (go.trans g4)
  have G : UnitGrow sE s4' := g3.trans (g34.trans G4)
  have hsc4' : s4'.ctx.scopes = [ps ++ [(k, .loc s4.ctx.locals.size)], sc] := by rw [sc4]; rfl
  have hfst : (cl.params.zip op.params).map (·.1) = cl.params := List.map_fst_zip (by omega)
  rw [hfst] at hpars
  have hspk : SPar (unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc])
      (s.ctx.level + 1) ⟨k, .cont op.ret cl.kind⟩ (k, .loc s4.ctx.locals.size) := by
    refine ⟨rfl, _, rfl, .inl ⟨rfl, ⟨⟨k, .var, CTy.cont (CTy.of op.ret) cl.kind, s4.ctx.level, cl.line⟩,
      ?_, rfl, rfl, .inr ⟨op.ret, cl.kind, rfl, hret, hkS⟩⟩, ?_⟩, ?_⟩
    · simp [unitDecl, unitPush]
    · simp [unitDecl, unitPush, Flow.get_setOrig, Flow.get_set]
    · simp [lvlOf, unitDecl, unitPush, hlv4]
  have hpars' : UnitF2 (SPar s4' (s.ctx.level + 1))
      (cl.params ++ [(⟨k, .cont op.ret cl.kind⟩ : Param)]).reverse
      (ps ++ [(k, Binding.loc s4.ctx.locals.size)]).reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    exact .cons (hspk.grow (go.trans g4)) (hpars.mono fun _ _ h => h.grow G4)
  have hnd' : (locIds (ps ++ [(k, Binding.loc s4.ctx.locals.size)])).Nodup := by
    rw [unit_locIds_append]
    refine List.nodup_append.mpr ⟨hnd, by simp [locIds], ?_⟩
    intro a ha b hb' e
    simp only [locIds, List.mem_singleton] at hb'
    have := (hrng a ha).2
    omega
  have hfr : ∀ f, s4'.ctx.frame = some f → f < s4'.ctx.locals.size ∧
      f ∉ locIds (ps ++ [(k, Binding.loc s4.ctx.locals.size)]) ∧ FrameNode s4'.ctx f := by
    intro f hf
    rw [G.frame] at hf
    have h1 := (fE f hf).1
    refine ⟨Nat.lt_of_lt_of_le h1 G.locals.size, fun hm' => ?_, G.frameNode h1 (fE f hf).2⟩
    rw [unit_locIds_append] at hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · have := (hrng f hm').1
      have := g3.locals.size
      omega
    · simp only [locIds, List.mem_singleton] at hm'
      have := g3.locals.size
      have := g34.locals.size
      omega
  -- the parameters' φ, `k` (a continuation) carrying no borrow (decision 2482)
  have hsz : s4.ctx.locals.size <
      (unitDecl s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc]).ctx.locals.size := by
    simp [unitDecl, unitPush]
  have hso' : SOrig s4' (ps ++ [(k, Binding.loc s4.ctx.locals.size)]) :=
    hso.snoc (t := CTy.cont (CTy.of op.ret) cl.kind) (fun j hj => (hrng j hj).2) G4.keeps.prog G4.frame
      (fun j hj => LocExt.getD G4.locals hj)
      (fun j hj => by rw [o4]; exact unitDecl_orig s4 k (CTy.cont (CTy.of op.ret) cl.kind) cl.line ps [sc] j hj)
      (by rw [LocExt.getD (go.trans g4).locals hsz]; simp [unitDecl, unitPush])
      fun h => by simp [Check.carriesBorrow] at h
  have hφ := SOrig.phi cl hso' (fun j hj => by
      rw [unit_locIds_append] at hj
      rcases List.mem_append.mp hj with hj | hj
      · exact Nat.lt_of_lt_of_le (hrng j hj).2 G4.locals.size
      · simp only [locIds, List.mem_singleton] at hj
        subst hj
        exact Nat.lt_of_lt_of_le hsz (go.trans g4).locals.size)
    ⟨Nat.le_refl _, fun _ _ h => h⟩ rfl rfl (let ⟨f, hf, _⟩ := xE; ⟨f, G.frame.trans hf⟩)
  have hqs : ∀ q ∈ cl.params ++ [(⟨k, .cont op.ret cl.kind⟩ : Param)], q.name ≠ "self" := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ((hg.hnames h hhm).2.2.2 cl hcl).2 q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hkself
  have kq : Keeps s s4' := kE.trans G.keeps
  have hcm : s4'.ctx.level = s.ctx.level + 1 := G.level.trans lE
  have hcl4 : s4'.ctx.clause = some ⟨h.shared, s.ctx.level + 1, cl.kind, withTy, h.fields, h.mutFields⟩ :=
    G.clause.trans cE
  have hctx := site_clauseCtx_susp (sigs := sigs) hkS hk hod
  have hinv := site_inv (C := C) (cl := cl) (sigs := sigs) (cm := s.ctx.level)
    (site_glob kq.known hg) (kq.prog.trans hp) (kq.mute.trans hm) hhm _ hctx hqs hsigs hU hlen
    hci hcm hcl4 rfl (G.withs.trans wE) (G.guards.trans gE) (G.pending.trans pE)
    (G.aborted.trans aE) (G.dead.trans dE) (G.flowSz zE) hsc4' hcaps hpars' hnd' hφ hfr
    (fun f hf hk => by
      obtain ⟨f', hf', ho⟩ := xE
      rw [G.frame, hf'] at hf; cases hf
      rw [G.old f (fE f hf').1]; exact ho hk)
    (fun hk' => by
      have hk'' : cl.kind = .fallible := hk'
      exact absurd hkS (by rw [hk'']; decide))
    (G.ownWrites.trans oE) (G.mutFree p mE) (G.keepBlock.trans bE) (G.loans.trans lnE)
    (G.variants.trans vnE)
    (fun j hj hk => if h : j < sE.ctx.locals.size then
      ngE j h ((congrArg (·.kind) (G.locals.getD h)).symm.trans hk)
      else G.newK j (Nat.not_lt.mp h) hj hk) hout hesc
    (G.selfTy.trans yE.1) (G.selfFields.trans yE.2) rfl hh
  -- the context: `k`, the parameters, `self`, then Δ_inst's capabilities
  have hΓ : clauseCtxR p h sigs cl = (k, W2.Entry.loc (.cont op.ret cl.kind) true) ::
      (W2.paramsCtx cl.params (clauseNode cl) ++ ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs) := by
    unfold clauseCtxR; rw [hk, hod]; simp [hkS]
  have hcapE : ∀ y ∈ capsCtxE p h.caps sigs, ∃ sg, y.2 = capE p sg := by
    intro y hy
    obtain ⟨c, sg, -, rfl⟩ := capsCtxE_mem hy
    exact ⟨sg, rfl⟩
  -- an entry of the context: `k`'s, a parameter's, `self`'s or a capability's
  have hmemΓ : ∀ y ∈ clauseCtxR p h sigs cl, y = (k, W2.Entry.loc (.cont op.ret cl.kind) true) ∨
      y ∈ W2.paramsCtx cl.params (clauseNode cl) ∨ y = ("self", W2.selfE p h false) ∨
      ∃ sg, y.2 = capE p sg := by
    intro y hy
    rw [hΓ] at hy
    rcases List.mem_cons.mp hy with hy | hy
    · exact .inl hy
    rcases List.mem_append.mp hy with hy | hy
    · exact .inr (.inl hy)
    rcases List.mem_cons.mp hy with hy | hy
    · exact .inr (.inr (.inl hy))
    · exact .inr (.inr (.inr (hcapE _ hy)))
  have hheld : ∀ x t, W2.Ctx.find (clauseCtxR p h sigs cl) x ≠ some (.held t) :=
    fun _ _ hx => clauseCtxR_held hx
  have hfvc : ∀ x ∈ W2.fv cl.body, x ≠ k → ∀ T' kd' o,
      W2.Ctx.find (clauseCtxR p h sigs cl) x ≠ some (.loc (.cont T' kd') o) := by
    intro x _ hxk T' kd' o hx
    rcases hmemΓ _ (unit_find_mem_name hx) with hc | hc | hc | ⟨sg, hc⟩
    · simp only [Prod.mk.injEq] at hc; exact hxk hc.1
    · obtain ⟨q, hq, -, ⟨hr, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hc
      · have := tyW2_of_tyW4 (hpq q hq) hr
        simp only [W2.Entry.loc.injEq] at he
        rw [← he.1] at this; simp [W2.tyW2] at this
      · cases he
    · have := congrArg Prod.snd hc
      rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
    · exact (capE_ne p sg).1 _ _ hc.symm
  -- a suspending clause's borrow parameters point into the perform site's frame: none is dead
  have hmask : ∀ x, maskOf (clauseCtxR p h sigs cl)
      ((clauseCtxR p h sigs cl).map fun e => staleBit e.2) x = false := fun x => by
    rw [maskOf_stale]
    exact clauseCtxR_stale fun hr => by
      rw [hr] at hkS; simp [W2.kindS] at hkS
  have hfk : W2.Ctx.find (clauseCtxR p h sigs cl) k = some (.loc (.cont op.ret cl.kind) true) := by
    rw [hΓ]
    simp [W2.Ctx.find]
  have hsim := htail cl.body hwd s4' (clauseCtxR p h sigs cl) s.ctx.level
    ((clauseCtxR p h sigs cl).map fun e => staleBit e.2) k op.ret cl.kind htl hsyn
    (Soundness.frag_clause_argsIn hg.frag.frag hhm hcl)
    (hg.cont h hhm cl hcl k hk hkS) (G.withs.trans wE) (G.guards.trans gE)
    (r4.trans (hrt4.trans (r3.trans rE)))
    (fun cl' hc' => by rw [hcl4] at hc'; cases hc'; exact ⟨hkS, hwt, hwn⟩)
    hmask (fun ht => by
      have hr := clauseCtxR_mask_raise ht
      rw [hr] at hkS; simp [W2.kindS] at hkS) hheld (fun _ _ hx => clauseCtxR_mu hx) hfvc hfk
    (clauseCtxR_side p h sigs cl) (clauseCtxR_noSelfFin p h sigs cl) hinv
  unfold QS at hsim
  rw [hB] at hsim
  obtain ⟨hctl, hwinv, hchkI, hcan⟩ := hsim qB
  -- the scope end after the body: every must-destroy local is consumed or the path dead
  have hm6 : s6.mute = 0 := by rw [k6.mute, hwinv.mute]
  have hsc6 : s6.ctx.scopes = (ps ++ [(k, Binding.loc s4.ctx.locals.size)]) :: [sc] := by
    rw [e6c, hctl.scopes, hsc4']
  have hend := unit_qs_endScope hsc6 hm6 hnd'
  unfold QS at hend
  rw [hEnd] at hend
  have hend := hend qEnd
  rw [e6c, e6f, k6.prog, hwinv.prog] at hend
  have hbinds : binds s4'.ctx = (ps ++ [(k, Binding.loc s4.ctx.locals.size)]).reverse ++ sc.reverse := by
    simp [binds, hsc4']
  have hlocs : locIds (binds s4'.ctx) = (locIds (ps ++ [(k, Binding.loc s4.ctx.locals.size)])).reverse := by
    rw [hbinds, unit_locIds_append, site_locIds_caps (fin_f2_rev hcaps), unit_locIds_reverse,
      List.append_nil]
  have hfree : EndFree p s4' s5 := by
    by_cases hdd : s5.flow.dead = true
    · exact .inl hdd
    · refine .inr fun i hi hmd => ?_
      have hlt : i < s4'.ctx.locals.size := hinv.winv.bindSz i hi
      rw [hlocs] at hi
      cases hget : s5.flow.get i
      · rfl
      · exfalso
        have h1 := hend (Bool.eq_false_iff.mpr hdd) i (List.mem_reverse.mp hi) hget
        have e : s5.ctx.locals.getD i default = s4'.ctx.locals.getD i default := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            hctl.locals.same i _ (Array.getElem?_eq_getElem hlt), Array.getElem?_eq_getElem hlt]
        rw [e, hmd] at h1
        cases h1
  obtain ⟨o, hchk, hty, hta⟩ := hchkI (.inl hfree)
  -- a capability weir binds in the clause is one of Δ_inst's
  have hcapb : ∀ c ci, ((binds s4'.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci) →
      ∃ x ∈ (h.caps.map (·.name)).zip inst, x.1 = c ∧ ci.level = x.2.level ∧ ci.uid = x.2.uid := by
    intro c ci hf
    obtain ⟨e, he, he1, he2⟩ := unit_find_mem hf
    rw [hbinds] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, -, -, id, h2, -⟩ := hpars'.mem_right _ he
      rw [he2] at h2; cases h2
    · obtain ⟨x, hx, h1, ci', h2, -, h4, h5, -⟩ := (fin_f2_rev hcaps).mem_right _ he
      rw [he2] at h2; cases h2
      exact ⟨x, List.mem_reverse.mp hx, h1 ▸ he1, h4, h5⟩
  have hnames := hg.hnames h hhm
  -- a clause that may `cancel` answers `()`
  have hcanc : W2.cancels cl.body = true → withTy.same (CTy.of .unit) = true := by
    intro hc
    have hnd0 := hcanL h hhm cl hcl hkS hc
    have hu := ((hcan hnd0).2 hc).1
    rw [hu] at hKs
    rcases hKs with h1 | h1 | h1 | h1 | h1
    · cases h1
    · cases h1
    · rw [hwt] at h1; cases h1
    · simp [CTy.hasErr] at h1
    · exact h1
  refine ⟨op, o, hod, site_map_ty har htys, hchk, ?_, ?_, ?_, fun _ => hty,
    fun _ => .inl hty, fun _ => .inl hty, fun _ => ⟨hty, hcanc⟩,
    fun hr => by rw [hr] at hkS; simp [W2.kindS] at hkS⟩
  · intro a ha hs; exact absurd hs (hta a ha).1
  · intro a ha hs
    refine ⟨site_val hchk a ha hs, fun j x hj hx => ?_⟩
    -- the capability `a` goes through: weir binds it to Δ_inst `j`, W₂ to `sigs[j]`
    obtain ⟨-, cb, hcb, hcause⟩ := hta a ha
    obtain ⟨sg, hfx', -⟩ := call_corr_find_cap hinv.corr hs hcb
    have hco := hcause sg hfx'
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := hcapb _ _ hcb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
    have hj' : (h.caps.map (·.name))[j]? = some y.1 := by simp [hj, hx, hy1]
    rw [site_nodup_idx hnames.1 hi1 hj'] at hi2
    have hjn : j < sigs.length := by
      rw [hsigs.1]; exact (List.getElem?_eq_some_iff.mp hi2).1
    have hl0 : 0 ≤ y.2.level := hci0 _ (List.mem_of_getElem? hi2)
    refine ⟨y.2, sg, hi2, site_clauseCtx_sig hnames.1 hfx' hj hx hjn, hco.1, fun op hop => ?_⟩
    obtain ⟨c, hc, hh⟩ := hco.2 op hop
    refine ⟨c, ?_, by rw [← hy3]; exact hh⟩
    rw [← hy2]
    exact heff _ _ (by rw [hy2]; exact hl0) hc
  · rintro (hk' | hk') <;> rw [hk'] at hkS <;> cases hkS

end KW.Refine
