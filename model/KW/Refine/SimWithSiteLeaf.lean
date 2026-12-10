/-
One clause at a `with` site, from the facts a quiet run of `chkClause` leaves (`site_leaf`): the
body checks under `clauseCtxR` (by `SimB` from `site_inv`), and the clause's kind checks give
the rest of `ClauseAt`.
-/
module

public import KW.Refine.SimWithSiteInv

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

theorem site_nodup_idx {α} : ∀ {l : List α} {i j : Nat} {a : α}, l.Nodup → l[i]? = some a →
    l[j]? = some a → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, hn, hi, hj => by
    simp at hi hj; subst hi
    exact absurd (List.mem_of_getElem? hj) (List.nodup_cons.mp hn).1
  | _ :: _, _ + 1, 0, _, hn, hi, hj => by
    simp at hi hj; subst hj
    exact absurd (List.mem_of_getElem? hi) (List.nodup_cons.mp hn).1
  | _ :: _, _ + 1, _ + 1, _, hn, hi, hj => by
    simp at hi hj
    rw [site_nodup_idx (List.nodup_cons.mp hn).2 hi hj]

theorem site_glob {p : Program} {C : W2.Cert} {s s' : St} (hk : s'.known = s.known)
    (hg : Glob p C s) : Glob p C s' :=
  ⟨hk ▸ hg.known, hg.frag, hg.decl, hg.cont, hk ▸ hg.cert, hg.kinds, hg.effs, hk ▸ hg.answers, hg.hnames,
    hg.syn, hg.ops⟩

/-- A clause that does not suspend has W₄ parameters and a W₂ body. -/
theorem site_clause_w2 {p : Program} {h : HandlerDecl} {cl : Clause} (hw : DeclW3 p)
    (hh : h ∈ p.handlers) (hcl : cl ∈ h.clauses) (hk : W2.kindS cl.kind = false) :
    (∀ q ∈ cl.params, W4.tyW4 q.ty = true) ∧ codeS1 cl.body = true :=
  ⟨hw.clauseSig h hh cl hcl, (hw.clauseBody h hh cl hcl).1 hk⟩

theorem site_locIds_of_mem {id : Nat} : ∀ {bs : List (String × Binding)} {y : String},
    (y, .loc id) ∈ bs → id ∈ locIds bs
  | [], _, h => nomatch h
  | (_, .loc _) :: _, _, h => by
    simp only [locIds]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (site_locIds_of_mem h)
  | (_, .cap _) :: _, _, h => by
    simp only [locIds]
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact site_locIds_of_mem h

theorem site_mem_locIds {id : Nat} : ∀ {bs : List (String × Binding)}, id ∈ locIds bs →
    ∃ x, (x, Binding.loc id) ∈ bs
  | [], h => by simp [locIds] at h
  | (x, .loc j) :: bs, h => by
    simp only [locIds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨y, hy⟩ := site_mem_locIds h; exact ⟨y, List.mem_cons_of_mem _ hy⟩
  | (_, .cap _) :: bs, h => by
    simp only [locIds] at h
    obtain ⟨y, hy⟩ := site_mem_locIds h; exact ⟨y, List.mem_cons_of_mem _ hy⟩

/-- An op has W₄ parameter and result types. -/
theorem site_opSig {p : Program} {e : String} {ed : EffectDecl} {o : String} {op : OpDecl}
    (hw : DeclW3 p) (hed : Check.effectDecl p e = some ed)
    (hop : ed.ops.find? (·.name == o) = some op) :
    (∀ q ∈ op.params, W4.tyW4 q.ty = true) ∧ W4.retW4 op.ret = true :=
  let h := hw.opSig ed (List.mem_of_find?_eq_some hed) op (List.mem_of_find?_eq_some hop)
  ⟨h.1, h.2⟩

theorem site_map_ty : ∀ {l1 l2 : List Param}, l1.length = l2.length →
    (∀ x ∈ l1.zip l2, x.1.ty = x.2.ty) → l1.map (·.ty) = l2.map (·.ty)
  | [], [], _, _ => rfl
  | a :: l1, b :: l2, hl, h => by
    simp only [List.map_cons, List.zip_cons_cons] at h ⊢
    rw [h (a, b) List.mem_cons_self,
      site_map_ty (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx)]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem site_never_err {t : Ty} (h : W4.tyW4 t = true) :
    (CTy.of t == .never || CTy.of t == .err) = false := by
  cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]

theorem site_of_ne {t : Ty} (h : W4.tyW4 t = true) : CTy.of t ≠ .never ∧ CTy.of t ≠ .fresh := by
  cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]

/-- The effect `chkClause` returns for a clause of kind `k` and body `body`. -/
def siteEff (own : Option Check.Eff) (k : Kind) (body : Expr) (b : Check.Eff) : Check.Eff :=
  match own with
  | some o => if (!Check.isTailLike k && Check.writesResume body) = true then o else b
  | none => b

mutual
/-- A W₂ expression writes no `resume`. -/
theorem site_resume_w2 : ∀ (e : Expr), codeS1 e = true → Check.writesResume.go e = false
  | .let_ _ _ _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resume_w2 a h.1.1.2, site_resume_w2 b h.1.2, Bool.or_false]
  | .seq _ a b, h | .bin _ _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resume_w2 a h.1.1, site_resume_w2 b h.1.2, Bool.or_false]
  | .onAbort _ a b, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resume_w2 a h.1.1, site_resume_w2 b h.1.2, Bool.or_false]
  | .if_ _ c t e, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resume_w2 c h.1.1.1, site_resume_w2 t h.1.1.2,
      site_resume_w2 e h.1.2, Bool.or_false]
  | .event _ e, h | .abort _ e, h => by
    simp only [codeS1] at h
    simp only [Check.writesResume.go, site_resume_w2 e h]
  | .call _ _ _ _ as, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resumeL_w2 as h.1.2]
  | .perform _ _ _ as, h | .variant _ _ _ as, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resumeL_w2 as h.1]
  | .assign _ q e, h => by
    cases q with
    | var _ =>
      simp only [codeS1, Bool.and_eq_true] at h
      simp only [Check.writesResume.go, site_resume_w2 e h.1.1.2]
    | deref q =>
      obtain ⟨_, rfl, -, he⟩ := codeS1_asgDeref h
      simp only [Check.writesResume.go, site_resume_w2 e he]
    | _ => simp [codeS1] at h
  | .with_ _ _ _ _ as b, h => by
    obtain ⟨has, -, -, hb, -⟩ := codeS1_with.mp h
    simp only [Check.writesResume.go, site_resumeL_w2 as has, site_resume_w2 b hb, Bool.or_false]
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .coin _, _ | .read .., _ | .structLit .., _
  | .destroy .., _ | .discard .., _ | .forget .., _ | .destroyCaps .., _ | .borrow .., _
  | .cancel .., _ | .queue .., _ | .push .., _ | .pop .., _ | .borrowMut .., _
  | .dropEmpty .., _ => by simp [Check.writesResume.go]
  | .match_ _ none x pats bodies, h => by
    simp only [codeS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.go, site_resume_w2 x h.1.1.2, site_resumeL_w2 bodies h.1.2,
      Bool.or_false]
  | .match_ _ (some _) _ _ bodies, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbs, -⟩ := codeS1_matchSome h
    simp [Check.writesResume.go, site_resumeL_w2 bodies hbs]
  | .resume .., h => by simp [codeS1] at h
theorem site_resumeL_w2 : ∀ (es : List Expr), codesS1 es = true →
    Check.writesResume.goList es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [codesS1, Bool.and_eq_true] at h
    simp only [Check.writesResume.goList, site_resume_w2 e h.1, site_resumeL_w2 es h.2, Bool.or_false]
end

/-- A W₂ clause resumes no body, so its effect is its body's, whatever its kind. -/
theorem site_eff_w2 {own : Option Check.Eff} {k : Kind} {body : Expr} {b : Check.Eff}
    (h : codeS1 body = true) : siteEff own k body b = b := by
  unfold siteEff
  have : Check.writesResume body = false := site_resume_w2 body h
  cases own <;> simp [this]

/-- A clause's context binds no moved local and no borrow of a local, so its body's assignments
ask nothing (S1a, S1b). -/
theorem site_clause_asgOK {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    (hk : W2.kindS cl.kind = false) (e : Expr) : AsgOK (clauseCtxR p h sigs cl) e := by
  refine asgOK_owned (fun y hy t he => ?_) fun y r hy n hn => ?_
  · rw [clauseCtxR_of_kindS hk] at hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hy <;> rw [he'] at he <;> cases he
    · rcases List.mem_cons.mp hy with rfl | hy
      · rcases selfE_false_cases p h with e | e <;> simp only [e] at he <;> cases he
      · obtain ⟨c, s, -, rfl⟩ := capsCtxE_mem hy
        exact (capE_ne p s).1 _ _ he
  · rw [clauseCtxR_of_kindS hk] at hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hy
      · cases he'
      · cases he'
        simp only [LvIn, List.mem_singleton] at hn
        rcases hn with hn | hn <;> (unfold clauseNode at hn; split at hn <;> cases hn)
    · rcases List.mem_cons.mp hy with he | hy
      · have := congrArg Prod.snd he
        rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
      · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
        exact (capE_ne p s).2.2.1 r (Prod.mk.inj he).2.symm

set_option maxHeartbeats 4000000 in
/-- A clause from the facts its quiet run leaves: the entry state (`enterHandlerLocal`), the
parameters (`SInv`), the body's run, the scope end, the kind checks and the edges check. -/
theorem site_leaf {p : Program} {C : W2.Cert} {m : Nat} {h : HandlerDecl} {ed : EffectDecl}
    {inst : List CapInfo} {sigs : List W2.Sig} {withTy : CTy} {own : Option Check.Eff}
    {cl : Clause} {op : OpDecl} {s sE s3 s4 s4' s5 s6 s7 : St} {sc : List (String × Binding)}
    {bi : Check.Info}
    (hall : All p C m) (hg : Glob p C s) (hp : s.prog = p) (hm : s.mute = 0)
    (hh : Check.handlerDecl p h.name = some h) (hed : Check.effectDecl p h.effect = some ed)
    (hsigs : SigsRel p sigs inst) (hU : ∀ sg ∈ sigs, sg ∈ SigU p C)
    (hlen : h.caps.length = inst.length)
    (hci : ∀ ci ∈ inst, CapOK p ci.sig ∧ ci.level ≤ s.ctx.level) (hwt : withTy.hasErr = false)
    (hcl : cl ∈ h.clauses) (hkS : W2.kindS cl.kind = false)
    (hop : ed.ops.find? (·.name == cl.op) = some op)
    (hsyn : synOK cl.body = true) (hwd : 3 * wd cl.body + 1 < m)
    (hout : Check.OUTER ≤ s.ctx.level)
    (kE : Keeps s sE) (lE : sE.ctx.level = s.ctx.level + 1)
    (cE : sE.ctx.clause = some ⟨h.shared, s.ctx.level + 1, cl.kind, withTy, h.fields, h.mutFields⟩)
    (wE : sE.ctx.withs = []) (gE : sE.ctx.guards = []) (pE : sE.ctx.pending = [])
    (aE : sE.aborted = []) (dE : sE.flow.dead = false)
    (zE : sE.flow.owned.size ≤ sE.ctx.locals.size)
    (fE : ∀ f, sE.ctx.frame = some f → f < sE.ctx.locals.size ∧ FrameNode sE.ctx f)
    (uE : ∃ f, sE.ctx.frame = some f ∧ (sE.ctx.locals.getD f default).kind = .frame ∧
      (cl.kind = .raise → sE.flow.get f = false) ∧ (cl.kind ≠ .raise → sE.flow.get f = true))
    (oE : sE.ctx.ownWrites = false) (mE : MutFree p sE.ctx)
    (yE : sE.ctx.selfTy = none ∧ sE.ctx.selfFields = none)
    (hcaps : UnitF2 HLRel ((h.caps.map (·.name)).zip inst) sc)
    (g3 : UnitGrow sE s3)
    (hL : SInv s3 sc (s.ctx.level + 1) (cl.params.zip op.params) s4)
    (har : cl.params.length = op.params.length)
    (g4 : UnitGrow s4 s4') (sc4 : s4'.ctx.scopes = s4.ctx.scopes) (o4 : s4'.flow = s4.flow)
    (kb4 : s4'.ctx.keepBlock = false) (ln4 : s4'.ctx.loans = []) (vn4 : s4'.ctx.variants = [])
    (hB : (Check.chkBlock m cl.body).run s4' = (bi, s5)) (qB : Quiet s4' s5)
    (e6c : s6.ctx = s5.ctx) (e6f : s6.flow = s5.flow) (k6 : Keeps s5 s6)
    (hEnd : Check.endScope.run s6 = ((), s7)) (qEnd : Quiet s6 s7)
    (hShape : s5.flow.dead = false → cl.kind = .tail ∨ cl.kind = .fallible →
      ∀ x ∈ s5.flow.reach bi.origins, HandOK s6 true true x)
    (hKt : cl.kind = .tail ∨ cl.kind = .fallible → bi.ty = .never ∨ bi.ty = .fresh ∨
      (CTy.of op.ret).hasErr = true ∨ bi.ty.hasErr = true ∨ (CTy.of op.ret).same bi.ty = true)
    (hKe : cl.kind = .terminal → (siteEff own cl.kind cl.body bi.eff).aborts.isEmpty = true ∧
      (bi.ty == .never || bi.ty == .err) = true)
    (hKr : cl.kind = .raise → bi.ty = .never ∨ bi.ty = .fresh ∨ withTy.hasErr = true ∨
      bi.ty.hasErr = true ∨ withTy.same bi.ty = true)
    (hsub : (Check.Edges.mk ((siteEff own cl.kind cl.body bi.eff).edges.a && cl.kind != .terminal)
      (siteEff own cl.kind cl.body bi.eff).edges.s).subset
        (Check.kindEdges cl.kind) = true) (hesc : ∀ ci ∈ inst, ci.escapes = [])
    (ngE : ∀ j < sE.ctx.locals.size, (sE.ctx.locals.getD j default).kind ≠ .generation) :
    ClauseAt p C h sigs inst withTy (siteEff own cl.kind cl.body bi.eff) cl := by
  have hhm : h ∈ p.handlers := List.mem_of_find?_eq_some hh
  obtain ⟨hpty, hex⟩ := site_clause_w2 hg.decl hhm hcl hkS
  rw [site_eff_w2 hex] at hKe hsub ⊢
  obtain ⟨hoty, hret⟩ := site_opSig hg.decl hed hop
  obtain ⟨ps, sc4', g34, hpars, hrng, hnd, -, htys, -, hso⟩ := hL
  have G : UnitGrow sE s4' := g3.trans (g34.trans g4)
  have hsc4 : s4'.ctx.scopes = [ps, sc] := by rw [sc4, sc4']
  have hfst : (cl.params.zip op.params).map (·.1) = cl.params := List.map_fst_zip (by omega)
  rw [hfst] at hpars
  have hpars' := hpars.mono fun _ _ h => h.grow g4
  have kq : Keeps s s4' := kE.trans G.keeps
  have hcm : s4'.ctx.level = s.ctx.level + 1 := G.level.trans lE
  have hcl4 : s4'.ctx.clause = some ⟨h.shared, s.ctx.level + 1, cl.kind, withTy, h.fields, h.mutFields⟩ :=
    G.clause.trans cE
  have hinv := site_inv (C := C) (cl := cl) (sigs := sigs) (cm := s.ctx.level)
    (site_glob kq.known hg) (kq.prog.trans hp) (kq.mute.trans hm) hhm cl.params
    (site_clauseCtx hkS) ((hg.hnames h hhm).2.2.2 cl hcl).2 hsigs hU hlen hci hcm hcl4 rfl
    (G.withs.trans wE) (G.guards.trans gE) (G.pending.trans pE) (G.aborted.trans aE)
    (G.dead.trans dE) (G.flowSz zE) hsc4 hcaps hpars' hnd
    (SOrig.phi cl hso (fun id hid => (hrng id hid).2) g4.locals o4 g4.frame
      (let ⟨f, hf, _⟩ := uE; ⟨f, G.frame.trans hf⟩))
    (fun f hf => by
      rw [G.frame] at hf
      have h1 := (fE f hf).1
      refine ⟨Nat.lt_of_lt_of_le h1 G.locals.size, fun hm => ?_, G.frameNode h1 (fE f hf).2⟩
      have := (hrng f hm).1
      have := g3.locals.size
      omega)
    (fun f hf hk => by
      obtain ⟨f', hf', -, -, ho⟩ := uE
      rw [G.frame, hf'] at hf; cases hf
      rw [G.old f (fE f hf').1]; exact ho hk)
    (fun _ => let ⟨f, hf, _⟩ := uE; ⟨f, G.frame.trans hf, fun id hid => by
      have := (fE f hf).1; have := (hrng id hid).1; have := g3.locals.size; omega⟩)
    (G.ownWrites.trans oE) (G.mutFree p mE) kb4 ln4 vn4
    (fun j hj hk => if h : j < sE.ctx.locals.size then
      ngE j h ((congrArg (·.kind) (G.locals.getD h)).symm.trans hk)
      else G.newK j (Nat.not_lt.mp h) hj hk) hout hesc
    (G.selfTy.trans yE.1) (G.selfFields.trans yE.2) rfl hh
  -- weir's quiet run of a `raise` clause's body names none of its borrow parameters: each points
  -- into the clause's frame node, created unowned, so `checkDeps` reports a use (decision 1722)
  have hraise : cl.kind = .raise → ∀ x ∈ W2.fv cl.body, ∀ r,
      (clauseCtxR p h sigs cl).find x ≠ some (.ref r) := by
    intro hkr x hx r hfx
    have hxs : x ≠ "self" := by
      rintro rfl
      rw [site_clauseCtx hkS, site_find_append_none _ fun q hq =>
        ((hg.hnames h hhm).2.2.2 cl hcl).2 q (List.mem_reverse.mp hq)] at hfx
      rcases selfE_false_cases p h with e | e <;> simp [W2.Ctx.find, e] at hfx
    obtain ⟨id, hid⟩ := call_corr_find_loc hinv.corr (.inr (.inr ⟨r, hfx⟩))
    obtain ⟨t, -, hc⟩ | ⟨r', hfr', hl, -⟩ := corr_find_loc hinv.corr hxs hid
    · rcases hc with ⟨-, hf⟩ | ⟨-, ⟨o, hf, -⟩ | ⟨hf, -⟩⟩ <;> rw [hfx] at hf <;> cases hf
    obtain ⟨l, hl4, -, hlt, hrt, -⟩ := hl.ok (clauseCtxR_mu hfr')
    -- the local is a parameter's
    have hb0 : binds s4'.ctx = ps.reverse ++ sc.reverse := by simp [binds, hsc4]
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hid
    rw [hb0] at he
    have hidp : id ∈ locIds ps := by
      rcases List.mem_append.mp he with he | he
      · have hm : (e.1, Binding.loc id) ∈ ps := by rw [← he2]; exact List.mem_reverse.mp he
        exact site_locIds_of_mem hm
      · obtain ⟨_, -, -, ci, h2, -⟩ := (fin_f2_rev hcaps).mem_right _ he
        rw [he2] at h2; cases h2
    obtain ⟨hlo, hhi⟩ := hrng id hidp
    -- its origins hold the frame node, unowned in a `raise` clause
    obtain ⟨f, hfE, hkf, hdf, -⟩ := uE
    have hf := (fE f hfE).1
    have hgetD : s4'.ctx.locals.getD id default = l := by
      rw [Array.getD_eq_getD_getElem?, hl4]; rfl
    have hcb : Check.carriesBorrow s4.prog (s4.ctx.locals.getD id default).ty = true := by
      rw [← LocExt.getD g4.locals hhi, hgetD, hlt]
      exact carries_of_ref hrt
    have horig : f ∈ s4'.flow.orig id := by
      rw [o4]; exact hso id hidp hcb f (g34.frame.trans (g3.frame.trans hfE))
    have hds : DeadSt s4' x id f :=
      ⟨hxs, hid, G.frame.trans hfE, fun e => by subst e; have := g3.locals.size; omega,
        Nat.lt_of_lt_of_le hf G.locals.size, by rw [LocExt.getD G.locals hf]; exact hkf,
        Nat.lt_of_lt_of_le hhi g4.locals.size,
        ⟨⟨by rw [G.old f hf]; exact hdf hkr, horig⟩, fun u F hF => by simp [G.aborted, aE] at hF⟩⟩
    -- weir's quiet run of the body reports at it
    have hns := hall.nstB cl.body hwd s4' hg.effs hex (hg.decl.raiseBody h hhm cl hcl hkr) hinv.winv
      (fun g hg => by rw [G.guards.trans gE] at hg; cases hg) ⟨hsyn, .inl (G.guards.trans gE)⟩
    unfold QS at hns
    rw [hB] at hns
    exact hns qB x hx id f hds
  have hvis : Vis (clauseCtxR p h sigs cl) ((clauseCtxR p h sigs cl).map fun e => staleBit e.2)
      cl.body := by
    refine fun x hx => ⟨by rw [maskOf_stale]; exact clauseCtxR_stale fun hk r => hraise hk x hx r,
      fun t ht => clauseCtxR_held ht, fun T kd o ht => ?_, fun _ r ht => clauseCtxR_mu ht⟩
    rw [clauseCtxR_of_kindS hkS] at ht
    obtain ⟨y, hy⟩ := unit_find_mem_ctx ht
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨q, hq, -, ⟨hr, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hy
      · have := tyW2_of_tyW4 (hpty q hq) hr
        simp only [W2.Entry.loc.injEq] at he
        rw [← he.1] at this; simp [W2.tyW2] at this
      · cases he
    · rcases List.mem_cons.mp hy with hy | hy
      · have := congrArg Prod.snd hy
        rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
      · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
        exact (capE_ne p s).1 _ o (Prod.mk.inj he).2.symm
  have hsim := hall.simB cl.body hwd s4' _ _ _ hex hsyn
    (Soundness.frag_clause_argsIn hg.frag.frag hhm hcl) hvis (site_clause_asgOK hkS _)
    ⟨MaskCl.of_locFree fun y r hy m hm' => (by
        rcases (clauseCtxR_side p h sigs cl) _ hy with he | ⟨r', he, hr'⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
        · simp [W2.Entry.old] at he
        · cases he; rcases hr' _ hm' with e | e <;> cases e
        · cases he
        · cases he),
      fun ⟨hgi, _⟩ => ⟨clauseB_bfree (hg.decl.clauseFree h hhm cl hcl hkS) (by
        rcases hgi with hgi | hgi
        · exact .inl hgi
        · exact absurd (G.guards.trans gE) hgi), (clauseCtxR_side p h sigs cl).imm⟩,
      fun hg' => absurd (G.guards.trans gE) hg', fun _ => clauseCtxR_noSelfFin p h sigs cl⟩
    hinv
    (GH.nil (G.guards.trans gE))
  unfold QS at hsim
  rw [hB] at hsim
  obtain ⟨o, hchk, hpost, -⟩ := hsim qB
  -- the scope end
  have hm6 : s6.mute = 0 := by rw [k6.mute, hpost.winv.mute]
  have hsc6 : s6.ctx.scopes = ps :: [sc] := by rw [e6c, hpost.ctl.scopes, hsc4]
  have hend := unit_qs_endScope hsc6 hm6 hnd
  unfold QS at hend
  rw [hEnd] at hend
  have hend := hend qEnd
  rw [e6c, e6f, k6.prog, hpost.winv.prog] at hend
  have hbinds : binds s4'.ctx = ps.reverse ++ sc.reverse := by simp [binds, hsc4]
  have hlocs : locIds (binds s4'.ctx) = (locIds ps).reverse := by
    rw [hbinds, unit_locIds_append, site_locIds_caps (fin_f2_rev hcaps), unit_locIds_reverse,
      List.append_nil]
  have hmd : o.ty ≠ .never → o.ctx.mdFree p = true := fun hn => by
    obtain ⟨hc, hd, -, -⟩ := hpost.ok hn
    refine unit_corr_mdFree hc hg.decl.fieldsMd fun id hid ho => ?_
    rw [hlocs] at hid
    exact hend hd id (List.mem_reverse.mp hid) ho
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
  -- an abort point weir's body names makes its aborts non-empty
  have habs : ∀ a ∈ o.arr, bi.eff.aborts ≠ [] := by
    intro a ha
    obtain ⟨t, -, ht⟩ := hpost.eff a ha
    intro he; rw [he] at ht; cases ht
  refine ⟨op, o, ?_, ?_, hchk, ?_, ?_, ?_, ?_, ?_, ?_, fun hk => absurd hk (by rw [hkS]; decide),
    hraise⟩
  · have : W2.findEffect p h.effect = some ed := hed
    simp [W2.findOp, this, hop]
  · exact site_map_ty har htys
  · intro a ha hs
    obtain ⟨cl', hcl', hk', hv⟩ := hpost.selfOk a ha hs
    rw [hcl4] at hcl'; cases hcl'
    refine ⟨hk', ?_⟩
    rcases hv with hv | hv | hv
    · exact .inl hv
    · rw [hwt] at hv; cases hv
    · exact .inr hv
  · intro a ha hs
    refine ⟨site_val hchk a ha hs, fun j x hj hx => ?_⟩
    -- the capability `a` goes through: weir binds it to Δ_inst `j`, W₂ to `sigs[j]`
    obtain ⟨t, hn, -⟩ := hpost.eff a ha
    obtain ⟨cb, hcb⟩ : ∃ cb, ((binds s4'.ctx).find? (·.1 == a.cap)).map (·.2) = some (.cap cb) := by
      rcases hn with ⟨cb, hcb, _⟩ | ⟨hs', -⟩
      · exact ⟨cb, hcb⟩
      · exact absurd hs' hs
    obtain ⟨sg, hfx', -⟩ := call_corr_find_cap hinv.corr hs hcb
    have hco := hpost.cause a ha cb hcb sg hfx'
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := hcapb _ _ hcb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
    have hj' : (h.caps.map (·.name))[j]? = some y.1 := by simp [hj, hx, hy1]
    rw [site_nodup_idx hnames.1 hi1 hj'] at hi2
    have hjn : j < sigs.length := by
      rw [hsigs.1]; exact (List.getElem?_eq_some_iff.mp hi2).1
    refine ⟨y.2, sg, hi2, site_clauseCtx_sig hnames.1 hfx' hj hx hjn, hco.1, fun op hop => ?_⟩
    obtain ⟨c, hc, hh⟩ := hco.2 op hop
    exact ⟨c, by rw [← hy2]; exact hc, by rw [← hy3]; exact hh⟩
  · rintro (hk | hk)
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have hne := habs a ha
      rw [hk] at hsub
      simp [Check.Edges.subset, Check.kindEdges, Check.Eff.edges] at hsub
      exact hne hsub.1
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have hne := habs a ha
      exact hne (List.isEmpty_iff.mp (hKe hk).1)
  · intro hk
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨-, -, hi, ⟨ht, -⟩, -⟩ := hpost.ok hn
    have := (hKe hk).2
    rw [hi, site_never_err ht] at this
    cases this
  · intro hk
    by_cases hn : o.ty = .never
    · exact .inl hn
    · obtain ⟨-, hd, hi, ⟨ht, hl⟩, hphi⟩ := hpost.ok hn
      have hx := hKt hk
      rw [hi] at hx
      -- the value borrows only the perform site's frame: `.ext` is excluded in a clause, and a
      -- level of the clause's own maps by φ (`PhiVal`) to a parameter's local among weir's value
      -- origins, which a quiet `handedValue` rejects (`HandOK`, decisions 3520, 3661)
      have hfr : ∀ n ∈ W2.tyOs o.ty o.os, n = .frame := by
        intro n hn'
        have hv := hl n (tyOs_sub hn')
        have key : ∀ k, LvIn k (W2.tyOs o.ty o.os) → False := fun k hk' => by
          obtain ⟨j, hj, hjo⟩ := hphi.2.2.1 k hk'
          have hj' : j ∈ locIds ps := by
            have := nuOf_locIds hj
            rw [hlocs] at this
            exact List.mem_reverse.mp this
          -- `j`, a parameter's `.var` local younger than the frame, is in the value's reach, so the
          -- quiet `handedValue` let it through (`HandOK`); no disjunct can name it
          have hJ := hShape hd hk j (Flow.reach_start hjo)
          obtain ⟨xn, hxm⟩ := site_mem_locIds hj'
          obtain ⟨q, -, -, id', h2, h3, -⟩ := hpars'.mem_right _ (List.mem_reverse.mpr hxm)
          injection h2 with h2; subst h2
          have hkv : (s6.ctx.locals.getD j default).kind = .var := by
            rw [e6c, LocExt.getD hpost.ctl.locals h3.size, Array.getD_eq_getD_getElem?]
            rcases h3 with ⟨-, ⟨l, hl, hk', -⟩, -⟩ | ⟨l, hl, hk', -⟩ <;> rw [hl] <;> exact hk'
          obtain ⟨f, hfE, -⟩ := uE
          have hf5 : s6.ctx.frame = some f := by rw [e6c, hpost.ctl.frame, G.frame, hfE]
          obtain ⟨-, -, -, hFN⟩ := hpost.winv.frame f (by rw [← e6c]; exact hf5)
          rw [← e6c] at hFN
          obtain ⟨-, -, -, -, -, -, -, hsd, hst, hin, hgk, han⟩ := hFN
          have hfj : f < j := by
            have := (fE f hfE).1; have := (hrng j hj').1; have := g3.locals.size; omega
          have hcr : s6.ctx.clauseRefs = [] := by rw [e6c]; exact hpost.winv.mutFree.clauseRefs
          rcases hJ with hJ | hJ | hJ | hJ | hJ | hJ
          · have hel : (s6.ctx.endedLoan j).isSome = true := by
              unfold Check.Ctx.loanMarker at hJ; rw [hkv, Bool.or_eq_true] at hJ
              exact hJ.resolve_left (by decide)
            unfold Check.Ctx.endedLoan at hel
            obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hel
            obtain ⟨g, hgf, -⟩ := Option.map_eq_some_iff.mp hg'
            have hgj : g.2 = j := by simpa using List.find?_some hgf
            have := (hgk g (List.mem_of_find?_eq_some hgf)).2
            rw [hgj, hkv] at this
            cases this
          · simp only [Check.shapeNode, Check.local_, Check.getCtx, StateT.run, bind, StateT.bind,
              get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hkv] at hJ
            cases hJ
          · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hJ
            rcases hJ with (hJ | hJ) | hJ
            · have := hsd j hJ.symm; omega
            · have := han j hJ.symm; omega
            · have := hin j hJ; omega
          · simp only [Bool.true_and, beq_iff_eq] at hJ
            have := hst j hJ.symm; omega
          · simp [hcr, hf5] at hJ; omega
          · -- no `&mut`: nothing `*self` reaches is skipped
            have hp6 : Check.usesMut s6.prog = false := by
              rw [k6.prog, hpost.winv.prog]; exact hpost.winv.mutFree.prog
            simp [hp6] at hJ
        cases n with
        | frame => rfl
        | ext =>
          have := hphi.2.1 hn'
          rw [hpost.ctl.clause, hcl4] at this; cases this
        | loc k => exact (key k (.inl hn')).elim
        | variant k v =>
          cases v with
          | none => exact (key k (.inr hn')).elim
          | some _ => simp [ValNode] at hv
        | variantOut =>
          -- `.variantOut` only in a suspending clause (`OutK`), and this one is not
          obtain ⟨cl', h1, h2⟩ := hphi.2.2.2 hn'
          rw [hpost.ctl.clause, hcl4] at h1; cases h1
          rw [hkS] at h2; cases h2
        | _ => simp [ValNode] at hv
      exact .inr ⟨(unit_expect_of ht hret hx).symm ▸ rfl, hmd hn, hl, hfr⟩
  · intro hk
    by_cases hn : o.ty = .never
    · exact .inl hn
    · obtain ⟨-, -, hi, ⟨ht, -⟩, -⟩ := hpost.ok hn
      have hx := hKr hk
      rw [hi] at hx
      obtain ⟨h1, h2⟩ := site_of_ne ht
      refine .inr ⟨?_, hmd hn⟩
      rcases hx with hx | hx | hx | hx | hx
      · exact absurd hx h1
      · exact absurd hx h2
      · rw [hwt] at hx; cases hx
      · rw [CTy.of_hasErr] at hx; cases hx
      · exact hx

end KW.Refine
