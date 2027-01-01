/-
A by-value `match` in tail position of a suspending clause (`tailK_match`): the W₂ scrutinee is
simulated, each arm body is a tail (`TailB`) from the arm's start, its binders declared as
`arm_sim` declares them. An arm's quiet `endScope` (an owned binder on a live path needs no
destruction) and the joined flow's `EndFree` give each arm's `EndFree` (`mergePaths` of a quiet
run owns a must-destroy local on both sides or neither), so each arm is `!` with its abort points
through capabilities, each with a cause in its effect (`TailArr`), and so is their join. The arms
run as frames too (`step_frame`), for `Ctl`/`WInv`.
-/
module

public import KW.Refine.SimMatch
public import KW.Refine.SimTailDefs
public import KW.Refine.SimTailNoDiv
public import KW.Refine.SimAllDefs

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

section tmatch
variable {p : Program} {C : W2.Cert} {n : Nat}

/-! ## Small facts -/

theorem tm_joinOwned_cases {a b t : CTy} (h : CTy.joinOwned a b = some t) :
    t = a ∨ t = b ∨ (t ≠ .never ∧ t ≠ .unit) := by
  unfold CTy.joinOwned at h
  split at h
  · cases h; exact Or.inl rfl
  split at h
  · cases h; exact Or.inr (Or.inl rfl)
  cases hb : CTy.bound .co false a b with
  | none => simp [hb] at h
  | some u =>
    have := CTy.bound_cases hb
    simp only [hb, Option.filter] at h
    split at h <;> cases h
    exact this

theorem tm_joinOwned_never {a b : CTy} (h : CTy.joinOwned a b = some .never) :
    a = .never ∨ b = .never := by
  rcases tm_joinOwned_cases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact absurd rfl h.1

theorem tm_join_never : ∀ {a b t : CTy}, a.join b = some t → t = .never → a = .never ∧ b = .never := by
  intro a b t h ht
  subst ht
  unfold CTy.join at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (simp_all; done)
    | (rcases tm_joinOwned_never h with h | h <;> simp_all)

theorem tm_join_unit : ∀ {a b t : CTy}, a.join b = some t → a.hasErr = false → b.hasErr = false →
    (a = .unit ∨ b = .unit) → t = .unit := by
  intro a b t h ha hb hu
  rcases hu with rfl | rfl
  · cases b <;> simp_all [CTy.join, CTy.same, CTy.hasErr, CTy.ownedIn]
  · cases a <;> simp_all [CTy.join, CTy.same, CTy.hasErr, CTy.ownedIn]

theorem tm_getD_of {A B : Array Local} {id : Nat}
    (h : ∀ (id : Nat) (l : Local), A[id]? = some l → B[id]? = some l) (hlt : id < A.size) :
    B.getD id default = A.getD id default := by
  have hA : A[id]? = some A[id] := Array.getElem?_eq_getElem hlt
  simp only [Array.getD_eq_getD_getElem?, hA, h id _ hA, Option.getD_some]

theorem tm_find_pre {Γ : W2.Ctx} {x : String} {e : W2.Entry} : ∀ (L : List (String × Ty)),
    W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) x = some e →
    (∃ b ∈ L, e = .loc b.2 true) ∨ ((∀ b ∈ L, b.1 ≠ x) ∧ W2.Ctx.find Γ x = some e)
  | [], h => Or.inr ⟨(fun _ h => nomatch h), h⟩
  | b :: L, h => by
    simp only [List.map_cons, List.cons_append, W2.Ctx.find] at h
    split at h
    · cases h; exact Or.inl ⟨b, List.mem_cons_self, rfl⟩
    · rename_i hb
      rcases tm_find_pre L h with ⟨b', hb', he⟩ | ⟨hn, hf⟩
      · exact Or.inl ⟨b', List.mem_cons_of_mem _ hb', he⟩
      · refine Or.inr ⟨fun b' hb' => ?_, hf⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · simpa using hb
        · exact hn b' hb'

theorem tm_find_pre_none {Γ : W2.Ctx} {x : String} : ∀ (L : List (String × Ty)), (∀ b ∈ L, b.1 ≠ x) →
    W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) x = W2.Ctx.find Γ x
  | [], _ => rfl
  | b :: L, h => by
    have hb : (b.1 == x) = false := by simpa using h b List.mem_cons_self
    simp only [List.map_cons, List.cons_append, W2.Ctx.find, hb, Bool.false_eq_true, ite_false]
    exact tm_find_pre_none L fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-- An arm body's abort points once its binders' scope ends: none goes through a binder (a local
weir declares, not a capability). -/
theorem tm_tailArr_drop {a s1 : St} {Δ : W2.Ctx} {e : Check.Eff} {arr : List W2.Arr}
    {pre : List (String × Binding)} (bs : List (String × Ty))
    (hb : binds s1.ctx = pre ++ binds a.ctx) (hloc : ∀ q ∈ pre, ∃ id, q.2 = .loc id)
    (hnm : ∀ b ∈ bs, ∃ q ∈ pre, q.1 = b.1)
    (h : TailArr s1 (W2.pushBinds bs Δ) e arr) : TailArr a Δ e (arr.map (adrop bs.length)) := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨hs, ci, hci, hc⟩ := h r' hr'
  rw [hb, List.find?_append] at hci
  cases hf : pre.find? (·.1 == r'.cap) with
  | some q =>
    rw [hf] at hci
    obtain ⟨id, hid⟩ := hloc q (List.mem_of_find?_eq_some hf)
    simp [hid] at hci
  | none =>
    rw [hf] at hci
    have hn := List.find?_eq_none.mp hf
    refine ⟨hs, ci, by simpa [adrop] using hci, fun sg hsg => hc sg ?_⟩
    rw [Soundness.pushBinds_eq, tm_find_pre_none]
    · exact hsg
    · intro b hb e'
      obtain ⟨q, hq, hqe⟩ := hnm b (List.mem_reverse.mp hb)
      exact hn q hq (by simp [hqe, e'])

theorem tm_maskOf_pre {Γ : W2.Ctx} {mk : List Bool} {x : String} (h : maskOf Γ mk x = false) :
    ∀ (L : W2.Ctx) (m : Nat), L.length = m → maskOf (L ++ Γ) (List.replicate m false ++ mk) x = false
  | [], _, hm => by subst hm; exact h
  | (y, e) :: L, m, hm => by
    subst hm
    simp only [List.cons_append, List.length_cons, List.replicate_succ, maskOf]
    split
    · rfl
    · exact tm_maskOf_pre h L _ rfl

theorem tm_declsSt_ctx (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    (declsSt o ds a).ctx.guards = a.ctx.guards ∧ (declsSt o ds a).ctx.resumeTy = a.ctx.resumeTy ∧
      ∀ (id : Nat) (l : Local), a.ctx.locals[id]? = some l → (declsSt o ds a).ctx.locals[id]? = some l
  | [], _ => ⟨rfl, rfl, fun _ _ h => h⟩
  | d :: ds, a => by
    obtain ⟨h1, h2, h3⟩ := tm_declsSt_ctx o ds (seqDecl a d.1 d.2.1 d.2.2.1 d.2.2.2 o)
    exact ⟨h1, h2, fun id l h => h3 id l (seqDecl_locExt.same id l h)⟩

theorem tm_contUses_mem {k : String} : ∀ {es : List Expr}, contUsesS k es = true →
    ∀ e ∈ es, contUseS k e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [contUsesS, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact tm_contUses_mem h.2 e' he

theorem tm_tails_mem {k : String} : ∀ {es : List Expr}, tailsS k es = true →
    ∀ e ∈ es, tailS k e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [tailsS, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact tm_tails_mem h.2 e' he

theorem tm_noDivs_append : ∀ (a b : List Expr), W3.noDivs (a ++ b) = (W3.noDivs a && W3.noDivs b)
  | [], _ => by simp [W3.noDivs]
  | e :: a, b => by simp [W3.noDivs, tm_noDivs_append a b, Bool.and_assoc]

theorem tm_cancelsAny_append : ∀ (a b : List Expr),
    W2.cancelsAny (a ++ b) = (W2.cancelsAny a || W2.cancelsAny b)
  | [], _ => by simp [W2.cancelsAny]
  | e :: a, b => by simp [W2.cancelsAny, tm_cancelsAny_append a b, Bool.or_assoc]

theorem tm_joinArms_never {s : St} {Γ : W2.Ctx} {e : Check.Eff} :
    ∀ (os : List W2.Out) (o : W2.Out), o.ty = .never → TailArr s Γ e o.arr →
    (∀ x ∈ os, x.ty = .never ∧ TailArr s Γ e x.arr) →
    ∃ J, W2.joinArms p o os = some J ∧ J.ty = .never ∧ TailArr s Γ e J.arr
  | [], o, h1, h2, _ => ⟨o, rfl, h1, h2⟩
  | o' :: os, o, h1, h2, h => by
    obtain ⟨h3, h4⟩ := h o' List.mem_cons_self
    obtain ⟨J, hJ, hJ1, hJ2⟩ := tm_joinArms_never os ⟨o'.ty, o'.ctx, o.arr ++ o'.arr, o'.os⟩ h3
      (h2.append h4) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨J, ?_, hJ1, hJ2⟩
    simp only [W2.joinArms, W2.joinOut, h1, ite_true, Option.bind_some]
    exact hJ

/-! ## Joined flows -/

/-- A flow that is dead or owns no must-destroy local `a` binds. -/
def TmFree (p : Program) (a : St) (f : Flow) : Prop :=
  f.dead = true ∨ ∀ id ∈ locIds (binds a.ctx),
    Check.mustDestroy p (a.ctx.locals.getD id default).ty = true → f.get id = false

theorem tm_free_merge {s1 sE : St} {a b j : Flow} (hm : SeqMerge sE a b j)
    (hloc : ∀ (id : Nat) (l : Local), s1.ctx.locals[id]? = some l → sE.ctx.locals[id]? = some l)
    (hlt : ∀ id ∈ locIds (binds s1.ctx), id < s1.ctx.locals.size) (hp : sE.prog = p)
    (h : TmFree p s1 j) : TmFree p s1 a ∧ TmFree p s1 b := by
  rcases hm with ⟨ha, rfl⟩ | ⟨-, hb, rfl⟩ | ⟨ha, hb, hj, hget, hmd, -⟩
  · exact ⟨Or.inl ha, h⟩
  · exact ⟨h, Or.inl hb⟩
  · rcases h with h | h
    · rw [hj] at h; cases h
    · have key : ∀ id ∈ locIds (binds s1.ctx),
          Check.mustDestroy p (s1.ctx.locals.getD id default).ty = true → a.get id = false ∧ b.get id = false := by
        intro id hid hmdt
        have hj0 := h id hid hmdt
        have hlt' := hlt id hid
        have hl : s1.ctx.locals[id]? = some s1.ctx.locals[id] := Array.getElem?_eq_getElem hlt'
        have hgd : s1.ctx.locals.getD id default = s1.ctx.locals[id] := by
          simp only [Array.getD_eq_getD_getElem?, hl, Option.getD_some]
        have heq := hmd id _ (hloc id _ hl) (by rw [hp, ← hgd]; exact hmdt)
        rw [hget] at hj0
        cases h1 : a.get id <;> cases h2 : b.get id <;> simp_all
      exact ⟨Or.inr fun id hid hm => (key id hid hm).1, Or.inr fun id hid hm => (key id hid hm).2⟩

theorem tm_merge_live {s : St} {a b j : Flow} (hm : SeqMerge s a b j)
    (h : a.dead = false ∨ b.dead = false) : j.dead = false := by
  rcases hm with ⟨ha, rfl⟩ | ⟨ha, -, rfl⟩ | ⟨-, -, hj, -⟩
  · rcases h with h | h
    · rw [ha] at h; cases h
    · exact h
  · exact ha
  · exact hj

/-! ## One arm, as a tail -/

set_option maxHeartbeats 4000000 in
/-- One arm of a `match` on an enum, after `matchArmPat` accepted it: its body a tail. -/
theorem tm_arm (hTB : TailB p C n) {cm : Int} {mk : List Bool} {Δ : W2.Ctx}
    {en : EnumDecl} {pat : Pat} {body : Expr} {vd : VariantDecl} {sOs : List Nat}
    {sOwner : Check.Owner} {a : St} {k : String} {T : Ty} {kd : Kind} {β : Type}
    {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop} (hK : ∀ bi os, Fr (K bi os))
    (hkb : 3 * wd body + 1 < n) (htb : tailS k body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hcub : contUseS k body = true)
    (hws : a.ctx.withs = []) (hgs : a.ctx.guards = []) (hrt : a.ctx.resumeTy = none)
    (hcl : ∀ cl, a.ctx.clause = some cl →
      W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧ cl.withTy ≠ .never)
    (hmask : ∀ x, maskOf Δ mk x = false) (hmk0 : true ∉ mk) (hheld : ∀ x t, W2.Ctx.find Δ x ≠ some (.held t))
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
        ∃ o', armOut p C Δ en pat body = some o' ∧ o'.ty = .never ∧ TailArr a Δ bi.eff o'.arr) →
      (W3.noDiv body = true → bi.ty.hasErr = false ∧
        (W2.cancels body = true → bi.ty = .unit ∧ sE.flow.dead = false)) →
      QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders none (some vd) sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hi.mute
  obtain ⟨hrel, hnames⟩ := mbDecls_rel a.prog vd sOs hty pat.binders 0 (by simpa using hl)
  simp only [List.drop_zero] at hrel
  have hlen := UnitF2.length hrel
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_matchBinders hm (hi.winv.prog ▸ hi.winv.mutFree.prog)) fun ids s1 ⟨hs1, hids, hnd⟩ _ _ => ?_)
  generalize hds : mbDecls a.prog (some vd) sOs 0 pat.binders = ds at *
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
  have hiD := decls_inv sOwner hrel a Δ mk hx hi
  have hi1 : Inv p C s1 (W2.pushBinds bs Δ) cm (List.replicate bs.length false ++ mk) := by
    rw [hs1]; exact inv_withScopes (by rw [← hs1, hb1]) hiD (GStack.arm hi.winv.stack sOwner ds)
  have hbt : ∀ b ∈ bs, W2.tyW2 b.2 = true := by
    rw [← hbs]; intro b hb
    obtain ⟨⟨⟨y, l'⟩, t⟩, hm, he⟩ := List.mem_filterMap.mp hb
    by_cases hy : y = "_"
    · simp [hy] at he
    · simp only [hy, ite_false, Option.some.injEq] at he
      subst he; exact hty t (List.of_mem_zip hm).2
  have hbn : bs.map (·.1) = (pat.binders.map (·.1)).filter (· != "_") := by
    rw [← DRel.names hrel, hnames]
  have hkn : ∀ b ∈ bs, b.1 ≠ k := by
    intro b hb e
    have : b.1 ∈ bs.map (·.1) := List.mem_map_of_mem hb
    rw [hbn] at this
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    exact hkb' c hc (hce.trans e)
  have hpre := Soundness.pushBinds_eq bs Δ
  have hloc1 : ∀ (id : Nat) (l : Local), a.ctx.locals[id]? = some l → s1.ctx.locals[id]? = some l := by
    intro id l h; rw [hs1]; exact hsl id l h
  have hmask1 : ∀ x, maskOf (W2.pushBinds bs Δ) (List.replicate bs.length false ++ mk) x = false := by
    intro x; rw [hpre]; exact tm_maskOf_pre (hmask x) _ _ (by simp)
  have hheld1 : ∀ x t, W2.Ctx.find (W2.pushBinds bs Δ) x ≠ some (.held t) := by
    intro x t h; rw [hpre] at h
    rcases tm_find_pre _ h with ⟨b, -, he⟩ | ⟨-, hf⟩
    · cases he
    · exact hheld x t hf
  have hmu1 : ∀ x r, W2.Ctx.find (W2.pushBinds bs Δ) x = some (.ref r) → r.mu = false := by
    intro x r h; rw [hpre] at h
    rcases tm_find_pre _ h with ⟨b, -, he⟩ | ⟨-, hf⟩
    · cases he
    · exact hmu x r hf
  have hcont1 : ∀ x ∈ W2.fv body, x ≠ k → ∀ T' kd' o,
      W2.Ctx.find (W2.pushBinds bs Δ) x ≠ some (.loc (.cont T' kd') o) := by
    intro x hx' hxk T' kd' o h; rw [hpre] at h
    rcases tm_find_pre _ h with ⟨b, hb, he⟩ | ⟨hn, hf⟩
    · simp only [W2.Entry.loc.injEq] at he
      have := hbt b (List.mem_reverse.mp hb)
      rw [← he.1] at this; simp [W2.tyW2] at this
    · refine hcont x hx' hxk (fun c hc hc_ e => ?_) T' kd' o hf
      have : c.1 ∈ bs.map (·.1) := by
        rw [hbn]; exact List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by simpa using hc_⟩
      obtain ⟨b, hb, hbe⟩ := List.mem_map.mp this
      exact hn b (List.mem_reverse.mpr hb) (hbe.trans e.symm)
  have hk1 : W2.Ctx.find (W2.pushBinds bs Δ) k = some (.loc (.cont T kd) true) := by
    rw [hpre, tm_find_pre_none _ (fun b hb => hkn b (List.mem_reverse.mp hb))]; exact hk
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (hTB body hkb s1 (W2.pushBinds bs Δ) cm (List.replicate bs.length false ++ mk) k T kd
      htb hsynb habb hcub (by rw [hs1]; exact hsw.trans hws) (by rw [hs1]; exact hsg.trans hgs)
      (by rw [hs1]; exact hsr.trans hrt) (fun cl h => hcl cl (by rw [hs1] at h; exact hscl ▸ h))
      hmask1 (fun h => by
        rcases List.mem_append.mp h with h | h
        · simp at h
        · exact hmk0 h) hheld1 hmu1 hcont1 hk1 (ImmCtxP.pushBinds bs hsd) (hnsf.pushBinds bs) hi1)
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
    obtain ⟨ob, hob, hobt, hoba⟩ := hend hE
    obtain ⟨hgo, -⟩ := Soundness.chk_gle' (p := p) (C := C) body hob
    have hpop : W2.popBinds p ob.ty bs.reverse ob.ctx = some (ob.ctx.drop bs.reverse.length) :=
      pop_ok (s := s7) (f := s7.flow) (G := fun _ => False) (cm := cm) (R := [])
        (Γ := Δ) (mk := mk) bs.reverse (declsPs a.ctx.locals.size ds).reverse ob.ctx
        (by simp [declsPs_length, hlen]) (by rw [← Soundness.pushBinds_eq]; exact hgo)
        (fun hn => absurd hobt hn)
    rw [List.length_reverse] at hpop
    have hnm : ∀ b ∈ bs, ∃ q ∈ (declsPs a.ctx.locals.size ds).reverse, q.1 = b.1 := by
      intro b hb
      have : b.1 ∈ ds.map (·.1) := by rw [DRel.names hrel]; exact List.mem_map_of_mem hb
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp this
      obtain ⟨id, hid⟩ := declsPs_name _ ds d hd
      exact ⟨_, List.mem_reverse.mpr hid, hde⟩
    have hta := tm_tailArr_drop bs (hb1.trans hbD)
      (fun q hq => (declsPs_mem _ ds q (List.mem_reverse.mp hq)).2) hnm hoba
    refine ⟨⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length), ob.arr.map (adrop bs.length), []⟩, ?_, hobt,
      hta⟩
    simp only [armOut, hbs', hob, hpop]
    simp only [hobt, W2.tyOs_of_not_ref (show W2.isRefTy .never = false from rfl),
      W2.Ctx.reachesFrom_nil, Bool.false_eq_true, ite_false]
  · intro hn
    obtain ⟨h1, h2⟩ := hnd7 hn
    exact ⟨h1, fun hc => ⟨(h2 hc).1, hdead.trans (h2 hc).2⟩⟩

/-! ## The arm loop -/

/-- The arm loop's tail invariant after the arms `done`, from the state `s1` after the scrutinee
in its outcome's context `Δ`: the joined flow `jf` and type `t`; where `jf` is `EndFree`-like or
`t` is `!`, each arm's outcome is `!` with its abort points as `TailArr` says from `s1`, with causes
in the loop's effect; with no code of type `!`, `t` has no error type, and is `()` on a live `jf`
if an arm may cancel. -/
def TmLoop (p : Program) (C : W2.Cert) (en : EnumDecl) (Δ : W2.Ctx) (s1 : St)
    (done : List (Pat × Expr))
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) : Prop :=
  (done = [] ∧ r.2.2.1 = none ∧ r.2.1 = none) ∨
  ∃ jf t ow, r.2.2.1 = some jf ∧ r.2.1 = some (t, ow) ∧
    (TmFree p s1 jf ∨ t = .never → ∃ os, W2.armOuts p C Δ en (done.map (·.1)) (done.map (·.2)) = some os ∧
      ∀ o ∈ os, o.ty = .never ∧ TailArr s1 Δ r.1 o.arr) ∧
    (W3.noDivs (done.map (·.2)) = true → t.hasErr = false ∧
      (W2.cancelsAny (done.map (·.2)) = true → t = .unit ∧ jf.dead = false))

set_option maxHeartbeats 8000000 in
/-- One step of the arm loop, as tails. -/
theorem tm_step (hTB : TailB p C n) {l : Nat} {sty : CTy} {en : EnumDecl}
    {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {s1 : St}
    {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {k : String} {T : Ty} {kd : Kind} {N : List String}
    {e0 : Check.Eff} {done : List (Pat × Expr)} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hi1 : Inv p C s1 Δ cm mk)
    (hkb : 3 * wd body + 1 < n) (htb : tailS k body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hcub : contUseS k body = true)
    (hws : s1.ctx.withs = []) (hgs : s1.ctx.guards = []) (hrt : s1.ctx.resumeTy = none)
    (hcl : ∀ cl, s1.ctx.clause = some cl →
      W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧ cl.withTy ≠ .never)
    (hmask : ∀ x, maskOf Δ mk x = false) (hmk0 : true ∉ mk) (hheld : ∀ x t, W2.Ctx.find Δ x ≠ some (.held t))
    (hmu : ∀ x r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)
    (hcont : ∀ x ∈ W2.fv body, x ≠ k → (∀ b ∈ pat.binders, b.1 ≠ "_" → x ≠ b.1) →
      ∀ T' kd' o, W2.Ctx.find Δ x ≠ some (.loc (.cont T' kd') o))
    (hkb' : ∀ b ∈ pat.binders, b.1 ≠ k) (hk : W2.Ctx.find Δ k = some (.loc (.cont T kd) true))
    (hsd : ImmCtxP (SideNode .frame) Δ) (hnsf : NoSelfFin Δ)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hty : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hF : LoopF p N False s1 e0 (eff, joined, jflow, jos) st)
    (hT : TmLoop p C en Δ s1 done (eff, joined, jflow, jos)) :
    QS (do
      let vd? ← Check.matchArmPat sty (some en) none nu pat
      Check.modifyFlow fun _ => s1.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧ TmLoop p C en Δ s1 (done ++ [(pat, body)]) b' := by
  obtain ⟨-, hF⟩ := hF
  have hpre : st.mute = 0 ∧ Inv p C (seqReset st s1.flow) Δ cm mk ∧ Ctl p s1 (seqReset st s1.flow) := by
    rcases hF with ⟨-, -, rfl⟩ | ⟨jf, -, hc, hw, -, -⟩
    · exact ⟨hi1.mute, hi1, Ctl.refl p _⟩
    · exact ⟨hw.mute, seq_inv_reset (s4 := seqReset st jf) hi1 hc hw fun h fr hfr =>
          ⟨(h fr (hc.frame.symm.trans hfr)).1, fun u F hF => absurd (hw.abKeys u F hF)
            (by rw [hc.withs, hws]; exact List.not_mem_nil)⟩,
        seq_reset_ctl (s4 := seqReset st jf) hc⟩
  obtain ⟨hmst, hia, hca⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome (Or.inl rfl))
  subst hvd'
  have hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd := hvd.symm
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hdone : (done ++ [(pat, body)]).map (·.1) = done.map (·.1) ++ [pat] ∧
      (done ++ [(pat, body)]).map (·.2) = done.map (·.2) ++ [body] := by simp
  refine tm_arm (a := seqReset st s1.flow) (Δ := Δ) hTB (fun _ _ => by fr_tac) hkb htb hsynb habb hcub
    (by rw [hca.withs]; exact hws) (by rw [hca.guards]; exact hgs) (by rw [hca.resumeTy]; exact hrt)
    (fun cl h => hcl cl (by rw [← hca.clause]; exact h))
    hmask hmk0 hheld hmu hcont hkb' hk hsd hnsf hself hia hf (hlen vd rfl) (hty vd (List.mem_of_find?_eq_some hf))
    fun bi os sE hmE hpE hlocE hfree hnd => ?_
  have hos1 : ∀ os0 o', W2.armOuts p C Δ en (done.map (·.1)) (done.map (·.2)) = some os0 →
      armOut p C Δ en pat body = some o' →
      W2.armOuts p C Δ en ((done ++ [(pat, body)]).map (·.1)) ((done ++ [(pat, body)]).map (·.2)) =
        some (os0 ++ [o']) := by
    intro os0 o' h1 h2
    rw [hdone.1, hdone.2, armOuts_snoc _ _ (by simp), h1, Option.bind_some, h2]; rfl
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
  have harm : ∀ e', EffLe bi.eff e' → TmFree p s1 sE.flow ∨ bi.ty = .never →
      ∃ o', armOut p C Δ en pat body = some o' ∧ o'.ty = .never ∧ TailArr s1 Δ e' o'.arr := by
    intro e' he h
    obtain ⟨o', ho', h1, h2⟩ := hfree (h.imp hfreeA id)
    exact ⟨o', ho', h1, (h2.of_binds (seq_ctl_binds hca)).mono he⟩
  have hcv : TmFree p s1 sE.flow ∨ (if sE.flow.dead then CTy.never else bi.ty) = .never →
      TmFree p s1 sE.flow ∨ bi.ty = .never := by
    rintro (h | h)
    · exact Or.inl h
    · rcases armTy_never h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  qs_bindc; apply qs_getFlow; intro _ _
  rcases hT with ⟨rfl, hj0, hJ0⟩ | ⟨jf, t, ow, hj0, hJ0, hA, hB⟩
  · simp only at hj0 hJ0
    subst hj0 hJ0
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    refine qs_pure ⟨_, rfl, Or.inr ⟨sE.flow, _, bi.owner, rfl, rfl, ?_, ?_⟩⟩
    · intro h
      obtain ⟨o', ho', h1, h2⟩ := harm (eff.join bi.eff) (effLe_join_right _ _) (hcv h)
      refine ⟨[o'], hos1 [] o' (by simp [W2.armOuts]) ho', fun o ho => ?_⟩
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
      have h' : (TmFree p s1 jf ∨ t = .never) ∧ (TmFree p s1 sE.flow ∨ bi.ty = .never) := by
        rcases h with h | h
        · obtain ⟨h1, h2⟩ := tm_free_merge hj hlocs (fun id hid => hi1.winv.bindSz id hid) hpE h
          exact ⟨Or.inl h1, Or.inl h2⟩
        · obtain ⟨h1, h2⟩ := tm_join_never ht' h
          exact ⟨Or.inr h1, hcv (Or.inr h2)⟩
      obtain ⟨os0, hos0, hall0⟩ := hA h'.1
      obtain ⟨o', ho', h1, h2⟩ := harm (eff.join bi.eff) (effLe_join_right _ _) h'.2
      refine ⟨os0 ++ [o'], hos1 os0 o' hos0 ho', fun o ho => ?_⟩
      rcases List.mem_append.mp ho with ho | ho
      · exact ⟨(hall0 o ho).1, (hall0 o ho).2.mono (effLe_join_left _ _)⟩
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

end tmatch

/-! ## `match x { pats => bodies }` by value, in tail position -/

set_option maxHeartbeats 16000000 in
theorem tailK_match {p C n} (h : AllLe p C n) (hT : TailsLe p C n) (l : Nat)
    (x : Expr) (pats : List Pat) (bodies : List Expr) :
    3 * wd (.match_ l none x pats bodies) < n + 2 →
    TailAt p C (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro hk s Γ cm mk k T kd htl hsyn hai hcu hws hgs hrt hcl hmask hmk0 hheld hmu hcont hkk hsd hnsf hi
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  have hA := h n (Nat.le_refl n)
  have hTB := (hT n (Nat.le_refl n)).tailB
  have hm := hi.mute
  have hkx : 3 * wd x < n := by
    simp only [wd] at hk; have := Nat.le_max_left (wd x) (wdL bodies); omega
  have htl' := htl
  simp only [tailS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at htl'
  obtain ⟨⟨⟨hlen, hwx⟩, hpk⟩, htbs⟩ := htl'
  have hxS := codeS1_of_w2 _ hwx
  have hcu' := hcu
  simp only [contUseS, Bool.and_eq_true, Bool.not_eq_true'] at hcu'
  obtain ⟨hkfx, hcus⟩ := hcu'
  have hkN : k ∉ W2.fv x := fun hm => by
    have : (W2.fv x).contains k = true := List.contains_iff_mem.mpr hm
    rw [hkfx] at this; cases this
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn'
  obtain ⟨⟨hsynx, hsynbs⟩, hself⟩ := hsyn'
  have hfx : ∀ y ∈ W2.fv x, y ∈ W2.fv (.match_ l none x pats bodies) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  have hvx : Vis Γ mk x := fun y hy => ⟨hmask y, hheld y, fun T' kd' o =>
    hcont y (hfx y hy) (fun e => hkN (e ▸ hy)) T' kd' o, fun _ => hmu y⟩
  have hwbT : ∀ body ∈ bodies, codeT body = true := fun body hb =>
    codeT_of_tailS k body (tm_tails_mem htbs body hb)
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hi.winv.prog ▸ hi.winv.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (qs_and
      (hA.simE x hkx s Γ cm mk hxS hsynx hai.1 hvx (AsgOK.of_nil (asgs_w2 _ hwx))
        (tail_gimm (bfree_w2 _ hwx) takesPayload_of_bfree hsd hnsf)
        hi (GH.nil hgs))
      (hA.ctlE x s (w2T hxS) hi.winv ⟨hsynx, .inl hgs⟩))
      (hA.frE x s hxS hi.winv ⟨hsynx, .inl hgs⟩))
      fun ix s1 ⟨⟨⟨ox, hox, hpx, _⟩, ⟨_, _, hk1, _⟩⟩, hfx⟩ => ?_))
  intro hm1 _
  dsimp only
  have hw1 := hpx.winv
  have hc1 := hpx.ctl
  have harr : TailArr s Γ ix.eff ox.arr := post_tailArr hpx (fun cl h => (hcl cl h).1)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, hnd, hnev, henum, hnon⟩ hm2 _ => ?_)
  by_cases hnv : ox.ty = .never
  · -- a scrutinee `!`: `chk` stops; weir's arms are a frame, and `noDiv` excludes it
    have hoN : W2.chk p C Γ (.match_ l none x pats bodies) = some ⟨.never, ox.ctx, ox.arr, []⟩ := by
      simp [W2.chk, hox, hnv]
    have hnd' : W3.noDiv (.match_ l none x pats bodies) = true → False := fun h => by
      simp only [W3.noDiv, Bool.and_eq_true] at h
      exact chk_live hi.frag x (ctxLive_of_corr hi.corr) hwx h.1.2 hox hnv
    obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
    split
    · qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨(hc1.trans hc2).trans (seq_ctl_dead p _), seq_winv_dead hw2,
        fun _ => ⟨_, hoN, rfl, harr⟩, fun h => (hnd' h).elim⟩
    · qs_bindc; apply qs_getFlow; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (unit_qs_forIn (pats.zip bodies)
          (fun _ r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st)
          (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2 ⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
          fun r st hI _ _ => ?_)
      · intro done a rest r st hL hI
        obtain ⟨pat, body⟩ := a
        obtain ⟨eff, joined, jflow, jos⟩ := r
        have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
        exact step_frame (C := C) hA.ctlB hw2 (hwbT body (List.of_mem_zip hmem).2)
          ⟨synOKL_mem hsynbs body (List.of_mem_zip hmem).2,
            .inl (by rw [(hc1.trans hc2).guards]; exact hgs)⟩
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hI
      · obtain ⟨eff, joined, jflow, jos⟩ := r
        rcases hI with ⟨hle, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, hc3, hw3, -, -⟩⟩
        · dsimp only
          qs_bindc; apply qs_getFlow; intro _ _
          exact qs_pure ⟨hc1.trans hc2, hw2, fun _ => ⟨_, hoN, rfl, harr.mono hle⟩,
            fun h => (hnd' h).elim⟩
        · dsimp only
          qs_bindc; apply qs_modifyFlow; intro _ _
          qs_bindc; apply qs_getFlow; intro _ _
          exact qs_pure ⟨(hc1.trans hc2).trans hc3, hw3, fun _ => ⟨_, hoN, rfl, harr.mono hle⟩,
            fun h => (hnd' h).elim⟩
  · -- a scrutinee of an enum: the arms are tails, joined
    obtain ⟨hcorr1, -, hty, ⟨htw, -⟩, -⟩ := hpx.ok hnv
    rw [hty] at hs2 hnev henum hnon
    rw [of_ne_never htw] at hs2
    simp only [Bool.false_eq_true, ite_false] at hs2
    subst s2
    obtain ⟨nm, hnm⟩ := hnon (of_ne_never htw) (of_ne_err htw)
    have hoty : ox.ty = .enum nm := of_enum htw hnm
    obtain ⟨en, hen, rfl, hcov⟩ := henum nm hnm
    have hp1 : s1.prog = p := hw1.prog
    rw [hp1] at hen
    have hcovOK : W2.coverOK en pats = true := by
      simp only [W2.coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        beq_iff_eq]
      exact ⟨hnd, hcov⟩
    have hgle : Soundness.Ctx.GLe p ox.ctx Γ := Soundness.chk_gle (p := p) (C := C) x hox
    have hi3 := seq_inv_post hi hpx hnv hgle hfx
    have htyp := payload_tyW2 hi.frag hen
    have hk3 : W2.Ctx.find ox.ctx k = some (.loc (.cont T kd) true) :=
      cont_kept hi hkk (hmask k) hkN hk1 (corrX_exNil hcorr1) hgle
    have hmask3 : ∀ y, maskOf ox.ctx mk y = false := fun y => by
      rw [seq_maskOf_gle mk y hgle]; exact hmask y
    have hheld3 : ∀ y t, W2.Ctx.find ox.ctx y ≠ some (.held t) := fun y t h =>
      hheld y t (seq_held_find_gle hgle h)
    have hmu3 : ∀ y r, W2.Ctx.find ox.ctx y = some (.ref r) → r.mu = false := fun y r h =>
      let ⟨r', h', hm'⟩ := ref_find_gle_mu hgle h; hm' ▸ hmu y r' h'
    split
    · rename_i hemp
      have hp0 : pats = [] := List.isEmpty_iff.mp hemp
      subst hp0
      have hb0 : bodies = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hb0
      have hoN : W2.chk p C Γ (.match_ l none x [] []) = some ⟨.never, ox.ctx, ox.arr, []⟩ := by
        simp [W2.chk, hox, hoty, hen, hcovOK, W2.armOuts]
      qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨hc1.trans (seq_ctl_dead p _), seq_winv_dead hw1, fun _ => ⟨_, hoN, rfl, harr⟩,
        fun h => by simp [W3.noDiv] at h⟩
    · rename_i hemp
      qs_bindc; apply qs_getFlow; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (unit_qs_forIn (pats.zip bodies)
          (fun done r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s1 ix.eff r st ∧
            TmLoop p C en ox.ctx s1 done r)
          (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s1
          ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩)
          fun r st hI _ _ => ?_)
      · intro done a rest r st hL ⟨hIF, hIT⟩
        obtain ⟨pat, body⟩ := a
        obtain ⟨eff, joined, jflow, jos⟩ := r
        have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
        have hbm := (List.of_mem_zip hmem).2
        have hpm := (List.of_mem_zip hmem).1
        have hcontb : ∀ y ∈ W2.fv body, y ≠ k → (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) →
            ∀ T' kd' o, W2.Ctx.find ox.ctx y ≠ some (.loc (.cont T' kd') o) := by
          intro y hy hyk hyb T' kd' o hf
          obtain ⟨o', hf'⟩ := seq_loc_find_gle hgle hf
          exact hcont y (by simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hyb))
            hyk T' kd' o' hf'
        have hkb' : ∀ b ∈ pat.binders, b.1 ≠ k := by
          intro b hb e
          have := hpk pat hpm
          simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
          exact this b hb e
        refine qs_mono (qs_and
          (step_frame (C := C) hA.ctlB hw1 (hwbT body hbm)
            ⟨synOKL_mem hsynbs body hbm, .inl (by rw [hc1.guards]; exact hgs)⟩
            (fun y hy hb => by
              simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
            (fun h => h.elim) hIF)
          (tm_step hTB hi3 (wd_match_body hbm hk) (tm_tails_mem htbs body hbm)
            (synOKL_mem hsynbs body hbm) (argsIns_mem hai.2 body hbm) (tm_contUses_mem hcus body hbm)
            (by rw [hc1.withs]; exact hws) (by rw [hc1.guards]; exact hgs)
            (by rw [hc1.resumeTy]; exact hrt) (fun cl h => hcl cl (by rw [← hc1.clause]; exact h))
            hmask3 hmk0 hheld3 hmu3 hcontb hkb' hk3 (hi.chkImm hxS (bfree_w2 _ hwx) hsd hi.corr.instIn hox).1
            (hnsf.gle hgle)
            (fun b hb => hself pat hpm b hb)
            htyp hIF hIT))
          fun r st' ⟨⟨b1, h1, hf1⟩, ⟨b2, h2, hf2⟩⟩ => ?_
        subst h1
        cases h2
        exact ⟨b1, rfl, hf1, hf2⟩
      · obtain ⟨eff, joined, jflow, jos⟩ := r
        obtain ⟨⟨hle, hIF⟩, hIT⟩ := hI
        have hz1 : (pats.zip bodies).map (·.1) = pats := List.map_fst_zip (Nat.le_of_eq hlen)
        have hz2 : (pats.zip bodies).map (·.2) = bodies := List.map_snd_zip (Nat.le_of_eq hlen.symm)
        rcases hIT with ⟨hd0, -, -⟩ | ⟨jf, t, ow, hj0, hJ0, hA', hB'⟩
        · exfalso
          cases pats with
          | nil => exact hemp rfl
          | cons q pats =>
            cases bodies with
            | nil => simp at hlen
            | cons b bodies => simp at hd0
        · simp only at hj0 hJ0
          subst hj0 hJ0
          rcases hIF with ⟨-, h1, -⟩ | ⟨jf', hjf, hc3, hw3, -, -⟩
          · cases h1
          · cases hjf
            dsimp only
            qs_bindc; apply qs_modifyFlow; intro _ _
            qs_bindc; apply qs_getFlow; intro _ _
            refine qs_pure ⟨hc1.trans hc3, hw3, fun hE => ?_, fun hnd => ?_⟩
            · have h' : TmFree p s1 jf ∨ t = .never := by
                rcases hE with hE | hE
                · rcases hE with hd | hall
                  · exact Or.inl (Or.inl hd)
                  · refine Or.inl (Or.inr fun id hid hmdt => ?_)
                    rw [seq_ctl_binds hc1] at hid
                    rw [tm_getD_of hc1.locals.same (hi.winv.bindSz id hid)] at hmdt
                    exact hall id hid hmdt
                · by_cases hd : jf.dead = true
                  · exact Or.inl (Or.inl hd)
                  · right; simpa [hd] using hE
              obtain ⟨os, hos, hall⟩ := hA' h'
              rw [hz1, hz2] at hos
              cases os with
              | nil =>
                exfalso
                cases bodies with
                | nil =>
                  cases pats with
                  | nil => exact hemp rfl
                  | cons => simp at hlen
                | cons b bs => exact armOuts_ne_nil hos
              | cons o os' =>
                obtain ⟨J, hJ, hJt, hJa⟩ := tm_joinArms_never (p := p) os' o
                  (hall o (by simp)).1 (hall o (by simp)).2 (fun y hy => hall y (by simp [hy]))
                have hta : TailArr s Γ eff (ox.arr ++ J.arr) :=
                  (harr.mono hle).append ((hJa.gle hgle).of_binds (seq_ctl_binds hc1))
                refine ⟨⟨J.ty, J.ctx, ox.arr ++ J.arr, J.os⟩, ?_, hJt, hta⟩
                simp [W2.chk, hox, hoty, hen, hcovOK, hos, hJ]
            · simp only [W3.noDiv, Bool.and_eq_true] at hnd
              rw [hz2] at hB'
              obtain ⟨ht, hc⟩ := hB' hnd.2
              refine ⟨by split <;> simp [ht, CTy.hasErr], fun hcan => ?_⟩
              simp only [W2.cancels] at hcan
              obtain ⟨rfl, hl⟩ := hc hcan
              simp [hl]


end KW.Refine
