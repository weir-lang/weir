/-
The clauses at a `with` site (`chkClauses`): what each establishes of W₂'s `clauseOk` (`ClauseAt`),
and the simulation invariant a clause body starts from (`site_inv`).
-/
module

public import KW.Refine.SimWithFinHL
public import KW.Refine.SimWithSiteW2
public import KW.Refine.SimAllDefs
public import KW.Refine.SimCallSpecs
public import KW.Refine.UnitsArr

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

/-- What weir's check of clause `cl` in its handler's body instance (Δ_inst `inst`, W₂ signatures
`sigs`, answer type `withTy`) gives W₂'s `clauseOk`; `eff` collects the clause edges through
Δ_inst, each abort point through one with, per op, a cause that holds by it at its W₂ signature.
A `tail`/`fallible` clause's value of the op's result type borrows only what outlives the clause
(`ValNode`), the perform site's frame: weir's quiet `handedValue` reports a value reaching the
clause's parameters, through whatever its body's locals held (`HandOK`; R-HandOut clause 2,
decisions 3520, 3661). A suspending clause has type `!` and a `()` answer if it may
`cancel`. A `raise` clause's context finds no borrow at a name its body names free: its borrow
parameters are dead, and weir's quiet run names none (decision 1722). -/
def ClauseAt (p : Program) (C : W2.Cert) (h : HandlerDecl) (sigs : List W2.Sig)
    (inst : List CapInfo) (withTy : CTy) (eff : Check.Eff) (cl : Clause) : Prop :=
  ∃ od o, W2.findOp p h.effect cl.op = some od ∧ cl.params.map (·.ty) = od.params.map (·.ty) ∧
    W2.chk p C (clauseCtxR p h sigs cl) cl.body = some o ∧
    (∀ a ∈ o.arr, a.cap = "self" → cl.kind = .fallible ∧
      (a.val = .never ∨ (withTy.same (CTy.of a.val) = true ∧ W4.tyW4 a.val = true))) ∧
    (∀ a ∈ o.arr, a.cap ≠ "self" → a.val = .never ∧
      ∀ (j : Nat) (x : CapParam), h.caps[j]? = some x → x.name = a.cap →
        ∃ ci sg, inst[j]? = some ci ∧ sigs[j]? = some sg ∧
          CauseOps eff ci sg a.ops) ∧
    (cl.kind = .tail ∨ cl.kind = .terminal → o.arr = []) ∧
    (cl.kind = .terminal → o.ty = .never) ∧
    ((cl.kind = .tail ∨ cl.kind = .fallible) → o.ty = .never ∨
      (o.ty = od.ret ∧ o.ctx.mdFree p = true ∧ (∀ n ∈ o.os, ValNode n) ∧
        ∀ n ∈ W2.tyOs o.ty o.os, n = .frame)) ∧
    (cl.kind = .raise → o.ty = .never ∨ (withTy.same (CTy.of o.ty) = true ∧ o.ctx.mdFree p = true)) ∧
    (W2.kindS cl.kind = true → o.ty = .never ∧
      (W2.cancels cl.body = true → withTy.same (CTy.of .unit) = true)) ∧
    (cl.kind = .raise → ∀ x ∈ W2.fv cl.body, ∀ r, (clauseCtxR p h sigs cl).find x ≠ some (.ref r))

theorem ClauseAt.mono {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    {inst : List CapInfo} {withTy : CTy} {e e' : Check.Eff} {cl : Clause}
    (he : EffLe e e')
    (hc : ClauseAt p C h sigs inst withTy e cl) : ClauseAt p C h sigs inst withTy e' cl := by
  obtain ⟨od, o, h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨od, o, h1, h2, h3, h4, fun a ha hs => ?_, h6⟩
  obtain ⟨v1, v3⟩ := h5 a ha hs
  refine ⟨v1, fun j x hj hx => ?_⟩
  obtain ⟨ci, sg, hci, hsg, hc⟩ := v3 j x hj hx
  exact ⟨ci, sg, hci, hsg, hc.mono fun c h => he _ _ h⟩

/-- A clause's escapes: its effect, joined with more where it resumes a body (`chkClause`). -/
theorem effLe_ite_join (c : Bool) (e x : Check.Eff) : EffLe e (if c = true then e.join x else e) := by
  cases c
  · exact EffLe.refl e
  · exact effLe_join_left e x

theorem held_held (f : Check.Fact) : Check.held (Check.held f) = Check.held f := by
  unfold Check.held; split <;> simp_all

theorem lookup_map_lvl {α β : Type} [BEq β] : ∀ {L : List (Int × α)} {f : Int → β} {t : Int},
    t ∈ L.map (·.1) → (L.map fun x => (x.1, f x.1)).lookup t = some (f t)
  | [], _, _, h => by simp at h
  | (a, b) :: L, f, t, h => by
    by_cases ht : t = a
    · subst ht; simp
    · have : (t == a) = false := by simpa using ht
      simp only [List.map_cons, List.lookup, this]
      exact lookup_map_lvl (by simpa [ht] using h)

/-- An edge's causes survive `edgesTo` at a level it picks. -/
theorem edgesTo_why {e : Check.Eff} {pick : Int → Bool} {t : Int} {c : Check.Cause}
    (hp : pick t = true) (h : c ∈ e.abortsWhy (· == t)) : c ∈ (e.edgesTo pick).abortsWhy (· == t) := by
  obtain ⟨⟨s, hm⟩, hc⟩ := mem_abortsWhy.mp h
  have hmem : (t, (none : Option Nat)) ∈ (e.edgesTo pick).aborts := by
    simp only [Check.Eff.edgesTo, List.mem_map, List.mem_filter]
    exact ⟨(t, s), ⟨hm, hp⟩, rfl⟩
  refine mem_abortsWhy.mpr ⟨⟨none, hmem⟩, ?_⟩
  have hl : t ∈ (e.edgesTo pick).aborts.map (·.1) := List.mem_map.mpr ⟨_, hmem, rfl⟩
  have : Check.factAt (e.edgesTo pick).whyA t = Check.held (Check.factAt e.whyA t) := by
    unfold Check.factAt
    have := lookup_map_lvl (f := fun l => Check.held (Check.factAt e.whyA l)) hl
    simp only [Check.Eff.edgesTo] at this ⊢
    rw [this]; rfl
  rw [this, held_held]; exact hc

/-- A cause of the body's edge through Δ_inst is one of the clause's escapes (`chkClause`): they
are the body's effect, or join its edges to levels `≥ 0`. -/
theorem esc_why {c : Bool} {e b : Check.Eff} {t : Int} {x : Check.Cause} (h0 : 0 ≤ t)
    (hb : x ∈ b.abortsWhy (· == t)) (he : c = false → e = b) :
    x ∈ (if c = true then e.join (b.edgesTo fun l => decide (0 ≤ l)) else e).abortsWhy (· == t) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [he rfl]; exact hb
  · exact effLe_join_right _ _ t x (edgesTo_why (by simpa using h0) hb)

/-! ## The relation at a clause's entry -/

/-- A clause parameter's binding: its name, a variable of its type (owned, or a borrow) at level
`lv`. -/
def SPar (s : St) (lv : Int) (q : Param) (b : String × Binding) : Prop :=
  b.1 = q.name ∧ ∃ id, b.2 = .loc id ∧ ParLoc s id q.ty ∧ lvlOf s id = lv

theorem SPar.grow {s s' : St} (hg : UnitGrow s s') {lv : Int} {q : Param} {b : String × Binding}
    (h : SPar s lv q b) : SPar s' lv q b := by
  obtain ⟨h1, id, h2, h3, h4⟩ := h
  exact ⟨h1, id, h2, h3.grow hg, by rw [LocExt.lvl hg.locals h3.size]; exact h4⟩

/-- The parameters' relation over `hc`; a borrow parameter's φ given by `hφ` (decision 2482). -/
theorem site_corr_parsN {p : Program} {s : St} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {o : W2.Node} (hG : ∀ id, ¬ G id) (ho : ImmNode o)
    {bsC : List (String × Binding)} {ΓC : W2.Ctx} {mkC : List Bool}
    (hc : CorrN p s s.flow G X ν cm bsC ΓC mkC) :
    ∀ {qs : List Param} {bs : List (String × Binding)}, UnitF2 (SPar s (cm + 1)) qs bs →
      (∀ id ∈ locIds bs, ∀ t, RefLocOK s id t → PhiFr s s.flow id [o]) →
      CorrN p s s.flow G X ν cm (bs ++ bsC) (qs.map (fun q => (q.name, W2.paramE q.ty o)) ++ ΓC)
        (qs.map (fun q => staleBit (W2.paramE q.ty o)) ++ mkC)
  | _, _, .nil, _ => hc
  | q :: _, (n, b) :: _, .cons ⟨h1, id, h2, h3, h4⟩ h, hφ => by
    dsimp only at h1 h2
    subst h1 h2
    simp only [List.map_cons, List.cons_append]
    have hφ' := fun j hj => hφ j (by simp only [locIds]; exact List.mem_cons_of_mem _ hj)
    rcases h3 with ⟨hr, hl, hf⟩ | hl
    · rw [show W2.paramE q.ty o = .loc q.ty true by simp [W2.paramE, hr]]
      exact .loc hl (by rw [h4]; omega) ⟨fun _ => rfl, fun _ _ => hf⟩ (hG id) (fun _ => rfl)
        (site_corr_parsN hG ho hc h hφ')
    · have hrt : W2.isRefTy q.ty = true := by obtain ⟨-, -, -, -, hrt, -⟩ := hl; exact hrt
      rw [show W2.paramE q.ty o = .ref ⟨q.ty, [o], false, false⟩ by simp [W2.paramE, hrt]]
      exact .ref (RefLocM.of_ok hl rfl) (by rw [h4]; omega)
        (RefOK.stale (fun n hn => by simp at hn; subst hn; exact ho) rfl)
        ((hφ id (by simp [locIds]) q.ty hl).phiRef (fun n hn => by simp at hn; subst hn; exact ho)
          (fun hb hs => by simp [staleBit] at hb hs; exact hb hs.symm)) (site_corr_parsN hG ho hc h hφ')

/-- Parameters named other than `self` push their levels above `ΓC`'s: `nuOf` below them is
`ΓC`'s. -/
theorem site_nuOf_pars {o : W2.Node} {P : Param → String × Binding → Prop}
    {bsC : List (String × Binding)} {ΓC : W2.Ctx} :
    ∀ {qs : List Param} {bs : List (String × Binding)}, UnitF2 (fun q b => b.1 = q.name ∧ P q b) qs bs →
      (∀ q ∈ qs, q.name ≠ "self") → ∀ n < ΓC.length,
      nuOf (bs ++ bsC) (qs.map (fun q => (q.name, W2.paramE q.ty o)) ++ ΓC) n = nuOf bsC ΓC n
  | _, _, .nil, _, _, _ => rfl
  | q :: _, b :: _, .cons _ h, hqs, n, hn => by
    simp only [List.map_cons, List.cons_append]
    rw [nuOf_cons_lt (hqs q (List.mem_cons_self ..)) (by simp; omega)]
    exact site_nuOf_pars h (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')) n hn

/-- The parameters' relation over `hc`; a borrow parameter's φ given by `hφ` (decision 2482). -/
theorem site_corr_pars {p : Program} {s : St} {G : Nat → Prop} {cm : Int} {o : W2.Node}
    (hG : ∀ id, ¬ G id) (ho : ImmNode o)
    {bsC : List (String × Binding)} {ΓC : W2.Ctx} {mkC : List Bool}
    (hc : Corr p s s.flow G cm bsC ΓC mkC) {qs : List Param} {bs : List (String × Binding)}
    (h : UnitF2 (SPar s (cm + 1)) qs bs) (hqs : ∀ q ∈ qs, q.name ≠ "self")
    (hφ : ∀ id ∈ locIds bs, ∀ t, RefLocOK s id t → PhiFr s s.flow id [o]) :
    Corr p s s.flow G cm (bs ++ bsC) (qs.map (fun q => (q.name, W2.paramE q.ty o)) ++ ΓC)
      (qs.map (fun q => staleBit (W2.paramE q.ty o)) ++ mkC) :=
  site_corr_parsN hG ho (hc.widen (fun _ _ h => nuOf_lt h)
    (site_nuOf_pars (P := fun q b => ∃ id, b.2 = .loc id ∧ ParLoc s id q.ty ∧ lvlOf s id = cm + 1)
      h hqs)) h hφ

/-- A parameter whose type carries a borrow has the clause's frame node in its origins
(`chkClause`'s `setOrig id [frame]`, decision 1722). -/
def SOrig (st : St) (ps : List (String × Binding)) : Prop :=
  ∀ id ∈ locIds ps, Check.carriesBorrow st.prog (st.ctx.locals.getD id default).ty = true →
    ∀ f, st.ctx.frame = some f → f ∈ st.flow.orig id

/-- The value parameters' loop after `done` (clause parameters zipped with the op's): declared in
the innermost scope, at level `lv`, owned, fresh; each of the op's parameter type; a borrow one
pointing into the frame. -/
def SInv (s0 : St) (sc : List (String × Binding)) (lv : Int) (done : List (Param × Param))
    (st : St) : Prop :=
  ∃ ps, st.ctx.scopes = ps :: [sc] ∧ UnitGrow s0 st ∧
    UnitF2 (SPar st lv) (done.map (·.1)).reverse ps.reverse ∧
    (∀ id ∈ locIds ps, s0.ctx.locals.size ≤ id ∧ id < st.ctx.locals.size) ∧
    (locIds ps).Nodup ∧ st.ctx.level = lv ∧ (∀ x ∈ done, x.1.ty = x.2.ty) ∧
    st.ctx.resumeTy = s0.ctx.resumeTy ∧ SOrig st ps

/-- `SOrig` past a new parameter `x` at the next local of `st`, in a state `S` that keeps the older
locals, their origins and the frame. -/
theorem SOrig.snoc {st S : St} {ps : List (String × Binding)} {x : String} {t : CTy}
    (hso : SOrig st ps) (hb : ∀ id ∈ locIds ps, id < st.ctx.locals.size)
    (hp : S.prog = st.prog) (hf : S.ctx.frame = st.ctx.frame)
    (hl : ∀ id < st.ctx.locals.size, S.ctx.locals.getD id default = st.ctx.locals.getD id default)
    (ho : ∀ id < st.ctx.locals.size, S.flow.orig id = st.flow.orig id)
    (ht : (S.ctx.locals.getD st.ctx.locals.size default).ty = t)
    (hn : Check.carriesBorrow st.prog t = true → ∀ f, st.ctx.frame = some f →
      f ∈ S.flow.orig st.ctx.locals.size) :
    SOrig S (ps ++ [(x, .loc st.ctx.locals.size)]) := by
  intro id hid hc f hfr
  rw [hp] at hc
  rw [hf] at hfr
  rw [unit_locIds_append] at hid
  rcases List.mem_append.mp hid with hid | hid
  · have hlt := hb id hid
    rw [hl id hlt] at hc
    rw [ho id hlt]
    exact hso id hid hc f hfr
  · simp only [locIds, List.mem_singleton] at hid
    subst hid
    rw [ht] at hc
    exact hn hc f hfr

/-- A clause's borrow parameter has φ at a later state `s` keeping its locals, origins and frame
node, the frame node existing (`chkClause`'s `setOrig id [frame]`, `SOrig`; decision 2482). -/
theorem SOrig.phi {st s : St} {ps : List (String × Binding)} (cl : Clause) (hso : SOrig st ps)
    (hb : ∀ id ∈ locIds ps, id < st.ctx.locals.size) (hl : LocExt st s) (ho : s.flow = st.flow)
    (hf : s.ctx.frame = st.ctx.frame) (hfr : ∃ f, s.ctx.frame = some f) :
    ∀ id ∈ locIds ps, ∀ t, RefLocOK s id t → PhiFr s s.flow id [clauseNode cl] := by
  rintro id hid t ⟨l, hl0, -, hlt, hrt, htw⟩
  refine ⟨fun _ => ?_, fun hm => ?_⟩
  · obtain ⟨f, hf'⟩ := hfr
    refine ⟨f, hf', ?_⟩
    rw [ho]
    refine hso id hid ?_ f (hf ▸ hf')
    obtain ⟨u, rfl⟩ : ∃ u, t = .ref u := by
      cases t <;> first | exact ⟨_, rfl⟩ | (simp [W2.isRefTy] at hrt; done) |
        simp [W4.tyW4, W2.tyW2] at htw
    rw [← LocExt.getD hl (hb id hid), Array.getD_eq_getD_getElem?, hl0]
    simp only [Option.getD_some, hlt]
    rfl
  · unfold clauseNode at hm; split at hm <;> simp at hm

theorem unitDecl_orig (s : St) (x : String) (t : CTy) (line : Nat) (sc : List (String × Binding))
    (rest : List (List (String × Binding))) :
    ∀ id < s.ctx.locals.size, (unitDecl s x t line sc rest).flow.orig id = s.flow.orig id := by
  intro id hid
  simp only [unitDecl, unitPush, Flow.orig_setOrig, Flow.orig_set, ite_eq_right (Nat.ne_of_lt hid)]

/-- One step of the parameter loop: the declaration, then whatever the preamble adds before the
next (a borrow parameter's origins), keeping the older locals' origins. -/
theorem site_sinv_step {s0 st S : St} {sc : List (String × Binding)} {lv : Int}
    {done : List (Param × Param)} {q d : Param} (line : Nat)
    (hq : W4.tyW4 q.ty = true) (hqd : q.ty = d.ty) (h : SInv s0 sc lv done st)
    {ps : List (String × Binding)} (hps : st.ctx.scopes = ps :: [sc])
    (hS : UnitGrow (unitDecl st q.name (CTy.of q.ty) line ps [sc]) S)
    (hsc : S.ctx.scopes = (ps ++ [(q.name, .loc st.ctx.locals.size)]) :: [sc])
    (hrtS : S.ctx.resumeTy = st.ctx.resumeTy)
    (ho : ∀ id < st.ctx.locals.size, S.flow.orig id = st.flow.orig id)
    (hn : Check.carriesBorrow st.prog (CTy.of q.ty) = true → ∀ f, st.ctx.frame = some f →
      f ∈ S.flow.orig st.ctx.locals.size) :
    SInv s0 sc lv (done ++ [(q, d)]) S := by
  obtain ⟨ps', hsc', hg, hr, hb, hnd, hlv, hty', hrt, hso⟩ := h
  rw [hsc'] at hps
  cases hps
  have hgd := unitGrow_decl st q.name (CTy.of q.ty) line ps [sc]
  have hg1 := hgd.trans hS
  have hn1 : st.ctx.locals.size < (unitDecl st q.name (CTy.of q.ty) line ps [sc]).ctx.locals.size := by
    simp [unitDecl, unitPush]
  refine ⟨ps ++ [(q.name, .loc st.ctx.locals.size)], hsc, hg.trans hg1, ?_, ?_, ?_,
    hg1.level.trans hlv, ?_, hrtS.trans hrt, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
    refine .cons ⟨rfl, _, rfl, (unit_parLoc hq).grow hS, ?_⟩ (hr.mono fun _ _ h => h.grow hg1)
    rw [LocExt.lvl hS.locals hn1]
    simp [lvlOf, unitDecl, unitPush, hlv]
  · intro id hid
    rw [unit_locIds_append] at hid
    rcases List.mem_append.mp hid with hid | hid
    · have := hb id hid
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hg1.locals.size⟩
    · simp only [locIds, List.mem_singleton] at hid; subst hid
      exact ⟨hg.locals.size, Nat.lt_of_lt_of_le hn1 hS.locals.size⟩
  · rw [unit_locIds_append]
    refine List.nodup_append.mpr ⟨hnd, by simp [locIds], ?_⟩
    intro a ha b hb' e
    simp only [locIds, List.mem_singleton] at hb'
    have := (hb a ha).2
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hty' x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hqd
  · refine hso.snoc (fun id hid => (hb id hid).2) hg1.keeps.prog hg1.frame
      (fun id hid => LocExt.getD hg1.locals hid) ho ?_ hn
    rw [LocExt.getD hS.locals hn1]
    simp [unitDecl, unitPush]

/-- A parameter whose type carries no borrow. -/
theorem site_sinv_val {s0 st : St} {sc : List (String × Binding)} {lv : Int}
    {done : List (Param × Param)} {q d : Param} (line : Nat)
    (hq : W4.tyW4 q.ty = true) (hqd : q.ty = d.ty) (h : SInv s0 sc lv done st)
    {ps : List (String × Binding)} (hps : st.ctx.scopes = ps :: [sc])
    (hcb : Check.carriesBorrow st.prog (CTy.of q.ty) = false) :
    SInv s0 sc lv (done ++ [(q, d)]) (unitDecl st q.name (CTy.of q.ty) line ps [sc]) :=
  site_sinv_step line hq hqd h hps (UnitGrow.refl _) rfl rfl (unitDecl_orig _ _ _ _ _ _)
    fun hc => absurd hc (by rw [hcb]; decide)

/-- A borrow parameter: its origins are the frame node `fr`. -/
theorem site_sinv_ref {s0 st : St} {sc : List (String × Binding)} {lv : Int}
    {done : List (Param × Param)} {q d : Param} (line : Nat)
    (hq : W4.tyW4 q.ty = true) (hqd : q.ty = d.ty) (h : SInv s0 sc lv done st)
    {ps : List (String × Binding)} (hps : st.ctx.scopes = ps :: [sc]) {fr : Nat}
    (hfr : st.ctx.frame = some fr) :
    SInv s0 sc lv (done ++ [(q, d)])
      { unitDecl st q.name (CTy.of q.ty) line ps [sc] with
        flow := (unitDecl st q.name (CTy.of q.ty) line ps [sc]).flow.setOrig st.ctx.locals.size [fr] } :=
  site_sinv_step line hq hqd h hps (unitGrow_setOrig _ _ _) rfl rfl
    (fun id hid => by
      dsimp only
      rw [Flow.orig_setOrig]
      simp only [Nat.ne_of_lt hid, ↓reduceIte]
      exact unitDecl_orig _ _ _ _ _ _ id hid)
    fun _ f hf => by
      rw [hfr] at hf
      cases hf
      dsimp only
      rw [Flow.orig_setOrig]
      simp

theorem site_find_append_none {x : String} {rest : W2.Ctx} {f : Param → W2.Entry} :
    ∀ (qs : List Param), (∀ q ∈ qs, q.name ≠ x) →
      W2.Ctx.find (qs.map (fun q => (q.name, f q)) ++ rest) x = W2.Ctx.find rest x
  | [], _ => rfl
  | q :: qs, h => by
    have hq : (q.name == x) = false := by simpa using h q List.mem_cons_self
    simp only [List.map_cons, List.cons_append, W2.Ctx.find, hq]
    exact site_find_append_none qs fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- A clause's context that does not suspend: parameters, `self`, Δ_inst's `capE` entries
(decision 2483). -/
theorem site_clauseCtx {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    (hk : W2.kindS cl.kind = false) :
    clauseCtxR p h sigs cl = cl.params.reverse.map (fun q => (q.name, W2.paramE q.ty (clauseNode cl))) ++
      ("self", W2.selfE p h false) :: ((h.caps.map (·.name)).zip sigs).reverse.map
        fun x => (x.1, capE p x.2) := by
  rw [clauseCtxR_of_kindS hk]
  simp [W2.paramsCtx, capsCtxE, List.zip_map_left, List.map_reverse, Function.comp_def]

/-- A suspending clause's context: its `cont k` binder as an innermost parameter (decision 2483:
Δ_inst's `capE` entries). -/
theorem site_clauseCtx_susp {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {k : String} {od : OpDecl} (hk : W2.kindS cl.kind = true) (hc : cl.cont = some k)
    (hod : W2.findOp p h.effect cl.op = some od) :
    clauseCtxR p h sigs cl = (cl.params ++ [(⟨k, .cont od.ret cl.kind⟩ : Param)]).reverse.map
        (fun q : Param => (q.name, W2.paramE q.ty (clauseNode cl))) ++
      ("self", W2.selfE p h false) :: ((h.caps.map (·.name)).zip sigs).reverse.map
        fun x => (x.1, capE p x.2) := by
  have he : W2.paramE (.cont od.ret cl.kind) (clauseNode cl) = .loc (.cont od.ret cl.kind) true := by
    simp [W2.paramE, W2.isRefTy]
  unfold clauseCtxR
  rw [hc, hod]
  simp [hk, he, W2.paramsCtx, capsCtxE, List.zip_map_left, List.map_reverse, Function.comp_def]

/-- A capability in a clause's context is at one of the pair's signatures. -/
theorem site_clauseCtx_cap {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {x : String} {sg : W2.Sig} (hx : capSig (W2.Ctx.find (clauseCtxR p h sigs cl) x) = some sg) :
    sg ∈ sigs := by
  obtain ⟨e, hx, hse⟩ := capSig_some hx
  obtain ⟨pre, hpre, heq⟩ := clauseCtxR_eq p h sigs cl
  obtain ⟨y, hy⟩ := unit_find_mem_ctx (heq ▸ hx)
  rcases List.mem_append.mp hy with hy | hy
  · have := hpre _ hy; dsimp only at this; rw [this] at hse; cases hse
  rcases List.mem_cons.mp hy with he | hy
  · simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    rcases selfE_false_cases p h with e | e <;> rw [e] at hse <;> cases hse
  · obtain ⟨cp, sg', hz, he⟩ := capsCtxE_mem hy
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [capSig_capE] at hse; cases hse
    exact (List.of_mem_zip hz).2

/-- The W₂ signature a clause's context binds Δ_inst capability `j`'s name at (names distinct;
by `capSig`, decision 2483). -/
theorem site_clauseCtx_sig {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {x : String} {sg : W2.Sig} {j : Nat} {cp : CapParam} (hnd : (h.caps.map (·.name)).Nodup)
    (hfx : capSig (W2.Ctx.find (clauseCtxR p h sigs cl) x) = some sg) (hc : h.caps[j]? = some cp)
    (hn : cp.name = x) (hj : j < sigs.length) : sigs[j]? = some sg := by
  obtain ⟨pre, hpre, heq⟩ := clauseCtxR_eq p h sigs cl
  have h1 : (W2.capsCtx h.caps sigs).find x = some (.cap sg) := by
    refine unit_capsCtx_cap ?_
    rw [← capSig_capsCtxE p]
    refine unit_capSig_append (A := pre ++ [("self", W2.selfE p h false)]) ?_
      (by rw [heq] at hfx; simpa using hfx)
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hpre e he
    · simp only [List.mem_singleton] at he; subst he
      rcases selfE_false_cases p h with e | e <;> simp only [e] <;> rfl
  have h2 := unit_find_capsCtx hnd hc (List.getElem?_eq_getElem hj)
  rw [hn, h1] at h2
  cases h2
  exact List.getElem?_eq_getElem hj

end KW.Refine
