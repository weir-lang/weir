/-
Eval-mode steps on locals: reads, struct literals, discards, forgets and destroys (moving a local's
value out).
-/
module

public import KW.Soundness.EvalFacts
public import KW.Soundness.TagFrame
public import KW.Soundness.StepBorrow

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Moving a local's value out -/

theorem glueOk_spec {sd : StructDecl} {body : Expr} (h : glueOk p C sd = true)
    (hd : sd.drop = some body) :
    ∃ o, chk p C [("self", .other)] body = some o ∧ (o.ty = .unit ∨ o.ty = .never) ∧ o.ab = false := by
  unfold glueOk at h
  simp only [hd, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · contradiction
  · rename_i o ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨o, ho, h.1, h.2⟩

/-- R-Kinds: a bitcopy struct is not linear and has no drop glue, so consuming a copy of one
runs nothing. -/
theorem bitcopy_kinds {n : String} (hck : check₂ p C = true) (hb : bitcopy p n = true) :
    isLinear p n = false ∧ (findStruct p n).bind (·.drop) = none := by
  unfold bitcopy at hb
  cases hf : findStruct p n with
  | none => simp [hf] at hb
  | some sd =>
    simp only [hf, Option.any_some] at hb
    have hg := (check₂_spec hck).2.1 sd (List.mem_of_find?_eq_some hf)
    unfold glueOk at hg
    simp only [hb, Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
    obtain ⟨⟨-, hdes, hnone⟩, -⟩ := hg
    refine ⟨?_, by simp [Option.isNone_iff_eq_none.mp hnone]⟩
    simp only [isLinear, hf, Option.any_some, hdes]
    decide

/-- W₂ drop glue takes no capabilities. -/
theorem glue_noCaps {n : String} (hck : check₂ p C = true) :
    ((findStruct p n).map (·.dropCaps)).getD [] = [] := by
  cases hf : findStruct p n with
  | none => rfl
  | some sd =>
    have hg := (check₂_spec hck).2.1 sd (List.mem_of_find?_eq_some hf)
    unfold glueOk at hg
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hg
    simpa using hg.1.1

/-- A struct value is its object, with or without fields (F1). Restated from "an `obj`". -/
theorem vty_struct {σ : Store} {v : Value} {n : String} (h : VTy p σ v (.struct n)) :
    ∃ o ob, (v = .obj o ∨ ∃ fs, v = .fobj o fs) ∧ σ.objs[o]? = some ob ∧ ob.ty = n := by
  cases v with
  | obj o =>
    simp only [VTy] at h
    obtain ⟨ob, h1, h2⟩ := h
    exact ⟨o, ob, .inl rfl, h1, h2⟩
  | fobj o fs =>
    simp only [VTy] at h
    obtain ⟨ob, -, h1, h2, -⟩ := h
    exact ⟨o, ob, .inr ⟨fs, rfl⟩, h1, h2⟩
  | _ => simp [VTy] at h

theorem count_take {cells : List Cell} {c : Nat} {cell : Cell} {v : Value}
    (hc : cells[c]? = some cell) (hv : cell.val = some v) (o : Nat) :
    (cellObjs (upd cells c fun y => { y with val := none })).count o + (valObjs v).count o =
      (cellObjs cells).count o := by
  have := count_cellObjs_upd o cells c (fun y => { y with val := none }) cell hc
  simp only [cellValObjs, hv, List.count_nil] at this
  omega

/-- A local `find` sees is at some level. -/
private theorem ent_of_find {x : String} {e : Entry} :
    ∀ {Γ : Ctx}, Γ.find x = some e → ∃ n, Γ.ent n = some e
  | [], h => by simp [Ctx.find] at h
  | (y, e') :: Γ, h => by
    by_cases hyx : y = x
    · subst hyx
      simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨Γ.length, by rw [Ctx.ent_cons]; simp⟩
    · have hf : Ctx.find Γ x = some e := by simpa [Ctx.find, hyx] using h
      obtain ⟨n, hn⟩ := ent_of_find hf
      exact ⟨n, by rw [Ctx.ent_cons]; simp [Ctx.ent_lt hn, hn]⟩

/-- Only borrow locals have borrow types. -/
private theorem nonRef_of_find {σ : Store} {Γ : Ctx} {env : Env} {x : String} {e : Entry} {t : Ty}
    (hcr : CellRooted p σ Γ env) (hf : Γ.find x = some e) (he : Entry.ty? e = some t)
    (hne : ∀ r, e ≠ .ref r) : isRefTy t = false := by
  obtain ⟨n, hn⟩ := ent_of_find hf
  cases ht : isRefTy t
  · rfl
  · obtain ⟨r, hr⟩ := hcr.refTy n e t hn he ht
    exact absurd hr (hne r)

/-- The only level whose cell is the one `lookup` finds for `x` is the level of the binding of `x`
`find` sees (the environment's cells are distinct). -/
private theorem ent_of_cell {σ : Store} {x : String} {e : Entry} {c n : Nat} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → (cellsOf env).Pairwise (· > ·) →
      Γ.find x = some e → lookup env x = some (.cell c) → envAt env n = some (.cell c) →
      Γ.ent n = some e
  | [], [], _, _, h, _, _ => by simp [Ctx.find] at h
  | (y, e') :: Γ, (y', b') :: env, ⟨hy, _, hr⟩, hpw, hf, hl, hn => by
    subst hy
    have hlen := real_length hr
    have hpw' : (cellsOf env).Pairwise (· > ·) := by
      cases b' <;> simp only [cellsOf, List.pairwise_cons] at hpw <;> first | exact hpw.2 | exact hpw
    rw [envAt_cons] at hn
    rw [Ctx.ent_cons, hlen]
    by_cases hyx : y = x
    · subst hyx
      simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at hf
      subst hf
      simp only [lookup, List.find?_cons] at hl
      simp at hl
      subst hl
      simp only [cellsOf, List.pairwise_cons] at hpw
      split at hn
      · have := hpw.1 c (envAt_cell_mem hn); omega
      · split at hn
        · rename_i h2; simp [h2]
        · cases hn
    · have hf' : Ctx.find Γ x = some e := by simpa [Ctx.find, hyx] using hf
      have hl' : lookup env x = some (.cell c) := by rw [lookup_skip hyx] at hl; exact hl
      split at hn
      · rename_i h1; simp [h1, ent_of_cell hr hpw' hf' hl' hn]
      · split at hn
        · cases hn
          simp only [cellsOf, List.pairwise_cons] at hpw
          have := hpw.1 c (lookup_cell_mem hl'); omega
        · cases hn
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => absurd h id

/-- Moving a non-copy owned local out of its cell keeps the borrow locals rooted: no borrow local
sees the emptied cell's value, and no local of a copy type had that cell. -/
private theorem cellRooted_take {σ σ' : Store} {Γ : Ctx} {env : Env} {x : String} {c : Nat}
    {cell : Cell} {t : Ty} (hr : Real p C σ Γ env) (hpw : (cellsOf env).Pairwise (· > ·))
    (hl : lookup env x = some (.cell c)) (hf : Γ.find x = some (.loc t true))
    (hnc : copyTy p t = false) (hc' : σ'.cells[c]? = some { cell with val := none })
    (hoth : ∀ c', c' ≠ c → σ'.cells[c']? = σ.cells[c']?) (hi : σ'.insts = σ.insts)
    (hil : InstsLe σ σ') (hwr : σ'.writes = σ.writes) (h : CellRooted p σ Γ env) :
    CellRooted p σ' (Γ.disown x) env := by
  have h1 := cellRooted_pw (Ctx.Pw.disown (p := p) x Γ) h
  have hback : ∀ (c1 : Nat) (cl' : Cell), σ'.cells[c1]? = some cl' → cl'.val = none ∨
      σ.cells[c1]? = some cl' :=
    fun c1 cl' h => by
      by_cases hc1 : c1 = c
      · subst hc1; rw [hc'] at h; cases h; exact .inl rfl
      · exact .inr (by rw [← hoth c1 hc1]; exact h)
  have hvals : ∀ (c1 : Nat) (cl' : Cell), σ'.cells[c1]? = some cl' → cl'.val = none ∨
      ∃ cl : Cell, σ.cells[c1]? = some cl ∧ cl.val = cl'.val := fun c1 cl' h =>
    (hback c1 cl' h).imp_right fun h' => ⟨cl', h', rfl⟩
  refine ⟨fun n r c0 cell0 v hn hce hcell hv => ?_, h1.refTy,
    fun n r c0 cell0 v hn hm hlv hce hcell hv => ?_, fun n e t' c0 hn he ht hce => ?_,
    fun n r c0 cell0 v hn hmu hlv hce hcell hv => ?_,
    fun n r c0 cell0 v hn hmu hlv hce hcell hv => ?_,
    fun n r c0 cell0 v hn hm hce hcell hv => ?_,
    h1.free.mono hil, h1.fin.mono hil fun _ _ hl => real_cap_lt hr hl,
    h1.reach.mono hil fun _ _ hl => real_inst_lt hr hl,
    h1.res.mono hil fun _ _ hl => real_inst_lt hr hl, h1.capI,
    Cover.mono hil (fun _ _ hl => real_inst_lt hr hl) h1.cover, h1.selfU,
    h1.pres.mono hil (fun _ _ hl => real_inst_lt hr hl) (SelfKeep.of_keep (InstKeep.of_insts hi))⟩
  · by_cases hcc : c0 = c
    · subst hcc
      rw [hc'] at hcell; cases hcell; simp at hv
    · rw [hoth c0 hcc] at hcell; exact (h1.val n r c0 cell0 v hn hce hcell hv).mono hil
  · by_cases hcc : c0 = c
    · subst hcc
      rw [hc'] at hcell; cases hcell; simp at hv
    · rw [hoth c0 hcc] at hcell; exact h1.mu n r c0 cell0 v hn hm hlv hce hcell hv
  · by_cases hcc : c0 = c
    · subst hcc
      have hent := ent_of_cell hr hpw hf hl hce
      have h2 := Ctx.Pw.entTy (Ctx.Pw.disown (p := p) x Γ) n
      rw [Ctx.entTy_of_ent hn, Ctx.entTy_of_ent hent, he] at h2
      simp only [Entry.ty?, Option.some.injEq] at h2
      subst h2
      rw [hnc] at ht; cases ht
    · rw [hoth c0 hcc]; exact h1.copy n e t' c0 hn he ht hce
  · by_cases hcc : c0 = c
    · subst hcc
      rw [hc'] at hcell; cases hcell; simp at hv
    · rw [hoth c0 hcc] at hcell
      exact epochOK_mono (fun _ _ _ _ _ hx => ⟨by simpa [Excl, hi] using hx,
        (EntAll.of_insts hi) _⟩) (VarOK.of_vals hvals)
        (FVarOK.mono fun _ _ _ _ _ _ _ hx =>
          ⟨by simpa [Excl, hi] using hx, (FldAll.of_insts hi) _ _⟩)
        (fun _ hx => by simpa [Excl, hi] using hx) (sf_frozenOK_back hback hi hwr)
        (ShKeep.of_eq hi hwr)
        (h1.epoch n r c0 cell0 v hn hmu hlv hce hcell hv)
  · by_cases hcc : c0 = c
    · subst hcc
      rw [hc'] at hcell; cases hcell; simp at hv
    · rw [hoth c0 hcc] at hcell
      exact VarOK.of_vals hvals (h1.muVar n r c0 cell0 v hn hmu hlv hce hcell hv)
  · by_cases hcc : c0 = c
    · subst hcc
      rw [hc'] at hcell; cases hcell; simp at hv
    · rw [hoth c0 hcc] at hcell; exact h1.muInst n r c0 cell0 v hn hm hce hcell hv

/-- After `takeVar` of a non-copy owned local, the context that no longer owns `x` is realized,
and the callers' cells are unchanged. The value taken is no continuation. -/
theorem take_store {s : State} {Γ : Ctx} {env : Env} {x : String} {c : Nat} {cell : Cell} {t : Ty}
    {w : Nat} (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hl : lookup env x = some (.cell c)) (hc : s.cells[c]? = some cell)
    (hvc : ∀ k, cell.val ≠ some (.cont k))
    (hf : Γ.find x = some (.loc t true)) (hnc : copyTy p t = false) {σ' : Store}
    (hcells : σ'.cells = upd s.cells c fun y => { y with val := none })
    (ho : ObjsLe (s.store g) σ')
    (hfl : ∀ (o : Nat) (ob : Obj), (s.store g).objs[o]? = some ob → ∃ ob' : Obj,
      σ'.objs[o]? = some ob' ∧ (ob.destroyed = true → ob'.destroyed = true) ∧
        (ob.leaked = true → ob'.leaked = true))
    (hi : σ'.insts = s.insts) (hpr : σ'.gh = g) (hn : σ'.conts = s.conts)
    (hwr : σ'.writes = s.writes) :
    RealW p C σ' (Γ.disown x) env w ∧ StoreAgree (· < w) (s.store g) σ' := by
  have hwc : w ≤ c := henv.2 c (lookup_cell_mem hl)
  have hoth : ∀ c', c' ≠ c → σ'.cells[c']? = (s.store g).cells[c']? := fun c' h => by
    rw [hcells, getElem?_upd_ne _ _ h]; rfl
  have hcc : σ'.cells[c]? = some { cell with val := none } := by
    rw [hcells, getElem?_upd_eq, hc]; rfl
  have hpr' : σ'.pairs = (s.store g).pairs := congrArg Ghost.pairs hpr
  have hhg : σ'.gh.hops = (s.store g).gh.hops := congrArg Ghost.hops hpr
  have hwo : WritesOff (· < w) (s.store g) σ' := sf_writesOff_eq hwr
  have hr := real_disown (σ := (s.store g)) hc hcc hoth ho (InstsLe.of_eq hi hpr')
    (InstKeep.of_insts hi) henv.1 hl (fun t' h => by rw [hf] at h; cases h)
    (fun r h => by rw [hf] at h; cases h) hreal.real
  have hx' := CellsExt.pw (Ctx.Pw.disown (p := p) x Γ) hreal.ext
  refine ⟨RealW.mk' hr (cellRooted_take hreal.real henv.1 hl hf hnc hcc hoth hi
      (InstsLe.of_eq hi hpr') hwr hreal.rooted) (fun n r c0 cell0 v hn hce hcell hv => by
        by_cases hc0 : c0 = c
        · subst hc0; rw [hcc] at hcell; cases hcell; simp at hv
        · rw [hoth c0 hc0] at hcell
          exact (hx' n r c0 cell0 v hn hce hcell hv).mono ho (InstsLe.of_eq hi hpr')
            (fun c' hc' => hoth c' (by omega))
            (hops_grow_of ho hhg) hwo),
    ⟨fun c' hc' => hoth c' (by omega), ho, InstsLe.of_eq hi hpr', fun c' cell' h => ?_, hfl,
      hn, fun c' cell' k h hv _ => ?_, fun c' cell' k h hv => ?_,
      fun _ _ => ⟨fun c u h => by rw [hhg] at h; exact h, fun _ c u h => by rw [hhg]; exact h⟩,
      hwo⟩⟩
  · by_cases he : c' = c
    · subst he
      have : cell' = cell := Option.some.inj (h.symm.trans hc)
      subst this
      exact ⟨_, hcc, .inr rfl⟩
    · exact ⟨cell', by rw [hoth c' he]; exact h, .inl rfl⟩
  · have he : c' ≠ c := by
      rintro rfl
      have : cell' = cell := Option.some.inj (h.symm.trans hc)
      subst this
      exact hvc k hv
    rw [hoth c' he]; exact h
  · by_cases he : c' = c
    · subst he
      rw [hcc] at h; cases h; simp at hv
    · exact ⟨cell', by rw [← hoth c' he]; exact h, rfl⟩

/-- A store change that logs no write and only empties one cell keeps the pending operands calm. -/
theorem PendFz.of_take {σ σ' : Store} {k : List Frame} {c : Nat}
    (hc : σ'.cells = upd σ.cells c fun y => { y with val := none }) (hwr : σ'.writes = σ.writes) :
    PendFz σ σ' k :=
  PendFz.of_cells hwr fun x _ _ ⟨cl, h1, h2, h3⟩ => by
    rw [hc, getElem?_upd] at h1
    split at h1
    · obtain ⟨cl0, -, rfl⟩ := Option.map_eq_some_iff.mp h1; simp at h3
    · exact ⟨cl, h1, h2, h3⟩

/-- Shared end of `destroy` without glue, `discard` and `forget`: `()` returns, `x` is no longer
owned, and every object still held is still alive. -/
theorem post_taken {s s' : State} {Γ Γk : Ctx} {env : Env} {x : String} {c : Nat} {cell : Cell}
    {t : Ty}
    {v : Value} {w n : Nat} (hwf : WfState p C s) (_hmo : modeObjs s.mode = [])
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hl : lookup env x = some (.cell c)) (hc : s.cells[c]? = some cell) (hv : cell.val = some v)
    (hvc : ∀ k, v ≠ .cont k) (hf : Γ.find x = some (.loc t true)) (hnc : copyTy p t = false)
    (hle : Ctx.Le p (Γ.disown x) Γk) (hkty : KTy p C (s.store g) Γk env .unit [] false w n s.k)
    (hp : s'.prog = s.prog) (hcells : s'.cells = upd s.cells c fun y => { y with val := none })
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) (hk : s'.k = s.k)
    (hobjs : StoreAgree (fun _ => True)
      ⟨s.cells, s.objs, s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩
      ⟨s.cells, s'.objs, s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩)
    (hd : ∀ o ∈ heldObjs { s' with mode := .ret .unit }, ∀ ob, s.objs[o]? = some ob →
      ob.destroyed = false → ∃ ob', s'.objs[o]? = some ob' ∧ ob'.destroyed = false)
    (hwr : s'.writes = s.writes := by rfl) (hfz : s'.frozen = s.frozen := by rfl)
    (hna : s'.noalias = s.noalias := by rfl) (hac : s'.acts = s.acts := by rfl) :
    Post p C (.ret .unit) s' := by
  obtain ⟨hr, hag⟩ := take_store (σ' := (s'.store g)) hreal henv hl hc
    (fun k h => hvc k (Option.some.inj (hv.symm.trans h))) hf hnc
    hcells ⟨hobjs.objs.ty, by simp [State.store, hcells, length_upd], by simp [State.store, hi]⟩
    hobjs.flags hi rfl hn hwr
  refine ⟨hp ▸ hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], false, w, n,
    realW_le hle hr, henv,
    ?_, by rw [show s'.insts = s.insts from hi]; exact hnI,
    hk ▸ FinOK.le hle ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb),
    ValW.of_vty trivial rfl,
    hk ▸ kty_mono_keep (hag.e0 hi) (InstKeep.of_insts hi) (PendFz.of_take hcells hwr) hkty⟩,
    objInv_le hwf.objects (fun o => ?_) hd,
    inv_ret hi hk rfl (Kept.of_agree hag hp) hwf.scope, hfz.trans hwf.frozen,
    hna.trans hwf.noalias, hwf.acts.mono hac (NaKeep.of_insts hi hp),
    hwf.nabnd.same hk (NaFw.cell hcells (fun cell' k h => by
        rw [hc] at h; cases h; rw [hv]; exact fun he => hvc k (Option.some.inj he))
      (fun cell' k h he => by rw [hcells, getElem?_upd_eq, hc] at h; cases h; simp at he)
      hi hn) hac,
    hwf.pend.notEval hk hn fun _ _ h => nomatch h⟩
  · show w ≤ s'.cells.length
    rw [hcells, length_upd]; exact hw
  · have := count_take hc hv o
    simp only [heldObjs, modeObjs, valObjs, hcells, hk, hn, hi, List.count_append, List.count_nil]
    omega

/-- Shared end of `forget` and `destroy` of a copy value (decision 124): the local's cell keeps
its value, and stays owned, and the objects there were are unchanged (a fresh copy may be
appended). -/
theorem post_copy_taken {s s' : State} {Γ Γk : Ctx} {env : Env} {w n : Nat}
    (hwf : WfState p C s) (_hmo : modeObjs s.mode = [])
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hle : Ctx.Le p Γ Γk) (hkty : KTy p C (s.store g) Γk env .unit [] false w n s.k)
    (hp : s'.prog = s.prog) (hc : s'.cells = s.cells) (hi : s'.insts = s.insts)
    (hn : s'.conts = s.conts) (hk : s'.k = s.k)
    (ho : ∀ o, o < s.objs.length → s'.objs[o]? = s.objs[o]?)
    (hwr : s'.writes = s.writes := by rfl) (hfz : s'.frozen = s.frozen := by rfl)
    (hna : s'.noalias = s.noalias := by rfl) (hac : s'.acts = s.acts := by rfl) :
    Post p C (.ret .unit) s' := by
  have ho' : ∀ o ob, s.objs[o]? = some ob → s'.objs[o]? = some ob := fun o ob h => by
    rw [ho o (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hag : StoreAgree (fun _ => True) (s.store g) (s'.store g) :=
    ⟨fun c _ => by simp [State.store, hc], ⟨fun o ob h => ⟨ob, ho' o ob h, rfl⟩,
      by simp [State.store, hc], by simp [State.store, hi]⟩,
      InstsLe.of_eq (by simp [State.store, hi]) rfl,
      fun c cell h => ⟨cell, by simpa [State.store, hc] using h, .inl rfl⟩,
      fun o ob h => ⟨ob, ho' o ob h, id, id⟩, by simp [State.store, hn],
      fun c cell k h _ _ => by simpa [State.store, hc] using h,
      fun c cell k h _ => ⟨cell, by simpa [State.store, hc] using h, rfl⟩,
      fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, sf_writesOff_eq hwr⟩
  refine ⟨hp ▸ hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], false, w, n,
    realW_le hle (realW_mono (hag.weaken fun _ _ => trivial) (SelfKeep.of_insts hi)
      (FldAll.of_insts hi).ref hreal),
    henv, ?_, by rw [show s'.insts = s.insts from hi]; exact hnI,
    hk ▸ FinOK.le hle hfb, ValW.of_vty trivial rfl,
    hk ▸ kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 hi) (InstKeep.of_insts hi)
      (PendFz.of_same hc hwr) hkty⟩,
    objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, ho' o ob h1, h2⟩,
    inv_ret hi hk rfl (Kept.of_eq hc hn hp fun o ob h => ⟨ob, ho' o ob h, rfl⟩) hwf.scope,
    hfz.trans hwf.frozen, hna.trans hwf.noalias, hwf.acts.mono hac (NaKeep.of_insts hi hp),
    hwf.nabnd.same hk (NaFw.of_eq hi hc hn) hac,
    hwf.pend.notEval hk hn fun _ _ h => nomatch h⟩
  · show w ≤ s'.cells.length
    rw [hc]; exact hw
  · simp only [heldObjs, modeObjs, valObjs, hc, hk, hn, hi, List.count_append, List.count_nil]
    omega

/-- The objects below a fresh copy are unchanged when the copy is leaked or destroyed. -/
theorem objs_fresh_upd (objs : List Obj) (ob : Obj) (f : Obj → Obj) :
    ∀ o, o < objs.length → (upd (objs ++ [ob]) objs.length f)[o]? = objs[o]? := fun o h => by
  rw [getElem?_upd_ne _ _ (Nat.ne_of_lt h), List.getElem?_append_left h]

/-- The object a local held is held nowhere once it is taken. -/
theorem taken_not_held {s s' : State} {c : Nat} {cell : Cell} {o : Nat} (hin : o ∈ heldObjs s')
    (hobj : ObjInv s) (hmo : modeObjs s.mode = []) (hc : s.cells[c]? = some cell)
    (hv : cell.val = some (.obj o)) (hcells : s'.cells = upd s.cells c fun y => { y with val := none })
    (hn : s'.conts = s.conts) (hk : s'.k = s.k) (hm' : modeObjs s'.mode = [])
    (hi : s'.insts = s.insts) : False := by
  have h1 := List.count_pos_iff.mpr hin
  have h2 := List.nodup_iff_count.mp hobj.1 o
  have := count_take hc hv o
  simp only [heldObjs, hmo, hm', hcells, hk, hn, hi, valObjs, List.count_append,
    List.count_cons_self, List.count_nil] at h1 h2 this
  omega

theorem held_of_cell {s : State} {c : Nat} {cell : Cell} {o : Nat} (hc : s.cells[c]? = some cell)
    (hv : cell.val = some (.obj o)) : o ∈ heldObjs s := by
  have := count_take hc hv o
  simp only [valObjs, List.count_cons_self, List.count_nil] at this
  have : 0 < (heldObjs s).count o := by simp only [heldObjs, List.count_append]; omega
  exact List.count_pos_iff.mp this

/-- A borrow local's cell is live and holds a borrow value. -/
theorem real_find_ref_cell {σ : Store} {Γ : Ctx} {env : Env} {x : String} {r : RefE}
    (hr : Real p C σ Γ env) (hfind : Γ.find x = some (.ref r)) :
    ∃ c cell lc ep wr, lookup env x = some (.cell c) ∧ σ.cells[c]? = some cell ∧
      cell.live = true ∧ cell.val = some (.ref lc ep wr) := by
  obtain ⟨n, b, -, hn, hb, hl, he⟩ := real_find_at hr hfind
  cases b <;> simp only [EntryReal] at he
  rename_i c
  obtain ⟨hrt, cell, hc, hlive, hsome, hvty, -⟩ := he
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
  obtain ⟨u, hu⟩ := hrt
  have hvt : VTy p σ v r.ty := vty_of_vtyC (hvty v hv) (by rw [hu]; rfl)
  obtain ⟨lc, ep, wr, rfl⟩ : ∃ lc ep wr, v = .ref lc ep wr := by
    rw [hu] at hvt; cases v <;> simp_all [VTy]
  exact ⟨c, cell, lc, ep, wr, hl, hc, hlive, hv⟩

/-! ### Struct values with fields (F1): their data, its copy, leak and destruction -/

/-- Every object of `objs` is in `objs'`, at its type. -/
private def TyTo (objs objs' : List Obj) : Prop :=
  ∀ (o : Nat) (ob : Obj), objs[o]? = some ob → ∃ ob' : Obj, objs'[o]? = some ob' ∧ ob'.ty = ob.ty

private theorem tyTo_refl (objs : List Obj) : TyTo objs objs := fun _ ob h => ⟨ob, h, rfl⟩

private theorem tyTo_append {objs objs' : List Obj} (h : TyTo objs objs') (N : List Obj) :
    TyTo objs (objs' ++ N) := fun o ob h1 => by
  obtain ⟨ob', h1', h2'⟩ := h o ob h1
  exact ⟨ob', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1').1]; exact h1', h2'⟩

private theorem tyTo_left {objs N objs' : List Obj} (h : TyTo (objs ++ N) objs') : TyTo objs objs' :=
  fun o ob h1 => h o ob (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1)

private theorem tyTo_upd (objs : List Obj) (o : Nat) (f : Obj → Obj) (hf : ∀ x, (f x).ty = x.ty) :
    TyTo objs (upd objs o f) := fun o' ob h => by
  by_cases he : o' = o
  · subst he; exact ⟨f ob, by rw [getElem?_upd_eq, h]; rfl, hf ob⟩
  · exact ⟨ob, by rw [getElem?_upd_ne _ _ he]; exact h, rfl⟩

mutual
/-- Field data stays typed where every object it names keeps its type. -/
private theorem dataVTy_objs {σ σ' : Store} (ho : TyTo σ.objs σ'.objs) (v : Value) (t : Ty)
    (h : DataVTy p σ v t) : DataVTy p σ' v t := by
  match v, h with
  | .obj o, h =>
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, h1, h2⟩ := h
    obtain ⟨ob', h1', h2'⟩ := ho o ob h1
    exact ⟨ob', h1', h2'.trans h2⟩
  | .fobj o fs, h =>
    cases t <;> simp only [DataVTy] at h ⊢
    obtain ⟨ob, sd, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨ob', h1', h2'⟩ := ho o ob h1
    exact ⟨ob', sd, h1', h2'.trans h2, h3, h4, fieldsVTy_objs ho fs _ h5⟩
  | .unit, h | .int _, h | .bool _, h | .str _, h | .enum _ _ _, h | .ref _ _ _, h | .cont _, h
  | .queue _, h | .box _, h | .gen _ _ _, h =>
    cases t <;> simp only [DataVTy] at h ⊢ <;> exact h
termination_by sizeOf v

private theorem fieldsVTy_objs {σ σ' : Store} (ho : TyTo σ.objs σ'.objs) (fs : List (Option Value))
    (ts : List Ty) (h : FieldsVTy p σ fs ts) : FieldsVTy p σ' fs ts := by
  match fs, ts, h with
  | [], [], _ => trivial
  | some v :: fs, t :: ts, h => exact ⟨dataVTy_objs ho v t h.1, fieldsVTy_objs ho fs ts h.2⟩
  | [], _ :: _, h | none :: _, [], h | none :: _, _ :: _, h | some _ :: _, [], h =>
    simp [FieldsVTy] at h
termination_by sizeOf fs
end

/-- What a copy of field data appended (`N`, live objects) and the objects `os` of the copy: new
and distinct, and `P` (the copy's typing) wherever the objects keep their types. -/
private def CopyOut (objs N : List Obj) (os : List Nat) (P : Store → Prop) : Prop :=
  (∀ x ∈ N, x.destroyed = false) ∧ os.Nodup ∧
    (∀ o ∈ os, objs.length ≤ o ∧ o < objs.length + N.length) ∧
    ∀ σ : Store, TyTo (objs ++ N) σ.objs → P σ

/-- `copyV` of field data holding no object: the value itself. -/
private theorem copyV_scalar {v : Value} {t : Ty} {s : State} {Q : Value → State → Prop}
    (hc : copyV v = pure v) (hvo : valObjs v = []) (hv : ∀ σ', DataVTy p σ' v t)
    (hf : ∀ o fs, v ≠ .fobj o fs)
    (hQ : ∀ N v', CopyOut s.objs N (valObjs v') (fun σ' => DataVTy p σ' v' t) →
      (∀ o fs, v = .fobj o fs → ∃ fs', v' = .fobj s.objs.length fs') →
      Q v' { s with objs := s.objs ++ N }) :
    WP (copyV v) s Q := by
  rw [hc, wp_pure]
  have := hQ [] v ⟨by simp, by simp [hvo], by simp [hvo], fun σ' _ => hv σ'⟩
    (fun o fs h => absurd h (hf o fs))
  rw [List.append_nil] at this; exact this

mutual
/-- `copyV` of field data: fresh objects for its structs, the copy typed as the original. A struct
with fields is copied into the first fresh object. -/
private theorem wp_copyV_dataL {σ : Store} (v : Value) (t : Ty) {s : State}
    {Q : Value → State → Prop} (h : DataVTy p σ v t) (ho : TyTo σ.objs s.objs)
    (hQ : ∀ N v', CopyOut s.objs N (valObjs v') (fun σ' => DataVTy p σ' v' t) →
      (∀ o fs, v = .fobj o fs → ∃ fs', v' = .fobj s.objs.length fs') →
      Q v' { s with objs := s.objs ++ N }) :
    WP (copyV v) s Q := by
  match v, h, hQ with
  | .unit, h, hQ | .int _, h, hQ | .bool _, h, hQ | .str _, h, hQ =>
    exact copyV_scalar (by simp [copyV]) rfl (fun _ => by cases t <;> simp only [DataVTy] at h ⊢)
      (fun _ _ h => by cases h) hQ
  | .obj o, h, hQ =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨ob, h1, h2⟩ := h
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob' h' => ?_
    obtain ⟨ob'', h'', hty⟩ := ho o ob h1
    rw [h''] at h'; cases h'
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_pure]
    refine hQ [⟨ob'.ty, false, false, none⟩] (.obj s.objs.length)
      ⟨by simp, by simp [valObjs], by simp [valObjs], fun σ' hσ' => ?_⟩ (fun _ _ h => by cases h)
    obtain ⟨ob3, h3, h3t⟩ := hσ' s.objs.length ⟨ob'.ty, false, false, none⟩ (by simp)
    exact ⟨ob3, h3, by simp [h3t, hty, h2]⟩
  | .fobj o fs, h, hQ =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨ob, sd, h1, h2, h3, h4, h5⟩ := h
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob' h' => ?_
    obtain ⟨ob'', h'', hty⟩ := ho o ob h1
    rw [h''] at h'; cases h'
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_bind]
    refine wp_copyPs_dataL fs _ h5 (tyTo_append ho _) fun N1 fs' hc => ?_
    rw [wp_pure]
    have := hQ (⟨ob'.ty, false, false, none⟩ :: N1) (.fobj s.objs.length fs') ⟨?_, ?_, ?_, ?_⟩
      (fun _ _ _ => ⟨fs', rfl⟩)
    · rw [List.append_assoc]; exact this
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hc.1 x hx
    · simp only [valObjs]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hc.2.1⟩
      have := (hc.2.2.1 _ hm).1
      simp only [List.length_append, List.length_singleton] at this; omega
    · intro o' ho'
      simp only [valObjs, List.mem_cons] at ho'
      rcases ho' with rfl | ho'
      · simp
      · have := hc.2.2.1 o' ho'
        simp at this ⊢; omega
    · intro σ' hσ'
      obtain ⟨ob3, h6, h6t⟩ := hσ' s.objs.length ⟨ob'.ty, false, false, none⟩ (by simp)
      exact ⟨ob3, sd, h6, by simp [h6t, hty, h2], h3, h4,
        hc.2.2.2 σ' (by rw [List.append_assoc]; exact hσ')⟩
  | .enum ty vn ps, h, hQ =>
    cases t <;> simp only [DataVTy] at h
    have hf : FlatPs ps := by
      obtain ⟨-, -, -, _, _, -, -, -, hp⟩ := h
      exact flatPs_of_payVTy hp
    exact copyV_scalar (by simp [copyV, copyPs_flat hf]) rfl (fun _ => by simp only [DataVTy]; exact h)
      (fun _ _ h => by cases h) hQ
  | .ref _ _ _, h, _ | .cont _, h, _ | .queue _, h, _ | .box _, h, _ | .gen _ _ _, h, _ =>
    cases t <;> simp only [DataVTy] at h
termination_by sizeOf v

private theorem wp_copyPs_dataL {σ : Store} (fs : List (Option Value)) (ts : List Ty) {s : State}
    {Q : List (Option Value) → State → Prop} (h : FieldsVTy p σ fs ts) (ho : TyTo σ.objs s.objs)
    (hQ : ∀ N fs', CopyOut s.objs N (slotObjs fs') (fun σ' => FieldsVTy p σ' fs' ts) →
      Q fs' { s with objs := s.objs ++ N }) :
    WP (copyPs fs) s Q := by
  match fs, ts, h, hQ with
  | [], _ :: _, h, _ | none :: _, [], h, _ | none :: _, _ :: _, h, _ | some _ :: _, [], h, _ =>
    simp [FieldsVTy] at h
  | [], [], _, hQ =>
    simp only [copyPs]; rw [wp_pure]
    have := hQ [] [] ⟨by simp, by simp [slotObjs], by simp [slotObjs], fun _ _ => by
      simp only [FieldsVTy]⟩
    rw [List.append_nil] at this; exact this
  | some v :: fs, t :: ts, h, hQ =>
    simp only [copyPs]
    rw [wp_bind]
    refine wp_copyV_dataL v t h.1 ho fun N1 v' h1 _ => ?_
    rw [wp_bind]
    refine wp_copyPs_dataL fs ts h.2 (tyTo_append ho N1) fun N2 fs' h2 => ?_
    rw [wp_pure]
    have := hQ (N1 ++ N2) (some v' :: fs') ⟨?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc] at this; exact this
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h1.1 x hx
      · exact h2.1 x hx
    · simp only [slotObjs]
      refine List.nodup_append.mpr ⟨h1.2.1, h2.2.1, fun a ha b hb hab => ?_⟩
      subst hab
      have := (h1.2.2.1 a ha).2
      have := (h2.2.2.1 a hb).1
      simp at this; omega
    · intro o ho'
      simp only [slotObjs, List.mem_append] at ho'
      rcases ho' with ho' | ho'
      · have := h1.2.2.1 o ho'; simp; omega
      · have := h2.2.2.1 o ho'; simp at this ⊢; omega
    · intro σ' hσ'
      exact ⟨h1.2.2.2 σ' (tyTo_left (N := N2) (by rw [List.append_assoc]; exact hσ')),
        h2.2.2.2 σ' (by rw [List.append_assoc]; exact hσ')⟩
termination_by sizeOf fs
end

/-- A leak: only flags change, `leaked` only on the objects `S`. -/
private def LeakRel (objs objs' : List Obj) (S : List Nat) : Prop :=
  objs'.length = objs.length ∧ (∀ o, o ∉ S → objs'[o]? = objs[o]?) ∧
    ∀ (o : Nat) (ob : Obj), objs[o]? = some ob → ∃ ob' : Obj, objs'[o]? = some ob' ∧ ob'.ty = ob.ty ∧
      ob'.destroyed = ob.destroyed ∧ (ob.leaked = true → ob'.leaked = true)

private theorem LeakRel.refl (objs : List Obj) (S : List Nat) : LeakRel objs objs S :=
  ⟨rfl, fun _ _ => rfl, fun _ ob h => ⟨ob, h, rfl, rfl, id⟩⟩

private theorem LeakRel.upd1 (objs : List Obj) (o : Nat) :
    LeakRel objs (upd objs o fun x => { x with leaked := true }) [o] :=
  ⟨length_upd _ _ _, fun o' h => getElem?_upd_ne _ _ (by simpa using h), fun o' ob h => by
    by_cases he : o' = o
    · subst he
      exact ⟨{ ob with leaked := true }, by rw [getElem?_upd_eq, h]; rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨ob, by rw [getElem?_upd_ne _ _ he]; exact h, rfl, rfl, id⟩⟩

private theorem LeakRel.trans {a b c : List Obj} {S T : List Nat} (h1 : LeakRel a b S)
    (h2 : LeakRel b c T) : LeakRel a c (S ++ T) :=
  ⟨h2.1.trans h1.1, fun o h => by
    simp only [List.mem_append, not_or] at h
    rw [h2.2.1 o h.2, h1.2.1 o h.1], fun o ob h => by
    obtain ⟨ob1, e1, t1, d1, l1⟩ := h1.2.2 o ob h
    obtain ⟨ob2, e2, t2, d2, l2⟩ := h2.2.2 o ob1 e1
    exact ⟨ob2, e2, t2.trans t1, d2.trans d1, l2 ∘ l1⟩⟩

mutual
private theorem wp_leakIn_data {σ : Store} (name : String) (v : Value) (t : Ty) {s : State}
    {Q : Unit → State → Prop} (h : DataVTy p σ v t)
    (hQ : ∀ objs', LeakRel s.objs objs' (valObjs v) → Q () { s with objs := objs' }) :
    WP (leakIn name v) s Q := by
  match v, h, hQ with
  | .unit, _, hQ | .int _, _, hQ | .bool _, _, hQ | .str _, _, hQ | .enum _ _ _, _, hQ =>
    simp only [leakIn]; rw [wp_pure]; exact hQ s.objs (LeakRel.refl _ _)
  | .obj o, _, hQ =>
    simp only [leakIn]; exact wp_modifyObj _ _ (hQ _ (LeakRel.upd1 s.objs o))
  | .fobj o fs, h, hQ =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨-, sd, -, -, -, -, h5⟩ := h
    simp only [leakIn]
    rw [wp_bind]
    refine wp_modifyObj _ _ ?_
    exact wp_leakInPs_data name fs _ h5 fun objs' hr => hQ objs' ((LeakRel.upd1 s.objs o).trans hr)
  | .ref _ _ _, h, _ | .cont _, h, _ | .queue _, h, _ | .box _, h, _ | .gen _ _ _, h, _ =>
    cases t <;> simp only [DataVTy] at h
termination_by sizeOf v

private theorem wp_leakInPs_data {σ : Store} (name : String) (fs : List (Option Value)) (ts : List Ty)
    {s : State} {Q : Unit → State → Prop} (h : FieldsVTy p σ fs ts)
    (hQ : ∀ objs', LeakRel s.objs objs' (slotObjs fs) → Q () { s with objs := objs' }) :
    WP (leakInPs name fs) s Q := by
  match fs, ts, h, hQ with
  | [], _ :: _, h, _ | none :: _, [], h, _ | none :: _, _ :: _, h, _ | some _ :: _, [], h, _ =>
    simp [FieldsVTy] at h
  | [], [], _, hQ => simp only [leakInPs]; rw [wp_pure]; exact hQ s.objs (LeakRel.refl _ _)
  | some v :: fs, t :: ts, h, hQ =>
    simp only [leakInPs]
    rw [wp_bind]
    exact wp_leakIn_data name v t h.1 fun o1 h1 =>
      wp_leakInPs_data name fs ts h.2 fun o2 h2 => hQ o2 (h1.trans h2)
termination_by sizeOf fs
end

private theorem wp_leak_data {σ : Store} (name : String) (v : Value) (t : Ty) {s : State}
    {Q : Unit → State → Prop} (h : DataVTy p σ v t)
    (hQ : ∀ objs', LeakRel s.objs objs' (valObjs v) → Q () { s with objs := objs' }) :
    WP (leak name v) s Q := by
  have : leak name v = leakIn name v := by
    cases v <;> first | rfl | (cases t <;> simp [DataVTy] at h)
  rw [this]; exact wp_leakIn_data name v t h hQ

private theorem storeAgree_leak {S : Nat → Prop} (cells : List Cell) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat} {objs' : List Obj} {T : List Nat}
    (h : LeakRel objs objs' T) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨cells, objs', insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun _ _ => rfl, ⟨fun o ob h' => ?_, Nat.le_refl _, Nat.le_refl _⟩, InstsLe.refl _,
    fun _ cell h => ⟨cell, h, .inl rfl⟩,
    fun o ob h' => ?_, rfl, fun _ _ _ h _ _ => h, fun _ cell _ h _ => ⟨cell, h, rfl⟩,
    fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, WritesOff.refl _ _⟩
  · obtain ⟨ob', e, t, -, -⟩ := h.2.2 o ob h'; exact ⟨ob', e, t⟩
  · obtain ⟨ob', e, -, d, l⟩ := h.2.2 o ob h'; exact ⟨ob', e, fun x => d.trans x, l⟩

private theorem abandonedPs_flat : ∀ (ps : List (Option Value)), FlatPs ps →
    abandonedPs ps = pure false
  | [], _ => by simp [abandonedPs]
  | none :: ps, h => by
    simp only [abandonedPs]
    exact abandonedPs_flat ps fun pl hm w hw => h pl (by simp [hm]) w hw
  | some v :: ps, h => by
    have hv : abandoned v = pure false := by
      have := h (some v) (by simp) v rfl
      cases v <;> simp_all [FlatV, abandoned]
    simp only [abandonedPs, hv, pure_bind, Bool.false_eq_true, ite_false]
    exact abandonedPs_flat ps fun pl hm w hw => h pl (by simp [hm]) w hw

mutual
/-- Giving up field data of a type that need not be destroyed abandons nothing: per level, a
struct that need not be destroyed has no field that must be (`W4.fieldsF`). -/
private theorem wp_abandoned_data {σ : Store} (v : Value) (t : Ty) {s : State}
    {Q : Bool → State → Prop} (hp : s.prog = p) (hfr : Frag p) (h : DataVTy p σ v t)
    (hmd : md p t = false) (ho : TyTo σ.objs s.objs) (hQ : Q false s) :
    WP (abandoned v) s Q := by
  match v, h with
  | .unit, _ | .int _, _ | .bool _, _ | .str _, _ => simp only [abandoned]; exact hQ
  | .enum _ _ ps, h =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨-, -, -, _, _, -, -, -, hpv⟩ := h
    simp only [abandoned, abandonedPs_flat ps (flatPs_of_payVTy hpv)]
    exact hQ
  | .obj o, h =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨ob, h1, h2⟩ := h
    subst h2
    obtain ⟨ob', h1', h2'⟩ := ho o ob h1
    have hnd : (findStruct p ob.ty).any (·.drop.isSome) = false := by
      simp only [md, Bool.or_eq_false_iff] at hmd
      obtain ⟨⟨-, hn⟩, -⟩ := hmd
      revert hn; unfold needsDrop; cases findStruct p ob.ty <;> simp
    simp only [abandoned]
    rw [wp_bind]
    refine wp_objAt o fun ob'' h'' => ?_
    rw [h1'] at h''; cases h''
    split
    · exact hQ
    · rw [wp_bind, wp_get]
      simp only [hp, h2', hnd]
      exact hQ
  | .fobj o fs, h =>
    cases t <;> simp only [DataVTy] at h
    obtain ⟨ob, sd, h1, h2, h3, h4, h5⟩ := h
    subst h2
    obtain ⟨ob', h1', h2'⟩ := ho o ob h1
    have hsd : sd ∈ p.structs := List.mem_of_find?_eq_some h3
    have hname : sd.name = ob.ty := by simpa using List.find?_some h3
    have hF := (frag_fieldsF hfr hsd).1
    simp only [W4.fieldsF, Bool.and_eq_true] at hF
    have hfm : ∀ t ∈ sd.fields.map (·.ty), md p t = false := by
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h6⟩, -⟩ := hF
      rw [hname, hmd] at h6
      simp only [Bool.false_or, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h6
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨f, hf, rfl⟩ := ht
      exact h6 f hf
    simp only [abandoned]
    rw [wp_bind]
    refine wp_objAt o fun ob'' h'' => ?_
    rw [h1'] at h''; cases h''
    split
    · exact hQ
    · rw [wp_bind, wp_get]
      simp only [hp, h2', h3, h4, Option.any_some, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      exact wp_abandonedPs_data fs _ hp hfr h5 hfm ho hQ
  | .ref _ _ _, h | .cont _, h | .queue _, h | .box _, h | .gen _ _ _, h =>
    cases t <;> simp only [DataVTy] at h
termination_by sizeOf v

private theorem wp_abandonedPs_data {σ : Store} (fs : List (Option Value)) (ts : List Ty) {s : State}
    {Q : Bool → State → Prop} (hp : s.prog = p) (hfr : Frag p) (h : FieldsVTy p σ fs ts)
    (hmd : ∀ t ∈ ts, md p t = false) (ho : TyTo σ.objs s.objs) (hQ : Q false s) :
    WP (abandonedPs fs) s Q := by
  match fs, ts, h, hmd with
  | [], _ :: _, h, _ | none :: _, [], h, _ | none :: _, _ :: _, h, _ | some _ :: _, [], h, _ =>
    simp [FieldsVTy] at h
  | [], [], _, _ => simp only [abandonedPs]; exact hQ
  | some v :: fs, t :: ts, h, hmd =>
    simp only [abandonedPs]
    rw [wp_bind]
    refine wp_abandoned_data v t hp hfr h.1 (hmd t (by simp)) ho ?_
    simp only [Bool.false_eq_true, ite_false]
    exact wp_abandonedPs_data fs ts hp hfr h.2 (fun t' ht' => hmd t' (by simp [ht'])) ho hQ
termination_by sizeOf fs
end

/-- `discard` of a linear struct with fields: what its fields hold need not be destroyed. -/
private theorem wp_discarded_fobj {σ : Store} {s : State} {Q : Unit → State → Prop} {o : Nat}
    {fs : List (Option Value)} {ob : Obj} {sd : StructDecl} (name : String) (hp : s.prog = p)
    (hfr : Frag p) (hob : s.objs[o]? = some ob) (hsd : findStruct p ob.ty = some sd)
    (hlin : sd.destr = .linear) (hF : FieldsVTy p σ fs (sd.fields.map (·.ty)))
    (ho : TyTo σ.objs s.objs) (h : Q () s) : WP (discarded name (.fobj o fs)) s Q := by
  have hmem : sd ∈ p.structs := List.mem_of_find?_eq_some hsd
  have hfm : ∀ t ∈ sd.fields.map (·.ty), md p t = false := by
    have hF := (frag_fieldsF hfr hmem).1
    simp only [W4.fieldsF, Bool.and_eq_true] at hF
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h5⟩, -⟩, -⟩ := hF
    have hb : (Destr.linear != Destr.linear) = false := by decide
    simp only [hlin, hb, Bool.false_or, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h5
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    exact h5 f hf
  unfold discarded
  rw [wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  split
  · exact h
  · have hb : (Destr.linear == Destr.linear) = true := by decide
    simp only [hp, hsd, hlin, hb, ite_true]
    rw [wp_bind]
    refine wp_abandonedPs_data fs _ hp hfr hF hfm ho ?_
    simp only [Bool.false_eq_true, ite_false]
    exact h

theorem fieldItems_flatMap : ∀ fs : List (Option Value),
    (fieldItems fs).flatMap valObjs = slotObjs fs
  | [] => rfl
  | none :: fs => by
    have ih := fieldItems_flatMap fs
    simp only [fieldItems] at ih ⊢
    simp [slotObjs, ih]
  | some v :: fs => by
    have ih := fieldItems_flatMap fs
    simp only [fieldItems] at ih ⊢
    cases v <;> simp [slotObjs, valObjs, ih]

private theorem mem_fieldItems {fs : List (Option Value)} {v : Value} (h : v ∈ fieldItems fs) :
    some v ∈ fs := by
  simp only [fieldItems, List.mem_filterMap] at h
  obtain ⟨a, ha, he⟩ := h
  rcases a with _ | a
  · simp at he
  · cases a <;> simp at he <;> subst he <;> exact ha

private theorem fieldsVTy_mem {σ : Store} : ∀ {fs : List (Option Value)} {ts : List Ty},
    FieldsVTy p σ fs ts → ∀ {v : Value}, some v ∈ fs → ∃ t ∈ ts, DataVTy p σ v t
  | [], [], _, _, h => by simp at h
  | some w :: fs, t :: ts, hf, v, h => by
    rcases List.mem_cons.mp h with he | h
    · cases he; exact ⟨t, by simp, hf.1⟩
    · obtain ⟨t', ht', h'⟩ := fieldsVTy_mem hf.2 h
      exact ⟨t', by simp [ht'], h'⟩
  | [], _ :: _, hf, _, _ | none :: _, _, hf, _, _ | some _ :: _, [], hf, _, _ => by
    simp [FieldsVTy] at hf

/-- The fields a struct with fields leaves to `destroyList`: data of non-linear types. -/
private theorem fieldItems_ty {σ σ' : Store} {fs : List (Option Value)} {sd : StructDecl}
    (hfr : Frag p) (hmem : sd ∈ p.structs) (hF : FieldsVTy p σ fs (sd.fields.map (·.ty)))
    (ho : TyTo σ.objs σ'.objs) :
    ∀ v ∈ fieldItems fs, ∃ t, DataVTy p σ' v t ∧ destrTy p t ≠ .linear := by
  intro v hv
  obtain ⟨t, ht, h⟩ := fieldsVTy_mem hF (mem_fieldItems hv)
  have hF := (frag_fieldsF hfr hmem).1
  simp only [W4.fieldsF, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h4⟩, -⟩, -⟩, -⟩ := hF
  simp only [List.all_eq_true] at h4
  simp only [List.mem_map] at ht
  obtain ⟨f, hf, rfl⟩ := ht
  refine ⟨f.ty, dataVTy_objs ho v _ h, fun he => ?_⟩
  have := h4 f hf
  rw [he] at this
  exact absurd this (by decide)

/-- Taking a local holding a struct with fields: a bitcopy one is copied, any other moves out. -/
private theorem wp_takeVar_fobj {s : State} {Q : Value → State → Prop} {env : Env} {x : String}
    {c : Nat} {cell : Cell} {o : Nat} {fs : List (Option Value)} {ob : Obj}
    (hl : lookup env x = some (.cell c)) (hc : s.cells[c]? = some cell) (hlive : cell.live = true)
    (hv : cell.val = some (.fobj o fs)) (hob : s.objs[o]? = some ob)
    (hcopy : bitcopy s.prog ob.ty = true → WP (copyV (.fobj o fs)) s Q)
    (hmove : bitcopy s.prog ob.ty = false →
      Q (.fobj o fs) { s with cells := upd s.cells c fun y => { y with val := none } }) :
    WP (takeVar env x) s Q := by
  unfold takeVar
  simp only [hl]
  rw [wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  simp only [hlive, hv, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [copyable]
  rw [wp_bind, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  rw [wp_pure]
  cases hb : bitcopy s.prog ob.ty
  · simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind]; exact wp_modifyCell _ _ (hmove hb)
  · simp only [ite_true]; exact hcopy hb

/-- `destroy` of a struct with fields, which has no glue: it is marked destroyed and its fields
are left to `destroyList`. -/
private theorem wp_destroyV_fobj {s : State} {Q : Mode → State → Prop} {o : Nat}
    {fs : List (Option Value)} {ob : Obj} {env : Env}
    (hob : s.objs[o]? = some ob) (hd : ob.destroyed = false) (hl : isLinear s.prog ob.ty = false)
    (hnd : (findStruct s.prog ob.ty).bind (·.drop) = none)
    (h : Q (.ret .unit) { { s with objs := upd s.objs o (fun x => { x with destroyed := true }) }
      with k := .destroyList (fieldItems fs) none env :: s.k }) :
    WP (destroyV env none (.fobj o fs)) s Q := by
  unfold destroyV checkObj
  rw [wp_bind, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  simp only [hd, Bool.false_eq_true, ite_false]
  rw [wp_pure, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob' hob' => ?_
  rw [hob] at hob'; cases hob'
  simp only [hl, Bool.false_eq_true, ite_false]
  split
  · rename_i body hb; rw [hnd] at hb; cases hb
  · rw [wp_bind]
    refine wp_modifyObj _ _ ?_
    rw [wp_bind]
    exact wp_push _ (by rw [wp_pure]; exact h)

/-- A store change that keeps the cells, instances, continuations and writes, and every object. -/
private theorem storeAgree_of_objs {s s' : State} (hc : s'.cells = s.cells)
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) (hwr : s'.writes = s.writes)
    (ho' : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → s'.objs[o]? = some ob) :
    StoreAgree (fun _ => True) (s.store g) (s'.store g) :=
  ⟨fun c _ => by simp [State.store, hc], ⟨fun o ob h => ⟨ob, ho' o ob h, rfl⟩,
      by simp [State.store, hc], by simp [State.store, hi]⟩,
    InstsLe.of_eq (by simp [State.store, hi]) rfl,
    fun c cell h => ⟨cell, by simpa [State.store, hc] using h, .inl rfl⟩,
    fun o ob h => ⟨ob, ho' o ob h, id, id⟩, by simp [State.store, hn],
    fun c cell k h _ _ => by simpa [State.store, hc] using h,
    fun c cell k h _ => ⟨cell, by simpa [State.store, hc] using h, rfl⟩,
    fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩, sf_writesOff_eq hwr⟩

/-- The objects held after a step that adds the fresh, distinct, live objects `os` to what `s`
holds. -/
private theorem objInv_add {s s' : State} (h : ObjInv s) (os : List Nat) (hos : os.Nodup)
    (hfresh : ∀ o ∈ os, s.objs.length ≤ o)
    (hcnt : ∀ o, (heldObjs s').count o = (heldObjs s).count o + os.count o)
    (hold : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → ob.destroyed = false →
      ∃ ob' : Obj, s'.objs[o]? = some ob' ∧ ob'.destroyed = false)
    (hnew : ∀ o ∈ os, ∃ ob' : Obj, s'.objs[o]? = some ob' ∧ ob'.destroyed = false) :
    ObjInv s' := by
  refine ⟨List.nodup_iff_count.mpr fun o => ?_, fun o ho => ?_⟩
  · rw [hcnt]
    by_cases hm : o ∈ os
    · have : (heldObjs s).count o = 0 := List.count_eq_zero.mpr fun hh => by
        obtain ⟨ob, h1, -⟩ := h.2 o hh
        have := (List.getElem?_eq_some_iff.mp h1).1
        have := hfresh o hm
        omega
      have := List.nodup_iff_count.mp hos o
      omega
    · rw [List.count_eq_zero.mpr hm]; exact List.nodup_iff_count.mp h.1 o
  · have := hcnt o
    by_cases hm : o ∈ os
    · exact hnew o hm
    · rw [List.count_eq_zero.mpr hm] at this
      have : o ∈ heldObjs s :=
        List.count_pos_iff.mp (by have := List.count_pos_iff.mpr ho; omega)
      obtain ⟨ob, h1, h2⟩ := h.2 o this
      exact hold o ob h1 h2

/-- The end of `destroy` of a struct with fields: `()` returns to `destroyList`, which holds the
fields' objects. -/
private theorem post_destroyList {s s' : State} {Γk : Ctx} {env env' : Env} {w n : Nat}
    {vs : List Value} (hwf : WfState p C s) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f)
    (hr : RealW p C (s'.store g) Γk env w) (henv : EnvOK w env) (hw : w ≤ s'.cells.length)
    (hnI : n ≤ s'.insts.length) (hfb : FinOK Γk env n s.k)
    (hkty : KTy p C (s'.store g) Γk env .unit [] false w n s.k)
    (hitems : ∀ v ∈ vs, ∃ t, DataVTy p (s'.store g) v t ∧ destrTy p t ≠ .linear)
    (hobj : ObjInv { s' with mode := .ret .unit })
    (hp : s'.prog = s.prog) (hi : s'.insts = s.insts) (hn : s'.conts = s.conts)
    (hk : s'.k = .destroyList vs none env' :: s.k) (hkept : Kept s { s' with mode := .ret .unit })
    (hnaf : NaFw s { s' with mode := .ret .unit })
    (hfz : s'.frozen = s.frozen) (hna : s'.noalias = s.noalias) (hac : s'.acts = s.acts) :
    Post p C (.ret .unit) s' := by
  refine ⟨hp ▸ hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .unit, [], false, w, n, hr, henv, hw,
    hnI, ?_, ValW.of_vty trivial rfl, ?_⟩, hobj, ?_, hfz.trans hwf.frozen, hna.trans hwf.noalias,
    hwf.acts.mono hac (NaKeep.of_insts hi hp), ?_, ?_⟩
  · show FinOK Γk env n s'.k
    rw [hk]; exact FinOK.cons _ hfb
  · show KTy p C (s'.store g) Γk env .unit [] false w n s'.k
    rw [hk, KTy]
    exact ⟨rfl, fun _ => rfl, rfl, hitems, Γk, hkty, fun _ => Ctx.Le.refl _⟩
  · exact inv_step (s := s) (pop := []) (push := [_]) (base := s.k) hi rfl hk (by simp)
      (by simp [frameInst])
      (by rintro x (hx | ⟨f, hf, hx⟩) <;> simp_all [modeCaps, frameCaps]) hkept (by simp)
      (by simp) hwf.scope
  · exact hwf.nabnd.step (pop := []) (push := [_]) (base := s.k) rfl hk (by simp)
      (by simp [Frame.params?]) hnaf fun a' h' => ⟨a', hac ▸ h', rfl, rfl⟩
  · exact hwf.pend.frames (pop := []) (push := [_]) (base := s.k) rfl hk (by simp [PendRef]) hph hn

/-- `post_destroyList` after a copy: the cells, instances, continuations and writes are kept, and
every object (fresh ones are appended). -/
private theorem post_destroyList_copy {s s' : State} {Γ Γk : Ctx} {env env' : Env} {w n : Nat}
    {vs : List Value} (hwf : WfState p C s) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k) (hle : Ctx.Le p Γ Γk)
    (hkty : KTy p C (s.store g) Γk env .unit [] false w n s.k)
    (hp : s'.prog = s.prog) (hc : s'.cells = s.cells) (hi : s'.insts = s.insts)
    (hn : s'.conts = s.conts) (hwr : s'.writes = s.writes)
    (hk : s'.k = .destroyList vs none env' :: s.k)
    (ho' : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → s'.objs[o]? = some ob)
    (hitems : ∀ v ∈ vs, ∃ t, DataVTy p (s'.store g) v t ∧ destrTy p t ≠ .linear)
    (hobj : ObjInv { s' with mode := .ret .unit })
    (hfz : s'.frozen = s.frozen) (hna : s'.noalias = s.noalias) (hac : s'.acts = s.acts) :
    Post p C (.ret .unit) s' := by
  have hag := storeAgree_of_objs (g := g) (s' := { s' with mode := .ret .unit }) hc hi hn hwr ho'
  exact post_destroyList hwf hph
    (realW_le hle (realW_mono (hag.weaken fun _ _ => trivial) (SelfKeep.of_insts hi)
      (FldAll.of_insts hi).ref hreal)) henv (by rw [hc]; exact hw) (by rw [hi]; exact hnI)
    (FinOK.le hle hfb)
    (kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 hi) (InstKeep.of_insts hi)
      (PendFz.of_same hc hwr) hkty)
    hitems hobj hp hi hn hk (Kept.of_agree hag hp) (NaFw.of_eq hi hc hn) hfz hna hac

/-- Reading a local holding a struct with fields (F1): as `wp_readVar`, a bitcopy one is copied
(`copyV`, fresh objects per struct level), any other moved out. -/
theorem wp_readVar_fobj {s : State} {Q : Value → State → Prop} {env : Env} {x : String} {c : Nat}
    {cell : Cell} {o : Nat} {fs : List (Option Value)} (hl : lookup env x = some (.cell c))
    (hc : s.cells[c]? = some cell) (hlive : cell.live = true) (hv : cell.val = some (.fobj o fs))
    (hcopy : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = true →
      WP (copyV (.fobj o fs)) (naNote s (.cell c) 0 false) Q)
    (hmove : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = false →
      Q (.fobj o fs)
        { naNote s (.cell c) 0 true with cells := upd s.cells c fun y => { y with val := none } }) :
    WP (readVar env x) s Q := by
  unfold readVar readLoc
  simp only [hl]
  rw [wp_bind]
  refine wp_walkTo_cells (z' := .clear) (.zero hc hlive) rfl (fun _ h => nomatch h) ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv, Zone.clear, naAccess, setSlot, copyable]
  rw [wp_bind, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob hob => ?_
  rw [wp_pure]
  cases hb : bitcopy s.prog ob.ty with
  | true =>
    simp only [ite_true]
    rw [wp_bind, wp_modify]
    exact hcopy ob hob hb
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [wp_bind, wp_modify, wp_bind]
    refine wp_modifyCell _ _ ?_
    rw [wp_pure, naNote_cells]
    exact hmove ob hob hb

section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap


set_option maxHeartbeats 800000 in
omit hcap in
theorem eval_read {ln : Nat} {x : String} (hnr : ∀ r, Γ.find x ≠ some (.ref r))
    (hchk : chk p C Γ (.read ln (.var x)) = some o) :
    WP (eval (.read ln (.var x)) env) { s with line := l } (Post p C) := by
  -- a move of a local's cell, which lies at or above the watermark, meets no live activation's
  -- referent (`NaBnd`, `KTy`'s pins): its access note is a no-op
  have hnb : NaBnd { s with line := l } := hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl
  have hmeet : ∀ {c : Nat}, lookup env x = some (.cell c) →
      ∀ a ∈ ({ s with line := l } : State).acts, (Loc.cell c).meets a.loc = false :=
    fun hl => naBnd_meets_cell hnb rfl rfl (kty_pinWalk hkty) rfl (henv.2 _ (lookup_cell_mem hl))
  simp only [chk] at hchk
  split at hchk
  · rename_i t hfind
    split at hchk
    · contradiction
    rename_i hnc
    cases hchk
    simp only [Out.ab_nil] at hle hkty
    obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, hmem⟩ := real_find_loc hreal.real hfind
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
    have htr := nonRef_of_find hreal.rooted hfind rfl (fun r h => by cases h)
    have hvt := vty_of_vtyC (hvty v hv) (by simpa using hnc)
    have hvc : ∀ k, cell.val ≠ some (.cont k) := fun k h =>
      vty_ne_cont hvt k (Option.some.inj (hv.symm.trans h))
    have hn := vty_ne_never hvt
    have hfw : NaFw { s with line := l }
        { s with line := l, cells := upd s.cells c fun y => { y with val := none } } :=
      NaFw.cell rfl (fun cell' k h => by
        change s.cells[c]? = some cell' at h
        rw [show s.cells[c]? = some cell from hc] at h; cases h; exact hvc k)
        (fun cell' k h hv => by
          change (upd s.cells c fun y => { y with val := none })[c]? = some cell' at h
          rw [getElem?_upd_eq, show s.cells[c]? = some cell from hc] at h
          cases h; simp at hv) rfl rfl
    simp only [eval]
    rw [wp_bind]
    by_cases hvf : ∃ o1 fs, v = .fobj o1 fs
    · -- a struct with fields: a bitcopy one is copied, any other moved out
      obtain ⟨o1, fs, rfl⟩ := hvf
      obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
      have hvt' := hvt
      simp only [VTy] at hvt'
      obtain ⟨ob', -, hob', hty, -⟩ := hvt'
      have hob1 : s.objs[o1]? = some ob' := hob'
      refine wp_readVar_fobj (s := { s with line := l }) hl hc hlive hv (fun ob hob hb => ?_)
        fun ob hob hb => ?_
      · have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob1)
        subst hobe
        have hcopy : copyTy p (.struct ob.ty) = true := by simpa [copyTy, ← hwf.prog] using hb
        rw [hty] at hcopy
        simp only [hcopy, ite_true] at hle
        exact wp_copyV_fobj_post hwf hmo hvt (realW_le (hle (by simp)) hreal) henv hw hnI
          (FinOK.le (hle (by simp)) hfb) (kty_os_sub (List.nil_subset _) hkty)
          fun v s' h => by rw [wp_pure]; exact h
      · rw [wp_pure, naOK_write (hmeet hl)]
        have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob1)
        subst hobe
        have hcopy : copyTy p (.struct ob.ty) = false := by simpa [copyTy, ← hwf.prog] using hb
        rw [hty] at hcopy
        simp only [hcopy, Bool.false_eq_true, ite_false] at hle
        obtain ⟨hr, hag⟩ := take_store (σ' := ⟨upd s.cells c fun y => { y with val := none },
          s.objs, s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) hreal henv hl hc
          hvc hfind hcopy rfl
          (ObjsLe.of_objs rfl (by simp [State.store, length_upd]) (Nat.le_refl _))
          (fun _ ob h => ⟨ob, h, id, id⟩) rfl rfl rfl rfl
        refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct n, [], false, w, _,
          realW_le (hle (by simp)) hr, henv,
          by simpa [length_upd] using hw, hnI,
          FinOK.le (hle (by simp)) ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb),
          ValW.of_vty (by
            refine vty_mono ?_ hvt
            exact ObjsLe.of_objs rfl (by simp [State.store, length_upd]) (Nat.le_refl _)) rfl,
          kty_mono_keep (hag.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_take rfl rfl)
            (kty_os_sub (List.nil_subset _) hkty)⟩,
          objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩,
          inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_agree hag) hwf.scope, hwf.frozen,
          hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl), hnb.same rfl hfw rfl,
          hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
        have := count_take hc hv o
        simp only [heldObjs, hmo]
        simp only [modeObjs, State.store, List.count_append, List.count_nil] at this ⊢
        omega
    refine wp_readVar (s := { s with line := l }) hl hc hlive hv (flatPs_of_vty hvt)
      (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt)
      ?_ ?_ ?_ ?_
    · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨ty', x', ps', rfl, hb⟩)
      · cases t <;> simp [VTy] at hvt
      · cases t <;> simp [VTy] at hvt
      · rw [wp_pure, naOK_write (hmeet hl)]
        have hb' : (findEnum p ty').any (·.copy) = false := by rw [← hwf.prog]; exact hb
        obtain ⟨n, rfl⟩ : ∃ n, t = .enum n := by cases t <;> simp_all [VTy]
        have hcopy : copyTy p (.enum n) = false := copyTy_of_enum_false hvt hb'
        simp only [hcopy, Bool.false_eq_true, ite_false] at hle
        obtain ⟨hr, hag⟩ := take_store (σ' := ⟨upd s.cells c fun y => { y with val := none }, s.objs,
          s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) hreal henv hl hc hvc hfind
          hcopy rfl
          (ObjsLe.of_objs rfl (by simp [State.store, length_upd]) (Nat.le_refl _))
          (fun _ ob h => ⟨ob, h, id, id⟩) rfl rfl rfl rfl
        refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .enum n, [], false, w, _,
          realW_le (hle (by simp)) hr, henv,
          by simpa [length_upd] using hw, hnI,
          FinOK.le (hle (by simp)) ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb),
          ValW.of_vty (by simp only [VTy] at hvt ⊢; exact hvt) rfl,
          kty_mono_keep (hag.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_take rfl rfl)
            (kty_os_sub (List.nil_subset _) hkty)⟩,
          objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩,
          inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_agree hag) hwf.scope, hwf.frozen,
          hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl),
          hnb.same rfl hfw rfl,
          hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
        have := count_take hc hv o
        simp only [heldObjs, hmo]
        simp only [modeObjs, valObjs, State.store, List.count_append, List.count_nil] at this ⊢
        omega
    · intro h1 _ _ hcp
      rw [copyRes_of_vty hvt htr, wp_pure]
      have hcopy : copyTy p t = true := by
        cases t with
        | enum n =>
          cases v with
          | enum ty vn pl => exact copyTy_of_enum hvt (by rw [← hwf.prog]; exact hcp _ _ _ rfl)
          | _ => simp_all [VTy]
        | _ => cases v <;> simp_all [VTy, copyTy, isRefTy]
      simp only [hcopy, ite_true] at hle
      exact post_naNote_read (post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl
        (realW_le (hle hn) hreal) henv hw hnI (FinOK.le (hle hn) hfb)
        (ValW.of_vty hvt htr)
        (by cases v <;> simp_all [valObjs]) hkty)
    · rintro o' ob rfl hob hb
      rw [wp_pure]
      refine post_naNote_read_objs ?_
      obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
      obtain ⟨ob', hob', hty⟩ := hvt
      simp only [State.store] at hob'
      have hob2 : s.objs[o']? = some ob := hob
      rw [hob2] at hob'; cases hob'
      have hcopy : copyTy p (.struct ob.ty) = true := by
        simpa [copyTy, ← hwf.prog] using hb
      simp only [hty] at hcopy
      simp only [hcopy, ite_true] at hle
      have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ [⟨ob.ty, false, false, none⟩],
          s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
        storeAgree_objs_append _ _ _ _ _ _
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct n, [], false, w, _,
        realW_le (hle (by simp)) (realW_mono (hag.weaken fun _ _ => trivial)
          (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
        FinOK.le (hle (by simp)) hfb,
        ValW.of_vty ⟨⟨ob.ty, false, false, none⟩, by simp [State.store], hty⟩ rfl,
        kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
          (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hkty)⟩,
        objInv_fresh hwf.objects ob.ty rfl fun o => ?_,
        inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_eq rfl rfl rfl (objs_append_ty _))
          hwf.scope, hwf.frozen, hwf.noalias, hwf.acts, hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
          hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
      simp only [heldObjs, hmo]
      simp only [modeObjs, valObjs, List.count_append, List.count_singleton, List.count_nil]
      split <;> simp_all <;> omega
    · rintro o' ob rfl hob hb
      rw [wp_pure, naOK_write (hmeet hl)]
      obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
      obtain ⟨ob', hob', hty⟩ := hvt
      have hob2 : s.objs[o']? = some ob := hob
      simp only [State.store] at hob'
      rw [hob2] at hob'; cases hob'
      have hcopy : copyTy p (.struct ob.ty) = false := by
        simpa [copyTy, ← hwf.prog] using hb
      simp only [hty] at hcopy
      simp only [hcopy, Bool.false_eq_true, ite_false] at hle
      obtain ⟨hr, hag⟩ := take_store (σ' := ⟨upd s.cells c fun y => { y with val := none }, s.objs,
        s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) hreal henv hl hc hvc hfind
        hcopy rfl
        (ObjsLe.of_objs rfl (by simp [State.store, length_upd]) (Nat.le_refl _))
        (fun _ ob h => ⟨ob, h, id, id⟩) rfl rfl rfl rfl
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct n, [], false, w, _,
        realW_le (hle (by simp)) hr, henv,
        by simpa [length_upd] using hw, hnI,
        FinOK.le (hle (by simp)) ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb),
        ValW.of_vty ⟨ob, hob2, hty⟩ rfl,
        kty_mono_keep (hag.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_take rfl rfl)
          (kty_os_sub (List.nil_subset _) hkty)⟩,
        objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩,
        inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_agree hag) hwf.scope, hwf.frozen,
        hwf.noalias, hwf.acts.mono rfl (NaKeep.of_insts rfl rfl), hnb.same rfl hfw rfl,
        hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
      have := count_take hc hv o
      simp only [heldObjs, hmo]
      simp only [modeObjs, State.store, List.count_append, List.count_nil] at this ⊢
      omega
  · -- a local a guard holds is read only if it is a copy value, so it stays owned
    rename_i t hfind
    clear hmeet hnb
    split at hchk
    · rename_i hcopy
      cases hchk
      simp only [Out.ab_nil] at hle hkty
      obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, -⟩ := real_find_held hreal.real hfind
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
      have htr := nonRef_of_find hreal.rooted hfind rfl (fun r h => by cases h)
      have hvt := vty_of_vtyC (hvty v hv) (by revert hcopy; cases t <;> simp [copyTy, isCont])
      have hn := vty_ne_never hvt
      simp only [eval]
      rw [wp_bind]
      by_cases hvf : ∃ o1 fs, v = .fobj o1 fs
      · obtain ⟨o1, fs, rfl⟩ := hvf
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        have hvt' := hvt
        simp only [VTy] at hvt'
        obtain ⟨ob', -, hob', hty, -⟩ := hvt'
        have hob1 : s.objs[o1]? = some ob' := hob'
        refine wp_readVar_fobj (s := { s with line := l }) hl hc hlive hv (fun _ _ _ => ?_)
          fun ob hob hb => ?_
        · exact wp_copyV_fobj_post hwf hmo hvt (realW_le (hle hn) hreal) henv hw hnI
            (FinOK.le (hle hn) hfb) (kty_os_sub (List.nil_subset _) hkty)
            fun v s' h => by rw [wp_pure]; exact h
        · have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob1)
          subst hobe
          have hnc : copyTy p (.struct ob.ty) = false := by simpa [copyTy, ← hwf.prog] using hb
          rw [hty] at hnc
          rw [hnc] at hcopy
          contradiction
      refine wp_readVar (s := { s with line := l }) hl hc hlive hv (flatPs_of_vty hvt)
        (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt) ?_ ?_ ?_ ?_
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨ty', x', ps', rfl, hb⟩)
        · cases t <;> simp [VTy] at hvt
        · cases t <;> simp [VTy] at hvt
        · obtain ⟨n, rfl⟩ : ∃ n, t = .enum n := by cases t <;> simp_all [VTy]
          have hb' : (findEnum p ty').any (·.copy) = false := by rw [← hwf.prog]; exact hb
          rw [copyTy_of_enum_false hvt hb'] at hcopy
          contradiction
      · intro h1 _ _ _
        rw [copyRes_of_vty hvt htr, wp_pure]
        exact post_naNote_read (post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl
          (realW_le (hle hn) hreal) henv hw hnI (FinOK.le (hle hn) hfb)
          (ValW.of_vty hvt htr)
          (by cases v <;> simp_all [valObjs]) hkty)
      · rintro o' ob rfl hob hb
        rw [wp_pure]
        refine post_naNote_read_objs ?_
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        obtain ⟨ob', hob', hty⟩ := hvt
        simp only [State.store] at hob'
        have hob2 : s.objs[o']? = some ob := hob
        rw [hob2] at hob'; cases hob'
        have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ [⟨ob.ty, false, false, none⟩],
            s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
          storeAgree_objs_append _ _ _ _ _ _
        refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct n, [], false, w, _,
          realW_le (hle (by simp)) (realW_mono (hag.weaken fun _ _ => trivial)
            (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
          FinOK.le (hle (by simp)) hfb,
          ValW.of_vty ⟨⟨ob.ty, false, false, none⟩, by simp [State.store], hty⟩ rfl,
          kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
            (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hkty)⟩,
          objInv_fresh hwf.objects ob.ty rfl fun o => ?_,
          inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_eq rfl rfl rfl (objs_append_ty _))
            hwf.scope, hwf.frozen, hwf.noalias, hwf.acts,
            hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
            hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
        simp only [heldObjs, hmo]
        simp only [modeObjs, valObjs, List.count_append, List.count_singleton, List.count_nil]
        split <;> simp_all <;> omega
      · rintro o' ob rfl hob hb
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        obtain ⟨ob', hob', hty⟩ := hvt
        have hob2 : s.objs[o']? = some ob := hob
        simp only [State.store] at hob'
        rw [hob2] at hob'; cases hob'
        have hnc : copyTy p (.struct ob.ty) = false := by
          simpa [copyTy, ← hwf.prog] using hb
        rw [hty] at hnc
        rw [hnc] at hcopy
        contradiction
    · contradiction
  · rename_i r' hf
    exact absurd hf (hnr r')
  · contradiction

omit hcap in
theorem eval_structLit {ln : Nat} {n : String} (hchk : chk p C Γ (.structLit ln n) = some o) :
    WP (eval (.structLit ln n) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i hsome
    cases hchk
    simp only [Out.ab_nil] at hle hkty
    obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.mp hsome
    simp only [eval]
    rw [wp_bind, wp_get]
    have hsd' : findStruct ({ s with line := l } : State).prog n = some sd := by
      rw [show ({ s with line := l } : State).prog = p from hwf.prog]; exact hsd
    simp only [hsd']
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_pure]
    have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ [⟨n, false, false, none⟩],
        s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
      storeAgree_objs_append _ _ _ _ _ _
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct n, [], false, w, _,
      realW_le (hle (by simp)) (realW_mono (hag.weaken fun _ _ => trivial)
        (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
      FinOK.le (hle (by simp)) hfb,
      ValW.of_vty ⟨⟨n, false, false, none⟩, by simp [State.store], rfl⟩ rfl,
      kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 rfl) (InstKeep.of_insts rfl)
        (PendFz.of_same rfl rfl) (kty_os_sub (List.nil_subset _) hkty)⟩,
      objInv_fresh hwf.objects n rfl fun o => ?_,
      inv_ret (s := s) (by rfl) (by rfl) (by rfl) (Kept.of_eq rfl rfl rfl (objs_append_ty _))
        hwf.scope, hwf.frozen, hwf.noalias, hwf.acts, hwf.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
        hwf.pend.notEval rfl rfl fun _ _ h => nomatch h⟩
    simp only [heldObjs, hmo]
    simp only [modeObjs, valObjs, List.count_append, List.count_singleton, List.count_nil]
    split <;> simp_all <;> omega
  · contradiction

omit hcap in
theorem eval_discard {ln : Nat} {x : String} (hchk : chk p C Γ (.discard ln x) = some o) :
    WP (eval (.discard ln x) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i n hfind
    split at hchk
    · rename_i hlin
      cases hchk
      simp only [Out.ab_nil] at hle hkty
      obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, -⟩ := real_find_loc hreal.real hfind
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
      have hvt := vty_of_vtyC (hvty v hv) rfl
      obtain ⟨o', ob, hvo, hob, hty⟩ := vty_struct hvt
      simp only [State.store] at hob
      have hbf : bitcopy p n = false := by
        cases hb : bitcopy p n
        · rfl
        · have := (bitcopy_kinds hwf.checked hb).1
          rw [this] at hlin; contradiction
      rcases hvo with rfl | ⟨fs, rfl⟩
      · simp only [eval]
        rw [wp_bind]
        refine wp_takeVar hl hc hlive hv (by intro _ _ _ h; cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h)
          (fun h => by rcases h with ⟨q, h⟩ | ⟨q, h⟩ | ⟨ty', x', ps', h, -⟩ <;> cases h)
          (fun h _ _ _ => absurd rfl (h o')) (fun o'' ob'' h hob'' hb => ?_) fun _ _ _ _ _ => ?_
        · -- a linear struct is not bitcopy (R-Kinds)
          cases h
          obtain rfl : ob = ob'' := Option.some.inj (hob.symm.trans hob'')
          have := (bitcopy_kinds hwf.checked (by rw [← hwf.prog]; exact hb)).1
          rw [hty] at this
          rw [this] at hlin
          contradiction
        rw [wp_bind]
        refine wp_discarded_linear _ hob (by simpa [hwf.prog, hty] using hlin) ?_
        rw [wp_bind]
        refine wp_leak_obj _ _ ?_
        rw [wp_pure]
        refine post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (fun _ h => by cases h)
          hfind hbf (hle (by simp)) hkty rfl rfl rfl rfl rfl
          (storeAgree_objs_upd _ _ _ _ _ o' (fun x => { x with leaked := true }) (fun _ => rfl)
            fun _ => ⟨id, fun _ => rfl⟩)
          fun o'' _ ob h1 h2 => ?_
        by_cases he : o'' = o'
        · subst he
          exact ⟨{ ob with leaked := true }, by simp only [getElem?_upd_eq, h1, Option.map_some], h2⟩
        · exact ⟨ob, by simp only [getElem?_upd_ne _ _ he]; exact h1, h2⟩
      · -- a linear struct with fields moves out, abandons nothing (`W4.fieldsF`) and is leaked
        have hdv : DataVTy p (s.store g) (.fobj o' fs) (.struct n) := by
          simp only [VTy] at hvt; simp only [DataVTy]; exact hvt
        have hdv' := hdv
        simp only [DataVTy] at hdv'
        obtain ⟨ob2, sd, hob2, -, hsd, -, hF⟩ := hdv'
        simp only [State.store] at hob2
        obtain rfl : ob2 = ob := Option.some.inj (hob2.symm.trans hob)
        have hlin' : sd.destr = .linear := by
          have h := hlin
          simp only [isLinear, hsd, Option.any_some] at h
          revert h; cases sd.destr <;> decide
        simp only [eval]
        rw [wp_bind]
        refine wp_takeVar_fobj hl hc hlive hv hob (fun hb => ?_) fun _ => ?_
        · have : bitcopy p n = true := by rw [← hty, ← hwf.prog]; exact hb
          rw [hbf] at this; contradiction
        rw [wp_bind]
        refine wp_discarded_fobj (σ := s.store g) x hwf.prog hwf.frag hob (by rw [hty]; exact hsd)
          hlin' hF (tyTo_refl _) ?_
        rw [wp_bind]
        refine wp_leak_data x (.fobj o' fs) (.struct n) hdv fun objs' hr => ?_
        rw [wp_pure]
        refine post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (fun _ h => by cases h)
          hfind hbf (hle (by simp)) hkty rfl rfl rfl rfl rfl (storeAgree_leak _ _ _ _ _ hr)
          fun o'' _ ob h1 h2 => ?_
        obtain ⟨ob', e, -, d, -⟩ := hr.2.2 o'' ob h1
        exact ⟨ob', e, d.trans h2⟩
    · contradiction
  · contradiction

omit hcap in
theorem eval_forget {ln : Nat} {x : String} (hchk : chk p C Γ (.forget ln x) = some o) :
    WP (eval (.forget ln x) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i t hfind
    split at hchk
    · rename_i hdt
      cases hchk
      simp only [Out.ab_nil] at hle hkty
      obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, -⟩ := real_find_loc hreal.real hfind
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
      have hvt := vty_of_vtyC (hvty v hv) (by revert hdt; cases t <;> simp [destrTy, isCont])
      by_cases hfo : ∃ o' fs, v = .fobj o' fs
      · -- a struct with fields: a bitcopy one is copied and the copy leaked, any other moves
        -- out and is leaked
        obtain ⟨o', fs, rfl⟩ := hfo
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        have hdv : DataVTy p (s.store g) (.fobj o' fs) (.struct n) := by
          simp only [VTy] at hvt; simp only [DataVTy]; exact hvt
        have hdv' := hdv
        simp only [DataVTy] at hdv'
        obtain ⟨ob, -, hob, hty, -⟩ := hdv'
        simp only [State.store] at hob
        simp only [eval, hl]
        rw [wp_bind]
        refine wp_takeVar_fobj hl hc hlive hv hob (fun hb => ?_) fun hb => ?_
        · have hct : copyTy p (.struct n) = true := by
            show bitcopy p n = true; rw [← hty, ← hwf.prog]; exact hb
          refine wp_copyV_dataL (.fobj o' fs) (.struct n) hdv (tyTo_refl _) fun N v' hco _ => ?_
          rw [wp_bind]
          refine wp_leak_data (σ := ({ s with objs := s.objs ++ N } : State).store g) x v'
            (.struct n) (hco.2.2.2 _ (tyTo_refl _)) fun objs' hr => ?_
          rw [wp_pure]
          refine post_copy_taken hwf hmo hreal henv hw hnI hfb
            (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl fun o ho => ?_
          have hno : o ∉ valObjs v' := fun hm => by
            have : s.objs.length ≤ o := (hco.2.2.1 o hm).1
            omega
          rw [hr.2.1 o hno]
          exact List.getElem?_append_left ho
        · have hct : copyTy p (.struct n) = false := by
            show bitcopy p n = false; rw [← hty, ← hwf.prog]; exact hb
          rw [wp_bind]
          refine wp_leak_data x (.fobj o' fs) (.struct n) hdv fun objs' hr => ?_
          rw [wp_pure]
          refine post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (fun _ h => by cases h)
            hfind hct (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl
            (storeAgree_leak _ _ _ _ _ hr) fun o'' _ ob h1 h2 => ?_
          obtain ⟨ob', e, -, d, -⟩ := hr.2.2 o'' ob h1
          exact ⟨ob', e, d.trans h2⟩
      have hnf : ∀ o fs, v ≠ .fobj o fs := fun o fs h => hfo ⟨o, fs, h⟩
      simp only [eval, hl]
      rw [wp_bind]
      refine wp_takeVar hl hc hlive hv (flatPs_of_vty hvt) hnf (vty_ne_box hvt)
        ?_ ?_ ?_ ?_
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨ty', x', ps', rfl, hb⟩)
        · cases t <;> simp [VTy] at hvt
        · cases t <;> simp [VTy] at hvt
        · -- a non-copy enum moves out and is leaked
          obtain ⟨n, rfl⟩ : ∃ n, t = .enum n := by cases t <;> simp_all [VTy]
          have hcopy : copyTy p (.enum n) = false :=
            copyTy_of_enum_false hvt (by rw [← hwf.prog]; exact hb)
          rw [wp_bind]
          refine wp_leak_plain _ _ (by simp) (by simp) (by simp) (by simp) (by simp) ?_
          rw [wp_pure]
          exact post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (vty_ne_cont hvt)
            hfind hcopy
            (by have h := hle (by simp); simpa [hcopy] using h) hkty rfl rfl rfl rfl rfl
            (StoreAgree.refl _ _) fun _ _ ob h1 h2 => ⟨ob, h1, h2⟩
      · -- a scalar or a copy enum: the local keeps its value
        intro h1 h2 h3 h4
        have htr := nonRef_of_find hreal.rooted hfind rfl (fun r h => by cases h)
        simp only [copyRes_of_vty hvt htr]
        have h4' : ∀ ty x ps, v = .enum ty x ps → (findEnum p ty).any (·.copy) = true :=
          fun ty x ps h => by rw [← hwf.prog]; exact h4 ty x ps h
        rw [wp_bind]
        refine wp_leak_plain _ _ h1 h2 h3 hnf (vty_ne_box hvt) ?_
        rw [wp_pure]
        have hct : copyTy p t = true :=
          copyTy_of_plain hvt htr h1 hnf h4'
        exact post_copy_taken hwf hmo hreal henv hw hnI hfb
          (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl fun _ _ => rfl
      · -- a bitcopy struct: a fresh copy is leaked, the local keeps its value
        rintro o' ob rfl hob hb
        rw [wp_bind]
        refine wp_leak_obj _ _ ?_
        rw [wp_pure]
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        obtain ⟨ob', hob', hty⟩ := hvt
        obtain rfl : ob = ob' := Option.some.inj (hob.symm.trans hob')
        have hct : copyTy p (.struct n) = true := by
          show bitcopy p n = true; rw [← hty, ← hwf.prog]; exact hb
        exact post_copy_taken hwf hmo hreal henv hw hnI hfb
          (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl
          (objs_fresh_upd _ _ _)
      · -- any other struct moves out and is leaked
        rintro o' ob rfl hob hb
        rw [wp_bind]
        refine wp_leak_obj _ _ ?_
        rw [wp_pure]
        obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
        obtain ⟨ob', hob', hty⟩ := hvt
        obtain rfl : ob = ob' := Option.some.inj (hob.symm.trans hob')
        have hct : copyTy p (.struct n) = false := by
          show bitcopy p n = false; rw [← hty, ← hwf.prog]; exact hb
        refine post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (fun _ h => by cases h)
          hfind hct
          (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl
          (storeAgree_objs_upd _ _ _ _ _ o' (fun x => { x with leaked := true }) (fun _ => rfl)
            fun _ => ⟨id, fun _ => rfl⟩)
          fun o'' _ ob h1 h2 => ?_
        by_cases he : o'' = o'
        · subst he
          exact ⟨{ ob with leaked := true }, by simp only [getElem?_upd_eq, h1, Option.map_some], h2⟩
        · exact ⟨ob, by simp only [getElem?_upd_ne _ _ he]; exact h1, h2⟩
    · contradiction
  · -- a capability: nothing happens
    rename_i eff hfind
    cases hchk
    obtain ⟨i, hl, -⟩ := real_find_cap hreal.real hfind
    simp only [eval, hl]
    rw [wp_pure]
    exact post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle (by simp)) hreal) henv hw hnI (FinOK.le (hle (by simp)) hfb)
      (ValW.of_vty (by simp [VTy]) rfl) rfl hkty
  · -- a capability instance: nothing happens either
    rename_i ie hfind
    cases hchk
    obtain ⟨i, hl, -⟩ := real_find_inst hreal.real hfind
    simp only [eval, hl]
    rw [wp_pure]
    exact post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle (by simp)) hreal) henv hw hnI (FinOK.le (hle (by simp)) hfb)
      (ValW.of_vty (by simp [VTy]) rfl) rfl hkty
  · -- a borrow: `takeVar` copies it and leaking a borrow does nothing (decision 1720)
    rename_i r hfind
    cases hchk
    obtain ⟨c, cell, lc, ep, wr, hl, hc, hlive, hv⟩ := real_find_ref_cell hreal.real hfind
    simp only [eval, hl]
    rw [wp_bind]
    refine wp_takeVar hl hc hlive hv (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)
      (fun h => by rcases h with ⟨q, h⟩ | ⟨q, h⟩ | ⟨ty', x', ps', h, -⟩ <;> cases h)
      (fun _ _ _ _ => ?_) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨a', par, hcr⟩ := copyRes_ref_cases { s with line := l } lc ep wr
    simp only [hcr]
    rw [wp_bind]
    refine wp_leak_plain _ _ (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h) ?_
    rw [wp_pure]
    exact (Post_parent (x := par) (s := { s with line := l })).2 <| post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle (by simp)) hreal) henv hw hnI
      (FinOK.le (hle (by simp)) hfb) (ValW.of_vty (by simp [VTy]) rfl) rfl hkty
  · contradiction

omit hcap in
theorem eval_destroy {ln : Nat} {x : String} (hchk : chk p C Γ (.destroy ln x) = some o)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.destroy ln x) env) { s with line := l } (Post p C) := by
  have hck := check₂_spec hwf.checked
  simp only [chk] at hchk
  split at hchk
  · rename_i t hfind
    split at hchk
    · contradiction
    rename_i hlin
    split at hchk
    · contradiction
    cases hchk
    simp only [Out.ab_nil] at hle hkty
    obtain ⟨c, hl, ⟨cell, hc, hlive, hsome, hvty, -⟩, -⟩ := real_find_loc hreal.real hfind
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
    have hvt := vty_of_vtyC (hvty v hv) (by revert hlin; cases t <;> simp [destrTy, isCont])
    by_cases hfo : ∃ o' fs, v = .fobj o' fs
    · -- a struct with fields, which has no glue: it (a bitcopy one's fresh copy) is marked
      -- destroyed and its fields are left to `destroyList`
      obtain ⟨o', fs, rfl⟩ := hfo
      obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
      have hlin' : isLinear p n = false := by
        cases hf : findStruct p n with
        | none => simp [isLinear, hf]
        | some sd =>
          simp only [destrTy, hf, Option.map_some, Option.getD_some] at hlin
          simp only [isLinear, hf, Option.any_some]
          cases hd : sd.destr <;> rw [hd] at hlin <;> first | rfl | exact absurd rfl hlin
      have hdv : DataVTy p (s.store g) (.fobj o' fs) (.struct n) := by
        simp only [VTy] at hvt; simp only [DataVTy]; exact hvt
      have hdv' := hdv
      simp only [DataVTy] at hdv'
      obtain ⟨ob, sd, hob, hty, hsd, hdrop, hF⟩ := hdv'
      simp only [State.store] at hob
      have hin : o' ∈ heldObjs s := by
        have := count_take (cells := s.cells) hc hv o'
        simp only [valObjs, List.count_cons_self] at this
        have : 0 < (heldObjs s).count o' := by simp only [heldObjs, List.count_append]; omega
        exact List.count_pos_iff.mp this
      obtain ⟨ob', hob', hd⟩ := hwf.objects.2 o' hin
      rw [hob] at hob'; cases hob'
      simp only [eval]
      rw [wp_bind]
      refine wp_takeVar_fobj hl hc hlive hv hob (fun hb => ?_) fun hb => ?_
      · -- a bitcopy struct: its fresh copy is destroyed, the local keeps its value
        have hct : copyTy p (.struct n) = true := by
          show bitcopy p n = true; rw [← hty, ← hwf.prog]; exact hb
        have hle' : Ctx.Le p Γ Γk := by have h := hle (by simp); simpa [hct] using h
        refine wp_copyV_dataL (.fobj o' fs) (.struct n) hdv (tyTo_refl _) fun N v' hco hsh => ?_
        obtain ⟨fs', rfl⟩ := hsh o' fs rfl
        have hdv2 := hco.2.2.2 (({ s with objs := s.objs ++ N } : State).store g) (tyTo_refl _)
        simp only [DataVTy] at hdv2
        obtain ⟨ob2, sd2, hob2, hty2, hsd2, hdrop2, hF2⟩ := hdv2
        simp only [State.store] at hob2
        have hN : ob2 ∈ N := by
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hob2
          exact List.mem_of_getElem? hob2
        have hnd := List.nodup_cons.mp hco.2.1
        have hrange : ∀ o ∈ slotObjs fs', s.objs.length ≤ o ∧ o < s.objs.length + N.length :=
          fun o hm => hco.2.2.1 o (by simp only [valObjs]; exact List.mem_cons_of_mem _ hm)
        refine wp_destroyV_fobj hob2 (hco.1 ob2 hN) (by simpa [hwf.prog, hty2] using hlin')
          (by simp [hwf.prog, hty2, hsd2, hdrop2]) ?_
        have ho' : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob →
            (upd (s.objs ++ N) s.objs.length fun x => { x with destroyed := true })[o]? =
              some ob := fun o ob h => by
          have hlt := (List.getElem?_eq_some_iff.mp h).1
          rw [getElem?_upd_ne _ _ (Nat.ne_of_lt hlt), List.getElem?_append_left hlt]; exact h
        refine post_destroyList_copy hwf hph hreal henv hw hnI hfb hle' hkty rfl rfl rfl rfl rfl rfl
          ho' (fieldItems_ty hwf.frag (List.mem_of_find?_eq_some hsd2) hF2
            (tyTo_upd _ _ _ fun _ => rfl)) ?_ rfl rfl rfl
        refine objInv_add hwf.objects (slotObjs fs') hnd.2 (fun o hm => (hrange o hm).1)
          (fun o => ?_) (fun o ob h hd' => ⟨ob, ho' o ob h, hd'⟩) fun o hm => ?_
        · simp only [heldObjs, hmo]
          simp only [modeObjs, valObjs, frameObjs, List.flatMap_cons, fieldItems_flatMap,
            List.count_append, List.count_nil]
          omega
        · have hne : o ≠ s.objs.length := fun he => hnd.1 (he ▸ hm)
          obtain ⟨h1, h2⟩ := hrange o hm
          have hlt : o < (s.objs ++ N).length := by simp; omega
          refine ⟨(s.objs ++ N)[o], ?_, hco.1 _ ?_⟩
          · show (upd (s.objs ++ N) s.objs.length _)[o]? = _
            rw [getElem?_upd_ne _ _ hne]; exact List.getElem?_eq_getElem hlt
          · rw [List.getElem_append_right h1]; exact List.getElem_mem _
      · -- any other struct moves out; its object is destroyed and held by nothing, its fields by
        -- `destroyList`
        have hct : copyTy p (.struct n) = false := by
          show bitcopy p n = false; rw [← hty, ← hwf.prog]; exact hb
        have hle' : Ctx.Le p (Γ.disown x) Γk := by have h := hle (by simp); simpa [hct] using h
        refine wp_destroyV_fobj hob hd (by simpa [hwf.prog, hty] using hlin')
          (by simp [hwf.prog, hty, hsd, hdrop]) ?_
        have hobjs := storeAgree_objs_upd (S := fun _ => True) s.cells s.objs s.insts g s.conts
          (writes := s.writes) (acts := s.acts) (acts' := s.acts) (par := s.parent)
          (par' := s.parent) (wv := s.writeVia) (wv' := s.writeVia) o'
          (fun x => { x with destroyed := true }) (fun _ => rfl) fun _ => ⟨fun _ => rfl, id⟩
        obtain ⟨hr, hag⟩ := take_store (σ' := ⟨upd s.cells c fun y => { y with val := none },
          upd s.objs o' fun x => { x with destroyed := true }, s.insts, g, s.conts, s.writes,
          s.acts, s.parent, s.writeVia⟩) hreal henv hl hc (fun k h => by rw [hv] at h; cases h)
          hfind hct rfl ⟨hobjs.objs.ty, by simp [State.store, length_upd], by simp [State.store]⟩
          hobjs.flags rfl rfl rfl rfl
        refine post_destroyList hwf hph (realW_le hle' hr) henv
          (by simp only [length_upd]; exact hw) hnI
          (FinOK.le hle' ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb))
          (kty_mono_keep (hag.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_take rfl rfl) hkty)
          (fieldItems_ty hwf.frag (List.mem_of_find?_eq_some hsd) hF (tyTo_upd _ _ _ fun _ => rfl))
          ?_ rfl rfl rfl rfl (Kept.of_agree hag)
          (NaFw.cell rfl (fun cell' k h => by
              change s.cells[c]? = some cell' at h
              rw [show s.cells[c]? = some _ from hc] at h; cases h; rw [hv]
              exact fun he => by cases he)
            (fun cell' k h he => by
              change (upd s.cells c fun y => { y with val := none })[c]? = some cell' at h
              rw [getElem?_upd_eq, show s.cells[c]? = some _ from hc] at h
              cases h; simp at he) rfl rfl) rfl rfl rfl
        refine objInv_le hwf.objects (fun o => ?_) fun o'' hin' ob h1 h2 => ?_
        · have := count_take (cells := s.cells) hc hv o
          have hcc : (slotObjs fs).count o ≤ (o' :: slotObjs fs).count o :=
            List.count_le_count_cons ..
          simp only [heldObjs, hmo]
          simp only [modeObjs, valObjs, frameObjs, List.flatMap_cons,
            fieldItems_flatMap, List.count_append, List.count_nil] at this hcc ⊢
          omega
        · have hne : o'' ≠ o' := by
            rintro rfl
            have h1 := List.count_pos_iff.mpr hin'
            have h2 := List.nodup_iff_count.mp hwf.objects.1 o''
            have := count_take (cells := s.cells) hc hv o''
            simp only [heldObjs, hmo] at h1 h2
            simp only [modeObjs, valObjs, frameObjs, List.flatMap_cons,
              fieldItems_flatMap, List.count_append, List.count_cons_self, List.count_nil] at h1 h2 this
            omega
          exact ⟨ob, by show (upd s.objs o' _)[o'']? = _; rw [getElem?_upd_ne _ _ hne]; exact h1, h2⟩
    have hnf : ∀ o fs, v ≠ .fobj o fs := fun o fs h => hfo ⟨o, fs, h⟩
    by_cases hvo : ∃ o', v = .obj o'
    rotate_left
    · -- a scalar: there is nothing to destroy, and the local keeps its value
      simp only [eval]
      rw [wp_bind]
      refine wp_takeVar hl hc hlive hv (flatPs_of_vty hvt) hnf (vty_ne_box hvt)
        ?_ ?_ ?_ ?_
      · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨ty', x', ps', rfl, hb⟩)
        · cases t <;> simp [VTy] at hvt
        · cases t <;> simp [VTy] at hvt
        · -- a non-copy enum moves out and is destroyed
          obtain ⟨n, rfl⟩ : ∃ n, t = .enum n := by cases t <;> simp_all [VTy]
          have hcopy : copyTy p (.enum n) = false :=
            copyTy_of_enum_false hvt (by rw [← hwf.prog]; exact hb)
          refine wp_destroyV_plain (fun ty'' vn pl h => ?_) (by simp) (by simp) (by simp) (by simp)
            (by simp) ?_
          · obtain ⟨a, b⟩ := enum_facts hvt ty'' vn pl h
            exact ⟨by simpa [hwf.prog] using a, b⟩
          · exact post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (vty_ne_cont hvt)
              hfind hcopy
              (by have h := hle (by simp); simpa [hcopy] using h) hkty rfl rfl rfl rfl rfl
              (StoreAgree.refl _ _) fun _ _ ob h1 h2 => ⟨ob, h1, h2⟩
      · intro h1 h2 h3 h4
        have h4' : ∀ ty x ps, v = .enum ty x ps → (findEnum p ty).any (·.copy) = true :=
          fun ty x ps h => by rw [← hwf.prog]; exact h4 ty x ps h
        have htr := nonRef_of_find hreal.rooted hfind rfl (fun r h => by cases h)
        simp only [copyRes_of_vty hvt htr]
        have hct : copyTy p t = true := copyTy_of_plain hvt htr h1 hnf h4'
        refine wp_destroyV_plain (fun ty vn pl h => ?_) h1 h2 h3 hnf (vty_ne_box hvt) ?_
        · obtain ⟨a, b⟩ := enum_facts hvt ty vn pl h
          exact ⟨by simpa [hwf.prog] using a, b⟩
        · exact post_copy_taken hwf hmo hreal henv hw hnI hfb
            (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl fun _ _ => rfl
      · rintro o' _ rfl; exact absurd ⟨o', rfl⟩ hvo
      · rintro o' _ rfl; exact absurd ⟨o', rfl⟩ hvo
    obtain ⟨o', rfl⟩ := hvo
    obtain ⟨n, rfl⟩ : ∃ n, t = .struct n := by cases t <;> simp_all [VTy]
    have hlin' : isLinear p n = false := by
      cases hf : findStruct p n with
      | none => simp [isLinear, hf]
      | some sd =>
        simp only [destrTy, hf, Option.map_some, Option.getD_some] at hlin
        simp only [isLinear, hf, Option.any_some]
        cases hd : sd.destr <;> rw [hd] at hlin <;> first | rfl | exact absurd rfl hlin
    obtain ⟨o', ob, he, hob, hty⟩ := vty_struct hvt
    rcases he with he | ⟨_, he⟩ <;> cases he
    simp only [State.store] at hob
    obtain ⟨ob', hob', hd⟩ := hwf.objects.2 o' (held_of_cell hc hv)
    rw [hob] at hob'; cases hob'
    simp only [eval]
    rw [wp_bind]
    refine wp_takeVar hl hc hlive hv (by intro _ _ _ h; cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)
      (fun h => by rcases h with ⟨q, h⟩ | ⟨q, h⟩ | ⟨ty', x', ps', h, -⟩ <;> cases h)
      (fun h _ _ _ => absurd rfl (h o')) (fun o'' ob'' h hob'' hb => ?_) fun _ ob'' h hob'' hb => ?_
    · -- a bitcopy struct: a fresh copy, which has no glue, is destroyed
      cases h
      obtain rfl : ob = ob'' := Option.some.inj (hob.symm.trans hob'')
      have hb' : bitcopy p ob.ty = true := by rw [← hwf.prog]; exact hb
      have hkd := bitcopy_kinds hwf.checked hb'
      refine wp_destroyObj (ob := ⟨ob.ty, false, false, none⟩) (by simp) rfl
        (by simpa [hwf.prog] using hkd.1) (by simpa [hwf.prog] using glue_noCaps hwf.checked)
        (fun body hbody => by simp [hwf.prog, hkd.2] at hbody)
        fun _ => ?_
      have hct : copyTy p (.struct n) = true := by show bitcopy p n = true; rw [← hty]; exact hb'
      exact post_copy_taken hwf hmo hreal henv hw hnI hfb
        (by have h := hle (by simp); simpa [hct] using h) hkty rfl rfl rfl rfl rfl
        (objs_fresh_upd _ _ _)
    cases h
    obtain rfl : ob = ob'' := Option.some.inj (hob.symm.trans hob'')
    have hct : copyTy p (.struct n) = false := by
      show bitcopy p n = false; rw [← hty, ← hwf.prog]; exact hb
    have hle' : Ctx.Le p (Γ.disown x) Γk := by have h := hle (by simp); simpa [hct] using h
    have hcells : ({ s with line := l, cells := upd s.cells c fun y => { y with val := none } } :
      State).cells = upd s.cells c fun y => { y with val := none } := rfl
    refine wp_destroyObj hob hd (by simpa [hwf.prog, hty] using hlin')
      (by simpa [hwf.prog] using glue_noCaps hwf.checked) (fun body hb => ?_) fun _ => ?_
    · -- drop glue runs with the object held by its frame
      obtain ⟨sd, hsd, hdrop⟩ := Option.bind_eq_some_iff.mp hb
      have hmem : sd ∈ p.structs := by
        rw [hwf.prog] at hsd; exact List.mem_of_find?_eq_some hsd
      obtain ⟨og, hog, hty', hab'⟩ := glueOk_spec (hck.2.1 sd hmem) hdrop
      obtain ⟨hr, hag⟩ := take_store (σ' := ⟨upd s.cells c fun y => { y with val := none }, s.objs,
        s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) hreal henv hl hc
        (fun k h => by rw [hv] at h; cases h)
        hfind hct rfl
        (ObjsLe.of_objs rfl (by simp [State.store, length_upd]) (Nat.le_refl _))
        (fun _ ob h => ⟨ob, h, id, id⟩)
        rfl rfl rfl rfl
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, [("self", .other)], og.ctx, og, s.cells.length,
        s.insts.length,
        RealW.of_noRef ⟨rfl, trivial, trivial⟩ (fun e he => by simp at he; subst he; rfl)
          (Ctx.CopyOwned.of_owned (by simp)) (SelfFree.of_noClause (by simp))
          (FinReach.of_noFin fun _ hn fs he _ => by
            obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
          (InstReach.of_none fun _ _ he => by obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
          (InstRes.of_none fun _ _ he => by obtain ⟨y, hy⟩ := Ctx.ent_mem he; simp at hy)
          (CapsInst.of_noCap (C := C) (σ := s.store g) ⟨rfl, trivial, trivial⟩
            fun _ x hx s => by simp at hx; subst hx; simp)
          (Cover.of_noCap (Ctx.InstBnd.of_noReach fun x i hx => by simp at hx)
            fun l c h => by obtain ⟨y, hy⟩ := envAt_mem h; simp at hy)
          (Ctx.SelfU.of_noSelf (by simp))
          (fun _ _ _ _ h => by
            unfold envInst at h
            split at h <;>
              first | (rename_i hb; obtain ⟨y, hy⟩ := envAt_mem hb; simp at hy) | cases h),
        ⟨by simp [cellsOf], by simp [cellsOf]⟩,
        by simp [length_upd], by simp, FinOK.of_old (fun e he => by simp at he; subst he; rfl),
        hog, fun _ => Ctx.Le.refl _, ?_,
        ⟨fun i hi => by simp [envCaps] at hi, fun r hr => by
          have hoarr : og.arr = [] := by simpa [Out.ab] using hab'
          rw [hoarr] at hr; cases hr⟩,
        .inl ⟨W4.exprInW4m_of_w4b _ _ (W4.exprInW4b_of_w4l _ (frag_drop hwf.frag hmem hdrop)),
          selfOK_noFin (by simp), frag_drop_argsIn hwf.frag hmem hdrop⟩, fun y i sg _ hf => ?_,
        Ctx.NoRef.bnd (fun e he => by simp at he; subst he; rfl)
          (Ctx.InstBnd.of_noReach fun x i hx => by simp at hx)⟩,
        ?_, inv_step (s := s) (pop := []) (push := [_]) (base := s.k) (by rfl) rfl (by rfl) (by simp)
          (by simp [frameInst])
          (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps, envCaps])
          (Kept.of_agree hag) (by simp) (by simp) hwf.scope, hwf.frozen, hwf.noalias, hwf.acts,
        hwf.nabnd.step (pop := []) (push := [_]) (base := s.k) rfl rfl (by simp)
          (by simp [Frame.params?]) (NaFw.cell rfl (fun cell' k h => by
              change s.cells[c]? = some cell' at h
              rw [show s.cells[c]? = some _ from hc] at h; cases h; rw [hv]
              exact fun he => by cases he)
            (fun cell' k h he => by
              change (upd s.cells c fun y => { y with val := none })[c]? = some cell' at h
              rw [getElem?_upd_eq, show s.cells[c]? = some _ from hc] at h
              cases h; simp at he) rfl rfl) fun a' h' => ⟨a', h', rfl, rfl⟩,
        hwf.pend.frames (pop := []) (push := [_]) (base := s.k) rfl rfl (by simp [PendRef]) hph rfl⟩
      · rw [KTy]
        refine ⟨hab', fun h => by rcases hty' with h' | h' <;> simp_all, Γk, env, w, _,
          realW_le hle' hr, ⟨fun j ⟨m, i, h1, _⟩ => by
              rcases m with _ | m <;> simp [envInst, envAt] at h1,
            fun m i h1 => by rcases m with _ | m <;> simp [envInst, envAt] at h1,
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨m, i, h1, _⟩ => by
              rcases m with _ | m <;> simp [envInst, envAt] at h1⟩,
          henv, fun c' hc' => ?_, hw,
          real_selfs_lt hreal.real, hnI,
          FinOK.le hle' ((FinOK.gle (Ctx.GLe.disown (p := p) x Γ)).2 hfb),
          kty_mono_keep (hag.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_take rfl rfl)
            (kty_os_sub (List.nil_subset _) hkty)⟩
        have := real_cells_lt hreal.real c' hc'
        simpa [State.store, length_upd] using this
      · unfold Ctx.capSig at hf
        by_cases hy : "self" = y
        · subst hy; simp [Ctx.find] at hf
        · rw [find_cons_ne hy] at hf; simp [Ctx.find] at hf
      · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
        have := count_take hc hv o
        simp only [heldObjs, hmo]
        simp only [modeObjs, frameObjs, State.store, valObjs, List.flatMap_cons, List.count_append,
          List.count_nil, List.count_singleton] at this ⊢
        omega
    · -- no glue: the object is destroyed and held by nobody
      refine post_taken hwf hmo hreal henv hw hnI hfb hl hc hv (fun _ h => by cases h)
        hfind hct hle' hkty rfl rfl rfl rfl rfl
        (storeAgree_objs_upd _ _ _ _ _ o' (fun x => { x with destroyed := true }) (fun _ => rfl)
          fun _ => ⟨fun _ => rfl, id⟩)
        fun o'' hin ob h1 h2 => ?_
      have hne : o'' ≠ o' := by
        rintro rfl
        exact taken_not_held hin hwf.objects hmo hc hv rfl rfl rfl (by simp [modeObjs, valObjs]) rfl
      exact ⟨ob, by simp only [getElem?_upd_ne _ _ hne]; exact h1, h2⟩
  · -- a borrow: `takeVar` copies it and destroying a borrow does nothing (decision 1720)
    rename_i r hfind
    cases hchk
    obtain ⟨c, cell, lc, ep, wr, hl, hc, hlive, hv⟩ := real_find_ref_cell hreal.real hfind
    simp only [eval]
    rw [wp_bind]
    refine wp_takeVar hl hc hlive hv (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)
      (fun h => by rcases h with ⟨q, h⟩ | ⟨q, h⟩ | ⟨ty', x', ps', h, -⟩ <;> cases h)
      (fun _ _ _ _ => ?_) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨a', par, hcr⟩ := copyRes_ref_cases { s with line := l } lc ep wr
    simp only [hcr]
    refine wp_destroyV_plain (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h) ?_
    exact (Post_parent (x := par) (s := { s with line := l })).2 <| post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le (hle (by simp)) hreal) henv hw hnI
      (FinOK.le (hle (by simp)) hfb) (ValW.of_vty (by simp [VTy]) rfl) rfl hkty
  · contradiction

end

end KW.Soundness
