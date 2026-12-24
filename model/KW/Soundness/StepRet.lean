/-
Preservation and progress for a state in ret mode: a value of the type the stack expects reaches
the frame on top.
-/
module

public import KW.Soundness.Code

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {g : Ghost} {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
  {os : List Node} {ab : Bool} {w n : Nat}

/-- A store change that logs no write writes no cell. -/
theorem sret_writesOff {S : Nat → Prop} {σ σ' : Store} (h : σ'.writes = σ.writes) :
    WritesOff S σ σ' := ⟨[], h, fun _ h => nomatch h⟩

/-- What a place rooted in a cell holds after a store change that keeps that cell, it held before
(frozen-referent: `CalmAt` reads what its referent holds). -/
theorem sret_locHolds_back {σ σ' : Store} : ∀ {l : Loc} {v : Value},
    (∀ c, l.root = .cell c → σ'.cells[c]? = σ.cells[c]?) → (∀ i f, l.root ≠ .field i f) →
    LocHolds σ' l v → LocHolds σ l v
  | .cell c, _, hc, _, h => by simpa only [LocHolds, hc c rfl] using h
  | .field i f, _, _, hf, _ => absurd rfl (hf i f)
  | .obj _, _, _, _, h => h
  | .payload b _ _, _, hc, hf, h => by
    obtain ⟨ty, ps, h1, h2⟩ := h
    exact ⟨ty, ps, sret_locHolds_back (l := b) hc hf h1, h2⟩
  | .member b _, _, hc, hf, h => by
    obtain ⟨o, fs, j, h1, h2⟩ := h
    exact ⟨o, fs, j, sret_locHolds_back (l := b) hc hf h1, h2⟩
  | .box _, _, _, _, h => h

/-- A shared borrow stays calm across a store change that logs no write and keeps the cell its
referent is rooted in. -/
theorem sret_frozenOK_back {σ σ' : Store} {v : Value} (hw : σ'.writes = σ.writes)
    (hc : ∀ l ep c, v = .ref l ep false → l.root = .cell c → σ'.cells[c]? = σ.cells[c]?)
    (hz : FzKeep σ σ' v) (h : FrozenOK σ v) : FrozenOK σ' v :=
  ⟨h.1, fun l ep hv hne hf => by
    obtain ⟨h1, h2⟩ := h.2.1 l ep hv hne hf
    rw [CalmAt, hw]
    exact ⟨h1, fun q hq => h2 q (sret_locHolds_back (fun c hr => hc l ep c hv hr) hf hq)⟩,
  fun l ep i f hv hr hp hx he => by
    obtain ⟨hx', he'⟩ := hz.field hv hr hx he
    rw [hw]; exact h.2.2 l ep i f hv hr hp hx' he'⟩

/-- A borrow of handler state stays calm across a store change that logs no write and keeps the
instance's kind and clause-entry count (`FzKeep`). -/
theorem sret_frozenOK_field {σ σ' : Store} {i : Nat} {f : String} {ep : Access} {wr : Bool}
    (hw : σ'.writes = σ.writes) (hz : FzKeep σ σ' (.ref (.field i f) ep wr))
    (h : FrozenOK σ (.ref (.field i f) ep wr)) : FrozenOK σ' (.ref (.field i f) ep wr) :=
  sret_frozenOK_back hw (fun _ _ _ hv hr => by cases hv; simp [Loc.root] at hr) hz h

/-- A place that exists is rooted in a cell that does. -/
theorem sret_rootIn_cell {σ : Store} {c : Nat} : ∀ {l : Loc}, RootIn σ l → l.root = .cell c →
    c < σ.cells.length
  | .cell _, h, hr => by cases hr; exact h
  | .field _ _, _, hr => by cases hr
  | .obj _, _, hr => by cases hr
  | .payload b _ _, h, hr => sret_rootIn_cell (l := b) h hr
  | .member b _, h, hr => sret_rootIn_cell (l := b) h hr
  | .box _, _, hr => by cases hr

/-- A value's shared borrow stays calm across a store change that logs no write and keeps every
cell there was. -/
theorem sret_frozenOK_agree {S : Nat → Prop} {σ σ' : Store} {v : Value} {t : Ty}
    (hσ : StoreAgree S σ σ') (hS : ∀ c, c < σ.cells.length → S c) (hw : σ'.writes = σ.writes)
    (hv : VTy p σ v t) (hz : FzKeep σ σ' v) (h : FrozenOK σ v) : FrozenOK σ' v :=
  sret_frozenOK_back hw (fun l ep c hvl hr => hσ.cells c (hS c (sret_rootIn_cell (by
    subst hvl; cases t <;> simp_all [VTy]) hr))) hz h

/-- A `match` arm's binder cells hold scalars, not continuations. -/
theorem armCells_noCont (bd : List (String × Nat)) : ∀ (vs : List Value),
    (∀ v ∈ vs, ∃ t, ScalarVTy v t) → ∀ c ∈ armCells (bd.zip (vs.map some)),
      ∀ k, c.val ≠ some (.cont k) := by
  induction bd with
  | nil => intro vs _ c hc; simp [armCells] at hc
  | cons x bd ih =>
    obtain ⟨b, i⟩ := x
    intro vs hs c hc
    cases vs with
    | nil => simp [armCells] at hc
    | cons v vs =>
      have hs' : ∀ w ∈ vs, ∃ t, ScalarVTy w t :=
        fun w hw => hs w (List.mem_cons_of_mem _ hw)
      simp only [List.map_cons, List.zip_cons_cons, armCells] at hc
      by_cases hb : (b == "_") = true
      · simp only [hb, ite_true] at hc
        exact ih vs hs' c hc
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hc
        · obtain ⟨t, ht⟩ := hs v List.mem_cons_self
          intro k hk
          simp only [Option.some.injEq] at hk
          subst hk
          cases t <;> simp [ScalarVTy] at ht
        · exact ih vs hs' c hc

/-- An arm's bindings are named by its pattern's binders. -/
theorem armBindsN_names : ∀ (bd : List (String × Nat)) (ts : List Ty) (n : Nat),
    ∀ B ∈ armBindsN bd ts n, ∃ b ∈ bd, b.1 = B.1
  | [], _, _ => by simp [armBindsN]
  | _ :: _, [], _ => by simp [armBindsN]
  | (b, i) :: bd, t :: ts, n => by
    intro B hB
    simp only [armBindsN] at hB
    split at hB
    · obtain ⟨b', hb', he⟩ := armBindsN_names bd ts n B hB
      exact ⟨b', List.mem_cons_of_mem _ hb', he⟩
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨(b, i), List.mem_cons_self, rfl⟩
      · obtain ⟨b', hb', he⟩ := armBindsN_names bd ts (n + 1) B hB
        exact ⟨b', List.mem_cons_of_mem _ hb', he⟩

/-- The frame below a value's code takes it with the origins the code gives it (nothing arrives
where the code does not complete). -/
theorem kty_next {σ : Store} {Γk : Ctx} {env : Env} {T2 : Ty} {os2 os' : List Node} {ab : Bool}
    {w n : Nat} {k : List Frame} (hk : KTy p C σ Γk env T2 os2 ab w n k)
    (h : T2 ≠ .never → os' ⊆ os2) : KTy p C σ Γk env T2 os' ab w n k := by
  by_cases hn : T2 = .never
  · subst hn; exact kty_never hk
  · exact kty_os_sub (h hn) hk

/-- A value in flight keeps only the origins its type does. -/
theorem ValW.toTyOs {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {v : Value} {t : Ty}
    {os : List Node} (h : ValW p σ Γ env w v t os) : ValW p σ Γ env w v t (W2.tyOs t os) := by
  cases ht : isRefTy t
  · exact ValW.of_vty h.vty ht
  · simpa [W2.tyOs, ht] using h

/-- A new `let` scope's local, whatever its entry, owes nothing at an abort point that owes
nothing unguarded (`abOK_cells` for any entry whose guarded weakenings are free). -/
theorem abOK_cellsE {σ : Store} {A : List Arr} {Γ : Ctx} {env : Env} {w n : Nat}
    {k : List Frame} {x : String} {e : Entry} {c : Nat}
    (he : ∀ a, Entry.GLe p a e → a.guarded p = true → a.free p = true)
    (h : AbOK p C σ (A.map Arr.tail) Γ env w n k) :
    AbOK p C σ A ((x, e) :: Γ) ((x, .cell c) :: env) w n (.cells [c] :: k) := by
  refine abOKw_mono (InstsLe.refl σ) (U := fun t Γa => ∃ env1 Γ1,
    CellsPre (fun e => e.free p = true) [c] ((x, .cell c) :: env) Γa env1 Γ1 ∧
      UTy p C σ t Γ1 env1 w n k) (fun t Γa h => by rw [UTy]; exact .inl h) ?_
  refine ⟨fun i hi => h.1 i (by simpa [envCaps] using hi), fun r hr => ?_⟩
  have hr' := h.2 r.tail (List.mem_map_of_mem hr)
  refine ⟨valOK_cell hr'.1, fun Γa hg hl hf t ht => ?_⟩
  obtain ⟨hne, ht'⟩ := tgtOf_cell ht
  match Γa, hg, r, hl, hr' with
  | (y, a) :: Γa', ⟨hy, ha, hg'⟩, ⟨n, (_, _) :: rest, val, ops⟩, ⟨_, _, hl'⟩, hr' =>
    subst hy
    have hf' : a.guarded p = true ∧ Ctx.abortFreeTo p Γa' n = true := by
      simpa [Ctx.abortFreeTo, hne] using hf
    exact ⟨env, Γa', ⟨y, a, env, Γa', rfl, rfl, he a ha hf'.1, rfl, rfl⟩,
      hr'.2 Γa' hg' hl' hf'.2 t ht'⟩

theorem selfOK_pushOwnB {o : Bool} {b : Bool → Bool} :
    ∀ {Bs : List ABind} {Γ : Ctx}, SelfOK p Γ b → SelfOK p (pushOwnB o Bs Γ) b
  | [], _, h => h
  | B :: Bs, Γ, h => show SelfOK p (pushOwnB o Bs ((B.1, .loc B.2.1 o) :: Γ)) b from
      selfOK_pushOwnB (SelfOK.cons (fun _ _ h => by cases h) h)

/-- A `match` arm's binders, scalars in cells holding values, keep the rooting and `Ctx.Bnd`. -/
theorem cellRooted_pushOwnB {σ : Store} : ∀ (Bs : List ABind) {Γ : Ctx} {env : Env},
    CellRooted p σ Γ env → Ctx.Bnd Γ → Γ.length = env.length →
    (∀ B ∈ Bs, isRefTy B.2.1 = false ∧ ∃ cell, σ.cells[B.2.2]? = some cell ∧ cell.val.isSome = true) →
    CellRooted p σ (pushOwnB true Bs Γ) (envOfB Bs env) ∧ Ctx.Bnd (pushOwnB true Bs Γ)
  | [], _, _, hc, hb, _, _ => ⟨hc, hb⟩
  | B :: Bs, Γ, env, hc, hb, hl, hB => by
    obtain ⟨hnr, cell, hcell, hsome⟩ := hB B List.mem_cons_self
    have hc' : CellRooted p σ ((B.1, .loc B.2.1 true) :: Γ) ((B.1, .cell B.2.2) :: env) :=
      cellRooted_cons hc hb hl (fun r h => by cases h)
        (fun t ht hr => by
          simp only [Entry.ty?, Option.some.injEq] at ht; subst ht; rw [hnr] at hr; cases hr)
        (fun t c _ _ hb' => by cases hb'; exact ⟨cell, hcell, hsome⟩)
        (fun c h => by cases h) (fun c h => by cases h) (fun hn _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (Cover.cons hl rfl (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hc.cover)
        (fun _ h => by rcases h with h | h <;> cases h)
    exact cellRooted_pushOwnB Bs hc' (hb.push (fun r h => by cases h) fun i h => by cases h)
      (by simp [hl])
      (fun B' hB' => hB B' (List.mem_cons_of_mem _ hB'))

/-- A `match` arm's binders, scalars, keep the borrow locals `ValExt`. -/
theorem cellsExt_pushOwnB {σ : Store} {w : Nat} : ∀ (Bs : List ABind) {Γ : Ctx} {env : Env},
    CellsExt p σ w Γ env → Ctx.Bnd Γ → Γ.length = env.length →
    CellsExt p σ w (pushOwnB true Bs Γ) (envOfB Bs env)
  | [], _, _, hx, _, _ => hx
  | B :: Bs, _, _, hx, hb, hl =>
    cellsExt_pushOwnB Bs (hx.cons hb hl fun r h => by cases h)
      (hb.push (fun r h => by cases h) fun i h => by cases h) (by simp [hl])

/-- An `&mut` type's entry records `&u` (`shareTy`, decision 8120). -/
theorem shareTy_ref {t : Ty} (h : isRefTy t = true) : ∃ u, shareTy t = .ref u := by
  cases t <;> simp_all [isRefTy, shareTy]

theorem shareTy_of_not_mut {t : Ty} (h : isMutRef t = false) : shareTy t = t := by
  cases t <;> simp_all [isMutRef, shareTy]

theorem isMutRef_of_not_ref {t : Ty} (h : isRefTy t = false) : isMutRef t = false := by
  cases t <;> simp_all [isRefTy, isMutRef]

theorem ret_let {x : String} {body : Expr} {env' : Env} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .let_ x body env' :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.let_ x body env' :: k)) :
    WP (retFrame (.let_ x body env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, os', hsub, hcode, Γk, T2, os2, ab2, hk2, hbody⟩ := hkty
  subst env'
  obtain ⟨hcl, hsus, hbnd, hob⟩ := hcode (vty_ne_never hv.vty)
  obtain ⟨ob, hchk, hty, hab, habok, hle⟩ := hbody (vty_ne_never hv.vty)
  subst hty
  -- the cell holds the value at the type its entry records (`shareTy`): an `&mut x` value is
  -- realized at `&u` (`MutW`), a writing borrow of the whole cell of a local below `Γ`'s top
  obtain ⟨hvS, hrootS, hextS, hmuS⟩ : VTy p (s.store g) v (shareTy T) ∧
      ValRooted p (s.store g) Γ env v (shareTy T) os ∧
      ValExt p (s.store g) w Γ env v (shareTy T) os ∧
      (isMutRef T = true → InstsRoot v ∧ (∃ u, shareTy T = .ref u ∧ payloadW2 u = true) ∧
        (OsLive Γ.length os → ∃ m c' ep, m < Γ.length ∧
          envAt env m = some (.cell c') ∧ v = .ref (.cell c') ep true)) := by
    cases hmu : isMutRef T
    · rw [shareTy_of_not_mut hmu]; exact ⟨hv.vty, hv.rooted, hv.ext, fun h => by cases h⟩
    · obtain ⟨u, rfl⟩ : ∃ u, T = .refMut u := by
        revert hmu; cases T <;> simp [isMutRef]
      obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := hv.wr u rfl
      exact ⟨h1, h4, h3, fun _ => ⟨h5, ⟨u, rfl, h7⟩, h6⟩⟩
  simp only [retFrame]
  rw [wp_bind]; refine wp_newCell _ _ ?_
  rw [wp_bind, noteOwnerDecl_eq (vty_ne_box hv.vty) (holdsBox_of_vty hv.vty), wp_pure]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  have hagree : StoreAgree (· < s.cells.length) (s.store g)
      ⟨s.cells ++ [⟨x, some v, true⟩], s.objs, s.insts, g, s.conts, s.writes, s.acts, s.parent,
        s.writeVia⟩ :=
    storeAgree_append _ _ _ _ _ (fun _ h => h) (by
      intro cell hc k; simp at hc; subst hc; simpa using vty_ne_cont hv.vty k)
  have hi := hagree.insts
  let σ' : Store := ⟨s.cells ++ [⟨x, some v, true⟩], s.objs, s.insts, g, s.conts, s.writes, s.acts,
    s.parent, s.writeVia⟩
  have hcell : σ'.cells[s.cells.length]? = some ⟨x, some v, true⟩ := by simp [σ']
  have hcr : CellReal p σ' s.cells.length (shareTy T) true :=
    ⟨⟨x, some v, true⟩, hcell, rfl, fun _ => rfl,
      fun v' hv' => by cases hv'; exact vtyC_of_vty (vty_mono hagree.objs hvS), fun _ _ _ => rfl⟩
  have hreal0 : RealW p C σ' Γ env w :=
    realW_mono (hagree.weaken (cellsOr_lt (real_cells_lt hreal.real) hw)) (SelfKeep.of_insts rfl)
      (FldAll.of_insts rfl).ref hreal
  have hbE : ∀ r, bindE T os' = .ref r →
      r = ⟨shareTy T, os', isMutRef T, false⟩ ∧ isRefTy T = true := by
    intro r h
    unfold bindE at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  have hER : EntryReal p C σ' (bindE T os') (.cell s.cells.length) := by
    unfold bindE; split
    · exact ⟨shareTy_ref (by assumption), hcr⟩
    · rename_i hT
      have h' := shareTy_of_not_mut (isMutRef_of_not_ref (by simpa using hT))
      rw [h'] at hcr; exact hcr
  have hroot : CellRooted p σ' ((x, bindE T os') :: Γ) ((x, .cell s.cells.length) :: env) :=
    cellRooted_cons hreal0.rooted hbnd (real_length hreal.real)
      (fun r h => by
        obtain ⟨rfl, hT⟩ := hbE r h
        have hob' : OsBnd Γ.length os' := by simpa [tyOs, hT] using hob
        refine ⟨hob', fun c cell v' hb hc hv' => ?_⟩
        cases hb; rw [hcell] at hc; cases hc; cases hv'
        have hE : Node.stale ∉ os' → isMutRef T = false → EpochOK σ' v := fun hst hmuT =>
          epochOK_mono (σ := s.store g) (fun i f ep _ _ hx => ⟨hx, (EntAll.of_insts rfl) i⟩)
            (VarOK.of_agree hagree hv.vty)
            (FVarOK.mono fun i f x j ep _ _ hx => ⟨hx, (FldAll.of_insts rfl) i f⟩) (fun _ h => h)
            (sret_frozenOK_agree hagree (fun _ h => h) rfl hv.vty (FzKeep.of_insts rfl))
            (ShKeep.of_eq rfl rfl)
            (hv.epoch ⟨fun h => hst (hsub h), hob'.sub hsub⟩ hmuT)
        have hW : isMutRef T = true → Node.stale ∉ os' → ∃ m c' ep, m < Γ.length ∧
            envAt env m = some (.cell c') ∧ v = .ref (.cell c') ep true := fun hmuT hst =>
          (hmuS hmuT).2.2 ⟨fun h => hst (hsub h), hob'.sub hsub⟩
        refine ⟨(hrootS.mono hi).mono_os hsub, fun hst => ⟨hE hst, ?_⟩,
          fun hmuT => ⟨(hmuS hmuT).1, fun hst => ?_⟩⟩
        · cases hmu : isMutRef T
          · exact (hE hst hmu).2.1
          · obtain ⟨m, c', ep, -, -, rfl⟩ := hW hmu hst
            exact VarOK.of_not fun _ _ _ _ _ h => by cases h
        · obtain ⟨m, c', ep, hml, hmc, rfl⟩ := hW hmuT hst
          obtain ⟨u, hu, hpay⟩ := (hmuS hmuT).2.1
          exact ⟨m, c', ep, hml, hmc, .inl ⟨rfl, u, hu, hpay⟩⟩)
      (fun t ht hr => by
        by_cases hT : isRefTy T = true
        · exact ⟨⟨shareTy T, os', isMutRef T, false⟩, by simp [bindE, hT]⟩
        · simp only [bindE, hT, Bool.false_eq_true, ite_false, Entry.ty?, Option.some.injEq] at ht
          subst ht; exact absurd hr hT)
      (fun t c _ _ hb => by cases hb; exact ⟨_, hcell, rfl⟩)
      (fun c h => by cases h) (fun c h => by cases h)
      (fun hn _ h => by unfold bindE at h; split at h <;> cases h)
      (fun _ _ _ h => by unfold bindE at h; split at h <;> cases h)
      (fun _ _ h => by unfold bindE at h; split at h <;> cases h) (fun _ _ h => by cases h)
      (Cover.cons (real_length hreal.real) (by unfold bindE; split <;> rfl)
        (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hreal0.rooted.cover)
      (fun _ h => by rcases h with h | h <;> cases h)
  have hP : (fun e => (∃ Tx o, e = .loc Tx o ∧ (o && md p Tx) = false) ∨ ∃ r, e = .ref r)
      (bindE T os').disown := by
    unfold bindE; split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨T, false, rfl, rfl⟩
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := [_]) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps, envCaps]) (Kept.of_agree hagree) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts,
      NaBnd.step (pop := [_]) (push := [_]) hwf.nabnd hk rfl (by simp [Frame.params?])
        (by simp [Frame.params?])
        (NaFw.app rfl (fun cell hc k => by simp at hc; subst hc; simpa using vty_ne_cont hv.vty k)
          rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩,
    hwf.pend.pop1 hk [_]⟩
  · refine ⟨(x, bindE T os') :: Γ, (x, (bindE T os').disown) :: Γk, ob, w, n,
      RealW.mk' ⟨rfl, hER, hreal0.real⟩ hroot
        (hreal0.ext.cons hbnd (real_length hreal.real) fun r h => by
          obtain ⟨rfl, hT⟩ := hbE r h
          refine ⟨by simpa [tyOs, hT] using hob, fun c cell v' hb hc hv' => ?_⟩
          cases hb; rw [hcell] at hc; cases hc; cases hv'
          exact (hextS.mono hagree.objs hagree.insts (fun c hc =>
            hagree.cells c (Nat.lt_of_lt_of_le hc hw))
            (hagree.hops_grow fun c hc => Nat.lt_of_lt_of_le hc hw) (sret_writesOff rfl)).mono_os hsub),
      envOK_cons x henv (real_cells_lt hreal.real) hw, by simp; omega, hn,
      ⟨FinBound.cons_iff.mpr ⟨fun _ _ _ h => (by unfold bindE at h; split at h <;> cases h), hfb.1⟩,
        FinFrame.cons _ (FinAll.cons_iff.mpr
          ⟨fun _ _ _ h => (by unfold bindE at h; split at h <;> cases h), hfb.2⟩)⟩, hchk,
      fun h => (hle h).1, ?_, ?_, ?_, ?_,
      hbnd.push (fun r h => by obtain ⟨rfl, hT⟩ := hbE r h; simpa [tyOs, hT] using hob)
          fun i h => (by unfold bindE at h; split at h <;> cases h)⟩
    · rw [KTy]
      exact .inl ⟨env, Γk, ⟨x, env, rfl, rfl⟩,
        fun _ => ⟨x, (bindE T os').disown, env, Γk, rfl, rfl, hP, rfl, rfl⟩,
        kty_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
          (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl)
          (kty_ab (kty_next hk2 fun h => (hle h).2) fun h => by simp [hab h])⟩
    · exact abOK_cellsE (fun a ha hg => by
          unfold bindE at ha
          split at ha
          · cases a <;> first | rfl | exact absurd ha id
          · exact Entry.free_of_gle ha hg)
        (abOK_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
        (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) habok)
    · rcases codeLet_mono hi hcl with h | ⟨kn, h1, hs, ha, hne, h2⟩
      · exact .inl h
      · exact .inr ⟨kn, h1, hs, ha, tailK_cell hne h2⟩
    · exact susOK_push (X := [.cells [_]]) (freshWB_of (by simp)) (susOK_cell (susOK_mono hi hsus))
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have hc1 : cellObjs [⟨x, some v, true⟩] = valObjs v := by simp [cellObjs, cellValObjs]
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, cellObjs_append, hc1, List.flatMap_cons,
      List.count_append, List.nil_append]
    omega

theorem ret_cells {cs : List Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .cells cs :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.cells cs :: k)) :
    WP (retFrame (.cells cs) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨Γ0, env0, os0, hreal0, henv0, hfb0, hk2, hsafe, hwc, hd0, hv0⟩ : ∃ Γ0 env0 os0,
      RealW p C (s.store g) Γ0 env0 w ∧ EnvOK w env0 ∧ FinOK Γ0 env0 n k ∧
      KTy p C (s.store g) Γ0 env0 T os0 ab w n k ∧
      (∀ c ∈ cs, CellSafe p (s.store g) c) ∧ (∀ c ∈ cs, w ≤ c) ∧ (∀ c ∈ cs, c ∉ cellsOf env0) ∧
      ValW p (s.store g) Γ0 env0 w v T os0 := by
    rcases hkty with ⟨env0, Γ0, -, hΓ, hk2⟩ | ⟨hin, hk2⟩
    · have hpre := hΓ (vty_ne_never hv.vty)
      have hcells := cellsPre_cellsOf hpre
      obtain ⟨hpw, hwle⟩ := henv
      rw [hcells] at hpw
      have hsafe := cellsPre_safe (P := fun e => (∃ Tx o, e = .loc Tx o ∧ (o && md p Tx) = false) ∨
          ∃ r, e = .ref r)
        (σ := s.store g) (fun e c' he hf => by
          rcases hf with ⟨Tx, o, rfl, hf'⟩ | ⟨r, rfl⟩
          · simp only [EntryReal] at he
            exact cellSafe_of_cellReal he hf'
          · exact cellSafe_of_entry he rfl) hpre hreal.real
      refine ⟨Γ0, env0, _, realW_cellsPre hpre hreal, ⟨(List.pairwise_append.1 hpw).2.1,
        fun c hc => hwle c (by rw [hcells]; exact List.mem_append_right _ hc)⟩,
        FinOK.of_cellsPre hpre hfb, hk2,
        fun c hc => hsafe c (by simpa using hc),
        fun c hc => hwle c (by rw [hcells]; exact List.mem_append_left _ (by simpa using hc)),
        fun c hc h => Nat.lt_irrefl c ((List.pairwise_append.1 hpw).2.2 c (by simpa using hc) c h),
        (valW_cellsPre hpre hreal hv).toTyOs⟩
    · exact ⟨Γ, env, os, hreal, henv, hfb, hk2, fun c hc => (hin c hc).1, fun c hc => (hin c hc).2.1,
        fun c hc => (hin c hc).2.2, hv⟩
  have hag : ∀ S : Nat → Prop, (∀ c, S c → c ∉ cs.reverse) → StoreAgree S (s.store g)
      ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
        s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩ := fun S hS =>
    storeAgree_kill_safe hS fun c hc => hsafe c (List.mem_reverse.mp hc)
  have hagree := hag (· < w) fun c h hc => by have := hwc c (List.mem_reverse.mp hc); omega
  have hagree0 := hag (fun c => c ∈ cellsOf env0 ∨ c < w) fun c h hc =>
    h.elim (hd0 c (List.mem_reverse.mp hc)) fun h' => by
      have := hwc c (List.mem_reverse.mp hc); omega
  simp only [retFrame]
  rw [wp_bind]
  refine wp_endCells cs hwf.prog (fun c hc => hsafe c (by simpa using hc)) ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_agree hagree) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts.filter rfl,
      hwf.nabnd.pop0 hk rfl (NaFw.kill rfl (fun c hc => hsafe c (List.mem_reverse.mp hc)) rfl rfl)
        rfl fun a h => (List.mem_filter.mp h).1,
    hwf.pend.pop1 hk []⟩
  · exact ⟨Γ0, env0, T, os0, ab, w, n,
      realW_mono hagree0 (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal0, henv0,
      by simpa [length_killCells] using hw, hn, hfb0,
      hv0.mono_cells hagree0.objs hagree0.insts (fun c hc => hagree0.cells c (.inl hc))
        (fun c hc => hagree0.cells c (.inr hc)) (hagree0.hops_grow fun _ hc => .inr hc)
        (sret_writesOff rfl) (SelfKeep.of_insts rfl) hreal0.real (FldAll.of_insts rfl).val,
      kty_mono_keep (hagree.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_killCells rfl rfl) hk2⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have := count_cellObjs_kill o cs.reverse s.cells
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.count_append,
      List.nil_append]
    omega

theorem ret_seq {b : Expr} {env' : Env} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .seq b env' :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.seq b env' :: k)) :
    WP (retFrame (.seq b env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, hcode, Γk, T2, os2, ab2, hk2, hb⟩ := hkty
  subst env'
  obtain ⟨hco, hsus, hcc⟩ := hcode (vty_ne_never hv.vty)
  obtain ⟨hmd, ob, hchk, rfl, hab, habok, hle⟩ := hb (vty_ne_never hv.vty)
  simp only [retFrame]
  rw [wp_bind, droppedAt_eq (vty_ne_box hv.vty) (holdsBox_of_vty hv.vty)]
  refine wp_droppedOwn p _ _ hwf.prog (dropOK_of_vty hv.vty hmd).1 ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  · exact ⟨Γ, Γk, ob, w, n, hreal, henv, hw, hn, hfb, hchk, fun h => (hle h).1,
      kty_ab (kty_next hk2 fun h => (hle h).2) fun h => by simp [hab h], habok, hco, hsus, hcc⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.count_append,
      List.nil_append]
    omega

theorem ret_if {t e : Expr} {env' : Env} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .if_ t e env' :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.if_ t e env' :: k)) :
    WP (retFrame (.if_ t e env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, hcode, Γk, T2, os2, ab2, hk2, hb⟩ := hkty
  subst env'
  obtain ⟨hcot, hcoe, hsus, hcc⟩ := hcode (vty_ne_never hv.vty)
  obtain ⟨rfl, ot, oe, hct, hce, habt, habe, habok, hlt, hle⟩ := hb (vty_ne_never hv.vty)
  obtain ⟨b, rfl⟩ := vty_bool hv.vty
  simp only [retFrame]
  rw [wp_pure]
  have branch : ∀ (e : Expr) (o : Out), chk p C Γ e = some o →
      (o.ab = true → ab2 = true) → (∀ r ∈ o.arr, r ∈ ot.arr ++ oe.arr) →
      (o.ty ≠ .never → o.ty = T2 ∧ Ctx.Le p o.ctx Γk ∧ o.os ⊆ os2) →
      CodeOK p C (s.store g) Γ env k e →
      WfState p C { s with k := k, mode := .eval e env } := by
    intro e o hc ha hsub hl hco
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
      hwf.pend.pop1 hk []⟩
    · refine ⟨Γ, Γk, o, w, n, hreal, henv, hw, hn, hfb, hc, fun h => (hl h).2.1, ?_,
        ⟨habok.1, fun r hr => habok.2 r (hsub r hr)⟩, hco, hsus,
        hcc⟩
      have hk3 : KTy p C (s.store g) Γk env T2 os2 o.ab w n k := kty_ab hk2 fun h => by simp [ha h]
      by_cases hnv : o.ty = .never
      · rw [hnv]; exact kty_never hk3
      · rw [(hl hnv).1]; exact kty_os_sub (hl hnv).2.2 hk3
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
        List.count_append, List.nil_append]
      omega
  cases b
  · exact branch e oe hce habe (fun r hr => List.mem_append_right _ hr) hle hcoe
  · exact branch t ot hct habt (fun r hr => List.mem_append_left _ hr) hlt hcot

theorem ret_binR {op : BinOp} {rhs : Expr} {env' : Env} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = .binR op rhs env' :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.binR op rhs env' :: k)) :
    WP (retFrame (.binR op rhs env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, hcode, Γk, T2, ab2, hk2, hb⟩ := hkty
  subst env'
  obtain ⟨hw2, hsus, hcc⟩ := hcode (vty_ne_never hv.vty)
  obtain ⟨rfl, ob, hchk, hab, habok, hrest⟩ := hb (vty_ne_never hv.vty)
  obtain ⟨m, rfl⟩ := vty_int hv.vty
  simp only [retFrame]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := [_]) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps, frameCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts,
      NaBnd.step (pop := [_]) (push := [_]) hwf.nabnd hk rfl (by simp [Frame.params?])
        (by simp [Frame.params?]) (NaFw.of_eq rfl rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩,
    hwf.pend.pop1 hk [_]⟩
  · refine ⟨Γ, Γk, ob, w, n, hreal, henv, hw, hn, hfb.cons _, hchk,
      fun h => (hrest h).2.2, ?_,
      abOK_push (fun _ _ h => by rw [UTy]; exact h) habok, .inl hw2,
      susOK_push (X := [.binL _ _]) (freshWB_of (by simp)) hsus, hcc⟩
    rw [KTy]
    exact ⟨T2, kty_ab hk2 (fun h => by simp [hab h]), fun h => ⟨(hrest h).1, (hrest h).2.1⟩⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
      List.count_append, List.nil_append]
    omega

theorem ret_binL {op : BinOp} {x : Int} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .binL op x :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.binL op x :: k)) :
    WP (retFrame (.binL op x) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨T2, hk2, hb⟩ := hkty
  obtain ⟨rfl, rfl⟩ := hb (vty_ne_never hv.vty)
  obtain ⟨y, rfl⟩ := vty_int hv.vty
  simp only [retFrame]
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, env, binTy op, [], ab, w, n, hreal, henv, hw, hn,
      hfb,
      ValW.of_vty (vty_binop op x y) (by cases op <;> rfl), hk2⟩,
    ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  have h1 : modeObjs (.ret (binop op x y)) = [] := by cases op <;> rfl
  have h2 : modeObjs (.ret (.int y)) = [] := rfl
  simp only [heldObjs, hm, hk, frameObjs, List.flatMap_cons, List.count_append, List.nil_append,
    h1, h2]
  omega

theorem ret_event (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .event :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.event :: k)) :
    WP (retFrame .event v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨T2, hk2, hb⟩ := hkty
  obtain ⟨rfl, rfl⟩ := hb (vty_ne_never hv.vty)
  obtain ⟨x, rfl⟩ := vty_str hv.vty
  simp only [retFrame]
  rw [wp_bind]; refine wp_emit _ ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, env, .unit, [], ab, w, n, hreal, henv, hw, hn,
      hfb,
      ValW.of_vty trivial rfl, hk2⟩,
    ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
    List.count_append, List.nil_append]
  omega

theorem ret_call {cs : List Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .call cs :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.call cs :: k)) :
    WP (retFrame (.call cs) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨hcs, -, hfree, Γc, envc, wc, nl, abc, osc, hrc, -, henvc, hltc, hwc, -, hnl, hfbc, hch,
    hcr, hk2⟩ := hkty
  have hsafe : ∀ c ∈ cs.reverse, CellSafe p (s.store g) c := fun c hc =>
    cellSafe_of_real hreal.real (hfree (vty_ne_never hv.vty)).1 c (hcs c (by simpa using hc))
  simp only [retFrame]
  rw [wp_bind]
  refine wp_endCells cs hwf.prog (fun c hc => hsafe c (by simpa using hc)) ?_
  rw [wp_pure]
  have hagree : StoreAgree (· < w) (s.store g)
      ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
        s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩ :=
    storeAgree_kill_safe (fun c h hc => by
      have := henv.2 c (hcs c (by simpa using hc)); omega) hsafe
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_agree hagree) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts.filter rfl,
      hwf.nabnd.popCall hk rfl (NaFw.kill rfl hsafe rfl rfl) rfl,
    hwf.pend.pop1 hk []⟩
  · have hrc' := realW_mono (hagree.weaken (cellsOr_lt hltc hwc)) (SelfKeep.of_insts rfl)
      (FldAll.of_insts rfl).ref hrc
    -- the result: not a borrow, or one of the hops the callee reached through its parameters,
    -- which are rooted in the caller (5c-res), or a field of handler state a capability of the
    -- callee enters, rooted in the caller under the origins `callBorrows` gave it (5c-res-c)
    have hvc : ValW p ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
        s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩ Γc envc wc v T osc := by
      obtain ⟨-, hfr⟩ := hfree (vty_ne_never hv.vty)
      cases hr : isRefTy T
      · exact ValW.move hagree.objs hr hv
      · obtain ⟨hlive, hos⟩ := hfr hr
        by_cases hmuT : ∃ u, T = .refMut u
        · -- an `&mut` value borrows the whole cell of a callee local (`MutW`), which no origin a
          -- result may leave with (`ext`, `state`) roots
          exfalso
          obtain ⟨u, rfl⟩ := hmuT
          obtain ⟨-, -, hext, -, -, hwhole, -⟩ := hv.wr u rfl
          obtain ⟨m, c, ep, -, hmc, rfl⟩ := hwhole hlive
          have hwc' : w ≤ c :=
            henv.2 c (by obtain ⟨y, hy⟩ := envAt_mem hmc; exact mem_cellsOf hy)
          rcases hext (.cell c) ep u rfl rfl hlive with
            ((⟨m', c', hm', -⟩ | ⟨m', i, hn, own, f, hm', -⟩ | ⟨m', j, f, -, -, hl, -⟩ |
              ⟨m', c', x, j, en, hm', -⟩ | ⟨m', i, hn, own, f, x, j, en, hm', -⟩) |
              ⟨-, hx⟩ | ⟨⟨-, hvo, -⟩, -⟩)
          · rcases hos _ hm' with h | ⟨_, h⟩ <;> cases h
          · rcases hos _ hm'.1 with h | ⟨_, h⟩ <;> cases h
          · cases hl
          · rcases hos _ hm'.1 with h | ⟨_, h⟩ <;> cases h
          · rcases hos _ hm'.1 with h | ⟨_, h⟩ <;> cases h
          · rcases extR_ref hx with ⟨c0, hc0, hlt, -⟩ | ⟨_, _, _, hc0, -⟩
            · cases hc0; omega
            · cases hc0
          · rcases hos _ hvo with h | ⟨_, h⟩ <;> cases h
        obtain ⟨u, rfl⟩ : ∃ u, T = .ref u := by cases T <;> simp_all [isRefTy]
        obtain ⟨l, ep, wr, rfl⟩ : ∃ l ep wr, v = .ref l ep wr := by
          have := hv.vty; cases v <;> simp_all [VTy]
        rcases hv.ext l ep u rfl rfl hlive with (⟨m, c, hm, -⟩ | ⟨m, i, hn, own, f, hm, -⟩ |
          ⟨m, j, f, hsm, ⟨i, hi, hji⟩, rfl, hfo, hor, hfb⟩ | ⟨m, c, -, -, -, ⟨hm, -⟩, -⟩ |
          ⟨m, _, _, _, _, _, _, _, ⟨hm, -, -⟩, -⟩) | ⟨-, hx⟩ |
          ⟨⟨-, hvo, -⟩, -⟩
        · rcases hos _ hm with h | ⟨_, h⟩ <;> cases h
        · rcases hos _ hm.1 with h | ⟨_, h⟩ <;> cases h
        · have hij : Enters (s.store g) i j := by
            rcases hji with rfl | ⟨-, h⟩
            · exact .refl _
            · exact h
          obtain ⟨-, x, hx, hst⟩ := hcr hr m i hsm hi j f u hij hor hfo
          have hroot : ValExt p (s.store g) wc Γc envc (.ref (.field j f) ep wr) (.ref u) osc :=
            fun l' ep' u' _ hv' ht' _ => by
              simp only [Value.ref.injEq, Ty.ref.injEq] at hv' ht'
              obtain ⟨rfl, rfl, rfl⟩ := hv'; subst ht'
              exact .inl (.inr (.inr (.inl ⟨x, j, f, hx, hst, rfl, hfo, hor, hfb⟩)))
          exact ValW.mk' (vty_mono hagree.objs hv.vty)
            (hroot.mono hagree.objs hagree.insts
              (fun c' hc' => hagree.cells c' (Nat.lt_of_lt_of_le hc' hwc))
              (hagree.hops_grow fun c' hc' => Nat.lt_of_lt_of_le hc' hwc) (sret_writesOff rfl))
            (fun _ => epochOK_mono (σ := s.store g)
              (fun _ _ _ _ _ hx' => ⟨hx', fun inst hi' => ⟨inst, hi', rfl⟩⟩)
              (fun _ => VarOK.of_not fun _ _ _ _ _ h => by cases h)
              (fun _ => FVarOK.of_not fun _ _ _ _ _ _ h => by cases h) (fun _ h => h)
              (sret_frozenOK_field rfl (FzKeep.of_insts rfl))
              (ShKeep.of_eq rfl rfl)
              (hv.epoch hlive rfl)) hrc' rfl
        · rcases hos _ hm with h | ⟨_, h⟩ <;> cases h
        · rcases hos _ hm with h | ⟨_, h⟩ <;> cases h
        · obtain ⟨c, hcl, hcw, hR, v0, hh0, -⟩ := extR_loc hx
          have hfz : FrozenOK ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
              s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩
              (.ref l ep wr) :=
            sret_frozenOK_back (σ := s.store g) rfl (fun l' _ c' h hr => by
              cases h; rw [Loc.root_of_cases hcl] at hr; cases hr
              exact hagree.cells c hcw) (FzKeep.of_insts rfl) (frozenOK_of_extR hx)
          refine ValW.mk' (vty_mono hagree.objs hv.vty)
            ((hch hr _ u ep hR.2 (frozenOK_of_extR hx) (extR_inst hx)).mono hagree.objs
              hagree.insts
              (fun c' hc' => hagree.cells c' (Nat.lt_of_lt_of_le hc' hwc))
              (hagree.hops_grow fun c' hc' => Nat.lt_of_lt_of_le hc' hwc) (sret_writesOff rfl))
            (fun _ => ?_) hrc' rfl
          rcases hcl with rfl | ⟨x, j, rfl⟩
          · exact epochOK_cell
              ((hv.epoch hlive rfl).2.2.2.2.2.1.nil fun _ _ h => by simp [Loc.root] at h) hfz
          · -- a payload of a cell below the callee (decision 797): it keeps its variant
            refine ⟨fun _ _ _ _ h => (by cases h), fun c' x' j' ep' _ h => ?_,
              FVarOK.of_not fun _ _ _ _ _ _ h => (by cases h),
              fun _ _ h _ _ hr' => by cases h; simp [Loc.root] at hr', hfz,
              (hv.epoch hlive rfl).2.2.2.2.2.1,
              fun _ _ _ _ h hr' => by cases h; simp [Loc.root] at hr'⟩
            simp only [Value.ref.injEq, Loc.payload.injEq, Loc.cell.injEq] at h
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := h
            exact variant_of_locHolds (locHolds_payload_cells (hagree.cells c hcw) hh0)
        · rcases hos _ hvo with h | ⟨_, h⟩ <;> cases h
    exact ⟨Γc, envc, T, osc, abc, wc, nl, hrc',
      henvc,
      by show wc ≤ (killCells s.cells cs.reverse).length; rw [length_killCells]; omega,
      Nat.le_trans hnl hn, hfbc, hvc,
      kty_mono_keep ((hagree.weaken fun c h => Nat.lt_of_lt_of_le h hwc).e0 rfl)
        (InstKeep.of_insts rfl) (PendFz.of_killCells rfl rfl) hk2⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have := count_cellObjs_kill o cs.reverse s.cells
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.count_append,
      List.nil_append]
    omega

theorem ret_dropBody {o : Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .dropBody o :: k) (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.dropBody o :: k)) :
    WP (retFrame (.dropBody o) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨-, hT, Γc, envc, wc, nl, hrc, -, henvc, hltc, hwc, -, hnl, hfbc, hk2⟩ := hkty
  have hvu : v = .unit := vty_unit (hT (vty_ne_never hv.vty) ▸ hv.vty)
  subst hvu
  simp only [retFrame]
  rw [wp_bind]
  refine wp_dropped (g := g) p _ _ hwf.prog ⟨trivial, by simp [holdsBox]⟩ ?_
  rw [wp_bind]; refine wp_modifyObj _ _ ?_
  rw [wp_pure]
  have hagree : ∀ S, StoreAgree S (s.store g)
      ⟨s.cells, upd s.objs o fun x => { x with destroyed := true }, s.insts, g, s.conts, s.writes,
        s.acts, s.parent, s.writeVia⟩ :=
    fun S => storeAgree_objs_upd _ _ _ _ _ _ _ (fun _ => rfl) fun _ => ⟨fun _ => rfl, id⟩
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_agree (g := g) (hagree fun _ => False)) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  · exact ⟨Γc, envc, .unit, [], false, wc, nl,
      realW_mono (hagree _) (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hrc, henvc,
      by show wc ≤ s.cells.length; omega, Nat.le_trans hnl hn, hfbc,
      ValW.of_vty trivial rfl, kty_mono_keep ((hagree _).e0 rfl) (InstKeep.of_insts rfl)
        (PendFz.of_same rfl rfl) hk2⟩
  · have hnd := List.nodup_iff_count.mp hwf.objects.1 o
    refine objInv_le hwf.objects (fun o' => ?_) fun o' ho' ob h1 h2 => ?_
    · simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
        List.count_append, List.nil_append]
      omega
    · have hne : o' ≠ o := by
        rintro rfl
        have h0 := List.count_pos_iff.mpr ho'
        simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
          List.count_append, List.nil_append, List.count_singleton_self] at hnd h0
        omega
      exact ⟨ob, by simp only [getElem?_upd_ne _ _ hne]; exact h1, h2⟩

/-- The guarded expression completed: the guard is skipped and its locals are owned again. -/
theorem ret_guard {gd : Expr} {env' : Env} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .guard gd env' :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.guard gd env' :: k)) :
    WP (retFrame (.guard gd env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨Γ0, Γk, ab0, hk2, hle⟩ := hkty
  simp only [retFrame]
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag,
    ⟨g, Γk, env, T, os, ab0, w, n, realW_le (hle (vty_ne_never hv.vty))
      (RealW.pw (Ctx.Pw.weaker_restore Γ Γ0) (real_restore hreal.real) hreal), henv, hw, hn,
      FinOK.le (hle (vty_ne_never hv.vty)) (finOK_restore hfb),
      (hv.pw (Ctx.Pw.weaker_restore Γ Γ0)
        (RealW.pw (Ctx.Pw.weaker_restore Γ Γ0) (real_restore hreal.real) hreal)).pw
        (Ctx.Pw.weaker_of_le (hle (vty_ne_never hv.vty)))
        (realW_le (hle (vty_ne_never hv.vty))
          (RealW.pw (Ctx.Pw.weaker_restore Γ Γ0) (real_restore hreal.real) hreal)), hk2⟩,
    ?_, inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.count_append,
    List.nil_append]
  omega

/-- A guard run as cleanup returned `()`: the unwind it interrupted goes on (R-OnAbort). -/
theorem ret_cleanup {u : Unwind} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .cleanup u :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.cleanup u :: k)) :
    WP (retFrame (.cleanup u) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨-, hpay, hrest, -⟩ := hkty
  obtain ⟨rfl, hu⟩ := hrest (vty_ne_never hv.vty)
  have hvu : v = .unit := vty_unit hv.vty
  subst hvu
  simp only [retFrame]
  rw [wp_bind]
  refine wp_dropped (g := g) p _ _ hwf.prog ⟨trivial, by simp [holdsBox]⟩ ?_
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, hpay, Γ, env, w, n, hreal, henv, hw, hn,
    hfb, hu⟩, ?_,
    inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree]) (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  simp only [heldObjs, hm, hk, modeObjs, frameObjs, valObjs, List.flatMap_cons,
    List.count_append, List.nil_append]
  omega

theorem isRefTy_of_scalar {v : Value} {t : Ty} (h : ScalarVTy v t) : isRefTy t = false := by
  cases v <;> cases t <;> simp_all [ScalarVTy, isRefTy]

/-- A `match` arm's binders, of scalar types, are no borrow locals. -/
theorem noRef_pushOwnB {o : Bool} : ∀ (Bs : List ABind) {Γ : Ctx},
    (∀ B ∈ Bs, isRefTy B.2.1 = false) → Ctx.NoRef Γ → Ctx.NoRef (pushOwnB o Bs Γ)
  | [], _, _, h => h
  | B :: Bs, Γ, hB, h => by
    show Ctx.NoRef (pushOwnB o Bs ((B.1, .loc B.2.1 o) :: Γ))
    exact noRef_pushOwnB Bs (fun B' hB' => hB B' (List.mem_cons_of_mem _ hB'))
      (Ctx.NoRef.cons (by simp [Entry.noRef, hB B List.mem_cons_self]) h)

/-- Nor `self`s. -/
theorem finAll_pushOwnB {o : Bool} {P : Nat → Prop} : ∀ (Bs : List ABind) {Γ : Ctx} {env : Env},
    FinAll P Γ env → FinAll P (pushOwnB o Bs Γ) (envOfB Bs env)
  | [], _, _, h => h
  | B :: Bs, Γ, env, h => by
    show FinAll P (pushOwnB o Bs ((B.1, .loc B.2.1 o) :: Γ)) (envOfB Bs ((B.1, .cell B.2.2) :: env))
    exact finAll_pushOwnB Bs (FinAll.cons_iff.mpr ⟨fun _ _ _ h => (by cases h), h⟩)

theorem finOK_pushOwnB {o : Bool} {n : Nat} {k : List Frame} (Bs : List ABind) {Γ : Ctx}
    {env : Env} (h : FinOK Γ env n k) : FinOK (pushOwnB o Bs Γ) (envOfB Bs env) n k :=
  ⟨finAll_pushOwnB Bs h.1, finAll_pushOwnB Bs h.2⟩

theorem ret_match {pats : List Pat} {bodies : List Expr} {env' : Env} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = .match_ pats bodies env' :: k)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.match_ pats bodies env' :: k)) :
    WP (retFrame (.match_ pats bodies env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨he, hcode, Γk, T2, os2, ab2, hk2, hbody⟩ := hkty
  subst env'
  obtain ⟨hca, hsus, hcc⟩ := hcode (vty_ne_never hv.vty)
  obtain ⟨en, n', obs, hTn, hen, hcov, hos, hosok, hAB⟩ := hbody (vty_ne_never hv.vty)
  subst hTn
  have hv := hv.vty
  obtain ⟨ty, vn, pl, rfl⟩ : ∃ ty vn pl, v = .enum ty vn pl := by
    cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd hv (by simp [VTy])
  simp only [VTy] at hv
  obtain ⟨-, -, -, en', vd, hen', hvd, hvn, hpl⟩ := hv
  have hen_eq : en' = en := Option.some.inj (hen'.symm.trans hen)
  subst en'
  have hen_mem : en ∈ p.enums := by
    unfold Check.enumDecl at hen; exact List.mem_of_find?_eq_some hen
  have hVnodup := nodup_of_flatMap_mem (fun e => e.variants.map fun v => v.name) p.enums
    (check₂_variants hwf.checked) en hen_mem
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hcov
  obtain ⟨hnodup, hcv⟩ := hcov
  obtain ⟨pat, hpat, hpv⟩ := hcv vd hvd
  have hpv' : pat.variant = vn := hpv.trans hvn
  obtain ⟨body, hmem, bs, ob, Γ', hbs, hc, hpop, hmemOs⟩ :=
    armOuts_mem Γ en pats bodies obs hos pat hpat
  obtain ⟨vd0, hfind0, hlen0, hbs0⟩ := armBinds_spec hbs
  have hvf : en.variants.find? (fun v => v.name == vn) = some vd := by
    rw [← hvn]; exact variant_find_of_nodup en.variants hVnodup hvd
  rw [hpv'] at hfind0
  have hvd0 : vd0 = vd := Option.some.inj (hfind0.symm.trans hvf)
  subst vd0
  obtain ⟨vs, rfl, hsf⟩ := payVTy_some pl vd.payload hpl
  have hbsn : bs = (armBindsN pat.binders vd.payload s.cells.length).map fun B => (B.1, B.2.1) :=
    hbs0.trans ((filterMap_armBindsN pat.binders vd.payload 0).symm.trans
      (filterMap_armBindsN pat.binders vd.payload s.cells.length))
  subst hbsn
  have hlen : pat.binders.length = vs.length := hlen0.trans (sforall_length hsf)
  have hsc : ∀ v ∈ vs, ∃ t, ScalarVTy v t := forall₂_scalar_mem hsf
  have hfind : armFor pats bodies vn = some (pat, body) := by
    have := armFor_of_mem pats bodies pat body hnodup hmem
    rwa [hpv'] at this
  simp only [retFrame]
  refine wp_matchValArm_enum env _ vn pats bodies pat body vs hfind hlen hwf.prog hsc ?_
  obtain ⟨hr1, hr2⟩ := armRes_closed pat.binders vd.payload vs s.cells.length env [] [] hsf
  rw [hr1, hr2, List.nil_append]
  have hagree : StoreAgree (· < s.cells.length) (s.store g)
      ⟨s.cells ++ armCells (pat.binders.zip (vs.map some)), s.objs, s.insts, g, s.conts, s.writes,
        s.acts, s.parent, s.writeVia⟩ :=
    storeAgree_append _ _ _ _ _ (fun _ h => h) (armCells_noCont pat.binders vs hsc)
  have hcellsIdx := armCells_index pat.binders vd.payload vs s.cells s.cells.length rfl hsf
  have hidx := armBindsN_idx pat.binders vd.payload s.cells.length
  have hnames := armBindsN_names pat.binders vd.payload s.cells.length
  generalize hBs : armBindsN pat.binders vd.payload s.cells.length = Bs
    at hcellsIdx hidx hnames hc hpop hmemOs ⊢
  have hcode' : CodeOK p C ⟨s.cells ++ armCells (pat.binders.zip (vs.map some)), s.objs, s.insts,
      g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ (pushOwnB true Bs Γ) (envOfB Bs env)
      (.cells (Bs.map fun B => B.2.2) :: k) body := by
    obtain ⟨j, hj1, hj2⟩ := mem_zip_idx hmem
    rcases hca j pat body hj1 hj2 with h | ⟨kn, h1, hs, ha, hnb, h2⟩
    · exact .inl ⟨h.1, selfOK_pushOwnB h.2.1, h.2.2⟩
    · have hne : ∀ B ∈ Bs, B.1 ≠ kn := fun B hB he => by
        obtain ⟨b, hb, hbe⟩ := hnames B hB
        exact hnb b hb (hbe.trans he)
      refine .inr ⟨kn, h1, selfOK_pushOwnB hs, ha, tailK_push (lookup_envOfB Bs env hne)
        (fun c hc => by rw [cellsOf_envOfB]; exact List.mem_append_right _ hc)
        (fun c hc => by rw [cellsOf_envOfB]; exact List.mem_append_left _ (by simpa using hc))
        (fun y b hb => mem_envOfB Bs env hb)
        (tailK_ctx (fun t o hf => ⟨o, by rw [find_pushOwnB true Bs Γ hne]; exact hf⟩)
          (tailK_mono hagree.insts h2))⟩
  have hreal' := realBinds Bs Γ env
    (real_mono (hagree.weaken (real_cells_lt hreal.real)) (SelfKeep.of_insts rfl) hreal.real)
    (fun B hB => by
      obtain ⟨v', h1, h2⟩ := hcellsIdx B hB
      exact ⟨v', h1, vty_of_scalar h2⟩)
  have hrW0 := realW_mono (hagree.weaken (cellsOr_lt (real_cells_lt hreal.real) hw))
    (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal
  have hroot' := cellRooted_pushOwnB Bs hrW0.rooted
    hcc (real_length hreal.real) (fun B hB => by
      obtain ⟨v', h1, h2⟩ := hcellsIdx B hB
      exact ⟨isRefTy_of_scalar h2, _, h1, rfl⟩)
  have hrealW' : RealW p C ⟨s.cells ++ armCells (pat.binders.zip (vs.map some)), s.objs, s.insts,
      g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ (pushOwnB true Bs Γ) (envOfB Bs env) w :=
    RealW.mk' hreal' hroot'.1 (cellsExt_pushOwnB Bs hrW0.ext hcc (real_length hreal.real))
  have hEnv : EnvOK w (envOfB Bs env) := envOK_binds Bs env henv
    (fun c hc B hB => Nat.lt_of_lt_of_le (real_cells_lt hreal.real c hc) (hidx.1 B hB))
    hidx.2 (fun B hB => Nat.le_trans hw (hidx.1 B hB))
  rw [pushBinds_map] at hc
  have hmemOs' : (⟨ob.ty, Γ'.prune, ob.arr.map (armDrop Bs.reverse.length), tyOs ob.ty ob.os⟩ : Out) ∈ obs := by
    simpa using hmemOs
  have hosk := hosok _ hmemOs'
  have hpopB : popBinds p ob.ty (Bs.reverse.map fun B => (B.1, B.2.1)) ob.ctx = some Γ' := by
    simpa using hpop
  have hLe : ob.ty ≠ .never → Ctx.Le p ob.ctx (pushOwnB false Bs Γk) := fun hne => by
    have := popBinds_le hne Bs.reverse ob.ctx Γ' Γk hpopB
      (Ctx.Le.trans (Ctx.Le.prune Γ') (hosk.2 hne).2.1)
    rwa [List.reverse_reverse] at this
  have hab' : ob.ab = true → (ab || ab2) = true := fun h => by
    have h2 := hosk.1 (by simpa [Out.ab] using h)
    simp [h2]
  have hkm : KTy p C (s.store g) Γk env ob.ty (tyOs ob.ty ob.os) ob.ab w n k := by
    by_cases hnv : ob.ty = .never
    · rw [hnv]; exact kty_ab (kty_never hk2) hab'
    · obtain ⟨hT, -, hsub⟩ := hosk.2 hnv
      exact kty_ab (kty_os_sub hsub (by rw [hT]; exact hk2)) hab'
  have hsub : ∀ r ∈ ob.arr.map (armDrop Bs.reverse.length), r ∈ obs.flatMap (·.arr) :=
    fun r hr => List.mem_flatMap.2 ⟨_, hmemOs', hr⟩
  have hABk : AbOK p C (s.store g) (ob.arr.map (armDrop Bs.reverse.length)) Γ env w n k :=
    abOKw_sub hsub hAB
  have hABarm := abOK_binds Bs.reverse ob.arr Γ env w n k
    (abOK_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
      (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) hABk)
  simp only [List.reverse_reverse] at hABarm
  have hCP0 : CellsPre (fun e => (∃ Tx o, e = .loc Tx o ∧ (o && md p Tx) = false) ∨ ∃ r, e = .ref r)
      (Bs.map fun B => B.2.2).reverse (envOfB Bs env) (pushOwnB false Bs Γk) env Γk := by
    have := cellsPreBinds (fun e => (∃ Tx o, e = .loc Tx o ∧ (o && md p Tx) = false) ∨
      ∃ r, e = .ref r) (fun t => .inl ⟨t, false, rfl, by simp⟩) Bs env Γk
    simpa using this
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, ?_, hwf.frozen, hwf.noalias, hwf.acts,
    NaBnd.step (pop := [_]) (push := [.cells _]) hwf.nabnd hk rfl (by simp [Frame.params?])
      (by simp [Frame.params?]) (NaFw.app rfl (armCells_noCont pat.binders vs hsc) rfl rfl)
      fun a h => ⟨a, h, rfl, rfl⟩,
    hwf.pend.pop1 hk [.cells _]⟩
  · refine ⟨pushOwnB true Bs Γ, pushOwnB false Bs Γk, ob, w, n,
      hrealW', hEnv, by simp only [List.length_append]; omega, hn, (finOK_pushOwnB Bs hfb).cons _, hc,
      hLe, ?_, hABarm, hcode',
      susOK_push (X := [.cells _]) (freshWB_of (by simp))
        (susOK_binds true Bs (susOK_mono hagree.insts hsus)),
      hroot'.2⟩
    rw [KTy]
    exact .inl ⟨env, Γk, envPre_of_cellsPre hCP0, fun _ => hCP0,
      kty_mono_keep ((hagree.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).e0 rfl)
        (InstKeep.of_insts rfl) (PendFz.of_append rfl rfl) hkm⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob' h1 h2 => ⟨ob', h1, h2⟩
    have hc0 : cellObjs (armCells (pat.binders.zip (vs.map some))) = [] :=
      cellObjs_nil_of _ (armCells_objs pat.binders vs hsc)
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, cellObjs_append, hc0, List.flatMap_cons,
      List.count_append, List.nil_append, List.append_nil]
    omega
  · exact inv_pop (s := s) (push := [.cells (Bs.map fun B => B.2.2)]) (k := k)
      (f := .match_ pats bodies env) rfl hm hk rfl (by simp [liveFree]) (by simp [frameInst])
      (by
        rintro x (hx | ⟨g', hg', hx⟩)
        · simpa [modeCaps, frameCaps, envCaps_envOfB] using hx
        · simp only [List.mem_singleton] at hg'
          subst hg'
          simp [frameCaps] at hx) (Kept.of_agree hagree) (fun _ _ _ h => nomatch h) (by simp)
      hwf.scope

end KW.Soundness
