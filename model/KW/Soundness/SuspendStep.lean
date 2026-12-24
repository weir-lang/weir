/-
`wp_suspend`: a `linear`/`once` perform captures the frames down to its handler's delimiter into a
fresh continuation, held by the clause's `cont` binder, and the clause runs above the `with`.
-/
module

public import KW.Soundness.Resume
public import KW.Soundness.ContScope

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-- The first delimiter of `i` in `pre ++ withBody i :: post` is at `pre.length`. -/
theorem findIdx_delim {i : Nat} {P : Frame → Bool} (hP : ∀ f, P f = true ↔ f = .withBody i) :
    ∀ {pre : List Frame} (post : List Frame), (∀ f ∈ pre, f ≠ .withBody i) →
      (pre ++ .withBody i :: post).findIdx? P = some pre.length
  | [], post, _ => by simp [List.findIdx?_cons, (hP _).mpr rfl]
  | f :: pre, post, h => by
    have hf : P f = false := by
      cases hpf : P f
      · rfl
      · exact absurd ((hP f).mp hpf) (h f (by simp))
    rw [List.cons_append, List.findIdx?_cons, hf, findIdx_delim hP post fun f' hf' =>
      h f' (List.mem_cons_of_mem _ hf')]
    simp

section
variable {s : State}

/-- A suspending clause entered with its handler's loan free if it is exclusive: it counts the
entry (an exclusive one takes the loan), binds its parameters and its `cont` binder (the last
cell, holding continuation `c`), and runs under a `clause` frame. -/
theorem wp_callClause_cont {Q : Mode → State → Prop} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {cl : Clause} {args : List Value} {kn : String} {c : Nat}
    (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hl : h.shared = false → inst.loan = false) (hlen : cl.params.length = args.length)
    (hnb : (∀ v ∈ args, ∀ o, v ≠ .box o) ∧ ∀ v ∈ args, holdsBox v = false)
    (hcont : cl.cont = some kn)
    (hq : Q (.eval cl.body ((kn, .cell (s.cells ++ newCells (cl.params.zip args)).length) ::
        (bindLoop (cl.params.zip args) s.cells.length (instEnv i h caps) []).1))
      { s with insts := upd s.insts i (enterInst (!h.shared)),
               cells := s.cells ++ newCells (cl.params.zip args) ++ [⟨kn, some (.cont c), true⟩],
               k := .clause i cl.op
                 ((bindLoop (cl.params.zip args) s.cells.length (instEnv i h caps) []).2 ++
                   [(s.cells ++ newCells (cl.params.zip args)).length]) (!h.shared) :: s.k }) :
    WP (callClause i h cl args (some c)) s Q := by
  unfold callClause
  cases hsh : h.shared
  · rw [hsh] at hq
    simp only [Bool.not_false, ite_true]
    rw [wp_bind]
    refine wp_checkLoan cl.op hi (hl hsh) ?_
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    have hi' : (upd (upd s.insts i fun x => { x with loan := true }) i
        fun x => { x with entries := x.entries + 1 })[i]? =
        some { inst with loan := true, entries := inst.entries + 1 } := by
      rw [upd_upd, getElem?_upd, ite_eq_left rfl, hi]; rfl
    refine wp_handlerEnv (inst := { inst with loan := true, entries := inst.entries + 1 }) hi' hk ?_
    rw [wp_bind]
    refine wp_bindParams _ _ _ hlen ?_
    rw [wp_bind, noteParamOwners_eq hnb.1 hnb.2, wp_pure]
    rw [hcont]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [wp_bind]
    refine wp_newCell _ _ ?_
    rw [wp_bind, wp_pure, wp_bind]
    refine wp_push _ ?_
    rw [wp_pure, upd_upd]
    exact hq
  · rw [hsh] at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_bind]
    have hi' : (upd s.insts i fun x => { x with entries := x.entries + 1 })[i]? =
        some { inst with entries := inst.entries + 1 } := by
      rw [getElem?_upd, ite_eq_left rfl, hi]; rfl
    refine wp_handlerEnv (inst := { inst with entries := inst.entries + 1 }) hi' hk ?_
    rw [wp_bind]
    refine wp_bindParams _ _ _ hlen ?_
    rw [wp_bind, noteParamOwners_eq hnb.1 hnb.2, wp_pure]
    rw [hcont]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [wp_bind]
    refine wp_newCell _ _ ?_
    rw [wp_bind, wp_pure, wp_bind]
    refine wp_push _ ?_
    rw [wp_pure]
    exact hq

end

/-- A clause that may `cancel` belongs to a pair whose `with` takes `()`. -/
theorem clauseOk_canc {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)} {cl : Clause}
    (hc : clauseOk p C h sigs wty esc cl = true) (hcn : cancels cl.body = true) : wty = .unit := by
  unfold clauseOk at hc
  split at hc
  · contradiction
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, h3⟩, -⟩ := hc
    simpa [hcn] using h3

/-- A perform's type at an op a suspending clause serves is the op's return type. -/
theorem opTy_of_kindS {k c : Kind} {od : OpDecl} (h : kindLe k c = true) (hc : kindS c = true) :
    opTy k od = od.ret := by
  cases c <;> simp [kindS] at hc <;> cases k <;> first | rfl | exact absurd h (by decide)

/-- A store that appends cells, keeps the objects, may update instances' flags and appends
continuations is one the old typing survives in. -/
theorem storeUp_of {σ σ' : Store} {new : List Cell} (hc : σ'.cells = σ.cells ++ new)
    (ho : σ'.objs = σ.objs) (hi : InstsLe σ σ') (hk : σ.conts <+: σ'.conts)
    (hh : σ'.gh.hops = σ.gh.hops := by rfl) (hw : σ'.writes = σ.writes := by rfl) :
    StoreUp (· < σ.cells.length) σ σ' := by
  refine ⟨fun c hcl => by rw [hc, List.getElem?_append_left hcl],
    ObjsLe.of_objs ho (by rw [hc]; simp) hi.length,
    hi, fun c cell h => ⟨cell, ?_, .inl rfl⟩, fun o ob h => ⟨ob, ho ▸ h, id, id⟩, hk,
    fun x _ => ⟨fun c u h => by rw [← hh]; exact h, fun _ c u h => by rw [hh]; exact h⟩,
    ⟨[], hw, fun _ h => nomatch h⟩⟩
  rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- `StoreAgree.setHops` for `StoreUp` (5c-op-a: a suspending clause records its hops). -/
theorem StoreUp.setHops {S : Nat → Prop} {σ : Store} {cells : List Cell} {objs : List Obj}
    {insts : List Inst} {g : Ghost} {conts : List Cont} {writes : List Loc}
    {acts : List Act} {par wv : List Nat}
    (h : StoreUp S σ ⟨cells, objs, insts, g, conts, writes, acts, par, wv⟩) (L : Nat)
    (R : Loc → Ty → Prop)
    (hR : (∀ c, c < L → S c) → (∀ c u, R c u → σ.gh.hops L c u) ∧
      (L < σ.cells.length → ∀ c u, σ.gh.hops L c u → R c u)) :
    StoreUp S σ ⟨cells, objs, insts, g.setHops L R, conts, writes, acts, par, wv⟩ := by
  refine ⟨h.cells, ⟨h.objs.ty, h.objs.cells, h.objs.insts⟩, fun i inst hi => h.insts i inst hi,
    h.vals, h.flags, h.conts, fun x hx => ?_, h.writes⟩
  by_cases hxL : x = L
  · subst hxL
    simp only [Ghost.setHops]
    exact hR hx
  · simp only [Ghost.setHops, ite_eq_right hxL]
    exact h.hops x hx

/-- A context above one holding an entry (`Ctx.Le`) holds one above it at the same position. -/
theorem EntAt.le {Δ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Δ n y e) :
    ∀ {Γ : Ctx}, Ctx.Le p Γ Δ → ∃ e', EntAt Γ n y e' ∧ Entry.Le p e' e := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  induction A with
  | nil =>
    intro Γ hg
    match Γ, hg with
    | (z, a) :: Γ', ⟨hz, ha, hg'⟩ =>
      subst hz
      exact ⟨a, ⟨[], Γ', rfl, Ctx.Le.length hg'⟩, ha⟩
  | cons d A ih =>
    intro Γ hg
    match Γ, hg with
    | g :: Γ', ⟨_, _, hg'⟩ =>
      obtain ⟨e', h1, h2⟩ := ih hg'
      exact ⟨e', h1.cons g, h2⟩

/-- The entry at the top position is the head. -/
theorem EntAt.top {Γ : Ctx} {n : Nat} {y : String} {e : Entry} (h : EntAt Γ n y e)
    (hl : Γ.length = n + 1) : ∃ B, Γ = (y, e) :: B := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  cases A with
  | nil => exact ⟨B, rfl⟩
  | cons a A => simp at hl; omega

/-- An update of instance `i` keeps every other instance's clause-entry count. -/
theorem entSame_upd_ne {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f) : ∀ j, j ≠ i → EntSame σ σ' j :=
  fun _ hji inst hj => ⟨inst, by rw [h, getElem?_upd_ne _ _ hji]; exact hj, rfl⟩

/-- An update of instance `i` keeps every other instance's entry count and fields. -/
theorem fldSame_upd_ne {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f) : ∀ j, j ≠ i → ∀ g, FldSame σ σ' j g :=
  fun _ hji _ inst hj => ⟨inst, by rw [h, getElem?_upd_ne _ _ hji]; exact hj, rfl, .inl rfl⟩

theorem wp_suspend {s s0 : State} {i : Nat} {op : String} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} {cl : Clause} {sg : Sig} {kd : Kind} {od : OpDecl}
    {vs : List Value} {Γ Γk : Ctx} {env : Env} {T2 : Ty} {osk : List Node} {abk : Bool} {w n : Nat}
    (hwf : WfState p C s) (hp : s0.prog = p) (hobjs : s0.objs = s.objs) (hfz : s0.frozen = none)
    (hna : s0.noalias = none) (hacts : NaOK s0) (hnbd : NaBnd s0)
    (hsc : ScopeInv { s0 with k := .args [] vs env (.perform i op) :: s0.k, mode := .ret .unit })
    (hpd : PendShape { s0 with k := .args [] vs env (.perform i op) :: s0.k, mode := .ret .unit })
    (hi : s0.insts[i]? = some inst) (hkind : inst.kind = .user h caps) (hact : inst.active = true)
    (hfind : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hcl : caps.length = h.caps.length)
    (hcaps : ∀ (j : Nat) (s : Sig) (c : Nat), ce.sigs[j]? = some s → caps[j]? = some c →
      Serves p C (s0.store g) s c)
    (hmo : InstModes p (s0.store g) caps ce) (hlo : InstLoans p (s0.store g) caps ce)
    (hpresI : FinGuard p → ∀ x, Enters (s0.store g) i x → ClausePres p (s0.store g) x)
    (hgce : g.pairs i = some ce) (hfc : findCert C h.name ce.sigs = some ce)
    (hfcl : h.clauses.find? (·.op == op) = some cl) (hks : kindS cl.kind = true)
    (hkop : sg.kinds.lookup op = some kd) (hkle : kindLe kd cl.kind = true)
    (heff : sg.effect = h.effect) (hod : findOp p sg.effect op = some od)
    (hlen : vs.length = od.params.length)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v →
      ∃ tj, (od.params.map (·.ty))[j]? = some tj ∧ VTy p (s0.store g) v tj)
    {H : Loc → Ty → Prop} (_hHL : ∀ l u, H l u → ∃ c, l.root = .cell c ∧ c < s0.cells.length)
    (hH : ∀ (j : Nat) v tj, vs[j]? = some v → (od.params.map (·.ty))[j]? = some tj →
      ExtR p (s0.store g) s0.cells.length H tj v)
    (hHw : w = s0.cells.length → ∀ c u, ¬ H c u)
    (hreal : RealW p C (s0.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s0.cells.length)
    (hnI : n ≤ s0.insts.length) (hfb : FinOK Γ env n s0.k)
    (hab : ∀ t', ThenTgt p C (s0.store g) (.perform i op) t' →
      UTy p C (s0.store g) t' Γ env w n s0.k)
    (hR : opTy kd od ≠ .never → T2 = opTy kd od ∧ Ctx.Le p Γ Γk)
    (hk : KTy p C (s0.store g) Γk env T2 osk abk w n s0.k)
    (hHk : isRefTy (opTy kd od) = true → ∀ c u ep, ∀ {wr}, H c u →
      FrozenOK (s0.store g) (.ref c ep wr) → ep.inst = [] →
        ValExt p (s0.store g) w Γk env (.ref c ep wr) (.ref u) osk)
    (hRk : isRefTy (opTy kd od) = true → ResRoot p (s0.store g) i (fun _ => True) Γk env osk)
    (hts : ThenSus p C (s0.store g) s0.k (.perform i op))
    (hkill : ∃ l, envAt env l = some (.cap i) ∧ KillAt p Γ [l])
    (hcnt : ∀ o, (vs.flatMap valObjs ++ cellObjs s0.cells ++ s0.k.flatMap frameObjs ++
      contsObjs s0.conts ++ instObjs s0.insts).count o ≤ (heldObjs s).count o) :
    WP (suspend i h cl vs) s0 (Post p C) := by
  have hchk := hwf.checked
  obtain ⟨h', hf', hok, -⟩ := certOk_spec ((check₂_spec hchk).2.2.2 ce hce)
  rw [hceh, hfind] at hf'; cases hf'
  obtain ⟨hsl, -, hcls⟩ := handlerOk_spec hok
  have hmem : h ∈ p.handlers := List.mem_of_find?_eq_some hfind
  have hclm : cl ∈ h.clauses := List.mem_of_find?_eq_some hfcl
  have hclop : cl.op = op := by simpa using List.find?_some hfcl
  subst hclop
  obtain ⟨od', hod', -, hpty, o, ho, hout⟩ := clauseOk_spec (hcls cl hclm)
  rw [← heff, hod] at hod'; cases hod'
  have hplen : cl.params.length = vs.length := by
    have := congrArg List.length hpty
    simp only [List.length_map] at this; omega
  obtain ⟨-, -, hfrag⟩ := frag_clause hwf.frag (List.mem_of_find?_eq_some hfind) hclm
  obtain ⟨kn, hcont, hkself, hkpar, htail⟩ := hfrag hks
  have hl : h.shared = false → inst.loan = false := fun hsh => loan_free hsc rfl
    (by simp [liveFree]) (fun _ _ _ h => nomatch h) (by simp [frameCaps, thenCaps]) hi hkind hsh
  have hsusp : SuspAt (s0.store g).insts i cl.op := ⟨inst, h, caps, cl, hi, hkind, hfcl, hks⟩
  obtain ⟨pre, post, hpre, hpost, hsk⟩ : ∃ pre post, (∀ f ∈ pre, f ≠ .withBody i) ∧
      InBodyH (s0.store g) post i ∧ s0.k = pre ++ .withBody i :: post := by
    have hd := hts.1 hsusp
    generalize s0.k = K at hd
    cases hd with
    | mk pre post h1 h2 => exact ⟨pre, post, h1, h2, rfl⟩
  -- the clause's body and context
  have hfo : findOp p h.effect cl.op = some od := heff ▸ hod
  have hout' : (o.arr.all fun r => clauseArrOk h ce.wty (escOps ce.escs [cl.op]) false r) = true ∧
      o.ty = .never := by
    cases hck : cl.kind <;> rw [hck] at hks <;> simp [kindS] at hks <;>
      simpa [clauseOutOk, hck] using hout
  obtain ⟨hall, hoT⟩ := hout'
  simp only [List.all_eq_true] at hall
  let tk : Ty := .cont od.ret cl.kind
  let base : Ctx := cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
    ("self", Entry.other) :: capsCtx h.caps ce.sigs
  let baseL : Ctx := cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
    ("self", selfE p h false) :: capsCtx h.caps ce.sigs
  let baseS : Ctx := paramsCtx cl.params (clauseOrigin cl) ++
    ("self", selfE p h false) :: capsCtx h.caps ce.sigs
  have hcc : clauseCtx p h ce.sigs cl = (kn, .loc tk true) :: base := by
    unfold clauseCtx; simp [hcont, hfo, hks, tk, base]
  have hcwS : Ctx.asCap (clauseCtxW p C h ce.sigs cl) = (kn, .loc tk true) :: baseS :=
    clauseCtxW_asCapP_s hcont hfo hks
  -- as `check₂` binds it: the binder on top of the parameters, `self` and capability instances
  obtain ⟨baseW, hccW⟩ : ∃ baseW, clauseCtxW p C h ce.sigs cl = (kn, .loc tk true) :: baseW := by
    cases hW : clauseCtxW p C h ce.sigs cl with
    | nil => rw [hW] at hcwS; cases hcwS
    | cons ye baseW =>
      rw [hW] at hcwS
      obtain ⟨y, e⟩ := ye
      simp only [Ctx.asCap_cons, List.cons.injEq, Prod.mk.injEq] at hcwS
      obtain ⟨⟨rfl, he⟩, -⟩ := hcwS
      refine ⟨baseW, ?_⟩
      cases e <;> simp [Entry.asCap] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  rw [← hpty] at hvs
  -- the new store
  let l := cl.params.zip vs
  let r := bindLoop l s0.cells.length (instEnv i h caps) []
  let nb := (s0.cells ++ newCells l).length
  have hnb : nb = s0.cells.length + l.length := by simp [nb, newCells]
  let F := pre ++ [Frame.withBody i]
  let c := s0.conts.length
  let bcell : Cell := ⟨kn, some (.cont c), true⟩
  let env' : Env := (kn, .cell nb) :: r.1
  let cs := r.2 ++ [nb]
  -- the clause's store records its hops `H` (5c-op-a)
  let σ' : Store := ⟨s0.cells ++ newCells l ++ [bcell], s0.objs,
    upd s0.insts i (enterInst (!h.shared)), g.setHops s0.cells.length H,
    s0.conts ++ [⟨some F, i, .fresh⟩], s0.writes, s0.acts, s0.parent, s0.writeVia⟩
  let σ'0 : Store := ⟨s0.cells ++ newCells l ++ [bcell], s0.objs,
    upd s0.insts i (enterInst (!h.shared)), g, s0.conts ++ [⟨some F, i, .fresh⟩], s0.writes,
    s0.acts, s0.parent, s0.writeVia⟩
  -- the clause's entry writes nothing
  have hwr0 : ∀ S, WritesOff S (s0.store g) σ' := fun _ => ⟨[], rfl, fun _ h => nomatch h⟩
  let σ0 := clauseStore s0 g i (!h.shared) l
  have hag : StoreAgree (· < s0.cells.length) (s0.store g) σ0 :=
    clauseStore_agree (newCells_noCont hvs)
  have hins : InstsLe (s0.store g) σ' :=
    instsLe_upd (σ := s0.store g) (σ' := σ') (f := enterInst _) (fun _ => rfl) rfl rfl
  have hins0 : InstsLe (s0.store g) σ'0 :=
    instsLe_upd (σ := s0.store g) (σ' := σ'0) (f := enterInst _) (fun _ => rfl) rfl rfl
  have hLw : (∀ c, c < s0.cells.length → c < w) → w = s0.cells.length := fun hx => by
    rcases Nat.eq_zero_or_pos s0.cells.length with h0 | h0
    · omega
    · have := hx _ (Nat.sub_lt h0 Nat.one_pos); omega
  have hRh : (∀ c, c < s0.cells.length → c < w) →
      (∀ c u, H c u → (s0.store g).gh.hops s0.cells.length c u) ∧
      (s0.cells.length < (s0.store g).cells.length →
        ∀ c u, (s0.store g).gh.hops s0.cells.length c u → H c u) :=
    fun hx => ⟨fun c u h => absurd h (hHw (hLw hx) c u), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  have hup0 : StoreUp (· < s0.cells.length) (s0.store g) σ'0 :=
    storeUp_of (σ := s0.store g) (σ' := σ'0) (new := newCells l ++ [bcell])
      (List.append_assoc _ _ _) rfl hins0 (List.prefix_append _ _)
  have hup : StoreUp (· < w) (s0.store g) σ' :=
    (hup0.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).setHops s0.cells.length H hRh
  have hupc : ∀ c, c < s0.cells.length → σ'.cells[c]? = (s0.store g).cells[c]? := hup0.cells
  -- the cells below the old length hold what they held, and nothing is written
  have hpend : ∀ {k : List Frame}, PendFz (s0.store g) (σ'.trunc c) k := fun {_} =>
    PendFz.of_cells rfl fun c' _ hc ⟨cell, h1, h2, h3⟩ =>
      ⟨cell, (hupc c' hc).symm.trans h1, h2, h3⟩
  have hupT0 : StoreUp (· < s0.cells.length) (s0.store g) (σ'0.trunc c) :=
    storeUp_of (σ := s0.store g) (σ' := σ'0.trunc c) (new := newCells l ++ [bcell])
      (List.append_assoc _ _ _) rfl (instsLe_upd (σ := s0.store g) (σ' := σ'0.trunc c)
        (f := enterInst _) (fun _ => rfl) rfl rfl)
      (by show s0.conts <+: (s0.conts ++ _).take s0.conts.length; simp)
  have hupT : StoreUp (· < w) (s0.store g) (σ'.trunc c) :=
    (hupT0.weaken fun c hc => Nat.lt_of_lt_of_le hc hw).setHops s0.cells.length H hRh
  have hupE : StoreUpE p (· < w) (· = i) (s0.store g) (σ'.trunc c) :=
    ⟨hupT, InstsAgreeE.upd (f := enterInst _) rfl fun inst hx => by
      have h : FieldsTy s0.prog (σ'.trunc c) inst := fieldsTy_of_fieldInv (x := i) hsc.fields
        (ObjsLe.of_objs
          (σ := ({ s0 with k := .args [] vs env (.perform i cl.op) :: s0.k, mode := .ret .unit } :
            State).store Ghost.none) (σ' := σ'.trunc c) rfl
          (by simp [σ', Store.trunc, State.store])
          (by simp [σ', Store.trunc, State.store, length_upd])) hx
      rw [hp] at h
      exact h⟩
  have hkeep : ∀ j, InstKeep p (s0.store g) σ' j :=
    InstKeep.of_upd (σ := s0.store g) (σ' := σ') (f := enterInst _) rfl (fun _ => ⟨rfl, rfl⟩)
  have hPT : PresKeep p (fun _ => False) (s0.store g) (σ'.trunc c) := PresKeep.of_keep hkeep
  have hi' : σ'.insts[i]? = some (enterInst (!h.shared) inst) := by
    show (upd s0.insts i (enterInst (!h.shared)))[i]? = _
    rw [getElem?_upd]; simp [hi]
  have hsusp' : SuspAt σ'.insts i cl.op := ⟨enterInst _ inst, h, caps, cl, hi', hkind, hfcl, hks⟩
  have hexo : ExOK σ' i (!h.shared) := ⟨_, h, caps, hi', hkind, rfl⟩
  have hnbget : σ'.cells[nb]? = some bcell := by
    show (s0.cells ++ newCells l ++ [bcell])[(s0.cells ++ newCells l).length]? = _
    simp
  have hcF : σ'.conts[c]? = some ⟨some F, i, .fresh⟩ := by
    show (s0.conts ++ _)[s0.conts.length]? = _
    simp
  have hcellsr : cellsOf r.1 = (List.range' s0.cells.length l.length).reverse := by
    simp only [r, cellsOf_bindLoop, cellsOf_instEnv, List.append_nil]
  have hcs0 : ∀ c ∈ r.2, c ∈ cellsOf r.1 := fun c hc => by
    simp only [r, bindLoop_cells, List.nil_append] at hc
    rw [hcellsr, List.mem_reverse]; exact hc
  have hcs : ∀ c ∈ cs, c ∈ cellsOf env' := fun c hc => by
    simp only [cs, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact List.mem_cons_of_mem _ (hcs0 c hc)
    · exact List.mem_cons_self
  have hlast : cs.getLast? = some nb := by simp [cs]
  have hpin : ∀ c, cs.head? = some c → c ≤ s0.cells.length := fun c hc => by
    have hr2 : r.2 = List.range' s0.cells.length l.length := by
      simp only [r, bindLoop_cells, List.nil_append]
    simp only [cs, hr2] at hc
    cases hl : l.length with
    | zero => simp [hl] at hc; omega
    | succ m => simp [hl, List.range'_succ] at hc; omega
  have hrange : ∀ c ∈ cellsOf r.1, s0.cells.length ≤ c ∧ c < nb := fun c hc => by
    rw [hcellsr, List.mem_reverse, List.mem_range'_1] at hc; omega
  -- the clause's context is realized
  have hreal0 : Real p C σ0 baseL r.1 := by
    have hi0 : σ0.insts[i]? = some (enterInst (!h.shared) inst) := by
      show (upd s0.insts i (enterInst (!h.shared)))[i]? = _; rw [getElem?_upd]; simp [hi]
    have hbase := real_instEnvE (p := p) (C := C) (σ := σ0) (i := i) hsl hcl
      (fun j b c h1 h2 => serves_mono hag.insts (hcaps j b c h1 h2))
      (entryReal_selfE_clause hi0 hkind hfind (by simpa using hact))
    have := real_bindLoop (p := p) l s0.cells.length (instEnv i h caps) [] _
      (fun j q v hj => ?_) hbase
    · have hmap : (l.map fun (q, _) => (q.name, Entry.loc q.ty true)) =
          cl.params.map fun q => (q.name, Entry.loc q.ty true) := by
        have := List.map_fst_zip (l₁ := cl.params) (l₂ := vs) (by omega)
        rw [← this, List.map_map]; rfl
      rw [hmap, ← List.map_reverse] at this
      exact this
    · refine ⟨?_, ?_⟩
      · show (s0.cells ++ newCells l)[s0.cells.length + j]? = _
        rw [List.getElem?_append_right (by simp)]
        simp [newCells, hj]
      · obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hj
        obtain ⟨tj, h3, h4⟩ := hvs j v h2
        simp only [List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h3
        subst h3; exact vty_mono hag.objs h4
  have hrealc0 : Real p C σ' (Ctx.asCap (clauseCtxW p C h ce.sigs cl)) env' := by
    rw [hcwS]
    refine ⟨rfl, ⟨bcell, hnbget, rfl, fun _ => rfl, fun v hv => ?_, fun _ _ _ => rfl⟩, ?_⟩
    · cases hv; trivial
    · refine real_mono' (σ := σ0) (σ' := σ') (ObjsLe.of_objs rfl (by simp [σ0, σ', clauseStore])
          (InstsLe.of_eq rfl rfl).length) (InstsLe.of_eq rfl rfl)
        (fun c hc => ?_) (SelfKeep.of_insts rfl) (real_paramsE (o := clauseOrigin cl)
          (X := ("self", selfE p h false) :: capsCtx h.caps ce.sigs) cl.params.reverse
          (fun q hq => isMutRef_of_tyW4 ((frag_clause hwf.frag hmem hclm).1 q
            (List.mem_reverse.mp hq))) hreal0)
      show (s0.cells ++ newCells l ++ [bcell])[c]? = (s0.cells ++ newCells l)[c]?
      exact List.getElem?_append_left (by have := hrange c hc; omega)
  have hold : Ctx.Old (clauseCtx p h ce.sigs cl) := by
    rw [hcc]
    exact Ctx.Old.cons rfl (Ctx.Old.append (fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; rfl) (Ctx.Old.cons rfl (plain_caps _ _).2))
  -- the clause's entry context: no borrow but the parameters', which point into the frame
  have hE0 : ∀ x ∈ Ctx.asCap (clauseCtxW p C h ce.sigs cl), Entry.noRef x.2 = true ∨
      ∃ t, x.2 = .ref ⟨t, [clauseOrigin cl], false, false⟩ := by
    rw [hcwS]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (by simp [Entry.noRef, tk, isRefTy])
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
      rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, hr⟩ | ⟨h1, -⟩ <;> simp only [h1]
      · exact .inl (by simp [Entry.noRef, hr])
      · exact .inr ⟨_, rfl⟩
    · exact .inl ((Ctx.NoRef.cons (selfE_noRef h false) (plain_caps _ _).1) x hx)
  have hownS : ∀ x ∈ Ctx.asCap (clauseCtxW p C h ce.sigs cl), ∀ hn fs,
      x.2 ≠ .selfS hn (some fs) := by
    rw [hcwS]
    intro x hx hn fs he
    rcases List.mem_cons.mp hx with rfl | hx
    · cases he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
      rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1] at he <;>
        cases he
    · rcases List.mem_cons.mp hx with rfl | hx
      · rcases selfE_clause_cases (p := p) h with h1 | h1 <;> simp only at he <;> rw [h1] at he <;>
          cases he
      · simp only [capsCtx, List.mem_map] at hx
        obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he
  have hbel : ∀ y ∈ caps, y < i := hsc.below i inst h caps hi hkind
  have hlt' : i < σ'.insts.length := (List.getElem?_eq_some_iff.mp hi').1
  have hcapsE : ∀ c ∈ envCaps env', c ∈ caps := fun c hc => by
    have hc' : c ∈ envCaps r.1 := by simpa [env', envCaps] using hc
    simp only [r, envCaps_bindLoop] at hc'
    exact envCaps_instEnv hc'
  have hfreeC : SelfFree σ' (Ctx.asCap (clauseCtxW p C h ce.sigs cl)) env' :=
    selfFree_of_lt (fun c hc => Nat.lt_trans (hbel c (hcapsE c hc)) hlt')
      (fun c hc x hx => by
        have hx' : x ∈ envSelfs r.1 := by simpa [env', envSelfs] using hx
        simp only [r, envSelfs_bindLoop] at hx'
        obtain ⟨y, hy⟩ := envSelfs_mem hx'
        rcases mem_instEnv hy with hy | ⟨c, -, hy⟩ <;> cases hy
        exact hbel c (hcapsE c hc))
  -- each borrow parameter holds its operand, a chain below the clause through its hops (5c-op-a)
  have hcen : ∀ y c, (y, Bind.cell c) ∉ instEnv i h caps := fun y c hm => by
    rcases mem_instEnv hm with he | ⟨c', -, he⟩ <;> cases he
  have hxE : clauseOrigin cl ≠ .stale → ∀ n rr c' cell v,
      (Ctx.asCap (clauseCtxW p C h ce.sigs cl)).ent n = some (.ref rr) →
      envAt env' n = some (.cell c') → σ'.cells[c']? = some cell → cell.val = some v →
      ExtOK p σ' s0.cells.length rr.ty v := by
    intro _ n rr c' cell v hn hce hcell hv
    have hlen : baseS.length = r.1.length := by
      have := real_length hrealc0; rw [hcwS] at this; simpa [env'] using this
    rw [hcwS, Ctx.ent_cons] at hn
    split at hn
    · rename_i hlt
      have hce' : envAt r.1 n = some (.cell c') := by
        rw [envAt_cons, ite_eq_left (by rw [← hlen]; exact hlt)] at hce; exact hce
      obtain ⟨j, q, hqj, rfl, rfl, hqr⟩ := param_at (ps := cl.params) (vs := vs)
        (X := ("self", selfE p h false) :: capsCtx h.caps ce.sigs) hcen
        (by simp [instEnv, capsCtx, List.length_zip, hsl, hcl]) hn hce'
      have hj : j < l.length := by
        have := (List.getElem?_eq_some_iff.mp hqj).1
        simp [l, List.length_zip]; omega
      obtain ⟨⟨pj, vj⟩, hlj⟩ : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
      have hcj : σ'.cells[s0.cells.length + j]? = some ⟨pj.name, some vj, true⟩ := by
        show (s0.cells ++ newCells l ++ [bcell])[s0.cells.length + j]? = _
        rw [List.getElem?_append_left (by simp [newCells]; omega),
          List.getElem?_append_right (by simp)]
        simp [newCells, hlj]
      rw [hcj] at hcell; cases hcell
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hlj
      obtain rfl : pj = q := by rw [h1] at hqj; exact Option.some.inj hqj
      have hlt' : s0.cells.length < σ'.cells.length := by
        show s0.cells.length < (s0.cells ++ newCells l ++ [bcell]).length
        simp [newCells]
      have hq : (od.params.map (·.ty))[j]? = some pj.ty := by
        rw [← hpty]; simp [h1]
      refine extR_sub (fun c u hcu => ⟨hlt', ?_⟩)
        (extR_mono hup.objs hupc (hwr0 _) (hH j vj pj.ty h2 hq))
      show (g.setHops s0.cells.length H).hops s0.cells.length c u
      simp only [Ghost.setHops]
      exact hcu
    · split at hn <;> cases hn
  have hcov : Cover p σ' (clauseCtxW p C h ce.sigs cl) env' := by
    have hcwE : clauseCtxW p C h ce.sigs cl = (kn, .loc tk true) ::
        (paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
          ("self", selfE p h false) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs) := by
      unfold clauseCtxW; simp [hfc, hcont, hfo, hks, tk]
    have hL : (clauseCtxW p C h ce.sigs cl).length = env'.length := by
      have := real_length hrealc0; simpa [Ctx.asCap] using this
    have hbnd := clauseCtxW_instBnd (p := p) (C := C) h ce.sigs cl
    rw [hcwE] at hL hbnd ⊢
    exact Cover.cons (by simpa [env'] using hL) rfl
      (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (cover_clauseEnv _ hcl hsl hbel hbnd.tail (InstModes.mono hins hmo)
        (InstLoans.mono hins hmo.1 hlo))
  have hrealc : RealW p C σ' (clauseCtxW p C h ce.sigs cl) env' s0.cells.length := by
    refine RealW.of_outerAsCap (o := clauseOrigin cl) ?_ hrealc0 hE0 ?_ hfreeC
      (finReach_of_noOwn hownS) (UnitCaps.clauseW h ce.sigs cl) hcov
      (selfU_clauseCtxW C h ce.sigs cl)
      (fun hg x n j hn hen _ => by
        have hj : envInst r.1 n = some j := by
          by_cases h1 : n < r.1.length
          · rwa [envInst_cons_lt' h1] at hn
          · exfalso
            unfold envInst at hn
            rw [envAt_cons, ite_eq_right h1] at hn
            by_cases h2 : n = r.1.length
            · rw [ite_eq_left h2] at hn; simp at hn
            · rw [ite_eq_right h2] at hn; simp at hn
        have hlt0 : i < s0.insts.length := (List.getElem?_eq_some_iff.mp hi).1
        have hx := enters_back hins hlt0
          (entersEnv_clauseEnv hi' (by exact hkind) hbel ⟨n, j, hj, hen⟩)
        exact ClausePres.mono hins (hkeep x) (enters_lt hx hlt0) (hpresI hg x hx)) hxE
    · rcases clauseOrigin_cases cl with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp
    · rw [hcwS]
      refine copyOwned_of fun x hx t he => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · cases he
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
        rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1] at he <;>
          cases he
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact selfE_notLoc h false t he
        · exact capsCtx_notLoc x hx t he
  -- the body's context has no dangling borrow
  have hcodeC : Ctx.Bnd (clauseCtxW p C h ce.sigs cl) := ⟨fun n' rr hn => by
      have hn' : (Ctx.asCap (clauseCtxW p C h ce.sigs cl)).ent n' = some (.ref rr) := by
        rw [Ctx.ent_asCap, hn]; rfl
      obtain ⟨y, hy⟩ := Ctx.ent_mem hn'
      rcases hE0 _ hy with h1 | ⟨t, h1⟩
      · simp [Entry.noRef] at h1
      · simp only [Entry.ref.injEq] at h1; subst h1
        intro o ho m hm; simp only [List.mem_singleton] at ho; subst ho
        rcases clauseOrigin_cases cl with ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp [h2, Node.lvl] at hm,
    clauseCtxW_instBnd h ce.sigs cl⟩
  -- the binder's continuation is typed as the perform's stack was
  obtain ⟨Γt, hrt, hpwt, hfbt, hkt, hht, hrrt⟩ : ∃ Γt, RealW p C (s0.store g) Γt env w ∧
      Ctx.Pw (Entry.Weaker p) Γ Γt ∧ FinOK Γt env n s0.k ∧
      KTy p C (s0.store g) Γt env od.ret osk abk w n s0.k ∧
      (isRefTy od.ret = true → ∀ c u ep, ∀ {wr}, H c u → FrozenOK (s0.store g) (.ref c ep wr) →
        ep.inst = [] →
        ValExt p (s0.store g) w Γt env (.ref c ep wr) (.ref u) osk) ∧
      (isRefTy od.ret = true → ResRoot p (s0.store g) i (fun _ => True) Γt env osk) := by
    by_cases hret : od.ret = .never
    · exact ⟨Γ, hreal, Ctx.Pw.weaker_of_le (Ctx.Le.refl _), hfb, by rw [hret]; exact kty_never hk,
        fun hr => by rw [hret] at hr; simp [isRefTy] at hr,
        fun hr => by rw [hret] at hr; simp [isRefTy] at hr⟩
    · obtain ⟨hT2, hle⟩ := hR (by rw [opTy_of_kindS hkle hks]; exact hret)
      rw [opTy_of_kindS hkle hks] at hT2; subst hT2
      exact ⟨Γk, realW_le hle hreal, Ctx.Pw.weaker_of_le hle, FinOK.le hle hfb, hk,
        fun hr => hHk (by rw [opTy_of_kindS hkle hks]; exact hr),
        fun hr => hRk (by rw [opTy_of_kindS hkle hks]; exact hr)⟩
  have hFk : F ++ post = s0.k := by simp [F, hsk]
  have hrlt := real_cells_lt hreal.real
  obtain ⟨mi, hmi, hkl⟩ := hkill
  have hentσ' : ∀ j, j ≠ i → ∀ g', FldSame (s0.store g) σ' j g' :=
    fldSame_upd_ne (f := enterInst _) rfl
  -- the use that performed killed every live borrow of the state `i` enters
  have haS : Avoid (s0.store g) Γ env (· = i) :=
    (avoid_of_kill hreal hmi hkl).sub fun j hj => by subst hj; exact .refl _
  have hlift : ∀ {Γ0 : Ctx}, Avoid (s0.store g) Γ0 env (· = i) → RealW p C (s0.store g) Γ0 env w →
      RealW p C σ' Γ0 env w := fun ha h0 =>
    RealW.mk' (real_mono' hup.objs hup.insts
      (fun c hc => hupc c (real_cells_lt hreal.real c hc)) (SelfKeep.of_keep hkeep) h0.real)
      (cellRooted_mono_cells (fun c hc => hupc c (real_cells_lt hreal.real c hc))
        (fun c hc => hupc c (Nat.lt_of_lt_of_le hc hw)) (hwr0 _) hup.insts
        h0.real h0.ext (RefEnt.of_avoid (E := (· = i)) hentσ' ha) (SelfKeep.of_keep hkeep) h0.rooted)
      (h0.ext.mono hup.objs hup.insts (fun c hc => hupc c (real_cells_lt hreal.real c hc))
        (fun c hc => hupc c (Nat.lt_of_lt_of_le hc hw))
        (hup.hops_grow fun c hc => hc) (hwr0 _))
  have hrealσ' : RealW p C σ' Γ env w := hlift haS hreal
  have haσ' : Avoid σ' Γ env (Enters σ' i) := avoid_of_kill hrealσ' hmi hkl
  have hEi : ∀ j, j = i → EntersEnv (s0.store g) env j ∨ n ≤ j := fun j hj => by
    subst hj; exact .inl (CapEnters.entersEnv ⟨mi, j, hmi, .refl j⟩)
  have hund : ∀ {Γ0 : Ctx}, Avoid σ' Γ0 env (Enters σ' i) → Under σ' Γ0 env n env' := fun ha =>
    under_of_inst hi' (by exact hkind) (hsc.below i inst h caps hi hkind)
      (fun y b hm => by
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact .inl ⟨nb, rfl⟩
        rcases mem_bindLoop _ _ _ _ hm with hc | hm
        · exact .inl hc
        rcases mem_instEnv hm with rfl | hc
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr hc)))
      (fun j hj => .inl ⟨mi, i, hmi, hj⟩) ha
  have hkty : KTy p C σ' o.ctx env' o.ty o.os o.ab s0.cells.length s0.insts.length
      (.clause i cl.op cs (!h.shared) :: post) := by
    rw [KTy]
    refine .inr ⟨hexo, ⟨_, hi'⟩, hcs, hpin, fun hn => absurd hsusp' hn, fun _ => ⟨hoT, nb, hlast,
      by omega, by simp [σ', nb], fun c' hhc => ?_⟩⟩
    obtain ⟨cell, hc1, hc2⟩ := hhc
    rw [hnbget] at hc1; cases hc1
    simp only [bcell, Option.some.injEq, Value.cont.injEq] at hc2; subst hc2
    refine ⟨by simp [σ', c], F, hcF, ⟨pre, rfl, hpre⟩, od.ret, osk, Γt, env, abk, w, n,
      ⟨enterInst _ inst, h, caps, od, hi', hkind, hfo, rfl⟩, hlift (Avoid.pw hpwt haS) hrt,
      hund (Avoid.pw hpwt haσ'), henv,
      fun x hx => ?_, hw, real_selfs_lt hreal.real, hnI, by rw [hFk]; exact hfbt,
      ?_, fun hr => ⟨fun c' u ep _ hc => ?_,
        (hrrt hr).mono hup.insts (List.getElem?_eq_some_iff.mp hi).1 fun _ h => h⟩, fun hon => ?_⟩
    · exact hrlt x hx
    · rw [hFk]; exact kty_lift hupE hPT (fun _ h => h.elim) hpend hkt hEi
    · have hc' : H c' u := by
        have : (g.setHops s0.cells.length H).hops s0.cells.length c' u := hc
        simpa [Ghost.setHops] using this
      intro hfz' hie
      obtain ⟨c0, hr0, hlt0⟩ := _hHL c' u hc'
      have hrs : RootSame (s0.store g) σ' c' :=
        ⟨fun c h => by rw [hr0] at h; cases h; exact hupc c0 hlt0,
          fun i f h => by rw [hr0] at h; cases h⟩
      refine (hht hr c' u ep hc' ⟨hfz'.1, fun l ep' hv he hrt => ?_,
        fun _ _ _ _ hv hrt _ _ _ => by cases hv; rw [hr0] at hrt; cases hrt⟩ hie).mono hup.objs
        hup.insts
        (fun c hc => hupc c (Nat.lt_of_lt_of_le hc hw))
        (hup.hops_grow fun c hc => hc) (hwr0 _)
      cases hv
      exact ⟨(hfz'.2.1 _ _ rfl he hrt).1,
        fun v hv' => (hfz'.2.1 _ _ rfl he hrt).2 v (locHolds_mono hrs hv')⟩
    · obtain ⟨inst2, h2, caps2, cl2, e1, e2, e3, e4⟩ := hon
      rw [hi'] at e1; cases e1
      rw [show (enterInst (!h.shared) inst).kind = inst.kind from rfl, hkind] at e2; cases e2
      rw [hfcl] at e3; cases e3
      refine ⟨Γ, hrealσ', (hund haσ').avoid, by rw [hFk]; exact hfb, ?_⟩
      rw [hFk]
      refine uty_lift hupE hPT (fun _ h => h.elim) hpend
        (hab i ?_) hEi
      simp only [ThenTgt]
      exact ⟨⟨inst, hi, .inr ⟨h, caps, cl, hkind, hfcl, by rw [e4]; rfl⟩⟩, .refl i _⟩
  -- the body cannot abort past the clause: every abort point owns the binder (Lemma A)
  have hlk : lookup env' kn = some (.cell nb) := by simp [env', lookup]
  have habok : AbOK p C σ' o.arr (clauseCtxW p C h ce.sigs cl) env' s0.cells.length
      s0.insts.length (.clause i cl.op cs (!h.shared) :: post) := by
    refine ⟨fun x hx => ?_, fun ra hra => ⟨fun hv => ?_, fun Γa hg hle hf t ht => ?_⟩⟩
    · have hx' : x ∈ envCaps r.1 := by simpa [env', envCaps] using hx
      simp only [r, envCaps_bindLoop] at hx'
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (envCaps_instEnv hx')
      have hjl : j < ce.sigs.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; omega
      exact serves_inst (serves_mono hins
        (hcaps j ce.sigs[j] x (List.getElem?_eq_getElem hjl) hj))
    · rcases clauseArrOk_cases (hall ra hra) with ⟨hf, -⟩ | ⟨hv', -⟩
      · cases hf
      · exact absurd hv' hv
    · exfalso
      have htk : isCont tk = true := rfl
      have hown : OwnsAt (clauseCtxW p C h ce.sigs cl) baseW.length kn tk := ⟨[], baseW, hccW, rfl⟩
      have hr := keep_cont_tail (C := C) htk cl.body htail ho hown ra hra
      obtain ⟨e', he', hle'⟩ := EntAt.le hr.entAt hle
      have hlen' : Γa.length = baseW.length + 1 := by rw [Ctx.GLe.length hg, hccW]; rfl
      obtain ⟨B, rfl⟩ := he'.top hlen'
      have hne : kn ≠ ra.cap := by
        intro he; rw [← he] at ht
        rcases ht with ⟨_, _, hl1, -⟩ | ⟨_, hl1, -⟩ <;> rw [hlk] at hl1 <;> cases hl1
      cases e' with
      | loc t' o' =>
        obtain ⟨rfl, ho', -⟩ := hle'
        have ho'' := ho' rfl; subst ho''
        simp [Ctx.abortFreeTo, hne, Entry.guarded, md_cont (p := p) htk] at hf
      | _ => simp [Entry.Le] at hle'
  -- the body is a tail of the binder, which finds the clause right below
  have hcode : CodeOK p C σ' (clauseCtxW p C h ce.sigs cl) env'
      (.clause i cl.op cs (!h.shared) :: post) cl.body := by
    refine .inr ⟨kn, htail, selfOK_clauseP, frag_clause_argsIn hwf.frag hmem hclm, [],
      i, cl.op, cs, post, nb,
      enterInst _ inst, h, caps, cl, od, rfl,
      by simp, hi', hkind, hfcl, hcont, hks, hfo, ⟨true, by rw [hccW]; simp [Ctx.find, tk]⟩, hlk,
      hlast, by simpa [framesCells] using hcs, ⟨fun hc => ⟨enterInst _ inst, h, caps, ce, hi', hkind,
        hgce, hfind, hce, hceh, hcl, fun j s c h1 h2 => serves_mono hins (hcaps j s c h1 h2), hfc,
        clauseOk_canc (hcls cl hclm) hc⟩, fun y c hm => ?_⟩⟩
    -- what the clause's environment binds, its instance enters: itself and its capabilities
    have hm' : (y, Bind.cap c) ∈ r.1 ∨ (y, Bind.selfInst c) ∈ r.1 := by
      simpa [env'] using hm
    have key : ∀ b, (y, b) ∈ r.1 → (b = .cap c ∨ b = .selfInst c) → Enters σ' i c := by
      intro b hb hbc
      rcases mem_bindLoop _ _ _ _ hb with ⟨c0, rfl⟩ | hb
      · rcases hbc with h0 | h0 <;> cases h0
      rcases mem_instEnv hb with rfl | ⟨c1, hc1, rfl⟩
      · rcases hbc with h0 | h0 <;> cases h0
        exact .refl _
      · rcases hbc with h0 | h0 <;> cases h0
        exact .cap hi' hkind hc1 (hsc.below i inst h caps hi hkind c hc1) (.refl c)
    rcases hm' with hm' | hm'
    · exact key _ hm' (.inl rfl)
    · exact key _ hm' (.inr rfl)
  have hInB : InBodyH σ' (.clause i cl.op cs (!h.shared) :: post) i :=
    inBodyH_push (X := [.clause i cl.op cs (!h.shared)]) (freshWB_of (by simp))
      (inBodyH_mono hins hpost)
  have hsus : SusOK σ' (clauseCtxW p C h ce.sigs cl) env'
      (.clause i cl.op cs (!h.shared) :: post) := by
    intro x c' s' hlx hfx
    replace hfx : Ctx.capSig (clauseCtx p h ce.sigs cl) x = some s' := by
      rw [← clauseCtxW_capSig]; exact hfx
    have hx : kn ≠ x := by rintro rfl; rw [hlk] at hlx; cases hlx
    have hl' : lookup r.1 x = some (.cap c') := (lookup_cons_ne hlx (by simp)).2
    have hf' : Ctx.capSig base x = some s' := by
      have hfx' := Ctx.find_cap_of_capSig hold hfx
      rw [hcc] at hfx'
      have : Ctx.find base x = some (.cap s') := by simpa [Ctx.find, hx] using hfx'
      simp [Ctx.capSig, this]
    exact susOK_clause hi' hkind hgce hsl hcl hInB (fun y hy => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; exact .inr ⟨q.ty, true, rfl⟩)
      l s0.cells.length x c' s' hl' hf'
  have henv' : EnvOK s0.cells.length env' := by
    refine ⟨?_, fun c hc => ?_⟩
    · show (nb :: cellsOf r.1).Pairwise (· > ·)
      refine List.Pairwise.cons (fun c hc => (hrange c hc).2) ?_
      rw [hcellsr, List.pairwise_reverse]
      exact List.pairwise_lt_range' 1 (by omega)
    · simp only [env', cellsOf, List.mem_cons] at hc
      rcases hc with rfl | hc
      · omega
      · exact (hrange c hc).1
  -- the machine
  unfold suspend
  rw [wp_bind]
  refine wp_checkLoan_user cl.op hi hkind hl ?_
  rw [wp_bind, wp_get, hsk]
  dsimp only
  rw [findIdx_delim (fun f => by cases f <;> simp) post hpre]
  simp only
  rw [wp_bind, wp_set, wp_bind]
  unfold newCont
  rw [wp_modifyGet]
  dsimp only
  have hnbox : (∀ v ∈ vs, ∀ o, v ≠ .box o) ∧ ∀ v ∈ vs, holdsBox v = false := by
    constructor <;> intro v hv <;> obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv <;>
      obtain ⟨tj, -, hty⟩ := hvs j v hj
    · exact vty_ne_box hty
    · exact holdsBox_of_vty hty
  refine wp_callClause_cont (inst := inst) hi hkind hl hplen hnbox hcont ?_
  have htk' : (pre ++ Frame.withBody i :: post).take (pre.length + 1) = F := by
    rw [List.take_append]; simp [F, List.take_of_length_le]
  have hdk : (pre ++ Frame.withBody i :: post).drop (pre.length + 1) = post := by simp
  simp only [htk', hdk]
  refine ⟨hp, hchk, hwf.frag, ⟨g.setHops s0.cells.length H, clauseCtxW p C h ce.sigs cl, o.ctx, o,
    s0.cells.length, s0.insts.length, hrealc, henv', by simp, by simp [length_upd],
    FinOK.asCap_iff.mp ⟨FinAll.of_noOwn hownS, FinAll.of_noOwn hownS⟩, ho,
    fun _ => Ctx.Le.refl _, hkty, habok, hcode, hsus, hcodeC⟩, ?_, ?_, hfz, hna,
    hacts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ hx => hx),
    hnbd.capture
      hsc rfl (fun F ⟨_, _, _, _, _, _, he, _⟩ => by cases he) (fun _ _ _ h => nomatch h)
      rfl rfl rfl hsk rfl rfl rfl (by simp [nb, l]) hlast
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (hrange x (hcs0 x hx)).1
        · simp)
      rfl rfl (upd_kind_fw fun _ => rfl) (upd_kind_bw fun _ => rfl) hsusp' rfl
      (fun a ha r hr => by
        obtain ⟨cs1, hcs1, hp1⟩ := hnbd a ha
        exact Nat.lt_of_lt_of_le
          (hp1.root_lt (σ := s0.store g) rfl rfl hcs1 (kty_pinWalk hk) r hr) hw), ?_⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, hobjs ▸ h1, h2⟩
    have := hcnt o
    rw [hsk] at this
    simp only [heldObjs, modeObjs, cellObjs_append, cellObjs_newCells _ _ hplen, contsObjs,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.count_append,
      instObjs_upd_same (f := enterInst _) (fun _ => rfl)] at this ⊢
    simp [cellObjs, cellValObjs, valObjs, frameObjs, F] at this ⊢
    omega
  · refine inv_suspend hsc hsk hpre hi hkind rfl rfl (fun b hb => ?_) (by simp)
      (fun b cell c' hb hc hv => ?_) rfl ⟨i, cl.op, cs, !h.shared, nb, c, rfl, hsusp', hlast,
        ⟨bcell, hnbget, rfl⟩, hcF⟩ (fun x hx => ?_) (fun x hx => ?_) rfl
      (fun _ ob h => ⟨ob, h, rfl⟩)
    · show (s0.cells ++ newCells l ++ [bcell])[b]? = _
      rw [List.append_assoc, List.getElem?_append_left hb]
    · change (s0.cells ++ newCells l ++ [bcell])[b]? = some cell at hc
      rw [List.append_assoc, List.getElem?_append_right hb] at hc
      have hm := List.mem_of_getElem? hc
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact absurd hv (newCells_noCont hvs cell hm c')
      · simp only [bcell, Option.some.injEq, Value.cont.injEq] at hv; exact hv.symm
    · have := hcs x hx
      simp only [env', cellsOf, List.mem_cons] at this
      show x < (s0.cells ++ newCells l ++ [bcell]).length
      rcases this with rfl | hx'
      · simp [nb]
      · have := (hrange x hx').2; simp [nb] at this ⊢; omega
    · simp only [modeCaps, envCaps, envCaps_bindLoop] at hx
      exact envCaps_instEnv hx
  · -- the captured frames and those left lay below the operands' frame: none holds a pending
    -- borrow
    have hall : ∀ f ∈ pre ++ Frame.withBody i :: post, ¬ PendRef f := hsk ▸ hpd.1
    refine ⟨fun f hf => hall f (List.mem_append_right _ (List.mem_cons_of_mem _ hf)),
      fun c F' i' st hc f hf => ?_, fun _ _ f _ hf hp => ?_⟩
    · by_cases hlt : c < s0.conts.length
      · rw [List.getElem?_append_left hlt] at hc
        exact hpd.2.1 c F' i' st hc f hf
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hc
        split at hc
        · cases hc
          rcases List.mem_append.mp hf with hf | hf
          · exact hall f (List.mem_append_left _ hf)
          · rw [List.mem_singleton.mp hf]
            exact hall _ (List.mem_append_right _ List.mem_cons_self)
        · cases hc
    · cases hf
      exact absurd hp (by simp [PendRef])


end KW.Soundness
