/-
W₄ steps 5a and 5b: the steps that take and read borrows (`&x`, `&self.f`, a read of a
borrow local, `*…*r` reads). Under the scaffold (`CellRooted`) every borrow a borrow local holds is
a borrow of a local's cell named by its origins, or (5b) of a field of a `shared` handler's or a
clause's `self`; a dereference chain hops from cell to cell (`CellChain`), each hop landing on the
cell of a local whose type is the borrowed one, and its last hop may land on such a field (a
field's type is no borrow type, so no chain goes on from there). 5c-param: a hop may land on a
parameter's referent (`ext` among the origins), from where the chain follows `ExtOK`'s cells.
-/
module

public import KW.Soundness.Code
public import KW.Soundness.Walk
public import KW.Soundness.TagFrame

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Cells of locals -/

/-- The cell of a local of type `t` is realized at `t`. -/
theorem cellReal_of_entTy {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) {m c : Nat}
    {t : Ty} (ht : Ctx.entTy Γ m = some t) (hm : envAt env m = some (.cell c)) :
    ∃ o, CellReal p σ c t o := by
  obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨b, hb, her⟩ := real_ent hr he
  rw [hm] at hb; cases hb
  cases e with
  | loc t0 o => simp only [Entry.ty?, Option.some.injEq] at hty; subst hty; exact ⟨o, her⟩
  | held t0 => simp only [Entry.ty?, Option.some.injEq] at hty; subst hty; exact ⟨true, her⟩
  | ref r => simp only [Entry.ty?, Option.some.injEq] at hty; subst hty; exact ⟨true, her.2⟩
  | _ => simp [Entry.ty?] at hty

/-- The cell of a local of a copy or borrow type holds a value of that type. -/
theorem cell_val_of_entTy {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (hcr : CellRooted p σ Γ env) {m c : Nat} {t : Ty} (ht : Ctx.entTy Γ m = some t)
    (hm : envAt env m = some (.cell c)) (hcp : copyTy p t = true ∨ isRefTy t = true) :
    ∃ cell v, σ.cells[c]? = some cell ∧ cell.live = true ∧ cell.val = some v ∧ VTyC p σ v t := by
  obtain ⟨o, cell, hc, hlive, hown, hvty, -⟩ := cellReal_of_entTy hr ht hm
  obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
  have hsome : cell.val.isSome = true := by
    rcases hcp with hcp | href
    · obtain ⟨cell', hc', hs⟩ := hcr.copy m e t c he hty hcp hm
      rw [hc] at hc'; cases hc'; exact hs
    · obtain ⟨r, rfl⟩ := hcr.refTy m e t he hty href
      obtain ⟨b, hb, her⟩ := real_ent hr he
      rw [hm] at hb; cases hb
      simp only [Entry.ty?, Option.some.injEq] at hty; subst hty
      obtain ⟨-, cell', hc', -, hown', -⟩ := her
      rw [hc] at hc'; cases hc'; exact hown' rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨cell, v, hc, hlive, hv, hvty v hv⟩

/-- A field's type is W₂, never a borrow (`frag_handler`). -/
theorem fieldTy_noRef (hf : Frag p) {hn f : String} {u : Ty} (h : fieldTy p hn f = some u) :
    isRefTy u = false := by
  obtain ⟨hd, q, hfh, hq, -, rfl⟩ := fieldTy_spec h
  have hmem : hd ∈ p.handlers := by unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
  exact isRefTy_of_tyW2 ((frag_handler hf hmem).1 q hq)

/-- A field of an instance's handler is of a W₂ type, never a borrow (`frag_handler`). -/
theorem fieldOf_noRef (hf : Frag p) {σ : Store} {j : Nat} {f : String} {u : Ty}
    (h : FieldOf p σ j f u) : isRefTy u = false := by
  obtain ⟨-, hd, -, q, -, -, hfh, hq, -, rfl⟩ := h
  have hmem : hd ∈ p.handlers := by unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
  exact isRefTy_of_tyW2 ((frag_handler hf hmem).1 q hq)

/-- A payload's declared type is a scalar (`frag_enum`, step 6a). -/
theorem payTy_W2 (hf : Frag p) {en : String} {ed : EnumDecl} {vd : VariantDecl} {j : Nat} {u : Ty}
    (hed : Check.enumDecl p en = some ed) (hvd : vd ∈ ed.variants) (hj : vd.payload[j]? = some u) :
    payloadW2 u = true := by
  have hmem : ed ∈ p.enums := by unfold Check.enumDecl at hed; exact List.mem_of_find?_eq_some hed
  exact (frag_enum hf ed hmem).2 vd hvd u (List.mem_of_getElem? hj)

theorem isRefTy_of_payloadW2 {u : Ty} (h : payloadW2 u = true) : isRefTy u = false := by
  cases u <;> simp_all [payloadW2, isRefTy]

theorem scalar_of_payloadW2 {σ : Store} {v : Value} {u : Ty} (h : payloadW2 u = true)
    (hv : VTy p σ v u) : ScalarVTy v u := by
  cases u <;> cases v <;> simp_all [payloadW2, VTy, ScalarVTy]

/-- What a capability in scope of the code enters is active: the capability is in scope
(`AmbientInv.mode`), and so is every capability of a handler in scope (`live_caps`). -/
theorem ScopeInv.active_enters {s : State} (h : ScopeInv s) {i j : Nat} (hi : i ∈ modeCaps s.mode)
    (he : Enters (s.store g) i j) : ∃ inst, s.insts[j]? = some inst ∧ inst.active = true := by
  obtain ⟨L, -, hV, -⟩ := h
  have key : ∀ {a b : Nat}, Enters (s.store g) a b → Live s.insts L a → Live s.insts L b := by
    intro a b he
    induction he with
    | refl => exact id
    | cap hi hk hc _ _ ih => exact fun hl => ih (live_caps hi hk hV.ambient.stack hl _ hc)
  exact hV.ambient.active j (key he (hV.ambient.mode i hi))

/-- A borrow local of type `&u` whose origins are alive holds a borrow of the cell of a local of
type `u` its origins name, or (5b) of field `f` of a `self` its origins name, of a `shared` handler
or a clause's, or (5c-param) of a parameter's referent: a live cell holding a value of type `u`
that is `ExtOK` in turn, or (5c-op-c) of a field of a `shared` instance whose state a level its
origins name stands for, or (6a, 6c) of a payload of a local's or an outer cell, or (decision 797) of
a parameter's referent's payload. -/
theorem hop_of_entTy {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : Real p C σ Γ env)
    (hcr : CellRooted p σ Γ env) {m c : Nat} {u : Ty} {os : List Node}
    (ht : Ctx.entTy Γ m = some (.ref u)) (hm : envAt env m = some (.cell c))
    (hal : Γ.alive p os = true)
    (hroot : ∀ cell v, σ.cells[c]? = some cell → cell.val = some v →
      ValExt p σ w Γ env v (.ref u) os) :
    ∃ cell ep wr, σ.cells[c]? = some cell ∧ cell.live = true ∧
      ((∃ m' c', cell.val = some (.ref (.cell c') ep wr) ∧ envAt env m' = some (.cell c') ∧
        Ctx.entTy Γ m' = some u ∧ isCont u = false ∧ Node.loc m' ∈ os ∧
        ∀ r, Γ.ent m' = some (.ref r) → r.mu = false) ∨
       (∃ m' i hn own f, cell.val = some (.ref (.field i f) ep wr) ∧
        (Node.field m' f ∈ os ∧ Node.state m' ∈ os) ∧
        envAt env m' = some (.selfInst i) ∧ Γ.ent m' = some (.selfS hn own) ∧
        (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true) ∧
        fieldTy p hn f = some u ∧ W4.fieldB p f = true) ∨
       (∃ c', cell.val = some (.ref (.cell c') ep wr) ∧ OuterIn os ∧ isCont u = false ∧
        isMutRef u = false ∧ ∃ v, LocHolds σ (.cell c') v ∧ VTy p σ v u ∧ ExtOK p σ w u v) ∨
       (∃ m' j f, cell.val = some (.ref (.field j f) ep wr) ∧ Node.state m' ∈ os ∧
        StRoot σ Γ env m' j ∧ FieldOf p σ j f u ∧ W4.opRetRef p = true ∧ W4.fieldB p f = true) ∨
       (∃ l', cell.val = some (.ref l' ep wr) ∧
        (PayRoot p Γ env l' u os ∨ OutPay p σ w l' u os ∨ FPayRoot p Γ env l' u os ∨
          (OuterIn os ∧ (∃ c x j, l' = .payload (.cell c) x j) ∧ payloadW2 u = true ∧
            ∃ v, LocHolds σ l' v ∧ VTy p σ v u)))) := by
  obtain ⟨cell, v, hc, hlive, hv, hvty⟩ := cell_val_of_entTy hr hcr ht hm (.inr rfl)
  have hvt : VTy p σ v (.ref u) := vty_of_vtyC hvty rfl
  obtain ⟨l, ep, wr, rfl⟩ : ∃ l ep wr, v = .ref l ep wr := by cases v <;> simp_all [VTy]
  refine ⟨cell, ep, wr, hc, hlive, ?_⟩
  rcases hroot cell _ hc hv l ep u rfl rfl (osLive_of_alive hal) with
    (⟨m', c', hm', hce, rfl, hty, hnc, hnmu⟩ | ⟨m', i, hn, own, f, hm', h1, rfl, h3, h4, h5⟩ |
      ⟨m', j, f, h1, h2, rfl, h3, h4⟩ | hpr) | ⟨hx, he⟩ | hop
  · exact .inl ⟨m', c', hv, hce, hty, hnc, hm', hnmu⟩
  · exact .inr (.inl ⟨m', i, hn, own, f, hv, hm', h1, h3, h4, h5⟩)
  · exact .inr (.inr (.inr (.inl ⟨m', j, f, hv, h1, h2, h3, h4⟩)))
  · rcases hpr with hpr | hpr
    · exact .inr (.inr (.inr (.inr ⟨l, hv, .inl hpr⟩)))
    · exact .inr (.inr (.inr (.inr ⟨l, hv, .inr (.inr (.inl hpr))⟩)))
  · rcases extR_ref he with ⟨c', rfl, -, -, hnc, hnm, -, -, v', h1, h2, h3⟩ |
      ⟨c', x, j, rfl, -, -, hpu, -, -, -, hh⟩
    · exact .inr (.inr (.inl ⟨c', hv, hx, hnc, hnm, v', h1, h2, h3⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, hv, .inr (.inr (.inr ⟨hx, ⟨c', x, j, rfl⟩, hpu, hh⟩))⟩)))
  · exact .inr (.inr (.inr (.inr ⟨l, hv, .inr (.inl hop)⟩)))

/-- The value in the cell of a local its origins name, of type `u`, is `ValExt` at what they
reach. -/
theorem rooted_next {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hcr : CellRooted p σ Γ env)
    (hx : CellsExt p σ w Γ env) {m c : Nat}
    {u : Ty} {os : List Node} (hm : envAt env m = some (.cell c)) (ht : Ctx.entTy Γ m = some u)
    (hmo : Node.loc m ∈ os) :
    ∀ cell v, σ.cells[c]? = some cell → cell.val = some v →
      ValExt p σ w Γ env v u (Γ.reach os) := by
  intro cell v hc hv
  cases hu : isRefTy u
  · exact ValExt.of_noRef hu
  · obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨r, rfl⟩ := hcr.refTy m e u he hty hu
    simp only [Entry.ty?, Option.some.injEq] at hty; subst hty
    exact (hx m r c cell v he hm hc hv).mono_os
      (Ctx.reach_closed (Ctx.reachF_self Γ Γ.length os hmo) he)

/-- The value in the cell of a borrow local its alive origins name, no `match &mut` binder, was
taken at its exclusive instance's current entry count (and is calm since, `FrozenOK`). -/
theorem epoch_next {σ : Store} {Γ : Ctx} {env : Env} (hcr : CellRooted p σ Γ env) {m c : Nat}
    {t : Ty} {os : List Node} (hm : envAt env m = some (.cell c)) (ht : Ctx.entTy Γ m = some t)
    (hT : isRefTy t = true) (hmo : Node.loc m ∈ os) (hal : Γ.alive p os = true)
    (hnm : ∀ r, Γ.ent m = some (.ref r) → r.mu = false) :
    ∀ cell v, σ.cells[c]? = some cell → cell.val = some v → EpochOK σ v := by
  intro cell v hc hv
  obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨r, rfl⟩ := hcr.refTy m e t he hty hT
  exact hcr.epoch m r c cell v he (hnm r he)
    (OsLive.sub (Ctx.reach_closed (Ctx.reachF_self Γ Γ.length os hmo) he)
      (osLive_of_alive (Ctx.alive_reach hal))) hm hc hv

/-- `epoch_next`'s epoch facts a strong realization reads, of any borrow local, a `match &mut`
binder too (`CellRooted.base`). -/
theorem base_next {σ : Store} {Γ : Ctx} {env : Env} (hcr : CellRooted p σ Γ env) {m c : Nat}
    {t : Ty} {os : List Node} (hm : envAt env m = some (.cell c)) (ht : Ctx.entTy Γ m = some t)
    (hT : isRefTy t = true) (hmo : Node.loc m ∈ os) (hal : Γ.alive p os = true) :
    ∀ cell v, σ.cells[c]? = some cell → cell.val = some v → EpochBase σ v := by
  intro cell v hc hv
  obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨r, rfl⟩ := hcr.refTy m e t he hty hT
  exact hcr.base he
    (OsLive.sub (Ctx.reach_closed (Ctx.reachF_self Γ Γ.length os hmo) he)
      (osLive_of_alive (Ctx.alive_reach hal))) hm hc hv

/-- A `shared` handler's instance is not exclusive. -/
theorem not_excl_of_shared {σ : Store} {i : Nat} {inst : Inst} {hd : HandlerDecl}
    {caps : List Nat} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user hd caps)
    (hs : hd.shared = true) : ¬ Excl σ i := by
  rintro ⟨inst', hd', caps', h1, h2, h3⟩
  rw [hi] at h1; cases h1
  rw [hk] at h2; cases h2
  rw [hs] at h3; cases h3

/-! ## Dereference chains -/

theorem CellChain.snoc {s : State} {c n c' d : Nat} {cell cell' : Cell} {ep : Access}
    {wr : Bool} :
    CellChain s c n c' → s.cells[c']? = some cell → cell.live = true →
      cell.val = some (.ref (.cell d) ep wr) → s.cells[d]? = some cell' → cell'.live = true →
      CellChain s c (n + 1) d := by
  intro h
  induction h with
  | zero hc hl =>
    intro hc' hl' hv hd hld
    rw [hc] at hc'; cases hc'
    exact .step hc hl hv (.zero hd hld)
  | step hc hl hv _ ih =>
    intro hc' hl' hv' hd hld
    exact .step hc hl hv (ih hc' hl' hv' hd hld)

/-- A place `derefPlace` reads is `*…*y`. -/
theorem derefs_of_derefPlace {Γ : Ctx} :
    ∀ {q : Place} {to : Ty × List Node}, derefPlace p Γ q = some to → ∃ y k, q = Place.derefs y k
  | .var y, _, _ => ⟨y, 0, rfl⟩
  | .deref q, _, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i hq
      obtain ⟨y, k, rfl⟩ := derefs_of_derefPlace hq
      exact ⟨y, k + 1, rfl⟩
    · contradiction
  | .selfField _, _, h => by simp [derefPlace] at h

/-- A value of a borrow type is a borrow. -/
theorem ref_of_vty_isRefTy {σ : Store} {v : Value} {t : Ty} (ht : isRefTy t = true)
    (hv : VTy p σ v t) : ∃ l ep wr, v = .ref l ep wr := by
  cases t <;> simp only [isRefTy, Bool.false_eq_true] at ht <;>
    cases v <;> simp only [VTy] at hv <;> exact ⟨_, _, _, rfl⟩

/-- A walk calm whole at a slot is calm there passing it. -/
theorem zoneCalm_part {s : State} {z : Zone} {l : Loc} (h : ZoneCalm s z l true) :
    ZoneCalm s z l false := fun t ht => by
  have h1 := h t ht
  rw [List.any_eq_false] at h1 ⊢
  intro x hx
  have h2 := h1 x hx
  simp only [Bool.true_and, Bool.or_eq_true, not_or] at h2
  simp only [Bool.false_and, Bool.or_false]
  exact h2.1

/-- Past a shared borrow the zone is frozen only at the borrow's own stamp, and only where the
borrow may freeze (`Access.freezes`: made in no handle's storage, or fresh through handler state
into storage no handle owns), or where it is of an instance's own state and fresh over it
(`Fresh.own`, decision 7842). -/
theorem Zone.through_frozen {z : Zone} {a : Access} {fr : Fresh} {t : Nat}
    (h : (z.through a false fr).freeze = .frozen t) :
    (a.freezes ∨ (a.past = .state .own ∧ fr = .own)) ∧ t = a.epoch := by
  obtain ⟨e, p, i, n⟩ := a
  cases p with
  | no => simp only [Zone.through, Freeze.through] at h; cases h; exact ⟨.inl (.inl rfl), rfl⟩
  | handle => simp [Zone.through, Freeze.through] at h
  | state o =>
    cases o <;> cases fr <;> simp [Zone.through, Freeze.through] at h <;> cases h
    all_goals first
      | exact ⟨.inl (.inr rfl), rfl⟩
      | exact ⟨.inr ⟨rfl, rfl⟩, rfl⟩

/-- Past a borrow that is calm since its epoch (`FrozenOK`), of storage that is not handler state
and not made in an instance's own state, the walk is calm at its referent: the zone is the
borrow's, or no frozen one. -/
theorem zoneCalm_through {s : State} {z : Zone} {l : Loc} {ep : Access} {wr : Bool} {fr : Fresh}
    (hfz : FrozenOK (s.store g) (.ref l ep wr)) (hroot : ∀ i f, l.root ≠ .field i f)
    (hown : ep.past ≠ .state .own) :
    ZoneCalm s (z.through ep wr fr) l true := by
  obtain ⟨hnw, hcalm, -⟩ := hfz
  cases wr
  · intro t ht
    obtain ⟨he | ⟨hp, -⟩, rfl⟩ := Zone.through_frozen ht
    · rw [List.any_eq_false]
      intro x hx
      obtain ⟨h1, h2⟩ := (hcalm l ep rfl he hroot).1 x hx
      simp [h1, h2]
    · exact absurd hp hown
  · exact absurd rfl (hnw l ep)

/-- A calm cell chain, then one more calm hop from its last cell. -/
theorem chainCalm_snoc {s : State} {z : Zone} {c n c' : Nat} {z' : Zone}
    (hch : CellChain s c n c') (hcc : ChainCalm s z c n z') (hzc : ZoneCalm s z' (.cell c') false)
    {cell : Cell} {d : Nat} {ep : Access} {wr : Bool} (hc : s.cells[c']? = some cell)
    (hv : cell.val = some (.ref (.cell d) ep wr)) (he : ep.inst = []) :
    ChainCalm s z c (n + 1) (z'.through ep wr (ep.fresh s.insts)) := by
  induction hch generalizing z with
  | zero =>
    simp only [ChainCalm] at hcc; subst hcc
    refine ⟨hzc, fun cell' d' ep' wr' hc' hv' => ?_⟩
    rw [hc] at hc'; cases hc'; rw [hv] at hv'; cases hv'
    exact ⟨he, rfl⟩
  | step hc0 _ hv0 _ ih =>
    obtain ⟨h1, h2⟩ := hcc
    refine ⟨h1, fun cell' d' ep' wr' hc' hv' => ?_⟩
    rw [hc0] at hc'; cases hc'; rw [hv0] at hv'; cases hv'
    exact ⟨(h2 _ _ _ _ hc0 hv0).1, ih (h2 _ _ _ _ hc0 hv0).2 hzc hc⟩

/-- A borrow that records no instance but its root's (`InstsRoot`), of storage no field roots,
records none (decisions 7840, 7841). -/
theorem inst_nil_of_root {l : Loc} {ep : Access} {wr : Bool} (h : InstsRoot (.ref l ep wr))
    (hroot : ∀ i f, l.root ≠ .field i f) : ep.inst = [] := by
  cases hi : ep.inst with
  | nil => rfl
  | cons x xs =>
    obtain ⟨-, f, hf⟩ := h l ep wr rfl x.1 x.2 (by rw [hi]; exact List.mem_cons_self)
    exact absurd hf (hroot _ _)

/-- `zoneCalm_through` past a borrow that records no instance: it is never fresh over an instance's
own state (`Access.fresh`), so its zone is its own, or no frozen one. -/
theorem zoneCalm_through_nil {s : State} {z : Zone} {l : Loc} {ep : Access} {wr : Bool}
    (hfz : FrozenOK (s.store g) (.ref l ep wr)) (hroot : ∀ i f, l.root ≠ .field i f)
    (he : ep.inst = []) : ZoneCalm s (z.through ep wr (ep.fresh s.insts)) l true := by
  obtain ⟨hnw, hcalm, -⟩ := hfz
  cases wr
  · intro t ht
    obtain ⟨hf | ⟨hp, hfr⟩, rfl⟩ := Zone.through_frozen ht
    · rw [List.any_eq_false]
      intro x hx
      obtain ⟨h1, h2⟩ := (hcalm l ep rfl hf hroot).1 x hx
      simp [h1, h2]
    · simp [Access.fresh, hp, he] at hfr
  · exact absurd rfl (hnw l ep)

/-- The hop past the borrow a dereference chain's cell holds records no instance, and the walk past
it is calm at its referent: the borrow is `EpochOK`, or (`y` itself a writing entry, in the clear
zone) a writing borrow of a whole cell (`let r = &mut x`, decision 8120), past which the walk is in
no shared borrow's zone. -/
theorem hopCalm_alt {s : State} {z : Zone} {c : Nat} {ep : Access} {wr : Bool}
    (h : EpochOK (s.store g) (.ref (.cell c) ep wr) ∨ (z = .clear ∧
      ((∃ c' ep', Value.ref (.cell c) ep wr = .ref (.cell c') ep' true) ∨
        ∃ c' x j ep', Value.ref (.cell c) ep wr = .ref (.payload (.cell c') x j) ep' true) ∧
      VarOK (s.store g) (.ref (.cell c) ep wr) ∧ InstsRoot (.ref (.cell c) ep wr))) :
    ep.inst = [] ∧ ZoneCalm s (z.through ep wr (ep.fresh s.insts)) (.cell c) true := by
  have hr : ∀ i f, (Loc.cell c).root ≠ .field i f := fun _ _ h => by simp [Loc.root] at h
  rcases h with h | ⟨rfl, ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩, -, hin⟩
  · have he := inst_nil_of_root h.2.2.2.2.2.1 hr
    exact ⟨he, zoneCalm_through_nil h.2.2.2.2.1 hr he⟩
  · cases h; exact ⟨inst_nil_of_root hin hr, zoneCalm_clear_through⟩
  · cases h

/-- A borrow that records no instance but its root's, of instance `i`'s state, records `i` alone at
its count (`InstsRoot`), as `checkAccess` asks. -/
theorem insts_root_field {l : Loc} {ep : Access} {wr : Bool} {i : Nat} {f : String}
    (h : InstsRoot (.ref l ep wr)) (hl : l.root = .field i f) :
    ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ j = i := fun j c hm => by
  obtain ⟨hc, f', hf'⟩ := h l ep wr rfl j c hm
  rw [hl] at hf'
  cases hf'
  exact ⟨hc, rfl⟩

/-- Past a shared borrow of instance `i`'s state, which was made in it and is `ShCalm`
(`StatePast`), the walk is calm at its referent: FrozenOK's field clause (an exclusive instance,
decision 7842) or `ShCalm` (a field its `shared` handler does not declare `mut`, decision 8234)
makes the borrow calm since its epoch. -/
theorem zoneCalm_through_field {s : State} {z : Zone} {l : Loc} {ep : Access} {wr : Bool}
    {i : Nat} {f : String} (hE : EpochOK (s.store g) (.ref l ep wr)) (hl : l.root = .field i f)
    (hseen : Excl (s.store g) i →
      ∃ inst, (s.store g).insts[i]? = some inst ∧ inst.entries = ep.seen) :
    ZoneCalm s (z.through ep wr (ep.fresh s.insts)) l true := by
  obtain ⟨hnw, -, hfld⟩ := hE.2.2.2.2.1
  cases wr
  · intro t ht
    obtain ⟨⟨lies, hp⟩, hsh⟩ := hE.2.2.2.2.2.2 l ep i f rfl hl
    obtain ⟨-, rfl⟩ := Zone.through_frozen ht
    have hcalm : Calm s.writes ep.epoch l := by
      rcases hsh with hx | ⟨-, hc⟩
      · exact hfld l ep i f rfl hl ⟨lies, hp⟩ hx (hseen hx)
      · exact hc
    rw [List.any_eq_false]
    intro x hx'
    obtain ⟨h1, h2⟩ := hcalm x hx'
    simp [h1, h2]
  · exact absurd rfl (hnw l ep)

/-- `*…*y` that `derefPlace` reads, of a borrow type `t` with origins `os`, which are alive: the
`k`-hop chain from `y`'s cell is calm (`ChainCalm`) and ends, in a zone calm at its last cell, at
the cell of a local of type `t`, whose value is `ValExt` at `os` and `EpochOK` (or, `y` itself a
writing entry, `k = 0` in the clear zone, its writing borrow of a whole cell, `let r = &mut x`, or
into a payload, `match &mut`, `VarOK`), or
(5c-param) past a parameter's referent (`ext ∈ os`), at a live cell holding a value of type `t`
that is `ExtOK` (a hop to handler state ends no chain: a field's type is no borrow,
`frag_handler`). A hop lands on no binder (`LocRooted`), and each hop is calm since its epoch
(`FrozenOK`), or past a writing whole-cell borrow from the clear zone, so the zone past it is calm
at the next cell. -/
theorem derefs_chain {s : State} {Γ : Ctx} {env : Env} {w : Nat} (hr : Real p C (s.store g) Γ env)
    (hcr : CellRooted p (s.store g) Γ env) (hx : CellsExt p (s.store g) w Γ env)
    (hf : Frag p) {y : String} :
    ∀ (k : Nat) {t : Ty} {os : List Node}, isRefTy t = true →
      derefPlace p Γ (Place.derefs y k) = some (t, os) →
      ∃ cy c z, lookup env y = some (.cell cy) ∧ Γ.alive p os = true ∧ CellChain s cy k c ∧
        ChainCalm s .clear cy k z ∧ ZoneCalm s z (.cell c) true ∧
        ((∃ m, envAt env m = some (.cell c) ∧ Ctx.entTy Γ m = some t ∧
          (∀ cell v, s.cells[c]? = some cell → cell.val = some v →
            ValExt p (s.store g) w Γ env v t os) ∧
          ∀ cell v, s.cells[c]? = some cell → cell.val = some v → EpochOK (s.store g) v ∨
            (z = .clear ∧ ((∃ c' ep, v = .ref (.cell c') ep true) ∨
              ∃ c' x j ep, v = .ref (.payload (.cell c') x j) ep true) ∧
              VarOK (s.store g) v ∧ InstsRoot v)) ∨
         (OuterIn os ∧ ∃ v, LocHolds (s.store g) (.cell c) v ∧ VTy p (s.store g) v t ∧
          ExtOK p (s.store g) w t v))
  | 0, t, os, _, h => by
    simp only [Place.derefs, derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · rename_i hal
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨n, b, -, hn, hb, hl, he⟩ := real_find_at hr hf
        cases b <;> simp only [EntryReal] at he
        rename_i c
        obtain ⟨-, cell, hc, hlive, -⟩ := he
        refine ⟨c, c, .clear, hl, hal, .zero hc hlive, rfl, (fun _ h => nomatch h),
          .inl ⟨n, hb, by rw [Ctx.entTy_of_ent hn]; rfl,
          fun cell v hc hv => hx n r c cell v hn hb hc hv, fun cell v hc hv => ?_⟩⟩
        cases hmu : r.mu
        · exact .inl (hcr.epoch n r c cell v hn hmu (osLive_of_alive hal) hb hc hv)
        · obtain ⟨-, c', ep, -, -, hve⟩ :=
            hcr.mu n r c cell v hn hmu (osLive_of_alive hal) hb hc hv
          refine .inr ⟨rfl, ?_, hcr.muVar n r c cell v hn hmu (osLive_of_alive hal) hb hc hv,
            hcr.muInst n r c cell v hn hmu hb hc hv⟩
          rcases hve with ⟨hve, -⟩ | ⟨x, j, hve⟩
          · exact .inl ⟨c', ep, hve⟩
          · exact .inr ⟨c', x, j, ep, hve⟩
      · contradiction
    · contradiction
  | k + 1, t, os, hT, h => by
    simp only [Place.derefs, derefPlace] at h
    split at h
    · rename_i u os0 hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨cy, c, z, hl, hal, hch, hcc, hzc, hend⟩ := derefs_chain hr hcr hx hf k rfl hq
      -- a hop past a parameter's referent stays on `ExtOK`'s chain
      have hext : ∀ {cell : Cell} {ep : Access} {c' : Nat} {wr : Bool} {v : Value},
          s.cells[c]? = some cell →
          cell.live = true → cell.val = some (.ref (.cell c') ep wr) →
          ZoneCalm s (z.through ep wr (ep.fresh s.insts)) (.cell c') true → ep.inst = [] →
          OuterIn os0 →
          LocHolds (s.store g) (.cell c') v → VTy p (s.store g) v u →
          ExtOK p (s.store g) w u v →
          ∃ cy c z, lookup env y = some (.cell cy) ∧ Γ.alive p (Γ.reach os0) = true ∧
            CellChain s cy (k + 1) c ∧ ChainCalm s .clear cy (k + 1) z ∧
            ZoneCalm s z (.cell c) true ∧
            ((∃ m, envAt env m = some (.cell c) ∧ Ctx.entTy Γ m = some u ∧
              (∀ cell v, s.cells[c]? = some cell → cell.val = some v →
                ValExt p (s.store g) w Γ env v u (Γ.reach os0)) ∧
              ∀ cell v, s.cells[c]? = some cell → cell.val = some v → EpochOK (s.store g) v ∨
                (z = .clear ∧ ((∃ c' ep, v = .ref (.cell c') ep true) ∨
                  ∃ c' x j ep, v = .ref (.payload (.cell c') x j) ep true) ∧
                  VarOK (s.store g) v ∧ InstsRoot v)) ∨
             (OuterIn (Γ.reach os0) ∧ ∃ v, LocHolds (s.store g) (.cell c) v ∧
              VTy p (s.store g) v u ∧ ExtOK p (s.store g) w u v)) :=
        fun {cell ep c' wr v} hc hlive hv hzc' hin hxo hh hvt he => by
          obtain ⟨cell', hc', hlive', hv'⟩ := hh
          exact ⟨cy, c', _, hl, Ctx.alive_reach hal, hch.snoc hc hlive hv hc' hlive',
            chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv hin,
            hzc',
            .inr ⟨hxo.reach, v, ⟨cell', hc', hlive', hv'⟩, hvt, he⟩⟩
      rcases hend with ⟨m, hm, ht, hroot, hepc⟩ | ⟨hxo, v0, ⟨cell, hc, hlive, hv⟩, hvt0, he0⟩
      · obtain ⟨cell, ep, wr, hc, hlive, ⟨m', c', hv, hm', ht', -, hmo, hnmu⟩ |
            ⟨-, -, hn, -, f, -, -, -, -, -, hft⟩ | ⟨c', hv, hxo, -, -, v', hh, hvt', he'⟩ |
            ⟨m'', j, f', -, -, -, hfo, -⟩ | ⟨l', -, hpr⟩⟩ :=
          hop_of_entTy hr hcr ht hm hal hroot
        · obtain ⟨o, cell', hc', hlive', -⟩ := cellReal_of_entTy hr ht' hm'
          obtain ⟨hin, hzc'⟩ := hopCalm_alt (hepc cell _ hc hv)
          exact ⟨cy, c', _, hl, Ctx.alive_reach hal, hch.snoc hc hlive hv hc' hlive',
            chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv hin, hzc',
            .inl ⟨m', hm', ht', rooted_next hcr hx hm' ht' hmo,
              fun cell v hc hv => .inl (epoch_next hcr hm' ht' hT hmo hal hnmu cell v hc hv)⟩⟩
        · rw [fieldTy_noRef hf hft.1] at hT; cases hT
        · obtain ⟨hin, hzc'⟩ := hopCalm_alt (hepc cell _ hc hv)
          exact hext hc hlive hv hzc' hin hxo hh hvt' he'
        · rw [fieldOf_noRef hf hfo] at hT; cases hT
        · rcases hpr with hpr | hop | hfp | ⟨-, -, hpu, -⟩
          · obtain ⟨m0, c0, x0, j0, en0, -, -, -, -, -, ⟨ed, vd, hed, hvd, -, hju⟩, -⟩ := hpr
            rw [isRefTy_of_payloadW2 (payTy_W2 hf hed hvd hju)] at hT; cases hT
          · rw [isRefTy_of_payloadW2 hop.1.2.2.2.1] at hT; cases hT
          · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, ⟨ed, vd, hed, hvd, -, hju⟩, -⟩ :=
              hfp
            rw [isRefTy_of_payloadW2 (payTy_W2 hf hed hvd hju)] at hT; cases hT
          · rw [isRefTy_of_payloadW2 hpu] at hT; cases hT
      · obtain ⟨l0, ep, wr, rfl⟩ := ref_of_vty_isRefTy rfl hvt0
        rcases extR_ref he0 with ⟨c', rfl, -, -, -, -, hfz, hin, v', hh, hvt', he'⟩ |
          ⟨-, -, -, rfl, -, -, hpu, -⟩
        · exact hext hc hlive hv
            (zoneCalm_through_nil hfz (fun _ _ h => by simp [Loc.root] at h) hin) hin hxo hh hvt' he'
        · rw [isRefTy_of_payloadW2 hpu] at hT; cases hT
    · contradiction

/-- A local whose entry is no borrow local has no borrow type (`CellRooted.refTy`). -/
theorem noRef_of_ent {σ : Store} {Γ : Ctx} {env : Env} (hcr : CellRooted p σ Γ env) {n : Nat}
    {e : Entry} {t : Ty} (hn : Γ.ent n = some e) (hty : Entry.ty? e = some t)
    (hne : ∀ r, e ≠ .ref r) : isRefTy t = false := by
  cases h : isRefTy t
  · rfl
  · obtain ⟨r, rfl⟩ := hcr.refTy n e t hn hty h
    exact absurd rfl (hne r)

/-- No local is of type `&mut _`: a borrow type is a borrow local's (`CellRooted.refTy`), whose
type is `&u` (`EntryReal`: a writing entry records the shared type, decision 8120). -/
theorem isMutRef_of_entTy {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (hcr : CellRooted p σ Γ env) {m : Nat} {u : Ty} (ht : Ctx.entTy Γ m = some u) :
    isMutRef u = false := by
  cases hmu : isMutRef u
  · rfl
  · obtain ⟨e, he, hty⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨r, rfl⟩ := hcr.refTy m e u he hty (by cases u <;> simp_all [isMutRef, isRefTy])
    simp only [Entry.ty?, Option.some.injEq] at hty; subst hty
    obtain ⟨b, -, her⟩ := real_ent hr he
    cases b <;> simp only [EntryReal] at her
    obtain ⟨⟨u', hu'⟩, -⟩ := her
    rw [hu'] at hmu; cases hmu

/-- A cell holding values of a type that is no borrow holds no writing borrow. -/
theorem noWr_of_cell_noRef {σ : Store} {c : Nat} {cell : Cell} {t : Ty}
    (hc : σ.cells[c]? = some cell) (hvty : ∀ v, cell.val = some v → VTyC p σ v t)
    (ht : isRefTy t = false) : ∀ v, LocHolds σ (.cell c) v → NoWr v := by
  rintro v ⟨cell', hc', -, hv⟩ l ep rfl
  rw [hc] at hc'; cases hc'
  have := hvty _ hv
  cases t <;> simp_all [VTyC, VTy, isRefTy]

/-- `&self.f`'s borrow records instance `i` alone, at its clause-entry count (`InstsRoot`;
`Insts.one` names none past `noInst`). -/
theorem instsRoot_self {s : State} {i : Nat} {f : String} {inst : Inst} {t : Nat} {lies : Lies}
    {fin : Bool} {via : Nat} (hi : s.insts[i]? = some inst) :
    InstsRoot (.ref (.field i f) ⟨t, .state lies,
      (Insts.one (instId i)).map fun j => (j, entriesAt s j), inst.entries, fin, via⟩ false) := by
  intro l ep wr h j c hm
  cases h
  simp only [Insts.one] at hm
  split at hm
  · simp at hm
  · rename_i hne
    have hii : instId i = i := by
      unfold instId at hne ⊢
      split <;> simp_all
    simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    rw [hii]
    exact ⟨by simp [entriesAt, hi], f, rfl⟩

/-- `&mut x` that a borrow chain's place walk takes (decision 8120): as `wp_borrow_cells`, a writing
borrow, with a fresh tag (restated for per-borrow tags, per-borrow-tags.md). -/
theorem wp_borrowMut_cells {s : State} {env : Env} {ln : Nat} {x : String} {c k c' : Nat}
    {z' : Zone} {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c k c') (hz : ChainCalm s .clear c k z')
    (hend : ZoneCalm s z' (.cell c') true)
    (h : Q (.ret (.ref (.cell c') { zoneAccess s z' (.cell c') with via := s.parent.length + 1 }
      true)) { s with parent := s.parent ++ [z'.via] }) :
    WP (eval (.borrowMut ln (Place.derefs x k)) env) s Q := by
  simp only [eval]
  rw [wp_bind]
  refine wp_place_derefs hx k ?_
  rw [wp_bind]
  refine wp_walkTo_cells hch hz hend ?_
  simp only [epochOf, Loc.root, naFresh]
  rw [wp_bind, wp_bind, wp_get, wp_bind, wp_pure, wp_bind, wp_modifyGet, wp_pure, wp_pure]
  exact h

/-! ## Copies of structs with fields (F1) -/

private theorem state_objs_nil (s : State) : ({ s with objs := s.objs ++ [] } : State) = s := by
  cases s; simp

/-- `copyV` of a value it copies as itself and that holds no object. -/
private theorem wp_copyV_self {s : State} {Q : Value → State → Prop} {v : Value} {t : Ty}
    (hc : copyV v = pure v) (hvo : valObjs v = []) (hv : ∀ σ' : Store, DataVTy p σ' v t)
    (h : ∀ v' (new : List Obj),
      (∀ σ' : Store, (∀ (o : Nat) (ob : Obj), (s.objs ++ new)[o]? = some ob →
        ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty) → DataVTy p σ' v' t) →
      (∀ o, (valObjs v').count o =
        if s.objs.length ≤ o ∧ o < s.objs.length + new.length then 1 else 0) →
      (∀ ob ∈ new, ob.destroyed = false) →
      Q v' { s with objs := s.objs ++ new }) :
    WP (copyV v) s Q := by
  rw [hc, wp_pure]
  have := h v [] (fun σ' _ => hv σ')
    (fun o => by
      simp only [hvo, List.count_nil, List.length_nil, Nat.add_zero]; split <;> omega)
    (by simp)
  rwa [state_objs_nil] at this

mutual
/-- `copyV` of a field's value (`DataVTy`): a copy of the same type, in fresh objects appended to
the store, one per struct level, none destroyed; the objects the copy holds are exactly the fresh
ones. -/
theorem wp_copyV_data : ∀ {σ : Store} {s : State} {Q : Value → State → Prop} {v : Value} {t : Ty},
    DataVTy p σ v t →
    (∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob →
      ∃ ob' : Obj, s.objs[o]? = some ob' ∧ ob'.ty = ob.ty) →
    (∀ v' (new : List Obj),
      (∀ σ' : Store, (∀ (o : Nat) (ob : Obj), (s.objs ++ new)[o]? = some ob →
        ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty) → DataVTy p σ' v' t) →
      (∀ o, (valObjs v').count o =
        if s.objs.length ≤ o ∧ o < s.objs.length + new.length then 1 else 0) →
      (∀ ob ∈ new, ob.destroyed = false) →
      Q v' { s with objs := s.objs ++ new }) →
    WP (copyV v) s Q
  | _, s, _, .obj o, t, hv, hσ, h => by
    cases t <;> simp only [DataVTy] at hv
    obtain ⟨ob, hob, rfl⟩ := hv
    obtain ⟨ob', hob', hty⟩ := hσ o ob hob
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob'' hob'' => ?_
    rw [hob'] at hob''; cases hob''
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_pure]
    refine h _ [⟨ob'.ty, false, false, none⟩] (fun σ' hσ' => ?_) (fun o' => ?_) (by simp)
    · obtain ⟨ob2, h2, h2t⟩ := hσ' s.objs.length ⟨ob'.ty, false, false, none⟩ (by simp)
      simp only [DataVTy]
      exact ⟨ob2, h2, by rw [h2t, hty]⟩
    · simp only [valObjs, List.count_cons, List.count_nil, List.length_singleton, beq_iff_eq]
      split <;> split <;> omega
  | _, s, _, .fobj o fs, t, hv, hσ, h => by
    cases t <;> simp only [DataVTy] at hv
    obtain ⟨ob, sd, hob, rfl, hsd, hdr, hfs⟩ := hv
    obtain ⟨ob', hob', hty⟩ := hσ o ob hob
    simp only [copyV]
    rw [wp_bind]
    refine wp_objAt o fun ob'' hob'' => ?_
    rw [hob'] at hob''; cases hob''
    rw [wp_bind]
    refine wp_newObj _ ?_
    rw [wp_bind]
    refine wp_copyPs_data hfs (fun o1 ob1 h1 => ?_) fun fs' new hft hcnt hnew => ?_
    · obtain ⟨ob2, h2, h2t⟩ := hσ o1 ob1 h1
      exact ⟨ob2, by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2, h2t⟩
    rw [wp_pure]
    have e : ({ { s with objs := s.objs ++ [(⟨ob'.ty, false, false, none⟩ : Obj)] } with
        objs := (s.objs ++ [(⟨ob'.ty, false, false, none⟩ : Obj)]) ++ new } : State) =
        { s with objs := s.objs ++ ((⟨ob'.ty, false, false, none⟩ : Obj) :: new) } := by simp
    simp only at hft hcnt
    rw [e]
    refine h _ _ (fun σ' hσ' => ?_) (fun o' => ?_) ?_
    · obtain ⟨ob2, h2, h2t⟩ := hσ' s.objs.length ⟨ob'.ty, false, false, none⟩ (by simp)
      simp only [DataVTy]
      exact ⟨ob2, sd, h2, by rw [h2t, hty], hsd, hdr,
        hft σ' fun o1 ob1 h1 => hσ' o1 ob1 (by simpa using h1)⟩
    · have := hcnt o'
      simp only [List.length_append, List.length_singleton] at this
      simp only [valObjs, List.count_cons, this, List.length_cons, beq_iff_eq]
      split <;> split <;> split <;> omega
    · intro ob1 h1
      rcases List.mem_cons.mp h1 with rfl | h1
      · rfl
      · exact hnew ob1 h1
  | _, s, _, .enum ty x ps, t, hv, _, h => by
    have hv0 := hv
    cases t <;> simp only [DataVTy] at hv
    obtain ⟨-, -, -, en, vd, -, -, -, hpl⟩ := hv
    rw [copyV_enum_flat (flatPs_of_payVTy hpl), wp_pure]
    have := h (.enum ty x ps) [] (fun σ' _ => by simpa only [DataVTy] using hv0)
      (fun o => by simp only [valObjs, List.count_nil, List.length_nil, Nat.add_zero]; split <;> omega)
      (by simp)
    rwa [state_objs_nil] at this
  | _, _, _, .unit, t, hv, _, h =>
    wp_copyV_self (by simp [copyV]) rfl (fun _ => by cases t <;> simp [DataVTy] at hv ⊢) h
  | _, _, _, .int _, t, hv, _, h =>
    wp_copyV_self (by simp [copyV]) rfl (fun _ => by cases t <;> simp [DataVTy] at hv ⊢) h
  | _, _, _, .bool _, t, hv, _, h =>
    wp_copyV_self (by simp [copyV]) rfl (fun _ => by cases t <;> simp [DataVTy] at hv ⊢) h
  | _, _, _, .str _, t, hv, _, h =>
    wp_copyV_self (by simp [copyV]) rfl (fun _ => by cases t <;> simp [DataVTy] at hv ⊢) h
  | _, _, _, .ref .., t, hv, _, _ | _, _, _, .cont _, t, hv, _, _ | _, _, _, .queue _, t, hv, _, _
  | _, _, _, .box _, t, hv, _, _ | _, _, _, .gen .., t, hv, _, _ => by
    cases t <;> simp [DataVTy] at hv

/-- `copyPs` of a struct's field slots (`FieldsVTy`), as `wp_copyV_data`. -/
theorem wp_copyPs_data : ∀ {σ : Store} {s : State} {Q : List (Option Value) → State → Prop}
    {fs : List (Option Value)} {ts : List Ty}, FieldsVTy p σ fs ts →
    (∀ (o : Nat) (ob : Obj), σ.objs[o]? = some ob →
      ∃ ob' : Obj, s.objs[o]? = some ob' ∧ ob'.ty = ob.ty) →
    (∀ fs' (new : List Obj),
      (∀ σ' : Store, (∀ (o : Nat) (ob : Obj), (s.objs ++ new)[o]? = some ob →
        ∃ ob' : Obj, σ'.objs[o]? = some ob' ∧ ob'.ty = ob.ty) → FieldsVTy p σ' fs' ts) →
      (∀ o, (slotObjs fs').count o =
        if s.objs.length ≤ o ∧ o < s.objs.length + new.length then 1 else 0) →
      (∀ ob ∈ new, ob.destroyed = false) →
      Q fs' { s with objs := s.objs ++ new }) →
    WP (copyPs fs) s Q
  | _, s, _, [], ts, hf, _, h => by
    simp only [copyPs]
    rw [wp_pure]
    have := h [] [] (fun σ' _ => by cases ts <;> simp [FieldsVTy] at hf ⊢)
      (fun o => by simp only [slotObjs, List.count_nil, List.length_nil, Nat.add_zero]; split <;> omega)
      (by simp)
    rwa [state_objs_nil] at this
  | _, _, _, none :: _, ts, hf, _, _ => by cases ts <;> simp [FieldsVTy] at hf
  | _, s, _, some v :: fs, ts, hf, hσ, h => by
    cases ts with
    | nil => simp [FieldsVTy] at hf
    | cons t ts =>
      simp only [FieldsVTy] at hf
      obtain ⟨hv, hfs⟩ := hf
      simp only [copyPs]
      rw [wp_bind]
      refine wp_copyV_data hv hσ fun v' new1 hvt1 hc1 hn1 => ?_
      rw [wp_bind]
      refine wp_copyPs_data hfs (fun o ob h1 => ?_) fun fs' new2 hft2 hc2 hn2 => ?_
      · obtain ⟨ob', h', ht'⟩ := hσ o ob h1
        exact ⟨ob', by
          show (s.objs ++ new1)[o]? = some ob'
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h', ht'⟩
      rw [wp_pure]
      have e : ({ { s with objs := s.objs ++ new1 } with objs := (s.objs ++ new1) ++ new2 } : State) =
          { s with objs := s.objs ++ (new1 ++ new2) } := by simp
      simp only at hft2 hc2
      rw [e]
      refine h _ _ (fun σ' hσ' => ?_) (fun o => ?_) ?_
      · simp only [FieldsVTy]
        exact ⟨hvt1 σ' fun o ob h1 => hσ' o ob (by
            rw [← List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
            exact h1),
          hft2 σ' fun o ob h1 => hσ' o ob (by simpa [List.append_assoc] using h1)⟩
      · have h1 := hc1 o
        have h2 := hc2 o
        simp only [List.length_append] at h2
        simp only [slotObjs, List.count_append, h1, h2, List.length_append]
        split <;> split <;> split <;> omega
      · intro ob hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hn1 ob hm
        · exact hn2 ob hm
end

/-- A struct value is a field value at its type: `VTy`'s struct arms are `DataVTy`'s. -/
theorem dataVTy_of_vty_struct {σ : Store} {v : Value} {n : String} (h : VTy p σ v (.struct n)) :
    DataVTy p σ v (.struct n) := by
  cases v <;> simp only [VTy, DataVTy] at h ⊢ <;> exact h

theorem vty_of_dataVTy_struct {σ : Store} {v : Value} {n : String}
    (h : DataVTy p σ v (.struct n)) : VTy p σ v (.struct n) := by
  cases v <;> simp only [VTy, DataVTy] at h ⊢ <;> exact h

/-- As `storeAgree_objs_append`, with a list of fresh objects appended. -/
theorem storeAgree_objs_appendL {S : Nat → Prop} (cells : List Cell) (objs : List Obj)
    (insts : List Inst) (pairs : Ghost) (conts : List Cont) {writes : List Loc}
    {acts acts' : List Act} {par par' wv wv' : List Nat} (new : List Obj) :
    StoreAgree S ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩
      ⟨cells, objs ++ new, insts, pairs, conts, writes, acts', par', wv'⟩ := by
  refine ⟨fun _ _ => rfl, ⟨fun o ob h => ⟨ob, ?_, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩,
    InstsLe.refl _,
    fun _ cell h => ⟨cell, h, .inl rfl⟩, fun o ob h => ⟨ob, ?_, id, id⟩, rfl,
    fun _ _ _ h _ _ => h, fun _ cell _ h _ => ⟨cell, h, rfl⟩, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
    WritesOff.refl _ _⟩
  · simp only at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · simp only at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

/-- As `objInv_fresh`, with fresh objects `new`, none destroyed, appended. -/
theorem objInv_freshL {s s' : State} (h : ObjInv s) {new : List Obj}
    (hobjs : s'.objs = s.objs ++ new) (hnew : ∀ ob ∈ new, ob.destroyed = false)
    (hc : ∀ o, (heldObjs s').count o ≤ (heldObjs s).count o +
      if s.objs.length ≤ o ∧ o < s.objs.length + new.length then 1 else 0) : ObjInv s' := by
  refine ⟨List.nodup_iff_count.mpr fun o => ?_, fun o ho => ?_⟩
  · have := hc o
    have h0 := List.nodup_iff_count.mp h.1 o
    split at this
    · have := count_lt_len h o (by omega); omega
    · omega
  · rw [hobjs]
    have h1 : 0 < (heldObjs s').count o := List.count_pos_iff.mpr ho
    have := hc o
    by_cases hlt : o < s.objs.length
    · simp only [show ¬(s.objs.length ≤ o ∧ o < s.objs.length + new.length) from by omega,
        ↓reduceIte, Nat.add_zero] at this
      obtain ⟨ob, h2, h3⟩ := h.2 o (List.count_pos_iff.mp (by omega))
      exact ⟨ob, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1]; exact h2, h3⟩
    · split at this
      · refine ⟨new[o - s.objs.length]'(by omega), ?_, hnew _ (List.getElem_mem _)⟩
        rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem]
      · have := count_lt_len h o (by omega); omega

/-- A step that appends fresh objects `new`, none destroyed, and returns a value of a type that is
no borrow holding exactly those objects (a copy of a struct with fields, `wp_copyV_data`). -/
theorem post_ret_fresh {s s' : State} {v : Value} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node}
    {ab : Bool} {w n : Nat} {new : List Obj} (hwf : WfState p C s) (_hmo : modeObjs s.mode = [])
    (hp : s'.prog = s.prog) (hc : s'.cells = s.cells) (ho : s'.objs = s.objs ++ new)
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) (hk : s'.k = s.k)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnl : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hvt : VTy p (s'.store g) v T) (hnr : isRefTy T = false)
    (hcnt : ∀ o, (valObjs v).count o =
      if s.objs.length ≤ o ∧ o < s.objs.length + new.length then 1 else 0)
    (hnew : ∀ ob ∈ new, ob.destroyed = false)
    (hkty : KTy p C (s.store g) Γ env T os ab w n s.k)
    (hwr : s'.writes = s.writes := by rfl) (hfz : s'.frozen = s.frozen := by rfl)
    (hna : s'.noalias = s.noalias := by rfl) (hac : s'.acts = s.acts := by rfl)
    (hpa : s'.parent = s.parent := by rfl) (hwv : s'.writeVia = s.writeVia := by rfl) :
    Post p C (.ret v) s' := by
  have hag : StoreAgree (fun _ => True) (s.store g) (s'.store g) := by
    simp only [State.store, hc, ho, hi, hn, hwr, hac, hpa, hwv]
    exact storeAgree_objs_appendL _ _ _ _ _ _
  refine ⟨hp ▸ hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, env, T, os, ab, w, n,
    realW_mono (hag.weaken fun _ _ => trivial) (SelfKeep.of_insts hi) (FldAll.of_insts hi).ref
      hreal,
    henv, by rw [show s'.cells = s.cells from hc]; exact hw,
    by rw [show s'.insts = s.insts from hi]; exact hnl, hk ▸ hfb, ValW.of_vty hvt hnr,
    hk ▸ kty_mono_keep ((hag.weaken fun _ _ => trivial).e0 hi) (InstKeep.of_insts hi)
      (PendFz.of_same hc hwr) hkty⟩,
    objInv_freshL (s' := { s' with mode := .ret v }) hwf.objects ho hnew fun o => ?_,
    inv_ret hi hk rfl (Kept.of_eq hc hn hp fun o ob h => ⟨ob, by
      rw [show s'.objs = s.objs ++ new from ho,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, rfl⟩) hwf.scope,
    hfz.trans hwf.frozen, hna.trans hwf.noalias, hwf.acts.mono hac (NaKeep.of_insts hi hp),
    hwf.nabnd.same hk (NaFw.of_eq hi hc hn) hac,
    hwf.pend.notEval hk hn fun _ _ h => nomatch h⟩
  simp only [heldObjs, modeObjs, hc, hk, hn, hi, List.count_append, hcnt]
  split <;> omega

/-- The copy of a bitcopy struct with fields `copyV` makes, read at `lc` through tag `via` (a read's
access note): fresh objects, a value of the struct's type, returned (`post_ret_fresh`). -/
theorem wp_copyV_fobj_post {s : State} {o : Nat} {fs : List (Option Value)} {nm : String}
    {lc : Loc} {via l : Nat} {Γ : Ctx} {env : Env} {os : List Node} {ab : Bool} {w n : Nat}
    {Q : Value → State → Prop} (hwf : WfState p C s) (hmo : modeObjs s.mode = [])
    (hvt : VTy p (s.store g) (.fobj o fs) (.struct nm)) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnl : n ≤ s.insts.length)
    (hfb : FinOK Γ env n s.k) (hkty : KTy p C (s.store g) Γ env (.struct nm) os ab w n s.k)
    (hQ : ∀ v s', Post p C (.ret v) s' → Q v s') :
    WP (copyV (.fobj o fs)) (naNote { s with line := l } lc via false) Q := by
  refine wp_copyV_data (σ := s.store g) (dataVTy_of_vty_struct hvt)
    (fun o ob h => ⟨ob, by rw [naNote_objs]; exact h, rfl⟩) fun v' new hvt' hcnt hnew => hQ _ _ ?_
  rw [naNote_objs]
  refine post_naNote_read_objs (post_ret_fresh (s := s) hwf hmo rfl rfl rfl rfl rfl rfl hreal henv
    hw hnl hfb (vty_of_dataVTy_struct (hvt' _ fun o ob h => ⟨ob, by rwa [naNote_objs] at h, rfl⟩))
    rfl (fun o => by rw [hcnt o, naNote_objs]) hnew hkty)

/-- `wp_readDeref_copy` of a struct with fields (F1), bitcopy: its copy, `wp_copyV_data`'s. -/
theorem wp_readDeref_copy_fobj {s : State} {env : Env} {ln : Nat} {x : String} {c k c' : Nat}
    {z' : Zone} {cell : Cell} {o : Nat} {fs : List (Option Value)} {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c (k + 1) c')
    (hz : ChainCalm s .clear c (k + 1) z') (hend : ZoneCalm s z' (.cell c') true)
    (hc : s.cells[c']? = some cell) (hv : cell.val = some (.fobj o fs))
    (hbit : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = true)
    (hcopy : ∀ Q' : Value → State → Prop, (∀ v s', Q (.ret v) s' → Q' v s') →
      WP (copyV (.fobj o fs)) (naNote s (.cell c') z'.via false) Q') :
    WP (eval (.read ln (Place.derefs x (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hx ?_
  rw [wp_bind]
  unfold readLoc
  rw [wp_bind]
  refine wp_walkTo_cells hch hz hend ?_
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_cellAt c' fun cell' hc' => ?_
  rw [hc] at hc'; cases hc'
  rw [wp_pure]
  simp only [hv, copyable]
  rw [wp_bind, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob hob => ?_
  rw [wp_pure]
  simp only [hbit ob hob, ite_true, naAccess]
  rw [wp_bind, wp_modify]
  exact hcopy _ fun v s' h => by rw [wp_pure]; exact h

/-- `wp_readDeref_field` of a struct with fields (F1), bitcopy: its copy, `wp_copyV_data`'s. -/
theorem wp_readDeref_field_fobj {s : State} {env : Env} {ln : Nat} {x : String} {c k c' i : Nat}
    {f : String} {ep : Access} {wr : Bool} {z' : Zone} {cell : Cell} {inst : Inst}
    {hd : HandlerDecl} {caps : List Nat} {o : Nat} {fs : List (Option Value)}
    {Q : Mode → State → Prop}
    (hx : lookup env x = some (.cell c)) (hch : CellChain s c k c')
    (hz : ChainCalm s .clear c k z') (hzc : ZoneCalm s z' (.cell c') false)
    (hc : s.cells[c']? = some cell) (hl : cell.live = true)
    (hrv : cell.val = some (.ref (.field i f) ep wr)) (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user hd caps) (hs : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen)
    (hins : ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ j = i)
    (hend : ZoneCalm s (z'.through ep wr (ep.fresh s.insts)) (.field i f) true)
    (ha : inst.active = true)
    (hany : inst.fields.any (·.1 == f) = true) (hv : FieldAt inst f = some (.fobj o fs))
    (hbit : ∀ ob, s.objs[o]? = some ob → bitcopy s.prog ob.ty = true)
    (hcopy : ∀ Q' : Value → State → Prop, (∀ v s', Q (.ret v) s' → Q' v s') →
      WP (copyV (.fobj o fs)) (naNote s (.field i f) ep.via false) Q') :
    WP (eval (.read ln (Place.derefs x (k + 1))) env) s Q := by
  simp only [Place.derefs, eval]
  rw [wp_bind]
  refine wp_place_derefs (k := k + 1) hx ?_
  rw [wp_bind]
  unfold readLoc walkTo
  rw [wp_bind, wp_bind]
  refine wp_walk_cells_then hch hz (wp_walk_field1 hc hl hzc hrv hi hk hs hins ha hany ?_)
  rw [wp_bind]
  refine wp_frozenAt (zoneCalm_pastHandle hend) ?_
  rw [wp_pure]
  simp only [slotVal]
  rw [wp_bind, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_pure]
  have hv' : ((inst.fields.find? (·.1 == f)).bind (·.2)) = some (.fobj o fs) := hv
  simp only [hv', copyable]
  rw [wp_bind, wp_bind, wp_get, wp_bind]
  refine wp_objAt o fun ob hob => ?_
  rw [wp_pure]
  simp only [hbit ob hob, ite_true, naAccess, Zone.pastHandle_through_via]
  rw [wp_bind, wp_modify]
  exact hcopy _ fun v s' h => by rw [wp_pure]; exact h

/-! ## The steps -/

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

omit habok hcap in
/-- A value that is no object, returned in the context the check started in. -/
theorem post_ret_same {v : Value} {T : Ty} {os : List Node} (hT : T ≠ .never)
    (hctx : o.ctx = Γ) (hty : o.ty = T) (hos : o.os = os) (hab : o.ab = false)
    (hv : ValW p (s.store g) Γ env w v T os) (hvo : valObjs v = []) :
    Post p C (.ret v) { s with line := l } := by
  subst hctx hty hos
  have hle' := hle hT
  exact post_ret_plain hwf hmo rfl rfl rfl rfl rfl rfl (realW_le hle' hreal) henv hw hnI
    (FinOK.le hle' hfb) (hv.pw (Ctx.Pw.weaker_of_le hle') (realW_le hle' hreal)) hvo
    (hab ▸ hkty)

omit habok hcap in
theorem eval_readRef {ln : Nat} {x : String} {r : RefE} (hfind : Γ.find x = some (.ref r))
    (hchk : chk p C Γ (.read ln (.var x)) = some o) :
    WP (eval (.read ln (.var x)) env) { s with line := l } (Post p C) := by
  simp only [chk, hfind] at hchk
  split at hchk
  · cases hchk
    rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨n, b, -, hn, hb, hl, he⟩ := real_find_at hreal.real hfind
    cases b <;> simp only [EntryReal] at he
    rename_i c
    obtain ⟨hrt, cell, hc, hlive, hsome, hvty, -⟩ := he
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsome rfl)
    obtain ⟨u, hu⟩ := hrt
    have hvt : VTy p (s.store g) v r.ty := vty_of_vtyC (hvty v hv) (by rw [hu]; rfl)
    have hmu : r.mu = false := by simpa using hok.1
    have hvw : ValW p (s.store g) Γ env w v r.ty r.os :=
      ValW.mk' hvt (hreal.ext n r c cell v hn hb hc hv)
        (fun hol => hreal.rooted.epoch n r c cell v hn hmu hol hb hc hv) hreal (by rw [hu]; rfl)
    -- a shared borrow local's borrow, its origins alive, is no writing one: its copy is itself
    have hnw : NoWr v :=
      (hreal.rooted.epoch n r c cell v hn hmu (osLive_of_alive hok.2) hb hc hv).2.2.2.2.1.1
    obtain ⟨lc, ep, wr, rfl⟩ : ∃ lc ep wr, v = .ref lc ep wr := by
      rw [hu] at hvt; cases v <;> simp_all [VTy]
    simp only [eval, readVar, hl]
    rw [wp_bind]
    refine wp_readLoc_cells (CellChain.zero hc hlive) rfl (fun _ h => nomatch h) hc hv
      (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ => ?_)
      (fun _ _ h => by cases h)
    rw [copyRes_noWr hnw, wp_pure]
    exact post_naNote_read (post_ret_same hwf hmo hreal henv hw hnI hfb hle hkty (by rw [hu]; simp)
      rfl rfl rfl rfl
      hvw rfl)
  · contradiction

omit habok hcap in
theorem eval_borrow {ln : Nat} {x : String} (hchk : chk p C Γ (.borrow ln (.var x)) = some o) :
    WP (eval (.borrow ln (.var x)) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i t os hbp
    cases hchk
    obtain ⟨m, c, cell, hl, hm, hc, hlive, ht, hnc, hmo', hnmu, hnw⟩ : ∃ m c cell,
        lookup env x = some (.cell c) ∧
        envAt env m = some (.cell c) ∧ (s.store g).cells[c]? = some cell ∧ cell.live = true ∧
        Ctx.entTy Γ m = some t ∧ isCont t = false ∧ Node.loc m ∈ os ∧
        (∀ r, Γ.ent m = some (.ref r) → r.mu = false) ∧
        ∀ v, LocHolds (s.store g) (.cell c) v → NoWr v := by
      simp only [borrowPlace] at hbp
      split at hbp
      · rename_i n t0 o0 hlv hf
        split at hbp
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq] at hbp
          obtain ⟨rfl, rfl⟩ := hbp
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          obtain ⟨n', b, hlv', hn, hb, hl, he⟩ := real_find_at hreal.real hf
          rw [hlv] at hlv'; cases hlv'
          cases b <;> simp only [EntryReal] at he
          obtain ⟨cell, hc, hlive, -, hvty, -⟩ := he
          exact ⟨n, _, cell, hl, hb, hc, hlive, by rw [Ctx.entTy_of_ent hn]; rfl, hok.1,
            List.mem_singleton_self _, fun _ h => (by rw [hn] at h; cases h),
            noWr_of_cell_noRef hc hvty (noRef_of_ent hreal.rooted hn rfl fun _ h => by cases h)⟩
        · contradiction
      · rename_i n t0 hlv hf
        split at hbp
        · contradiction
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq] at hbp
          obtain ⟨rfl, rfl⟩ := hbp
          obtain ⟨n', b, hlv', hn, hb, hl, he⟩ := real_find_at hreal.real hf
          rw [hlv] at hlv'; cases hlv'
          cases b <;> simp only [EntryReal] at he
          obtain ⟨cell, hc, hlive, -, hvty, -⟩ := he
          exact ⟨n, _, cell, hl, hb, hc, hlive, by rw [Ctx.entTy_of_ent hn]; rfl,
            by simpa using hok, List.mem_singleton_self _, fun _ h => (by rw [hn] at h; cases h),
            noWr_of_cell_noRef hc hvty (noRef_of_ent hreal.rooted hn rfl fun _ h => by cases h)⟩
      · rename_i n r hlv hf
        split at hbp
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq] at hbp
          obtain ⟨rfl, rfl⟩ := hbp
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
          obtain ⟨n', b, hlv', hn, hb, hl, he⟩ := real_find_at hreal.real hf
          rw [hlv] at hlv'; cases hlv'
          cases b <;> simp only [EntryReal] at he
          obtain ⟨hrt, cell, hc, hlive, -⟩ := he
          refine ⟨n, _, cell, hl, hb, hc, hlive, by rw [Ctx.entTy_of_ent hn]; rfl,
            by obtain ⟨u, hu⟩ := hrt; simp [hu, isCont], List.mem_cons_self,
            fun _ h => (by rw [hn] at h; cases h; exact hok.1), ?_⟩
          rintro v ⟨cell', hc', -, hv'⟩
          exact (hreal.rooted.epoch n r _ cell' v hn hok.1 (osLive_of_alive hok.2) hb hc'
            hv').2.2.2.2.1.1
        · contradiction
      · contradiction
    have hvw : ValW p (s.store g) Γ env w (.ref (.cell c) { zoneAccess s .clear (.cell c) with via := s.parent.length + 1 } false)
        (.ref t) os :=
      ValW.mk' (List.getElem?_eq_some_iff.mp hc).1
        (fun l' ep u _ hv hu _ => by
          cases hv; cases hu
          exact .inl (.inl ⟨m, c, hmo', hm, rfl, ht, hnc, hnmu⟩))
        (fun _ => epochOK_cell (by simp [zoneAccess, zonePast, Zone.clear, Loc.root])
          ⟨fun _ _ h => (by cases h), fun _ _ h _ _ => by
            cases h
            exact ⟨fun w' hw' => by
              simp [writesAfter, State.store, zoneAccess, zonePast, Zone.clear] at hw', hnw⟩,
            fun _ _ _ _ h hr => by cases h; simp [Loc.root] at hr⟩) hreal rfl
    exact wp_borrow_cells (k := 0) hl (CellChain.zero hc hlive) rfl (fun _ h => nomatch h)
      ((Post_parent (s := { s with line := l })).mpr
        (post_ret_same hwf hmo hreal henv hw hnI hfb hle hkty (by simp) rfl rfl rfl rfl hvw rfl))
  · contradiction

omit habok hcap in
/-- `&mut x` (decision 8120) of an owned local of a scalar type: a writing borrow of `x`'s whole
cell, rooted at `x` (`[.loc n]`), recording no instance (`MutW`). -/
theorem eval_borrowMut {ln : Nat} {x : String}
    (hchk : chk p C Γ (.borrowMut ln (.var x)) = some o) :
    WP (eval (.borrowMut ln (.var x)) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i n t hlv hf
    split at hchk
    · rename_i hpw
      obtain ⟨Γ', hk, rfl⟩ := Option.map_eq_some_iff.mp hchk
      obtain ⟨n', b, hlv', hn, hb, hl, he⟩ := real_find_at hreal.real hf
      rw [hlv] at hlv'; cases hlv'
      cases b <;> simp only [EntryReal] at he
      rename_i c
      obtain ⟨cell, hc, hlive, -⟩ := he
      have hnc : isCont t = false := by cases t <;> simp_all [payloadW2, isCont]
      have hroot : RootIn (s.store g) (.cell c) := (List.getElem?_eq_some_iff.mp hc).1
      have hvx : ValExt p (s.store g) w Γ env
          (.ref (.cell c) { zoneAccess s .clear (.cell c) with via := s.parent.length + 1 } true) (.ref t) [.loc n] :=
        fun l' ep u _ hv hu _ => by
          cases hv; cases hu
          exact .inl (.inl ⟨n, c, List.mem_singleton_self _, hb, rfl,
            by rw [Ctx.entTy_of_ent hn]; rfl, hnc, fun _ h => (by rw [hn] at h; cases h)⟩)
      have hin : InstsRoot (.ref (.cell c) { zoneAccess s .clear (.cell c) with via := s.parent.length + 1 } true) :=
        fun _ _ _ h j c' hm => by
          cases h; simp [zoneAccess, zonePast, Zone.clear, Loc.root] at hm
      have hvw : ValW p (s.store g) Γ env w (.ref (.cell c) { zoneAccess s .clear (.cell c) with via := s.parent.length + 1 } true)
          (.refMut t) [.loc n] :=
        ValW.mkMut hroot (fun _ _ _ _ _ hu _ => by cases hu) (fun _ h => by cases h) hreal
          fun u hu => by
            cases hu
            exact ⟨hroot, refReal_of_rooted hreal.real hreal.rooted hvx fun _ =>
                ⟨fun _ _ _ _ h _ => (by cases h), VarOK.of_not fun _ _ _ _ _ h => (by cases h),
                  FVarOK.of_not fun _ _ _ _ _ _ h => (by cases h), hin⟩,
              hvx, hvx.rooted, hin, fun _ => ⟨n, c, _, Ctx.ent_lt hn, hb, rfl⟩, hpw⟩
      have hr' : RealW p C (s.store g) Γ' env w := realW_kill hk hreal
      exact wp_borrowMut_cells (k := 0) hl (CellChain.zero hc hlive) rfl (fun _ h => nomatch h)
        ((Post_parent (s := { s with line := l })).mpr
          (post_ret_same hwf hmo hr' henv hw hnI ((FinOK.gle (Ctx.GLe.kill (p := p) hk)).2 hfb) hle
            hkty (by simp) rfl rfl rfl rfl (hvw.pw (Ctx.Pw.killIn Γ _ hk) hr') rfl))
    · contradiction
  · contradiction

omit habok hcap in
/-- `&self.f` (5b): where it runs, `self` is a `shared` handler's, a clause's or a borrowing
`finally`'s (`SelfOK`: a non-borrowing exclusive `finally` runs no `&self.f`, 5b-fin), bound to an
active instance that has the field (`FieldInv`); the borrow is of the field, rooted at
`.state n` and `.field n f`, taken at the instance's current entry count, of a field `&self.f` may
be taken of (`argsIn` code, `W4.fieldB`, decision 795). -/
theorem eval_borrowSelf {ln : Nat} {f : String}
    (hself : SelfOK p Γ (W4.finInM (matchOk p) · (.borrow ln (.selfField f))))
    (hA : W4.argsIn (W4.sigOf p) (.borrow ln (.selfField f)) = true)
    (hchk : chk p C Γ (.borrow ln (.selfField f)) = some o) :
    WP (eval (.borrow ln (.selfField f)) env) { s with line := l } (Post p C) := by
  have hfB : W4.fieldB p f = true := by simpa [W4.argsIn, W4.sigOf] using hA
  simp only [chk] at hchk
  split at hchk
  rotate_left; · contradiction
  rename_i t os hbp
  cases hchk
  simp only [borrowPlace] at hbp
  split at hbp
  rotate_left; · contradiction
  rename_i n hnm own hlv hf
  split at hbp
  rotate_left; · contradiction
  rename_i t0 hft
  split at hbp
  rotate_left; · contradiction
  rename_i hcond
  simp only [Option.some.injEq, Prod.mk.injEq] at hbp
  obtain ⟨rfl, rfl⟩ := hbp
  obtain ⟨n', b, hlv', hen, hb, hlk, her⟩ := real_find_at hreal.real hf
  rw [hlv] at hlv'; cases hlv'
  cases b <;> simp only [EntryReal] at her <;> try contradiction
  rename_i i
  obtain ⟨inst, hd, caps, hi, hkd, hfh, hact, -⟩ := her
  change s.insts[i]? = some inst at hi
  have hsh : handlerShared p hnm = true ∨ own = none ∨ finBorrows p hnm = true := by
    cases hns : handlerShared p hnm
    · right
      cases own with
      | none => exact .inl rfl
      | some ow =>
        obtain ⟨y, hy⟩ := Ctx.ent_mem hen
        have := hself y hnm ow hy hns
        simp only [W4.finInM] at this
        exact .inr this
    · exact .inl rfl
  obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hft
  rw [hfh] at hfh'; cases hfh'
  subst hqt hqn
  have hfi := hwf.scope.fields i inst hi
  rw [hkd] at hfi
  obtain ⟨n1, -⟩ := hfi
  have hname : q.name ∈ inst.fields.map (·.1) := by
    rw [n1]; exact List.mem_map_of_mem (f := (·.name)) hq
  have hany : inst.fields.any (·.1 == q.name) = true := by
    obtain ⟨e, he, hen⟩ := List.mem_map.mp hname
    exact List.any_eq_true.mpr ⟨e, he, by simp [hen]⟩
  have hvw : ValW p (s.store g) Γ env w
      (.ref (.field i q.name) ⟨s.writes.length, .state .own,
        (Insts.one (instId i)).map fun j => (j, entriesAt s j), inst.entries,
        finAt s (Insts.one (instId i)), s.parent.length + 1⟩ false)
      (.ref q.ty)
      ([.state n, .field n q.name] ++
        (match q.ty with
         | .enum _ => if handlerShared p hnm && own.isNone then [.shared] else []
         | _ => [])) :=
    ValW.mk' (List.getElem?_eq_some_iff.mp hi).1
      (fun l' ep u _ hv hu _ => by
        cases hv; cases hu
        exact .inl (.inr (.inl ⟨n, i, hnm, own, q.name, ⟨by simp, by simp⟩, hb, rfl, hen, hsh,
          hft, hfB⟩)))
      (fun _ => ⟨fun _ _ _ _ hv _ => by cases hv; exact ⟨inst, hi, rfl⟩,
        VarOK.of_not fun _ _ _ _ _ hv => (by cases hv),
        FVarOK.of_not fun _ _ _ _ _ _ hv => (by cases hv),
        WriteOK.of_not fun _ _ hv => (by cases hv),
        ⟨fun _ _ h => (by cases h), fun _ _ h _ hr => by cases h; exact absurd rfl (hr i q.name),
          fun _ _ _ _ h _ _ _ _ => by
            cases h
            intro w' hw'
            simp [writesAfter, State.store] at hw'⟩,
        instsRoot_self hi, fun _ _ _ _ h hr => by
          cases h
          simp only [Loc.root, Loc.field.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          -- of an exclusive instance, or of a field its `shared` handler does not declare `mut`
          -- (`check₂`'s `borrowPlace`, decision 8234), at the log's length
          refine ⟨⟨.own, rfl⟩, ?_⟩
          cases hsd : hd.shared
          · exact .inl ⟨inst, hd, caps, hi, hkd, hsd⟩
          refine .inr ⟨fun g' hg' => ?_, fun w' hw' => by simp [writesAfter, State.store] at hw'⟩
          simp only [Loc.root] at hg'
          cases hg'
          refine ⟨inst, hd, caps, hi, hkd, fun hmem => ?_⟩
          have hc := ((Bool.and_eq_true _ _).mp hcond).2
          simp [handlerShared, fieldMut, hfh, hsd, hmem] at hc⟩)
      hreal rfl
  exact wp_borrow_self hlk hi hact hany ((Post_parent (s := { s with line := l })).mpr
    (post_ret_same hwf hmo hreal henv hw hnI hfb hle hkty (by simp) rfl rfl rfl rfl hvw rfl))

set_option maxHeartbeats 1200000 in
omit habok in
/-- `*…*y`, a copy read through borrows: the chain ends at a local's cell, or (5b) at a field of
an active instance, `shared` or not entered since the borrow (`EpochOK`), which has it (a copy
field, `FieldInv`); or (5c-op-c) at a field of a `shared` instance a level's state stands for,
active as a `self` instance is, or as what a capability in scope enters is (`hcap`). -/
theorem eval_readDeref {ln : Nat} {q : Place} (hchk : chk p C Γ (.read ln (.deref q)) = some o) :
    WP (eval (.read ln (.deref q)) env) { s with line := l } (Post p C) := by
  simp only [chk] at hchk
  split at hchk
  · rename_i u os hq
    split at hchk
    · rename_i hcp
      cases hchk
      obtain ⟨y, k, rfl⟩ := derefs_of_derefPlace hq
      obtain ⟨cy, c, z, hl, hal, hch, hcc, hzc, hend⟩ :=
        derefs_chain (s := { s with line := l }) hreal.real hreal.rooted hreal.ext hwf.frag k rfl hq
      -- what the read continues with, for either endpoint
      have hpost : ∀ v, VTy p (s.store g) v u →
          ValW p (s.store g) Γ env w v u (tyOs u (Γ.reach os)) →
          (∀ ty x ps, v = .enum ty x ps → (findEnum s.prog ty).any (·.copy) = true ∧
            copyablePs ps = pure true ∧ copyPs ps = pure ps) ∧
          (∀ o ob, v = .obj o → s.objs[o]? = some ob → bitcopy s.prog ob.ty = true) ∧
          ((∀ o, v ≠ .obj o) → (∀ o fs, v ≠ .fobj o fs) → Post p C (.ret v) { s with line := l }) ∧
          (∀ o ob, v = .obj o → s.objs[o]? = some ob →
            Post p C (.ret (.obj s.objs.length))
              { s with line := l, objs := s.objs ++ [⟨ob.ty, false, false, none⟩] }) ∧
          (∀ o1 fs, v = .fobj o1 fs →
            (∀ ob, s.objs[o1]? = some ob → bitcopy s.prog ob.ty = true) ∧
            ∀ lc via (Q' : Value → State → Prop), (∀ v s', Post p C (.ret v) s' → Q' v s') →
              WP (copyV (.fobj o1 fs)) (naNote { s with line := l } lc via false) Q') := by
        intro v hvt hvw
        have hn := vty_ne_never hvt
        refine ⟨fun ty x ps h => ?_, fun o ob h hob => ?_, fun h hf => ?_, fun o' ob h hob => ?_,
          fun o1 fs h => ?_⟩
        · subst h
          obtain ⟨en, rfl⟩ : ∃ en, u = .enum en := by cases u <;> simp_all [VTy]
          have hf := flatPs_of_vty hvt ty x ps rfl
          obtain ⟨rfl, -⟩ := hvt
          refine ⟨?_, copyablePs_flat hf, copyPs_flat hf⟩
          have : copyTy p (.enum ty) = true := by simpa [isRefTy] using hcp
          show (findEnum s.prog ty).any (·.copy) = true
          rw [hwf.prog]; exact this
        · subst h
          obtain ⟨sn, rfl⟩ : ∃ sn, u = .struct sn := by cases u <;> simp_all [VTy]
          obtain ⟨ob', hob', hty⟩ := hvt
          have hob2 : s.objs[o]? = some ob := hob
          simp only [State.store] at hob'
          rw [hob2] at hob'; cases hob'
          have : copyTy p (.struct sn) = true := by simpa [isRefTy] using hcp
          show bitcopy s.prog ob.ty = true
          rw [hwf.prog, hty]; exact this
        · exact post_ret_same hwf hmo hreal henv hw hnI hfb hle hkty hn rfl rfl rfl rfl hvw
            (by cases v <;> simp_all [valObjs])
        rotate_left
        · subst h
          obtain ⟨sn, rfl⟩ : ∃ sn, u = .struct sn := by cases u <;> simp_all [VTy]
          have hvt' := hvt
          simp only [VTy] at hvt'
          obtain ⟨ob', -, hob', hty, -⟩ := hvt'
          refine ⟨fun ob hob => ?_, fun lc via Q' hQ => ?_⟩
          · have hobe : ob = ob' := Option.some.inj (hob.symm.trans hob')
            subst hobe
            have : copyTy p (.struct sn) = true := by simpa [isRefTy] using hcp
            show bitcopy s.prog ob.ty = true
            rw [hwf.prog, hty]; exact this
          · have hle' := hle (by simp)
            exact wp_copyV_fobj_post hwf hmo hvt (realW_le hle' hreal) henv hw hnI
              (FinOK.le hle' hfb) (kty_os_sub (List.nil_subset _) hkty) hQ
        · subst h
          obtain ⟨sn, rfl⟩ : ∃ sn, u = .struct sn := by cases u <;> simp_all [VTy]
          obtain ⟨ob', hob', hty⟩ := hvt
          simp only [State.store] at hob'
          have hob2 : s.objs[o']? = some ob := hob
          rw [hob2] at hob'; cases hob'
          have hle' := hle (by simp)
          have hag : StoreAgree (fun _ => True) (s.store g) ⟨s.cells, s.objs ++ [⟨ob.ty, false, false, none⟩],
              s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
            storeAgree_objs_append _ _ _ _ _ _
          refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, .struct sn, [], false, w, _,
            realW_le hle' (realW_mono (hag.weaken fun _ _ => trivial)
              (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hreal), henv, hw, hnI,
            FinOK.le hle' hfb,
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
      -- past a parameter's referent (5c-param): the value read is `ExtOK`'s, `ValExt` by `ext`
      have hext : ∀ {cell : Cell} {ep : Access} {c' : Nat} {wr : Bool} {v : Value},
          s.cells[c]? = some cell →
          cell.live = true → cell.val = some (.ref (.cell c') ep wr) →
          ZoneCalm { s with line := l } (z.through ep wr (ep.fresh s.insts)) (.cell c') true →
          ep.inst = [] → OuterIn os →
          LocHolds (s.store g) (.cell c') v → VTy p (s.store g) v u →
          ExtOK p (s.store g) w u v → isMutRef u = false →
          WP (eval (.read ln (.deref (Place.derefs y k))) env) { s with line := l } (Post p C) := by
        intro cell ep c' wr v hc hlive hv hzc' hin hxo hh hvt he hmuU
        obtain ⟨cell', hc', hlive', hv'⟩ := hh
        have hvx : ValExt p (s.store g) w Γ env v u (tyOs u (Γ.reach os)) :=
          fun _ _ u' _ _ hu _ => .inr (.inl ⟨by subst hu; exact hxo.reach, he⟩)
        have hep0 : EpochOK (s.store g) v := by
          cases v with
          | ref l0 ep0 wr0 =>
            obtain ⟨u', rfl⟩ := vty_ref_ty hvt hmuU _ _ _ rfl
            rcases extR_ref he with ⟨c'', rfl, -, -, -, -, hfz', hin', -⟩ |
              ⟨c'', x, j, rfl, -, -, -, -, hfz', hin', v'', hh'', -⟩
            · exact epochOK_cell hin' hfz'
            · refine ⟨fun _ _ _ _ h => (by cases h), fun c1 x1 j1 ep1 _ h => ?_,
                fun _ _ _ _ _ _ h => (by cases h),
                fun _ _ h _ _ hr' => by cases h; simp [Loc.root] at hr', hfz',
                fun _ _ _ h _ _ hm => by cases h; simp [hin'] at hm,
                fun _ _ _ _ h hr => by cases h; simp [Loc.root] at hr⟩
              simp only [Value.ref.injEq, Loc.payload.injEq, Loc.cell.injEq] at h
              obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := h
              exact variant_of_locHolds hh''
          | _ => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
              fun _ _ _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
              ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                fun _ _ _ _ h => (by cases h)⟩, fun _ _ _ h => (by cases h),
              fun _ _ _ _ h => (by cases h)⟩
        have hep : OsLive Γ.length (tyOs u (Γ.reach os)) → EpochOK (s.store g) v := fun _ => hep0
        -- no writing borrow is read through a chain (`FrozenOK`): its copy is itself
        have hnw : NoWr v := hep0.2.2.2.2.1.1
        obtain ⟨h1, h2, h3, h4, h5⟩ := hpost v hvt (ValW.mk' hvt hvx hep hreal hmuU)
        by_cases hvf : ∃ o1 fs, v = .fobj o1 fs
        · obtain ⟨o1, fs, rfl⟩ := hvf
          obtain ⟨hb, hcp'⟩ := h5 o1 fs rfl
          exact wp_readDeref_copy_fobj (s := { s with line := l }) hl
            (hch.snoc hc hlive hv hc' hlive') (chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv hin)
            hzc' hc' hv' hb (hcp' _ _)
        exact wp_readDeref_copy (s := { s with line := l }) hl (hch.snoc hc hlive hv hc' hlive')
          (chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv hin)
          hzc'
          hc' hv' (vty_ne_cont hvt) (fun q h => by subst h; cases u <;> simp [VTy] at hvt)
          (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt) h1 h2
          (fun ho => by rw [copyRes_noWr hnw]; exact post_naNote_read (h3 ho fun o fs h => hvf ⟨o, fs, h⟩))
          (fun o ob h h' => post_naNote_read_objs (h4 o ob h h'))
      -- a payload of a cell (6a, 6c, decision 797): the cell holds the borrow's variant, with the
      -- payload present
      have hpayR : ∀ {cell : Cell} {ep : Access} {c'' j : Nat} {wr : Bool} {x : String}
          {v' : Value},
          s.cells[c]? = some cell → cell.live = true →
          cell.val = some (.ref (.payload (.cell c'') x j) ep wr) →
          ep.inst = [] →
          ZoneCalm { s with line := l } (z.through ep wr (ep.fresh s.insts))
            (.payload (.cell c'') x j) true →
          payloadW2 u = true →
          LocHolds (s.store g) (.payload (.cell c'') x j) v' → VTy p (s.store g) v' u →
          WP (eval (.read ln (.deref (Place.derefs y k))) env) { s with line := l } (Post p C) := by
        intro cell ep c'' j wr x v' hc hlive hv hin hzp hw2 hh hvt'
        obtain ⟨ty, ps, ⟨cell', hc', hlive', hv'⟩, hj⟩ := hh
        have hnr : isRefTy u = false := isRefTy_of_payloadW2 hw2
        have hsc := scalar_of_payloadW2 hw2 hvt'
        obtain ⟨-, -, h3, -⟩ := hpost v' hvt' (ValW.of_vty hvt' hnr)
        exact wp_readDeref_payload (s := { s with line := l }) hl hch hcc (zoneCalm_part hzc) hzp
          hc hlive hv hin hc' hlive' hv' hj hsc
          (post_naNote_read (h3 (fun o h => by subst h; cases u <;> simp [ScalarVTy] at hsc)
            fun o fs h => by subst h; cases u <;> simp [ScalarVTy] at hsc))
      -- a field of an active instance that has it (`FieldInv`), `shared` or not entered since the
      -- borrow
      have hfield : ∀ {cell : Cell} {ep : Access} {i : Nat} {wr : Bool} {inst : Inst}
          {hd : HandlerDecl}
          {caps : List Nat} {fq : Param}, s.cells[c]? = some cell → cell.live = true →
          cell.val = some (.ref (.field i fq.name) ep wr) → s.insts[i]? = some inst →
          inst.kind = .user hd caps → fq ∈ hd.fields → fq.ty = u → isRefTy u = false →
          (hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen) → inst.active = true →
          EpochOK (s.store g) (.ref (.field i fq.name) ep wr) →
          WP (eval (.read ln (.deref (Place.derefs y k))) env) { s with line := l } (Post p C) := by
        intro cell ep i wr inst hd caps fq hc hlive hv hi hkd hfq hqt hnr hsd hact hE
        subst hqt
        have hcu : copyTy p fq.ty = true := by simpa [hnr] using hcp
        have hfi := hwf.scope.fields i inst hi
        rw [hkd] at hfi
        obtain ⟨n1, -, n3, n4, -⟩ := hfi
        have hname : fq.name ∈ inst.fields.map (·.1) := by
          rw [n1]; exact List.mem_map_of_mem (f := (·.name)) hfq
        have hany : inst.fields.any (·.1 == fq.name) = true := by
          obtain ⟨e, he, hen⟩ := List.mem_map.mp hname
          exact List.any_eq_true.mpr ⟨e, he, by simp [hen]⟩
        obtain ⟨v, hv'⟩ := n4 hact fq hfq (by rw [hwf.prog]; exact hcu)
        have hvt : VTy p (s.store g) v fq.ty := by
          have := n3 fq hfq v hv'
          rw [hwf.prog] at this
          refine vty_mono ?_ this
          exact ObjsLe.of_objs rfl (Nat.le_refl _) (Nat.le_refl _)
        have hnw : NoWr v := (epochOK_of_vty hvt hnr).2.2.2.2.1.1
        obtain ⟨h1, h2, h3, h4, h5⟩ := hpost v hvt (ValW.of_vty hvt hnr)
        by_cases hvf : ∃ o1 fs, v = .fobj o1 fs
        · obtain ⟨o1, fs, rfl⟩ := hvf
          obtain ⟨hb, hcp'⟩ := h5 o1 fs rfl
          exact wp_readDeref_field_fobj (s := { s with line := l }) hl hch hcc (zoneCalm_part hzc) hc
            hlive hv hi hkd hsd (insts_root_field hE.2.2.2.2.2.1 rfl)
            (zoneCalm_through_field (s := { s with line := l }) hE rfl
              (fun hx => hE.1 i fq.name ep rfl hx)) hact hany hv' hb (hcp' _ _)
        exact wp_readDeref_field (s := { s with line := l }) hl hch hcc (zoneCalm_part hzc) hc hlive
          hv hi hkd hsd (insts_root_field hE.2.2.2.2.2.1 rfl)
          (zoneCalm_through_field (s := { s with line := l }) hE rfl
            (fun hx => hE.1 i fq.name ep rfl hx)) hact
          hany hv' (vty_ne_cont hvt) (fun q' h => by subst h; cases fq.ty <;> simp [VTy] at hvt)
          (fun o fs h => hvf ⟨o, fs, h⟩) (vty_ne_box hvt) h1 h2
          (fun ho => by rw [copyRes_noWr hnw]; exact post_naNote_read (h3 ho fun o fs h => hvf ⟨o, fs, h⟩))
          (fun o ob h h' => post_naNote_read_objs (h4 o ob h h'))
      rcases hend with ⟨m, hm, ht, hroot, hepc⟩ | ⟨hxo, v0, ⟨cell, hc, hlive, hv⟩, hvt0, he0⟩
      rotate_left
      · obtain ⟨l0, ep, wr, rfl⟩ : ∃ l ep wr, v0 = .ref l ep wr := by
          clear hpost; cases v0 <;> simp_all [VTy]
        rcases extR_ref he0 with ⟨c', rfl, -, -, -, hnm, hfz, hin, v', hh, hvt', he'⟩ |
          ⟨c'', x, j, rfl, -, -, hw2, -, hfz, hin, v', hh, hvt'⟩
        · exact hext hc hlive hv
            (zoneCalm_through_nil hfz (fun _ _ h => by simp [Loc.root] at h) hin) hin hxo hh hvt' he'
            hnm
        · exact hpayR hc hlive hv hin
            (zoneCalm_through_nil hfz (fun _ _ h => by simp [Loc.root] at h) hin) hw2 hh hvt'
      -- the borrow `c` holds: `EpochOK`, or (`y` a writing entry, in the clear zone) a writing
      -- borrow of a whole cell (`let r = &mut x`) or into a payload, which finds its variant
      have hzn : ∀ {cell : Cell} {l' : Loc} {ep : Access} {wr : Bool}, s.cells[c]? = some cell →
          cell.val = some (.ref l' ep wr) → (∀ i f, l'.root ≠ .field i f) →
          ZoneCalm { s with line := l } (z.through ep wr (ep.fresh s.insts)) l' true := by
        intro cell l' ep wr hc hv hr
        rcases hepc cell _ hc hv with he | ⟨rfl, ⟨_, _, he⟩ | ⟨_, _, _, _, he⟩, -⟩
        · exact zoneCalm_through_nil he.2.2.2.2.1 hr (inst_nil_of_root he.2.2.2.2.2.1 hr)
        · cases he; exact zoneCalm_clear_through
        · cases he; exact zoneCalm_clear_through
      have hepk : ∀ {cell : Cell} {l' : Loc} {ep : Access} {wr : Bool}, s.cells[c]? = some cell →
          cell.val = some (.ref l' ep wr) → (∀ c', l'.root ≠ .cell c') →
          EpochOK (s.store g) (.ref l' ep wr) := by
        intro cell l' ep wr hc hv hl'
        rcases hepc cell _ hc hv with he | ⟨-, ⟨c', _, he⟩ | ⟨c', x, j, _, he⟩, -⟩
        · exact he
        · cases he; exact absurd rfl (hl' c')
        · cases he; exact absurd rfl (hl' c')
      have hvar0 : ∀ {cell : Cell} {v : Value}, s.cells[c]? = some cell → cell.val = some v →
          VarOK (s.store g) v := fun hc hv => by
        rcases hepc _ _ hc hv with he | ⟨-, -, he, -⟩
        · exact he.2.1
        · exact he
      have hinst0 : ∀ {cell : Cell} {v : Value}, s.cells[c]? = some cell → cell.val = some v →
          InstsRoot v := fun hc hv => by
        rcases hepc _ _ hc hv with he | ⟨-, -, -, he⟩
        · exact he.2.2.2.2.2.1
        · exact he
      obtain ⟨cell, ep, wr, hc, hlive, ⟨m', c', hv, hm', ht', hnc, hmo', hnmu⟩ |
          ⟨m', i, hnm, own, f, hv, hmf, hmi, he, hsh, hft⟩ |
          ⟨c', hv, hxo, -, hmu', v', hh, hvt', he'⟩ |
          ⟨m', j, f, hv, hst, hsr, hfo, hsa⟩ | ⟨l', hv, hpr⟩⟩ :=
        hop_of_entTy hreal.real hreal.rooted ht hm hal hroot
      rotate_right
      · obtain hpr | hfp : (PayRoot p Γ env l' u os ∨ OutPay p (s.store g) w l' u os ∨
            (OuterIn os ∧ (∃ c x j, l' = .payload (.cell c) x j) ∧ payloadW2 u = true ∧
              ∃ v, LocHolds (s.store g) l' v ∧ VTy p (s.store g) v u)) ∨
            FPayRoot p Γ env l' u os := by
          rcases hpr with h | h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr (.inl h))
          · exact .inr h
          · exact .inl (.inr (.inr h))
        rotate_left
        · -- a payload of an exclusive `self`'s enum field (step 6d): the instance, active, was
          -- entered no more since the borrow and still holds the field (`field_present`: the
          -- field node is alive) in the borrow's variant (`FVarOK`)
          obtain ⟨m'', i, hn, own, f, x, j, en, ⟨hfo, -, -⟩, hmi, rfl, hen, hns, -, hft, hpay,
              ⟨ed, vd, hed, hvd, -, hju⟩, -, hok⟩ := hfp
          obtain ⟨b, hb, her⟩ := real_ent hreal.real hen
          rw [hmi] at hb; cases hb
          have hSR := her
          obtain ⟨inst, hd, caps, hi, hkd, hfh, hact, -⟩ := her
          change s.insts[i]? = some inst at hi
          have hsf : hd.shared = false := by simpa [handlerShared, hfh] using hns
          obtain ⟨inst', hi', hep, hvar⟩ :=
            (hepk hc hv fun _ h => by simp [Loc.root] at h).2.2.1 i f x j ep rfl
              ⟨inst, hd, caps, hi, hkd, hsf⟩
          change s.insts[i]? = some inst' at hi'
          rw [hi] at hi'; cases hi'
          obtain ⟨hd', fq, hfh', hfq, hqn, hqt⟩ := fieldTy_spec hft
          rw [hfh] at hfh'; cases hfh'
          have howned : fieldOwned own f = true := by
            have hmr : Node.field m'' f ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hfo
            have hok' := List.all_eq_true.mp hal _ hmr
            cases own with
            | none => simp [fieldOwned]
            | some fs => simpa [Ctx.nodeOk, hen, fieldOwned] using hok'
          have hfi := hwf.scope.fields i inst hi
          rw [hkd] at hfi
          obtain ⟨-, -, n3, n4, -, n6⟩ := hfi
          obtain ⟨fv, hfv⟩ := field_present hreal.rooted hen hmi hSR hi hkd hfh hfq hqn
            (fun ha' q' hq' hc' => n4 ha' q' hq' (by rw [hwf.prog]; exact hc')) n6 howned hok
          subst hqn
          have hvt0 := n3 fq hfq fv hfv
          rw [hwf.prog, hqt] at hvt0
          cases fv with
          | enum ty y pl =>
            have hyx := hvar ty y pl hfv
            subst hyx
            simp only [VTy] at hvt0
            obtain ⟨-, -, -, ed', vd', hed', hvd', hvn', hpl⟩ := hvt0
            obtain ⟨v', hj, hs⟩ := payVTy_get hpl (hpay ed' vd' hed' hvd' hvn')
            have hvt' : VTy p (s.store g) v' u := vty_of_scalar hs
            have hnr : isRefTy u = false := isRefTy_of_payloadW2 (payTy_W2 hwf.frag hed hvd hju)
            obtain ⟨-, -, h3, -⟩ := hpost v' hvt' (ValW.of_vty hvt' hnr)
            have hE := hepk hc hv fun _ h => by simp [Loc.root] at h
            exact wp_readDeref_fpayload (s := { s with line := l }) hl hch hcc (zoneCalm_part hzc)
              hc hlive hv hi hkd (.inr hep) (insts_root_field hE.2.2.2.2.2.1 rfl)
              (zoneCalm_through_field (s := { s with line := l }) hE rfl
                (fun hx => (hE.2.2.1 i _ _ j ep rfl hx).imp fun _ h => ⟨h.1, h.2.1⟩))
              hact hfv hj hs
              (post_naNote_read (h3 (fun o h => by subst h; cases u <;> simp [ScalarVTy] at hs)
                fun o fs h => by subst h; cases u <;> simp [ScalarVTy] at hs))
          | _ => simp [VTy] at hvt0
        -- a payload of an enum local's cell (step 6a): the cell still holds the borrow's variant;
        -- or (6c) of a cell below the watermark, which holds it (`OutPay`), or (decision 797) a
        -- parameter's referent's payload, which holds it (`ExtOK`)
        obtain ⟨c'', x, j, rfl, hw2, v', hh, hvt'⟩ :
            ∃ c'' x j, l' = .payload (.cell c'') x j ∧ payloadW2 u = true ∧
              ∃ v', LocHolds (s.store g) (.payload (.cell c'') x j) v' ∧
                VTy p (s.store g) v' u := by
          rcases hpr with hpr | ⟨⟨-, -, ⟨c'', x, j, rfl⟩, hw2, -⟩, -, -, hh⟩ |
              ⟨-, ⟨c'', x, j, rfl⟩, hw2, hh⟩
          · obtain ⟨m'', c'', x, j, en, ⟨hmo'', -⟩, hm'', rfl, ht'', hpay,
                ⟨ed, vd, hed, hvd, -, hju⟩, -⟩ := hpr
            have hmr : Node.loc m'' ∈ Γ.reach os := Ctx.reachF_self Γ Γ.length os hmo''
            obtain ⟨v0, hh0, hvt0⟩ := cell_holds_of_alive hreal.real hreal.rooted hm'' ht'' rfl
              (List.all_eq_true.mp hal _ hmr)
            exact ⟨c'', x, j, rfl, payTy_W2 hwf.frag hed hvd hju,
              locHolds_payload hh0 hvt0 (fun cl ty y ps h1 h2 =>
                hvar0 hc hv c'' x j ep rfl cl ty y ps h1 h2) hpay⟩
          · exact ⟨c'', x, j, rfl, hw2, hh⟩
          · exact ⟨c'', x, j, rfl, hw2, hh⟩
        exact hpayR hc hlive hv (inst_nil_of_root (hinst0 hc hv) fun _ _ h => by simp [Loc.root] at h)
          (hzn hc hv fun _ _ h => by simp [Loc.root] at h) hw2 hh hvt'
      · -- a local's cell
        obtain ⟨cell', v, hc', hlive', hv', hvty⟩ :=
          cell_val_of_entTy hreal.real hreal.rooted ht' hm' (by simpa using hcp)
        have hvt : VTy p (s.store g) v u := vty_of_vtyC hvty hnc
        have hmuU := isMutRef_of_entTy hreal.real hreal.rooted ht'
        have hch' : CellChain { s with line := l } cy (k + 1) c' :=
          hch.snoc hc hlive hv hc' hlive'
        have hrt : ValExt p (s.store g) w Γ env v u (tyOs u (Γ.reach os)) := by
          cases hu : isRefTy u
          · exact ValExt.of_noRef hu
          · simpa [tyOs, hu] using rooted_next hreal.rooted hreal.ext hm' ht' hmo' cell' v hc' hv'
        have hep0 : EpochOK (s.store g) v := by
          cases hu : isRefTy u
          · exact epochOK_of_vty hvt hu
          · exact epoch_next hreal.rooted hm' ht' hu hmo' hal hnmu cell' v hc' hv'
        have hep : OsLive Γ.length (tyOs u (Γ.reach os)) → EpochOK (s.store g) v := fun _ => hep0
        have hnw : NoWr v := hep0.2.2.2.2.1.1
        obtain ⟨h1, h2, h3, h4, h5⟩ := hpost v hvt (ValW.mk' hvt hrt hep hreal hmuU)
        by_cases hvf : ∃ o1 fs, v = .fobj o1 fs
        · obtain ⟨o1, fs, rfl⟩ := hvf
          obtain ⟨hb, hcp'⟩ := h5 o1 fs rfl
          exact wp_readDeref_copy_fobj (s := { s with line := l }) hl hch'
            (chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv
              (inst_nil_of_root (hinst0 hc hv) fun _ _ h => by simp [Loc.root] at h))
            (hzn hc hv fun _ _ h => by simp [Loc.root] at h) hc' hv' hb (hcp' _ _)
        exact wp_readDeref_copy (s := { s with line := l }) hl hch'
          (chainCalm_snoc hch hcc (zoneCalm_part hzc) hc hv
            (inst_nil_of_root (hinst0 hc hv) fun _ _ h => by simp [Loc.root] at h))
          (hzn hc hv fun _ _ h => by simp [Loc.root] at h) hc' hv' (vty_ne_cont hvt)
          (fun q h => by subst h; cases u <;> simp [VTy] at hvt) (fun o fs h => hvf ⟨o, fs, h⟩)
          (vty_ne_box hvt)
          h1 h2 (fun ho => by
            rw [copyRes_noWr hnw]; exact post_naNote_read (h3 ho fun o fs h => hvf ⟨o, fs, h⟩))
          (fun o ob h h' => post_naNote_read_objs (h4 o ob h h'))
      · -- a field of a `self` instance, `shared` or not entered since the borrow
        obtain ⟨b, hb, her⟩ := real_ent hreal.real he
        rw [hmi] at hb; cases hb
        obtain ⟨inst, hd, caps, hi, hkd, hfh, hact, -⟩ := her
        change s.insts[i]? = some inst at hi
        have hsd : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen := by
          cases hs : hd.shared
          · obtain ⟨inst', hi', he'⟩ :=
              (hepk hc hv fun _ h => by simp [Loc.root] at h).1 i f ep rfl
                ⟨inst, hd, caps, hi, hkd, hs⟩
            change s.insts[i]? = some inst' at hi'
            rw [hi] at hi'; cases hi'
            exact .inr he'
          · cases hw : wr
            · exact .inl ⟨rfl, rfl⟩
            · exact absurd ((hepk hc (hw ▸ hv) fun _ h => by simp [Loc.root] at h).2.2.2.1 _ ep rfl
                i f rfl)
                (not_excl_of_shared hi hkd hs)
        obtain ⟨hd', fq, hfh', hfq, hqn, hqt⟩ := fieldTy_spec hft.1
        rw [hfh] at hfh'; cases hfh'
        subst hqn
        exact hfield hc hlive hv hi hkd hfq hqt (fieldTy_noRef hwf.frag hft.1) hsd hact
          (hepk hc hv fun _ h => by simp [Loc.root] at h)
      · -- a parameter's referent (5c-param)
        exact hext hc hlive hv (hzn hc hv fun _ _ h => by simp [Loc.root] at h)
          (inst_nil_of_root (hinst0 hc hv) fun _ _ h => by simp [Loc.root] at h) hxo hh hvt' he'
          hmu'
      · -- a field of an instance a level's state stands for (5c-op-c): a `self` instance (a
        -- `self` level is no parameter) or what a capability in scope enters
        have hnr := fieldOf_noRef hwf.frag hfo
        have hact' : ∃ inst, s.insts[j]? = some inst ∧ inst.active = true := by
          obtain ⟨i', hei, hji⟩ := hsr
          unfold envInst at hei
          cases hb : envAt env m' with
          | none => rw [hb] at hei; cases hei
          | some b =>
            rw [hb] at hei
            cases b with
            | cap i0 =>
              simp only [Option.some.injEq] at hei; subst hei
              have hen : Enters (s.store g) i0 j := by
                rcases hji with rfl | ⟨-, h⟩
                · exact .refl _
                · exact h
              exact hwf.scope.active_enters (hcap _ (envAt_cap_mem hb)) hen
            | selfInst i0 =>
              simp only [Option.some.injEq] at hei; subst hei
              obtain ⟨e, hen, her⟩ := real_envAt hreal.real hb
              have hp : Γ.param m' = false := by
                unfold Ctx.param; rw [hen]
                cases e with
                | inst ie => simp only [EntryReal] at her
                | _ => rfl
              rcases hji with rfl | ⟨hp', -⟩
              · cases e <;> simp only [EntryReal] at her
                all_goals first
                  | exact her
                  | (obtain ⟨inst, hd, caps, hi, -, -, hact, -⟩ := her; exact ⟨inst, hi, hact⟩)
              · rw [hp] at hp'; cases hp'
            | _ => simp at hei
        obtain ⟨inst, hd, caps, fq, hi, hkd, -, hfq, hqn, hqt⟩ := hfo
        change s.insts[j]? = some inst at hi
        subst hqn
        have hsd : hd.shared = true ∧ wr = false ∨ inst.entries = ep.seen := by
          cases hs : hd.shared
          · obtain ⟨inst', hi', he'⟩ :=
              (hepk hc hv fun _ h => by simp [Loc.root] at h).1 j _ ep rfl
                ⟨inst, hd, caps, hi, hkd, hs⟩
            change s.insts[j]? = some inst' at hi'
            rw [hi] at hi'; cases hi'
            exact .inr he'
          · cases hw : wr
            · exact .inl ⟨rfl, rfl⟩
            · exact absurd ((hepk hc (hw ▸ hv) fun _ h => by simp [Loc.root] at h).2.2.2.1 _ ep rfl
                j _ rfl)
                (not_excl_of_shared hi hkd hs)
        obtain ⟨inst', hi', hact⟩ := hact'
        rw [hi] at hi'; cases hi'
        exact hfield hc hlive hv hi hkd hfq hqt hnr hsd hact
          (hepk hc hv fun _ h => by simp [Loc.root] at h)
    · contradiction
  · contradiction

end

end KW.Soundness
