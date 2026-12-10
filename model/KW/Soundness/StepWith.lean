/-
Preservation and progress for handlers: installing a `with`, and a value returning through a
`with` body's end, its exit (`finally`, then deactivation), a clause's exit and a `terminal`
marker (terminal-return).
-/
module

public import KW.Soundness.Code

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-- Capability arguments serve the signatures `capSigs` reads off a realised context. -/
theorem serves_capSigs {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env) :
    ∀ (caps : List String) (sigs : List Sig) (ids : List Nat), capSigs Γ caps = some sigs →
      ids.length = caps.length →
      (∀ (j : Nat) (c : String) (i : Nat), caps[j]? = some c → ids[j]? = some i →
        lookup env c = some (.cap i)) →
      ∀ (j : Nat) (sg : Sig) (i : Nat), sigs[j]? = some sg → ids[j]? = some i → Serves p C σ sg i
  | [], sigs, ids, h, hl, _ => by
    simp only [capSigs, Option.some.injEq] at h; subst h; simp
  | c :: cs, sigs, [], _, hl, _ => by simp at hl
  | c :: cs, sigs, i :: ids, h, hl, hid => by
    simp only [capSigs] at h
    split at h
    · rename_i sg ss hfind hss
      cases h
      intro j sg' i' hj hi'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hi'
        subst hj hi'
        obtain ⟨i'', hl', hserv⟩ := real_find_cap hr hfind
        rw [lookup_cap_inj (hid 0 c i rfl rfl) hl']
        exact hserv
      | succ j =>
        exact serves_capSigs hr cs ss ids hss (by simpa using hl)
          (fun j c i h1 h2 => hid (j + 1) c i (by simpa using h1) (by simpa using h2)) j sg' i'
          (by simpa using hj) (by simpa using hi')
    · rename_i ie ss hfind hss
      cases h
      intro j sg' i' hj hi'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hi'
        subst hj hi'
        obtain ⟨i'', hl', hserv⟩ := real_find_inst hr hfind
        rw [lookup_cap_inj (hid 0 c i rfl rfl) hl']
        exact hserv
      | succ j =>
        exact serves_capSigs hr cs ss ids hss (by simpa using hl)
          (fun j c i h1 h2 => hid (j + 1) c i (by simpa using h1) (by simpa using h2)) j sg' i'
          (by simpa using hj) (by simpa using hi')
    · contradiction

/-- A new instance installed from pair `ce`: the ghost map records the pair at its index. -/
theorem instsLe_append {σ : Store} (new : Inst) (ce : HCert) :
    InstsLe σ ⟨σ.cells, σ.objs, σ.insts ++ [new], σ.gh.setPair σ.insts.length ce, σ.conts, σ.writes,
      σ.acts, σ.parent, σ.writeVia⟩ :=
  fun x inst h => by
  have hx := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨inst, by simp only; rw [List.getElem?_append_left hx]; exact h, rfl,
    by show (if x = σ.insts.length then some ce else σ.gh.pairs x) = σ.gh.pairs x
       rw [ite_eq_right (Nat.ne_of_lt hx)]⟩

/-- `capSigs` reads each capability argument's signature off the context. -/
theorem capSigs_find {Γ : Ctx} : ∀ {caps : List String} {sigs : List Sig},
    capSigs Γ caps = some sigs → ∀ {j : Nat} {c : String} {s : Sig}, caps[j]? = some c →
      sigs[j]? = some s → Ctx.capSig Γ c = some s
  | [], _, _, _, _, _, hc, _ => by simp at hc
  | x :: xs, sigs, h, j, c, s, hc, hs => by
    simp only [capSigs] at h
    split at h
    · rename_i sg ss hfind hss
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hs
        subst hc hs; simp [Ctx.capSig, hfind]
      | succ j => exact capSigs_find hss (by simpa using hc) (by simpa using hs)
    · rename_i i' ss hfind hss
      cases h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hs
        subst hc hs; simp [Ctx.capSig, hfind]
      | succ j => exact capSigs_find hss (by simpa using hc) (by simpa using hs)
    · contradiction

theorem escArrs_in {E : Nat → List String} {caps : List String} {L : Ctx} {j : Nat} {c : String}
    (hc : caps[j]? = some c) (hne : E j ≠ []) : (⟨c, L, .never, E j⟩ : Arr) ∈ escArrs E caps L := by
  unfold escArrs
  have hj : j < caps.length := (List.getElem?_eq_some_iff.mp hc).1
  refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
  simp only [hc]
  cases he : E j with
  | nil => exact absurd he hne
  | cons _ _ => rfl

theorem mem_escOps {escs : List (String × Nat × String)} {O : List String} {o o' : String} {j : Nat}
    (h : (o, j, o') ∈ escs) (ho : o ∈ O) : o' ∈ escOps escs O j := by
  unfold escOps
  exact List.mem_filterMap.mpr ⟨(o, j, o'), h, by simp [ho]⟩

theorem mem_finOps {fs : List (Nat × String)} {o' : String} {j : Nat} (h : (j, o') ∈ fs) :
    o' ∈ finOps fs j := by
  unfold finOps
  exact List.mem_filterMap.mpr ⟨(j, o'), h, by simp⟩

/-- An unwind by ops some of which can abort names an op. -/
theorem CanAb.ne_nil {σ : Store} {s : Sig} {O : List String} {i : Nat} (h : CanAb σ s O i) :
    O ≠ [] := by
  obtain ⟨op, -, -, -, -, h4⟩ := h
  exact List.ne_nil_of_mem h4

theorem Entry.guarded_ge {a b : Entry} (hab : Entry.Le p a b)
    (h : b.guarded p = true) : a.guarded p = true := by
  cases a <;> cases b <;> simp only [Entry.Le] at hab <;> try contradiction
  · obtain ⟨rfl, _, h3⟩ := hab
    rename_i t o _ o'
    cases hm : md p t
    · simp [Entry.guarded, hm]
    · rw [h3 hm]; simpa [Entry.guarded, hm] using h
  all_goals first | rfl | exact (Entry.SelfLe.guarded_eq hab).trans h

theorem Ctx.abortFreeTo_ge : ∀ {Γ Δ : Ctx} (n : String), Ctx.Le p Γ Δ →
    Δ.abortFreeTo p n = true → Γ.abortFreeTo p n = true
  | [], [], _, _, _ => rfl
  | (x, a) :: Γ, (y, b) :: Δ, n, ⟨hxy, hab, hl⟩, h => by
    subst hxy
    simp only [Ctx.abortFreeTo] at h ⊢
    split
    · rfl
    · rename_i hne
      simp only [hne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      rw [Entry.guarded_ge hab h.1, Ctx.abortFreeTo_ge n hl h.2]; rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id

theorem Entry.guarded_le {a b : Entry} (hab : Entry.Le p a b)
    (h : a.guarded p = true) : b.guarded p = true := by
  cases a <;> cases b <;> simp only [Entry.Le] at hab <;> try contradiction
  · obtain ⟨rfl, _, h3⟩ := hab
    rename_i t o _ o'
    cases hm : md p t
    · simp [Entry.guarded, hm]
    · rw [← h3 hm]; simpa [Entry.guarded, hm] using h
  all_goals first | rfl | exact (Entry.SelfLe.guarded_eq hab).symm.trans h

/-- An abort point's context owes what its order below owes (`Ctx.Le` keeps what must be destroyed
owned in both or neither). -/
theorem Ctx.abortFreeTo_le : ∀ {Γ Δ : Ctx} (n : String), Ctx.Le p Γ Δ →
    Γ.abortFreeTo p n = true → Δ.abortFreeTo p n = true
  | [], [], _, _, _ => rfl
  | (x, a) :: Γ, (y, b) :: Δ, n, ⟨hxy, hab, hl⟩, h => by
    subst hxy
    simp only [Ctx.abortFreeTo] at h ⊢
    split
    · rfl
    · rename_i hne
      simp only [hne, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
      rw [Entry.guarded_le hab h.1, Ctx.abortFreeTo_le n hl h.2]; rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id

theorem tgt_le {σ : Store} {i t : Nat} {O : List String} (h : Tgt σ i O t) : t ≤ i := by
  induction h with
  | refl => exact Nat.le_refl _
  | esc _ _ _ _ _ _ _ _ _ hc _ ih => omega

theorem tgt_cases {σ : Store} {i t : Nat} {O : List String} (h : Tgt σ i O t) :
    t = i ∨ ∃ o ∈ O, AbAt σ i o ∧ Esc σ o i t := by
  cases h with
  | refl => exact .inl rfl
  | esc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .inr ⟨_, h4, h5, _, _, _, _, _, _, _, _, h1, h2, h3, h6, h7, h8, h9, h10, h11⟩

theorem real_selfInst {σ : Store} : ∀ {Γ : Ctx} {env : Env} {n : String} {j : Nat},
    Real p C σ Γ env → lookup env n = some (.selfInst j) → ∃ inst, σ.insts[j]? = some inst
  | [], [], _, _, _, h => by simp [lookup] at h
  | (x, e) :: Γ, (y, b) :: env, n, j, ⟨_, he, hr⟩, h => by
    by_cases hy : y = n
    · subst hy
      simp only [lookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at h
      subst h
      cases e <;> simp only [EntryReal] at he
      · obtain ⟨inst, h1, -⟩ := he; exact ⟨inst, h1⟩
      · obtain ⟨inst, -, -, h1, -⟩ := he; exact ⟨inst, h1⟩
    · have : lookup env n = some (.selfInst j) := by
        simpa [lookup, List.find?_cons, hy] using h
      exact real_selfInst hr this
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- What a name means in a handler instance's environment: its `with` (`self`), or one of the
handler's capabilities. -/
theorem lookup_instEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {x : String} {b : Bind}
    (hl : lookup (instEnv i h caps) x = some b) :
    (x = "self" ∧ b = .selfInst i) ∨
      (x ≠ "self" ∧ ∃ (j : Nat) (q : CapParam) (c : Nat), h.caps[j]? = some q ∧ caps[j]? = some c ∧
        q.name = x ∧ b = .cap c) := by
  by_cases hx : x = "self"
  · subst hx
    simp [instEnv, lookup] at hl
    exact .inl ⟨rfl, hl.symm⟩
  · unfold instEnv at hl
    rw [lookup_skip (Ne.symm hx)] at hl
    have h3 := lookup_mem_env hl
    simp only [capEnv_foldl, List.append_nil] at h3
    obtain ⟨q, c, hqc, hqn, rfl⟩ := mem_capEnv h3
    obtain ⟨j, h4, h5⟩ := mem_zip_idx hqc
    exact .inr ⟨hx, j, q, c, h4, h5, hqn, rfl⟩

/-- `finally`'s own capability aside, its environment is its instance's. -/
theorem lookup_finEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {n : String} {b : Bind}
    (hl : lookup (finEnv i h caps) n = some b) (hf : h.finallyCap ≠ some n) :
    lookup (instEnv i h caps) n = some b := by
  unfold finEnv at hl
  cases hc : h.finallyCap with
  | none => simpa [hc] using hl
  | some c' =>
    rw [hc] at hl hf
    have : c' ≠ n := fun h' => hf (h' ▸ rfl)
    simpa [lookup_skip this] using hl

/-- The capability a `with` binds: its handler's signature, as a `.cap` entry or (in a program
with handler state) a capability instance. -/
theorem withEntry_cases {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hw : withEntry p ce h caps Γ = some we) :
    we = .cap (handlerSig p h) ∨ ∃ ie : InstE, we = .inst ie ∧ ie.sig = handlerSig p h := by
  unfold KW.W2.withEntry at hw
  split at hw
  · exact .inl (Option.some.inj hw).symm
  · simp only at hw
    split at hw
    · contradiction
    · exact .inr ⟨_, (Option.some.inj hw).symm, rfl⟩

/-- The capability a `with` binds, exactly: a `.cap` entry without handler state; with it, an
instance reaching what the supplied capabilities enter, knowing its pair's op results, whose
modes and loans `withEntry` checked (5c-op-c). -/
theorem withEntry_spec {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hw : withEntry p ce h caps Γ = some we) :
    (stateful p = false ∧ we = .cap (handlerSig p h)) ∨
      (stateful p = true ∧ we = .inst ⟨handlerSig p h, h.shared,
        some (Γ.entered (caps.filterMap Γ.lvl)), some ce.results, []⟩ ∧
        Γ.modesOk p ce.modes (caps.filterMap Γ.lvl) = true ∧
        ce.loans.any (Ctx.loanBad p (("", Entry.inst ⟨handlerSig p h, h.shared,
          some (Γ.entered (caps.filterMap Γ.lvl)), some ce.results, []⟩) :: Γ) (some Γ.length)
          (caps.filterMap Γ.lvl ++ [Γ.length])) = false) := by
  unfold KW.W2.withEntry at hw
  cases hst : stateful p
  · simp only [hst, Bool.not_false, ↓reduceIte, Option.some.injEq] at hw
    exact .inl ⟨rfl, hw.symm⟩
  · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    split at hw
    · contradiction
    · rename_i hok
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
      exact .inr ⟨rfl, (Option.some.inj hw).symm, hok.1, by simpa using hok.2⟩

/-- An instance a capability at level `la` enters is one whose state a level a use of `la`
enters stands for (`InstReach`, or a parameter's `StRoot`; 5c-op-c-excl). -/
theorem entered_stRoot {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    (hst : stateful p = true) {la c j : Nat} (hla : envAt env la = some (.cap c))
    (hen : Enters σ c j) : ∃ x ∈ Γ.entered [la], StRoot σ Γ env x j := by
  obtain ⟨ie, hent⟩ := hr.rooted.capI hst la c hla
  have hei : envInst env la = some c := by simp [envInst, hla]
  cases hrr : ie.reach with
  | none =>
    exact ⟨la, by simp [Ctx.entered], c, hei, .inr ⟨by simp [Ctx.param, hent, hrr], hen⟩⟩
  | some ls' =>
    rcases hr.rooted.reach la ie ls' c hent hrr hei j hen with rfl | ⟨l, hl, -, hst'⟩
    · exact ⟨la, by simp [Ctx.entered], _, hei, .inl rfl⟩
    · exact ⟨l, by simp [Ctx.entered, hent, hrr, hl], hst'⟩

/-- What a site's `modesOk` checked over the levels `ls` its capability arguments `ids` are bound
at holds of them: one supplied for a `shared` mode enters no exclusive instance with fields
(the site's `Cover`; 5c-op-c-excl, 5c-op-d). -/
theorem modesOK_of_site {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    {ids ls : List Nat} {M : List Bool}
    (halign : ∀ (a c : Nat), ids[a]? = some c → ∃ l, ls[a]? = some l ∧ envAt env l = some (.cap c))
    (hmok : Γ.modesOk p M ls = true) :
    W4.opRetRef p = true → ∀ (a c j : Nat) f u, M[a]? = some true → ids[a]? = some c →
      Enters σ c j → FieldOf p σ j f u → ¬ Excl σ j := by
  intro hor a x j f u hm hxa hen hfo hx
  obtain ⟨la, hla, hlc⟩ := halign a x hxa
  obtain ⟨m, hm1, hm2⟩ := entered_stRoot hr (fieldOf_stateful hfo) hlc hen
  have h1 := (hr.rooted.cover.2 hor m j la x f u hm2 hfo hx hlc hen).1
  unfold Ctx.modesOk at hmok
  have h3 := List.all_eq_true.mp hmok (true, la)
    (List.mem_iff_getElem?.mpr ⟨a, List.getElem?_zip_eq_some.mpr ⟨hm, hla⟩⟩)
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h3
  have h4 := h3 m hm1
  rw [h1] at h4; cases h4

/-- What a call site's `loanBad` checked (no own instance) holds of the capability arguments: a
loan pair's two share no exclusive instance with fields (the site's `Cover`; 5c-op-d). -/
theorem loansOK_of_site {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} (hr : RealW p C σ Γ env w)
    {ids ls : List Nat} {L : List (Nat × Nat)}
    (halign : ∀ (a c : Nat), ids[a]? = some c → ∃ l, ls[a]? = some l ∧ envAt env l = some (.cap c))
    (hlb : ∀ ab ∈ L, Γ.loanBad p none ls ab = false) :
    W4.opRetRef p = true → ∀ (a b ca cb j : Nat) f u, (a, b) ∈ L → ids[a]? = some ca →
      ids[b]? = some cb → Enters σ ca j → Enters σ cb j → FieldOf p σ j f u → ¬ Excl σ j := by
  intro hor a b ca cb j f u hab hca hcb hea heb hfo hx
  obtain ⟨la, hla, hlc⟩ := halign a ca hca
  obtain ⟨lb, hlb', hlbc⟩ := halign b cb hcb
  obtain ⟨m, hm1, hm2⟩ := entered_stRoot hr (fieldOf_stateful hfo) hlc hea
  obtain ⟨h1, h2⟩ := hr.rooted.cover.2 hor m j lb cb f u hm2 hfo hx hlbc heb
  refine absurd ?_ (Bool.eq_false_iff.mp (hlb (a, b) hab))
  simp only [Ctx.loanBad, hla, hlb', Ctx.lent, reduceCtorEq, ↓reduceIte, List.any_eq_true]
  exact ⟨m, hm1, by simp [Ctx.hit, h1, h2]⟩

theorem filterMap_getElem?_all {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → ∀ a : Nat, (l.filterMap f)[a]? = l[a]?.bind f
  | [], _, a => by simp
  | x :: l, h, a => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    rw [List.filterMap_cons, hy]
    cases a with
    | zero => simp [hy]
    | succ a => simpa using filterMap_getElem?_all (fun z hz => h z (List.mem_cons_of_mem _ hz)) a

/-- Each capability a `with` is supplied is bound in the context. -/
theorem capSigs_mem {Γ : Ctx} : ∀ {caps : List String} {sigs : List Sig},
    capSigs Γ caps = some sigs → ∀ x ∈ caps, ∃ e, Γ.find x = some e
  | [], _, _, x, hx => by simp at hx
  | c :: cs, sigs, h, x, hx => by
    simp only [capSigs] at h
    split at h
    · rename_i s ss hf hss
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, hf⟩
      · exact capSigs_mem hss x hx
    · rename_i ie ss hf hss
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, hf⟩
      · exact capSigs_mem hss x hx
    · contradiction

/-- The objects a new instance's fields hold are the operands'. -/
theorem fieldObjs_zip : ∀ (ns : List String) (vs : List Value), ns.length = vs.length →
    (ns.zip (vs.map some)).flatMap (fun f => optObjs f.2) = vs.flatMap valObjs
  | [], [], _ => rfl
  | _ :: ns, v :: vs, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [fieldObjs_zip ns vs (by simpa using h)]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A handler's field names are distinct (`handlerOk`). -/
theorem handlerOk_nodup {h : HandlerDecl} {sigs : List Sig} {wty : Ty}
    {esc : List (String × Nat × String)}
    (hh : handlerOk p C h sigs wty esc = true) : (h.fields.map (·.name)).Nodup := by
  simp only [handlerOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh.1.1.1 with ⟨-, hn⟩ | ⟨-, he⟩
  · exact hn
  · rw [List.isEmpty_iff.mp he]; exact List.nodup_nil

/-- A kill only kills borrows: a dead borrow asks nothing. -/
theorem Ctx.Le.killIn (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' → Ctx.Le p Γ Γ'
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, ⟨rfl, rfl, rfl, .inr (by simp [RefE.kill])⟩, Ctx.Le.killIn Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Entry.Le.refl _, Ctx.Le.killIn Δ bad hR⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Entry.Le.refl _, Ctx.Le.killIn Δ bad hR⟩

theorem Ctx.Le.use {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} (h : Γ.use p E hs = some Γ') :
    Ctx.Le p Γ Γ' := by
  unfold Ctx.use at h
  split at h
  · contradiction
  · exact Ctx.Le.killIn Γ _ h

/-- `finally`'s entry only kills borrows. -/
theorem Ctx.Le.finUse {Γ Γ' : Ctx} {h : HandlerDecl} {caps : List String} {hs : List Node}
    (hu : finUse p h caps Γ hs = some Γ') : Ctx.Le p Γ Γ' := by
  unfold KW.W2.finUse at hu
  split at hu
  · cases hu; exact Ctx.Le.refl Γ
  · exact Ctx.Le.use hu

/-- The abort points crossing a `with` keep their capability and value; `finally`'s entry only
kills borrows of their contexts. -/
theorem finArrs_le {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' →
      ∀ r ∈ rs, ∃ r' ∈ rs', r'.cap = r.cap ∧ r'.val = r.val ∧ r'.ops = r.ops ∧ Ctx.Le p r.ctx r'.ctx
  | [], _, _, _, hr => by cases hr
  | r :: rs, rs', hf, r0, hr0 => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs'' hL hrs
      cases hf
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, Ctx.Le.finUse hL⟩
      · obtain ⟨r', h1, h2⟩ := finArrs_le hrs r0 hr0
        exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩
    · contradiction

/-- Each abort point crossing a `with` is, after `finally`'s entry, what that entry's use left of
it (decision 684). -/
theorem finArrs_use {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' →
      ∀ r ∈ rs, ∃ r' ∈ rs', r'.cap = r.cap ∧ r'.val = r.val ∧ r'.ops = r.ops ∧
        finUse p h caps r.ctx [] = some r'.ctx
  | [], _, _, _, hr => by cases hr
  | r :: rs, rs', hf, r0, hr0 => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs'' hL hrs
      cases hf
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, hL⟩
      · obtain ⟨r', h1, h2⟩ := finArrs_use hrs r0 hr0
        exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩
    · contradiction

/-- What `finally`'s use leaves covers what `finally` may enter (decision 684): each capability the
instance was installed with is bound at a level the use entered, so no live borrow local holds an
exclusive state it may enter (`killAt_use`), and the handed value `hs` holds none (the use's handed
check). -/
theorem finCover_of_use {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {ids : List Nat}
    {ce : HCert} {caps : List String} {L L' : Ctx} {env : Env} {hs : List Node}
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h ids) (hg : σ.pairs i = some ce)
    (hmo : InstModes p σ ids ce) (hlo : InstLoans p σ ids ce)
    (hu : finUse p h caps L hs = some L')
    (hal : ∀ x ∈ ids, ∃ la ∈ caps.filterMap L.lvl, envAt env la = some (.cap x)) :
    FinCover p σ i L' env hs := by
  refine ⟨inst, h, ids, ce, hi, hk, hg, hmo, hlo, fun hfb c hc => ?_⟩
  obtain ⟨la, hla, hlc⟩ := hal c hc
  have hnone : h.finBody.isNone = false := by
    cases hb : h.finBody <;> simp_all
  unfold KW.W2.finUse at hu
  rw [hnone] at hu
  simp only [Bool.false_eq_true, ↓reduceIte] at hu
  have hkeys : ∀ n, L'.keyAt n = L.keyAt n :=
    Ctx.Pw.keyAt (Ctx.Pw.of_le (Ctx.Le.use hu)) (fun _ _ h => Entry.Le.key h)
  have hsub : ∀ a ∈ L.entered [la], a ∈ L.entered (caps.filterMap L.lvl) := fun a ha => by
    simp only [Ctx.entered, List.mem_append, List.mem_flatMap, List.mem_singleton] at ha ⊢
    rcases ha with rfl | ⟨l, rfl, ha⟩
    · exact .inl hla
    · exact .inr ⟨_, hla, ha⟩
  refine ⟨la, hlc, (killAt_use hu).sub (by simpa using hla), fun m hm hx => ?_⟩
  have hany : (L.reach hs).any (L.hit p (L.entered (caps.filterMap L.lvl))) = false := by
    unfold Ctx.use at hu
    split at hu
    · contradiction
    · rename_i hok
      cases h1 : (L.reach hs).any (L.hit p (L.entered (caps.filterMap L.lvl)))
      · rfl
      · simp [h1] at hok
  cases hme : L'.mayEnter (L'.entered [la]) m
  · rfl
  exfalso
  rw [Ctx.entered_of_key fun n _ => hkeys n,
    Ctx.mayEnter_of_key (hkeys m) fun n _ => hkeys n] at hme
  rw [Ctx.excl_of_key (hkeys m)] at hx
  have hhit : L.hit p (L.entered (caps.filterMap L.lvl)) (.state m) = true := by
    simp [Ctx.hit, Ctx.mayEnter_mono hsub hme, hx]
  rw [List.any_eq_false] at hany
  exact absurd hhit (by simpa using hany _ (Ctx.reachF_self L L.length hs hm))

/-- What the abort points after `finally`'s entry may do, they may before it. -/
theorem abOKw_finArrs_append {σ : Store} {U : Nat → Ctx → Prop} {h : HandlerDecl}
    {caps : List String} {A A' B : List Arr} {Γ : Ctx} {env : Env}
    (hf : finArrs p h caps A = some A') (hok : AbOKw p C σ U (A' ++ B) Γ env) :
    AbOKw p C σ U (A ++ B) Γ env := by
  refine ⟨hok.1, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r', hr', hc, hv, ho, hl⟩ := finArrs_le hf r hr
    have h' := hok.2 r' (List.mem_append_left _ hr')
    refine ⟨fun hvn i hli => ?_, fun Γa hg hle hfr t ht => ?_⟩
    · have := h'.1 (hv ▸ hvn) i (hc ▸ hli); rwa [hv] at this
    · exact h'.2 Γa hg (hle.trans hl) (hc ▸ hfr) t (by rw [hc, ho]; exact ht)
  · exact hok.2 r (List.mem_append_right _ hr)

section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus

omit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus in
set_option maxHeartbeats 800000 in
/-- Installing a handler (`thenDo`'s `with_` arm): a new active instance whose fields are the
operands, typed at the fields' types, above its `withOuter` and `withBody` frames, serves the
handler's signature to the body (R-Conform, through `certOk`); the ghost map records the pair it
is installed from. The body's capabilities find their delimiters: the new one its `withBody`, the
others theirs below, as at the `with`. What the `with` goes on with is `WithK`, from the context
the operands left. -/
theorem wp_install {sw : State} {h : HandlerDecl} {c : String} {ids : List Nat} {body : Expr}
    {vs : List Value} {T2 : Ty} {osk : List Node} {abk ab2 : Bool}
    (hwf : WfState p C sw) (hp : s.prog = p) (hobjs : s.objs = sw.objs) (hfz : s.frozen = none)
    (hna : s.noalias = none) (hacts : NaOK s) (hnb : NaBnd s)
    (hsc : ScopeInv { s with k := .args [] vs env (.with_ h c ids body) :: s.k, mode := .ret .unit })
    (hpd : PendShape { s with k := .args [] vs env (.with_ h c ids body) :: s.k, mode := .ret .unit })
    (hfh : findHandler p h.name = some h) (hvlen : vs.length = h.fields.length)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v →
      ∃ tj, (h.fields.map (·.ty))[j]? = some tj ∧ VTy p (s.store g) v tj)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hwk : WithK p C (s.store g) (fun t' Γa => UTy p C (s.store g) t' Γa env w n s.k) Γ env h c
      ids body ab2 Γk T2 osk)
    (hab2 : ab2 = true → abk = true)
    (hk : KTy p C (s.store g) Γk env T2 osk abk w n s.k)
    (hsus : SusOK (s.store g) Γ env s.k) (hbnd : Ctx.Bnd Γ)
    (hcnt : ∀ o, (vs.flatMap valObjs ++ cellObjs s.cells ++ s.k.flatMap frameObjs ++
      contsObjs s.conts ++ instObjs s.insts).count o ≤ (heldObjs sw).count o) :
    WP (thenDo (.with_ h c ids body) vs env) s (Post p C) := by
  obtain ⟨caps, sigs, ce, ow, hlen, hids, hcs, hfc, hcl, hbw2, hbso, hbA, hwt, hwab, habok,
    hTk⟩ := hwk
  simp only [chkWithTail] at hwt
  split at hwt
  · contradiction
  rename_i we hwe
  have hweS : Ctx.capSig ((c, we) :: Γ) c = some (handlerSig p h) := by
    rcases withEntry_cases hwe with rfl | ⟨ie, rfl, hs⟩ <;> simp [Ctx.capSig_cons, *]
  have hweN : Entry.noRef we = true := by
    rcases withEntry_cases hwe with rfl | ⟨ie, rfl, hs⟩ <;> rfl
  have hweR : ∀ (σ : Store) (i : Nat), Serves p C σ (handlerSig p h) i → EntryReal p C σ we (.cap i) := by
    intro σ i hs'
    rcases withEntry_cases hwe with rfl | ⟨ie, rfl, hs⟩
    · exact hs'
    · simp only [EntryReal]; rw [hs]; exact hs'
  have hweF : ∀ hn fs, we ≠ .selfS hn fs := by
    intro hn fs he
    rcases withEntry_cases hwe with rfl | ⟨ie, rfl, -⟩ <;> cases he
  split at hwt
  rotate_left; · contradiction
  rename_i T xe Γb arr bos hb
  generalize hown : List.map (fun x => List.tail x.ctx) (List.filter (fun x => x.cap == c) arr) = own
    at hwt
  generalize hpass : List.map Arr.tail (List.filter (fun x => x.cap != c) arr) = pass at hwt
  generalize hescd : withEscs h ce caps c arr = esc at hwt
  generalize hFA : (h.finBody.isSome && ce.finAb) = fa at hwt
  generalize hTw : (if T = .never then (if own.isEmpty = true then Ty.never else ce.wty) else T) = Tw
    at hwt
  split at hwt
  · contradiction
  rename_i Γj hja
  split at hwt
  rotate_left; · contradiction
  rename_i Γa pe hfu hfa
  -- the instance's end and `finally`'s entry only kill borrows
  have hja' : Ctx.Le p Γj Γa := Ctx.Le.trans (Ctx.Le.prune Γj) (Ctx.Le.finUse hfu)
  generalize hfinl : (if (fa && decide (Tw ≠ .never)) = true then
    escArrs (finOps ce.finEscs) caps Γa else []) = fin
    at hwt
  split at hwt
  · contradiction
  rename_i hwty
  split at hwt
  · contradiction
  split at hwt
  · contradiction
  rename_i hesc
  split at hwt
  · contradiction
  rename_i hfin
  cases hwt
  simp only [List.nil_append] at hwab habok hTk
  -- the abort points as `finally`'s use left them (`finArrs`), which the unwind crosses (decision 684)
  have habokK := habok
  replace habok := abOKw_finArrs_append hfa habok
  generalize hA' : pe ++ fin = A' at hwab hTk
  generalize hA : pass ++ esc ++ fin = A at habok
  -- the `with`'s outcome: its value goes on at `T2` in `Γk`, its aborts cross the stack
  have hle : Tw ≠ .never → Ctx.Le p Γa Γk := fun hT => (hTk hT).2.1
  have hkty : KTy p C (s.store g) Γk env Tw (tyOs T bos) (Out.ab ⟨Tw, Γa, A', tyOs T bos⟩) w n s.k := by
    refine kty_ab ?_ (fun h => hab2 (hwab h))
    by_cases hTn : Tw = .never
    · rw [hTn]; exact kty_never hk
    · obtain ⟨rfl, -, hos⟩ := hTk hTn
      exact kty_os_sub hos hk
  obtain ⟨hcem, hceh, hcesigs⟩ := findCert_spec hfc
  subst hcesigs
  have hhn : h.name = h.name := rfl
  obtain ⟨h', hf', hok, -⟩ := certOk_spec ((check₂_spec hwf.checked).2.2.2 ce hcem)
  rw [hceh, hfh] at hf'; cases hf'
  have hnd := handlerOk_nodup hok
  obtain ⟨hx, -, hgb⟩ := chk_gle body hb
  obtain ⟨x, e⟩ := xe
  simp only at hx; subst x
  -- what the checker's conditions give
  obtain ⟨hj1, hj2, hj3⟩ := joined_spec hja
  have hownm : ∀ r ∈ arr, r.cap = c → r.ctx.tail ∈ own := fun r hr hc => hown ▸
    List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hc]⟩, rfl⟩
  have hpassm : ∀ r ∈ arr, r.cap ≠ c → r.tail ∈ pass := fun r hr hc => hpass ▸
    List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hc]⟩, rfl⟩
  have hescm : ∀ r ∈ arr, r.cap = c → ∀ j cn, caps[j]? = some cn →
      escOps ce.escs (r.ops ++ raiseOps h) j ≠ [] →
      (⟨cn, r.ctx.tail, .never, escOps ce.escs (r.ops ++ raiseOps h) j⟩ : Arr) ∈ esc :=
    fun r hr hc j cn hcn hne => hescd ▸ List.mem_flatMap.mpr
      ⟨r, List.mem_filter.mpr ⟨hr, by simp [hc]⟩, escArrs_in hcn hne⟩
  have hAp : ∀ r ∈ pass, r ∈ A := fun r h => hA ▸ List.mem_append_left _ (List.mem_append_left _ h)
  have hAe : ∀ r ∈ esc, r ∈ A := fun r h => hA ▸ List.mem_append_left _ (List.mem_append_right _ h)
  have hAf : ∀ r ∈ fin, r ∈ A := fun r h => hA ▸ List.mem_append_right _ h
  have hescF : ∀ r ∈ esc ++ fin, r.ctx.abortFreeTo p r.cap = true := by
    have : (esc ++ fin).all (fun r => r.ctx.abortFreeTo p r.cap) = true := by simpa using hesc
    exact List.all_eq_true.mp this
  have hfin' : fa = true → pass ++ esc = [] ∧ (Tw ≠ .never → md p Tw = false) := by
    intro hf
    rw [hf] at hfin
    refine ⟨?_, fun hT => ?_⟩
    · cases hpe : (pass ++ esc).isEmpty
      · simp [hpe] at hfin
      · exact List.isEmpty_iff.mp hpe
    · cases hmd : md p Tw <;> simp [hT, hmd] at hfin ⊢
  have hFA' : FinAb h ce = fa := hFA
  have hfinm : fa = true → Tw ≠ .never → ∀ j cn, caps[j]? = some cn → finOps ce.finEscs j ≠ [] →
      (⟨cn, Γa, .never, finOps ce.finEscs j⟩ : Arr) ∈ fin := fun hf hTn j cn hcn hne => by
    rw [← hfinl, hf, Bool.true_and, ite_eq_left (decide_eq_true hTn)]; exact escArrs_in hcn hne
  have hTwT : T ≠ .never → Tw = T := fun hT => by rw [← hTw]; simp [hT]
  have hTwW : own ≠ [] → ce.wty ≠ .never → Tw = ce.wty := fun hne hW => by
    rw [← hTw]
    by_cases hT : T = .never
    · have : own.isEmpty = false := by cases own <;> simp_all
      simp [hT, this]
    · simp only [hT, ite_false]
      exact Classical.byContradiction fun hne' => hwty ⟨hT, hW, hne'⟩
  simp only [thenDo, newInst]
  rw [wp_bind, wp_modifyGet, wp_bind]
  refine wp_push _ ?_
  rw [wp_bind]
  refine wp_push _ ?_
  rw [wp_pure]
  let new : Inst := ⟨.user h ids, h.effect, true, (h.fields.map (·.name)).zip (vs.map some),
    false, 0⟩
  let g' : Ghost := g.setPair s.insts.length ce
  let σ' : Store := ⟨s.cells, s.objs, s.insts ++ [new], g', s.conts, s.writes, s.acts, s.parent,
    s.writeVia⟩
  have hag : ∀ S, StoreAgree S (s.store g) σ' :=
    fun S => storeAgree_insts rfl rfl (instsLe_append (σ := (s.store g)) new ce) rfl
  have hnew : σ'.insts[s.insts.length]? = some new := by simp [σ']
  have hgn : σ'.pairs s.insts.length = some ce := by
    show (if s.insts.length = s.insts.length then some ce else g.pairs _) = some ce
    rw [ite_eq_left rfl]
  have hlen' : ids.length = h.caps.length := by omega
  have hserv : ∀ (j : Nat) (sg : Sig) (i : Nat), ce.sigs[j]? = some sg → ids[j]? = some i →
      Serves p C σ' sg i := fun j sg i h1 h2 =>
    serves_mono (hag (fun _ => True)).insts (serves_capSigs hreal.real caps ce.sigs ids hcs hlen hids j sg i h1 h2)
  have hwi : ∀ P : HandlerDecl → HCert → Prop, P h ce → WithInst p C σ' s.insts.length P :=
    fun P hP => ⟨new, h, ids, ce, hnew, rfl, hgn, hhn ▸ hfh, hcem, hceh.trans hhn.symm, hlen', hserv,
      hfc, hP⟩
  have hcaps : ∀ x ∈ ids, x ∈ envCaps env := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjc : j < caps.length := by omega
    exact lookup_cap_mem (hids j caps[j] ids[j] (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hj))
  -- each supplied capability is bound at a level among the `with`'s supplied levels (5c-op-c)
  have hlvl : ∀ x ∈ ids, ∃ la ∈ caps.filterMap Γ.lvl, envAt env la = some (.cap x) ∧
      la < Γ.length := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjc : j < caps.length := by omega
    obtain ⟨e, hfe⟩ := capSigs_mem hcs _ (List.getElem_mem hjc)
    obtain ⟨la, b, h1, h2, h3, h4, -⟩ := real_find_at hreal.real hfe
    rw [hids j caps[j] ids[j] (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hj)] at h4
    cases h4
    exact ⟨la, List.mem_filterMap.mpr ⟨_, List.getElem_mem hjc, h1⟩, h3, Ctx.ent_lt h2⟩
  have hagE : ∀ S, StoreAgreeE p S (fun _ => False) (s.store g) σ' :=
    fun S => ⟨hag S, .append (new := [new]) rfl⟩
  have hkeep : ∀ j, InstKeep p (s.store g) σ' j := InstKeep.of_append (new := [new]) rfl
  have hslt : SelfLt env s.insts.length := real_selfs_lt hreal.real
  -- the supplied capabilities, index by index, at the levels `withEntry` checked (5c-op-c-excl)
  have halign : ∀ (a x : Nat), ids[a]? = some x → ∃ la, (caps.filterMap Γ.lvl)[a]? = some la ∧
      envAt env la = some (.cap x) := by
    intro a x hx
    have hac : a < caps.length := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
    obtain ⟨e, hfe⟩ := capSigs_mem hcs _ (List.getElem_mem hac)
    obtain ⟨la, b, h1, h2, h3, h4, -⟩ := real_find_at hreal.real hfe
    rw [hids a caps[a] x (List.getElem?_eq_getElem hac) hx] at h4
    cases h4
    refine ⟨la, ?_, h3⟩
    rw [filterMap_getElem?_all (fun y hy => ?_) a, List.getElem?_eq_getElem hac]
    · simpa using h1
    · obtain ⟨e', hfe'⟩ := capSigs_mem hcs _ hy
      obtain ⟨la', -, h1', -⟩ := real_find_at hreal.real hfe'
      simp [h1']
  have hls : ∀ a ∈ caps.filterMap Γ.lvl, a < Γ.length := by
    intro a ha
    obtain ⟨y, hy, h1⟩ := List.mem_filterMap.mp ha
    obtain ⟨e', hfe'⟩ := capSigs_mem hcs _ hy
    obtain ⟨la', -, h1', h2', -⟩ := real_find_at hreal.real hfe'
    rw [h1] at h1'; cases h1'; exact Ctx.ent_lt h2'
  have hidsL : ∀ x ∈ ids, x < s.insts.length := fun x hx => by
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨la, -, hlc⟩ := halign a x ha
    exact hslt la x (by simp [envInst, hlc])
  have hcovN : Cover p σ' ((c, we) :: Γ) ((c, .cap s.insts.length) :: env) ∧
      InstModes p σ' ids ce ∧ InstLoans p σ' ids ce := by
    have hIns0 : InstsLe (s.store g) σ' := (hag (fun _ => True)).insts
    have hcov0 : Cover p σ' Γ env := Cover.mono hIns0 (fun l c' hl => hslt l c' hl) hreal.rooted.cover
    rcases withEntry_spec hwe with ⟨hst, -⟩ | ⟨hst, hw', hmok, hlbad⟩
    · have hnf : ∀ {σ0 : Store} {j : Nat} {f : String} {u : Ty}, ¬ FieldOf p σ0 j f u :=
        fun hfo => by rw [fieldOf_stateful hfo] at hst; cases hst
      exact ⟨Cover.of_stateless (hbnd.2.push (withEntry_reach_lt hbnd.2 hwe)) hst,
        ⟨fun x hx => Nat.lt_of_lt_of_le (hidsL x hx) (by simp [σ']),
          fun _ _ _ _ _ _ _ _ _ hfo _ => hnf hfo⟩,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ hfo _ => hnf hfo⟩
    have hb0 := hreal.rooted.cover.1
    have hmo0 : InstModes p (s.store g) ids ce := ⟨hidsL, fun hor a x j f u hm hxa hen hfo hx => by
      obtain ⟨la, hla, hlc⟩ := halign a x hxa
      obtain ⟨m, hm1, hm2⟩ := entered_stRoot hreal hst hlc hen
      have h1 := (hreal.rooted.cover.2 hor m j la x f u hm2 hfo hx hlc hen).1
      unfold Ctx.modesOk at hmok
      have h3 := List.all_eq_true.mp hmok (true, la)
        (List.mem_iff_getElem?.mpr ⟨a, List.getElem?_zip_eq_some.mpr ⟨hm, hla⟩⟩)
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h3
      have h4 := h3 m hm1
      rw [h1] at h4; cases h4⟩
    have hlo0 : InstLoans p (s.store g) ids ce :=
      fun hor a b ca cb j f u hab hca hcb hea heb hfo hx => by
        obtain ⟨la, hla, hlc⟩ := halign a ca hca
        obtain ⟨lb, hlb, hlbc⟩ := halign b cb hcb
        obtain ⟨m, hm1, hm2⟩ := entered_stRoot hreal hst hlc hea
        obtain ⟨h1, h2⟩ := hreal.rooted.cover.2 hor m j lb cb f u hm2 hfo hx hlbc heb
        have hlaL : la < Γ.length := hls la (List.mem_of_getElem? hla)
        have hlbL : lb < Γ.length := hls lb (List.mem_of_getElem? hlb)
        have hmL : m < Γ.length :=
          Ctx.entered_lt_len hb0 (fun y hy => by simp at hy; omega) m hm1
        have hk : ∀ (ie : InstE) n, n < Γ.length →
            Ctx.keyAt (("", Entry.inst ie) :: Γ) n = Γ.keyAt n := fun _ n hn => Ctx.keyAt_cons_lt hn
        have hE : ∀ (ie : InstE) l, l < Γ.length →
            Ctx.entered (("", Entry.inst ie) :: Γ) [l] = Γ.entered [l] := fun ie l hl =>
          Ctx.entered_of_key fun n hn => hk ie n (by simp at hn; omega)
        have hal : a < (caps.filterMap Γ.lvl).length := (List.getElem?_eq_some_iff.mp hla).1
        have hbl : b < (caps.filterMap Γ.lvl).length := (List.getElem?_eq_some_iff.mp hlb).1
        have hne : Γ.length ≠ la := by omega
        refine absurd ?_ (List.any_eq_false.mp hlbad (a, b) hab)
        unfold Ctx.loanBad
        rw [List.getElem?_append_left hal, List.getElem?_append_left hbl, hla, hlb]
        simp only [Ctx.lent, Option.some.injEq, hne, ↓reduceIte, hE _ la hlaL, hE _ lb hlbL,
          List.any_eq_true]
        refine ⟨m, hm1, ?_⟩
        simp only [Ctx.hit, Bool.and_eq_true]
        rw [Ctx.mayEnter_of_key (hk _ m hmL) (fun n hn => hk _ n
          (Ctx.entered_lt_len hb0 (fun y hy => by simp at hy; omega) n hn)),
          Ctx.excl_of_key (hk _ m hmL)]
        exact ⟨h2, h1⟩
    refine ⟨?_, InstModes.mono hIns0 hmo0, InstLoans.mono hIns0 hidsL hlo0⟩
    rw [hw']
    refine Cover.withPush (real_length hreal.real) hcov0 rfl hls
      (fun inst hd caps0 h1 h2 => by
        rw [hnew] at h1; cases h1
        simp only [new, InstKind.user.injEq] at h2
        obtain ⟨rfl, -⟩ := h2; rfl) hslt (fun j hj => ?_)
    cases hj with
    | refl => exact .inl rfl
    | @cap _ _ c0 inst0 h0 caps0 h1 h2 h3 _ h5 =>
      rw [hnew] at h1; cases h1
      simp only [new, InstKind.user.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp h3
      obtain ⟨la, hla, hlc⟩ := halign a c0 ha
      exact .inr ⟨la, List.mem_of_getElem? hla, c0, hlc, h5⟩
  -- what the new instance enters other than itself, the capabilities it took from `env` do
  have hwn : WithNest σ' n s.insts.length env := by
    refine ⟨hnI, hslt, fun j hj => ?_⟩
    cases hj with
    | refl => exact .inl rfl
    | cap h1 h2 h3 _ h5 =>
      rw [hnew] at h1; cases h1
      simp only [new, InstKind.user.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact .inr (capEnters_of_mem (hcaps _ h3) h5)
  have habok' : AbOK p C σ' A Γ env w n s.k :=
    abOK_mono_keep (hagE _) hkeep (PendFz.of_same rfl rfl) habok
  have habokK' : AbOK p C σ' (pe ++ fin) Γ env w n s.k :=
    abOK_mono_keep (hagE _) hkeep (PendFz.of_same rfl rfl) habokK
  -- `finally`'s use, on the way out (`finUse`) and on every abort point that crosses the `with`
  -- (`finArrs`), covers what `finally` may enter: the supplied capabilities' levels (decision 684)
  have harrG : ∀ r ∈ arr, Ctx.GLe p r.ctx.tail Γ := fun r hr => by
    have h0 := (chk_gle' body hb).2 r hr
    cases hrc : r.ctx with
    | nil => rw [hrc] at h0; exact absurd h0 id
    | cons ze L => rw [hrc] at h0; exact h0.2.2
  have hownG : ∀ L ∈ own, Ctx.GLe p L Γ := fun L hL => by
    rw [← hown] at hL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    exact harrG r (List.mem_filter.mp hr).1
  have hfcov : ∀ {L L' : Ctx} {hs : List Node}, Ctx.GLe p L Γ → finUse p h caps L hs = some L' →
      FinCover p σ' s.insts.length L' env hs := fun {L L' hs} hL hu =>
    finCover_of_use hnew rfl hgn hcovN.2.1 hcovN.2.2 hu fun x hx => by
      obtain ⟨la, hla, hlc, -⟩ := hlvl x hx
      rw [show L.lvl = Γ.lvl from funext (Ctx.lvl_of_names (Ctx.GLe.names hL))]
      exact ⟨la, hla, hlc⟩
  have hgj : Ctx.GLe p (Ctx.prune Γj) Γ := by
    refine (Ctx.GLe.of_le (Ctx.Le.prune (p := p) Γj)).trans ?_
    cases hown' : own with
    | nil => exact (Ctx.GLe.of_le (hj3 hown')).trans hgb
    | cons L Ls =>
      have hL : L ∈ own := hown' ▸ List.mem_cons_self
      exact (Ctx.GLe.of_le (hj1 L hL)).trans (hownG L hL)
  have hΓaC : FinCover p σ' s.insts.length Γa env (tyOs T bos) := hfcov hgj hfu
  -- the `with` runs where no borrowing `finally`'s `self` is bound
  have hso : SelfOK p Γ (! ·) := hbso.mono fun _ h' => by
    simp only [Bool.and_eq_true] at h'; exact h'.1
  have hkty' : KTy p C σ' Γk env Tw (tyOs T bos) (Out.ab ⟨Tw, Γa, A', tyOs T bos⟩) w n s.k :=
    kty_mono_keep (hagE _) hkeep (PendFz.of_same rfl rfl) hkty
  -- an escape of the new instance: through capability `j` of its handler, among those its pair
  -- lists, seen here at the signature the pair was found for
  have hescOf : ∀ (Q : HandlerDecl → HCert → Nat → List String → Prop) t,
      EscVia σ' Q s.insts.length t → ∃ j cn c' sg O',
      Q h ce j O' ∧ caps[j]? = some cn ∧ lookup env cn = some (.cap c') ∧
      Ctx.capSig Γ cn = some sg ∧ CanAb σ' sg O' c' ∧ Tgt σ' c' O' t := by
    intro Q t ht
    obtain ⟨inst', h'', ids', ce', j, c', sg, O', hi1, hk1, hg1, hj, hc1, hs1, hca, -, htg⟩ := ht
    rw [hnew] at hi1; cases hi1
    simp only [new, InstKind.user.injEq] at hk1
    obtain ⟨rfl, rfl⟩ := hk1
    rw [hgn] at hg1; cases hg1
    have hjc : j < caps.length := by
      have := (List.getElem?_eq_some_iff.mp hc1).1; omega
    exact ⟨j, caps[j], c', sg, O', hj, List.getElem?_eq_getElem hjc,
      hids j _ c' (List.getElem?_eq_getElem hjc) hc1,
      capSigs_find hcs (List.getElem?_eq_getElem hjc) hs1, hca, htg⟩
  -- delimiters (W₃): the new instance's capabilities find theirs where the `with` site's do (the
  -- frames pushed hold no `withBody` of an instance of the old store), and a suspending op on the
  -- new instance finds its `withBody`
  have hIns : InstsLe (s.store g) σ' := (hag (fun _ => True)).insts
  have hFW : ∀ X : List Frame, (∀ f ∈ X, ∀ j, f = .withBody j → j = s.insts.length) →
      FreshWB (s.store g) X := fun X hX f hf j he => by
    rw [hX f hf j he]; simp [State.store]
  have hcapsS : ∀ X, FreshWB (s.store g) X → ∀ (j : Nat) (sg : Sig) (c' : Nat),
      ce.sigs[j]? = some sg → ids[j]? = some c' →
      InBodyS σ' c' sg (X ++ s.k) ∧ InBodyH σ' (X ++ s.k) c' := by
    intro X hX j sg c' hs hc'
    have hjc : j < caps.length := by have := (List.getElem?_eq_some_iff.mp hc').1; omega
    have h0 := hsus caps[j] c' sg (hids j _ c' (List.getElem?_eq_getElem hjc) hc')
      (capSigs_find hcs (List.getElem?_eq_getElem hjc) hs)
    exact ⟨inBodyS_mono hIns (inBodyS_push hX h0.1), inBodyH_mono hIns (inBodyH_push hX h0.2)⟩
  have hHX : ∀ X, FreshWB (s.store g) X → InBodyH σ' (X ++ s.k) s.insts.length := by
    intro X hX
    refine .mk ⟨new, hnew⟩ (fun inst h0 caps0 ce0 j c' sg e1 e2 e3 e4 e5 => ?_)
      (fun inst h0 caps0 c' e1 e2 e3 => ?_)
    · rw [hnew] at e1; cases e1
      simp only [new, InstKind.user.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      rw [hgn] at e3; cases e3
      exact (hcapsS X hX j sg c' e4 e5).1
    · rw [hnew] at e1; cases e1
      simp only [new, InstKind.user.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp e3
      have hjs : j < ce.sigs.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rw [capSigs_length hcs]; omega
      exact (hcapsS X hX j _ c' (List.getElem?_eq_getElem hjs) hj).2
  have hFW1 : FreshWB (s.store g) [.withOuter s.insts.length] := hFW _ (by simp)
  have hFW2 : FreshWB (s.store g) [.withBody s.insts.length, .withOuter s.insts.length] :=
    hFW _ (by simp)
  have hH0 : InBodyH σ' s.k s.insts.length := hHX [] (hFW _ (by simp))
  have hH1 : InBodyH σ' (.withOuter s.insts.length :: s.k) s.insts.length := hHX _ hFW1
  -- the `with` exits: `finally` runs; its aborts cross what the `with` leaves (R-Edge)
  have hOut : ∀ (Γ0 : Ctx) (T' : Ty) (os' : List Node) (ab' : Bool), Ctx.GLe p Γ0 Γ →
      (T' ≠ .never → T' = Tw ∧ Ctx.Le p Γ0 Γa) → (T' ≠ .never → tyOs T' os' ⊆ tyOs T bos) →
      (T' ≠ .never → KTy p C σ' Γk env T' os' (Out.ab ⟨Tw, Γa, A', tyOs T bos⟩) w n s.k) →
      KTy p C σ' Γ0 env T' os' ab' w n (.withOuter s.insts.length :: s.k) := by
    intro Γ0 T' os' ab' hg hT' hos hkT
    rw [KTy]
    refine ⟨hwi _ ⟨Γa, fun hTn => ⟨(hT' hTn).2, hΓaC.os_sub (hos hTn)⟩, fun hF hTn => ?_, Γk,
      Out.ab ⟨Tw, Γa, A', tyOs T bos⟩, fun hTn => ?_, ?_⟩, hH0, hnI, hslt, hwn,
      fun _ => hso.gle hg⟩
    · obtain ⟨rfl, hl0⟩ := hT' hTn
      have hF' : fa = true := hFA' ▸ hF
      refine ⟨(hfin' hF').2 hTn, fun t ht => ?_⟩
      obtain ⟨j, cn, c', sg, O', hj, hcn, hlc, hfc', hca, htg⟩ := hescOf _ t ht
      have hsub : ∀ o ∈ O', o ∈ finOps ce.finEscs j := fun o ho => mem_finOps (hj o ho)
      have hne : finOps ce.finEscs j ≠ [] := by
        obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hca.ne_nil
        exact List.ne_nil_of_mem (hsub o ho)
      have hm := hfinm hF' hTn j cn hcn hne
      exact (habok'.2 _ (hAf _ hm)).2 Γa ((Ctx.GLe.of_le hl0).trans hg) (Ctx.Le.refl _)
        (hescF _ (List.mem_append_right _ hm)) t
        (.inl ⟨c', sg, hlc, hfc', hca.sub hsub, htg.sub fun o ho _ => hsub o ho⟩)
    · obtain ⟨rfl, -⟩ := hT' hTn
      exact hle hTn
    · by_cases hTn : T' = .never
      · subst hTn; exact kty_never hkty'
      · exact hkT hTn
  -- a clause's abort through the handler's capabilities, from a context its `with` takes: one an
  -- abort that ends here runs, by its ops or a `raise` clause
  have hUesc : ∀ r ∈ arr, r.cap = c → ∀ (Γ0 : Ctx), Ctx.GLe p Γ0 Γ → Ctx.Le p Γ0 r.ctx.tail →
      ∀ (Q : HandlerDecl → HCert → Nat → List String → Prop) t,
      (∀ j O', Q h ce j O' → ∀ o' ∈ O', o' ∈ escOps ce.escs (r.ops ++ raiseOps h) j) →
      EscVia σ' Q s.insts.length t →
      UTy p C σ' t Γ0 env w n (.withOuter s.insts.length :: s.k) := by
    intro r hr hrc0 Γ0 hg hl Q t hQ ht
    obtain ⟨j, cn, c', sg, O', hj, hcn, hlc, hfc', hca, htg⟩ := hescOf Q t ht
    have hsub := hQ j O' hj
    have hne : escOps ce.escs (r.ops ++ raiseOps h) j ≠ [] := by
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hca.ne_nil
      exact List.ne_nil_of_mem (hsub o ho)
    have hm := hescm r hr hrc0 j cn hcn hne
    obtain ⟨r', hr', hrc, -, hro, hu⟩ := finArrs_use hfa _ (List.mem_append_right _ hm)
    have hu' : finUse p h caps r.ctx.tail [] = some r'.ctx := hu
    have hl' : Ctx.Le p Γ0 r'.ctx := hl.trans (Ctx.Le.finUse hu')
    rw [UTy]
    refine ⟨hwi _ fun hfb => ?_, hH0, hnI, hslt, hwn, hso.gle hg, r'.ctx, hl', hfcov (harrG r hr) hu',
      (habokK'.2 r' (List.mem_append_left _ hr')).2 r'.ctx ((Ctx.GLe.of_le hl').trans hg)
        (Ctx.Le.refl _) (by
          rw [hrc]
          exact Ctx.abortFreeTo_le cn hl' (Ctx.abortFreeTo_ge cn hl
            (hescF _ (List.mem_append_left _ hm)))) t
        (by rw [hrc, hro]; exact .inl ⟨c', sg, hlc, hfc', hca.sub hsub, htg.sub fun o ho _ => hsub o ho⟩)⟩
    cases hfa : ce.finAb
    · rfl
    · have := (hfin' (by rw [← hFA, hfb, hfa]; rfl)).1
      exact absurd (List.mem_append_right pass hm) (by rw [this]; simp)
  have hlk : ∀ n, n ≠ c → lookup ((c, Bind.cap s.insts.length) :: env) n = lookup env n :=
    fun n hn' => by simp [lookup, Ne.symm hn']
  have henvi : ∀ x ∈ envCaps env, x < s.insts.length := fun x hx => by
    obtain ⟨inst, hi⟩ := habok.1 x hx
    exact (List.getElem?_eq_some_iff.mp hi).1
  -- nothing the enclosing environment names unwinds to the new instance
  have hTgtLt : ∀ n O t, TgtOf σ' Γ env n O t → t < s.insts.length := by
    intro n O t ht
    rcases ht with ⟨x, -, hl, -, -, htg⟩ | ⟨j, hl, rfl⟩
    · exact Nat.lt_of_le_of_lt (tgt_le htg) (henvi x (lookup_cap_mem hl))
    · obtain ⟨inst, hi⟩ := real_selfInst hreal.real hl
      exact (List.getElem?_eq_some_iff.mp hi).1
  have hbodyAb : AbOK p C σ' arr ((c, we) :: Γ) ((c, .cap s.insts.length) :: env)
      w n (.withBody s.insts.length :: .withOuter s.insts.length :: s.k) := by
    refine ⟨fun x hx => ?_, fun r hr => ⟨fun hv j hlj => ?_, fun Γa' hg hl hf t ht => ?_⟩⟩
    · simp only [envCaps, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨new, hnew⟩
      · exact habok'.1 x hx
    · by_cases hc : r.cap = c
      · rw [hc] at hlj; simp [lookup] at hlj
      · rw [hlk _ hc] at hlj
        exact (habok'.2 _ (hAp _ (hpassm r hr hc))).1 hv j hlj
    · cases Γa' with
      | nil => exact absurd hg id
      | cons ye Γa0 =>
        obtain ⟨y, ea⟩ := ye
        obtain ⟨hy, -, hg0⟩ := hg
        subst y
        obtain ⟨ze, L, hrc⟩ : ∃ ze L, r.ctx = ze :: L := by
          cases hrc : r.ctx with
          | nil => rw [hrc] at hl; exact absurd hl id
          | cons ze L => exact ⟨ze, L, rfl⟩
        have hl' := hl
        rw [hrc] at hl'
        obtain ⟨-, -, hl0⟩ := hl'
        have hLt : r.ctx.tail = L := by rw [hrc]; rfl
        rw [UTy]
        by_cases hc : r.cap = c
        · -- an abort to this `with`: it arrives with what its abort point owned (decision 42)
          rw [hc] at ht
          have htg : Tgt σ' s.insts.length r.ops t := by
            rcases ht with ⟨i', -, hl', -, -, htg⟩ | ⟨j, hl', -⟩
            · simp [lookup] at hl'; subst hl'; exact htg
            · simp [lookup] at hl'
          have hL : L ∈ own := hLt ▸ hownm r hr hc
          have hne : own ≠ [] := List.ne_nil_of_mem hL
          have hl0' : Ctx.Le p Γa0 r.ctx.tail := by rw [hLt]; exact hl0
          refine ⟨⟨new, h, ids, hnew, rfl⟩, hH1, c, ea, env, Γa0, rfl, rfl, hwn, hso.gle hg0, fun hti => ?_,
            fun hti => ?_⟩
          · rcases tgt_cases htg with rfl | ⟨o, ho, -, hesc⟩
            · exact absurd rfl hti
            · exact hUesc r hr hc Γa0 hg0 hl0' _ t
                (fun j O' hQ o' ho' => mem_escOps (hQ o' ho') (List.mem_append_left _ ho)) hesc
          · refine hwi _ ⟨Γa0, Ctx.Le.refl _, hOut Γa0 _ [] false hg0 (fun hW => ?_)
              (fun _ _ hx => by unfold tyOs at hx; split at hx <;> simp at hx) (fun hW => ?_),
              fun t' ht' => hUesc r hr hc Γa0 hg0 hl0' _ t'
                (fun j O' ⟨o, ho, hQ⟩ o' ho' => mem_escOps (hQ o' ho') (List.mem_append_right _ ho))
                ht'⟩
            · exact ⟨(hTwW hne hW).symm, Ctx.Le.trans hl0 ((hj1 L hL).trans hja')⟩
            · have h1 := hTwW hne hW
              subst h1
              exact kty_os_sub (List.nil_subset _) hkty'
        · -- an abort that passes the `with`, whose `finally` then runs as cleanup
          have ht' : TgtOf σ' Γ env r.cap r.ops t := by
            have hc' : (c == r.cap) = false := by simpa using Ne.symm hc
            rcases ht with ⟨i', sg, hl', hfs, hca, htg⟩ | ⟨j, hl', rfl⟩
            · rw [hlk _ hc] at hl'
              simp only [Ctx.capSig_cons, hc', Bool.false_eq_true, ↓reduceIte] at hfs
              exact .inl ⟨i', sg, hl', hfs, hca, htg⟩
            · rw [hlk _ hc] at hl'; exact .inr ⟨_, hl', rfl⟩
          have hlt := hTgtLt _ _ _ ht'
          have hf0 : Ctx.abortFreeTo p Γa0 r.cap = true := by
            simp [Ctx.abortFreeTo, Ne.symm hc] at hf; exact hf.2
          have hpm := hpassm r hr hc
          obtain ⟨r', hr', hrc, -, hro, hu⟩ := finArrs_use hfa _ (List.mem_append_left _ hpm)
          have hl' : Ctx.Le p Γa0 r'.ctx := by
            have h1 : Ctx.Le p Γa0 r.tail.ctx := by simpa [Arr.tail, hLt] using hl0
            exact h1.trans (Ctx.Le.finUse hu)
          refine ⟨⟨new, h, ids, hnew, rfl⟩, hH1, c, ea, env, Γa0, rfl, rfl, hwn, hso.gle hg0, fun _ => ?_,
            fun hti => absurd hti (Nat.ne_of_lt hlt)⟩
          rw [UTy]
          refine ⟨hwi _ fun hfb => ?_, hH0, hnI, hslt, hwn, hso.gle hg0, r'.ctx, hl',
            hfcov (harrG r hr) hu, (habokK'.2 r' (List.mem_append_left _ hr')).2 r'.ctx
              ((Ctx.GLe.of_le hl').trans hg0) (Ctx.Le.refl _)
              (by rw [hrc]; exact Ctx.abortFreeTo_le _ hl' hf0) t (by rw [hrc, hro]; exact ht')⟩
          cases hfa : ce.finAb
          · rfl
          · have := (hfin' (by rw [← hFA, hfb, hfa]; rfl)).1
            exact absurd (List.mem_append_left esc hpm) (by rw [this]; simp)
  have hbodySus : SusOK σ' ((c, we) :: Γ) ((c, .cap s.insts.length) :: env)
      (.withBody s.insts.length :: .withOuter s.insts.length :: s.k) := by
    intro x c' sg hl hf
    by_cases hx : c = x
    · subst hx
      simp only [lookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq, Bind.cap.injEq] at hl
      subst hl
      rw [hweS] at hf; cases hf
      exact ⟨.mk ⟨new, hnew⟩ fun _ _ _ _ => DelimAt.mk [] _ (by simp) hH1, hHX _ hFW2⟩
    · rw [lookup_skip hx] at hl
      have hxb : (c == x) = false := by simpa using hx
      simp only [Ctx.capSig_cons, hxb, Bool.false_eq_true, ↓reduceIte] at hf
      have h0 := hsus x c' sg hl hf
      exact ⟨inBodyS_mono hIns (inBodyS_push hFW2 h0.1), inBodyH_mono hIns (inBodyH_push hFW2 h0.2)⟩
  have hweNR : ∀ r, we ≠ .ref r := fun r he => by
    rcases withEntry_cases hwe with rfl | ⟨ie, rfl, -⟩ <;> cases he
  have hrm : CellRooted p σ' Γ env := cellRooted_mono_cells (σ := s.store g) (σ' := σ')
    (fun _ _ => rfl) (fun _ _ => rfl) ⟨[], rfl, fun _ h => nomatch h⟩ hIns hreal.real hreal.ext
    (FldAll.of_append (new := [new]) rfl).ref
    (SelfKeep.of_keep hkeep) hreal.rooted
  have hrootB : CellRooted p σ' ((c, we) :: Γ) ((c, .cap s.insts.length) :: env) :=
    cellRooted_cons hrm hbnd
      (real_length hreal.real) (fun r he => absurd he (hweNR r))
      (fun t ht _ => by rcases withEntry_cases hwe with rfl | ⟨ie, rfl, -⟩ <;> simp [Entry.ty?] at ht)
      (fun _ _ _ _ hb => by cases hb)
      (fun c' hb => by
        cases hb
        refine ⟨by simp [σ'], fun m hn i he hb' hen => ?_⟩
        rcases hwn.2.2 i hen with rfl | ⟨n', c'', hc'', he''⟩
        · exact Nat.lt_irrefl _ (hslt.at hb')
        · obtain ⟨hlt, hne⟩ := hreal.rooted.free m hn i he hb' n' c'' hc''
          exact hne (enters_back hIns hlt he''))
      (fun _ _ => hso) (fun hn own he => hweF hn own he)
      (fun ie ls i he hrs hb j hj => by
        rcases withEntry_spec hwe with ⟨-, hw'⟩ | ⟨hst, hw', -⟩
        · rw [hw'] at he; cases he
        rw [hw'] at he; cases he
        cases hrs
        rcases hb with hb | hb <;> cases hb
        cases hj with
        | refl => exact .inl rfl
        | @cap _ _ c0 inst0 h0 caps0 h1 h2 h3 _ h5 =>
          rw [hnew] at h1; cases h1
          simp only [new, InstKind.user.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          obtain ⟨la, hla, hat, hlt⟩ := hlvl c0 h3
          obtain ⟨ie', hent⟩ := hreal.rooted.capI hst la c0 hat
          have hei : envInst env la = some c0 := by simp [envInst, hat]
          have hlaE : la ∈ Γ.entered (caps.filterMap Γ.lvl) := List.mem_append_left _ hla
          cases hr : ie'.reach with
          | none =>
            have hpar : Γ.param la = true := by simp [Ctx.param, hent, hr]
            exact .inr ⟨la, hlaE, hlt, c0, hei, .inr ⟨hpar, h5⟩⟩
          | some ls' =>
            have h5' := enters_back hIns (henvi c0 (hcaps c0 h3)) h5
            rcases hreal.rooted.reach la ie' ls' c0 hent hr hei j h5' with rfl | ⟨l, hl, hll, hst'⟩
            · exact .inr ⟨la, hlaE, hlt, j, hei, .inl rfl⟩
            · refine .inr ⟨l, List.mem_append_right _ (List.mem_flatMap.mpr ⟨la, hla, ?_⟩),
                Nat.lt_trans hll hlt, hst'.mono hIns⟩
              rw [hent]; simpa [hr] using hl)
      (fun ie i he hb => by
        rcases withEntry_spec hwe with ⟨-, hw'⟩ | ⟨-, hw', -⟩
        · rw [hw'] at he; cases he
        rw [hw'] at he; cases he
        rcases hb with hb | hb <;> cases hb
        exact ⟨rfl, fun rs hrs => ⟨ce, hgn, Option.some.inj hrs⟩⟩)
      (fun hst c' hb => by
        rcases withEntry_spec hwe with ⟨hst', -⟩ | ⟨-, hw', -⟩
        · rw [hst] at hst'; cases hst'
        · exact ⟨_, hw'⟩) hcovN.1
      (fun i hb hg x' hen hnf => by
        rcases hb with hb | hb <;> cases hb
        cases hen with
        | refl =>
          intro inst hd caps hx hk q hq _
          rw [hnew] at hx; cases hx
          simp only [new, InstKind.user.injEq] at hk
          obtain ⟨rfl, -⟩ := hk
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
          obtain ⟨v, -, hv⟩ := fieldAt_zip (x := new) rfl hvlen hnd hj
          exact ⟨v, hv⟩
        | @cap _ _ c0 inst0 h0 caps0 h1 h2 h3 _ h5 =>
          rw [hnew] at h1; cases h1
          simp only [new, InstKind.user.injEq] at h2
          obtain ⟨-, rfl⟩ := h2
          obtain ⟨la, -, hat, -⟩ := hlvl c0 h3
          exact hrm.pres hg x' la c0 (by simp [envInst, hat]) h5
            fun hf => hnf (hf.cons (real_length hreal.real)))
  refine ⟨hp, hwf.checked, hwf.frag, ⟨g', ?_⟩, ?_, ?_, hfz,
    hna, hacts.mono rfl (NaKeep.append rfl rfl),
    NaBnd.step (pop := []) (push := [.withBody _, .withOuter _]) hnb rfl rfl (by simp)
      (by simp [Frame.params?]) (NaFw.insts (instsSame_append _ fun _ h => by cases h) rfl rfl
        (by obtain ⟨_, _, _, h3, _⟩ := hsc; exact h3))
      fun a h => ⟨a, h, rfl, rfl⟩,
    hpd.pop1 rfl [.withBody _, .withOuter _]⟩
  · refine ⟨(c, we) :: Γ, (c, e) :: Γb, ⟨T, (c, e) :: Γb, arr, bos⟩, w, n,
      RealW.mk' (Γ := (c, we) :: Γ) (env := (c, .cap s.insts.length) :: env)
        ⟨rfl, ?_, real_mono (hag _) (SelfKeep.of_keep hkeep) hreal.real⟩ hrootB
        ((hreal.ext.mono (F := fun _ _ => False) (hag (fun _ => True)).objs hIns (fun _ _ => rfl)
          (fun _ _ => rfl) ((hag (fun _ => True)).hops_grow fun _ _ => trivial)
          ⟨[], rfl, fun _ h => nomatch h⟩).cons
          (hbnd) (real_length hreal.real) (fun r he => absurd he (hweNR r))),
      ⟨by simpa [cellsOf] using henv.1,
        fun c' hc' => henv.2 c' (by simpa [cellsOf] using hc')⟩, hw,
      Nat.le_trans hnI (by simp),
      ⟨FinBound.cons_iff.mpr ⟨fun hn' fs _ he _ => absurd he (hweF hn' (some fs)), hfb.1⟩,
        FinFrame.cons _ (FinFrame.cons _ (FinAll.cons_iff.mpr
          ⟨fun hn' fs _ he _ => absurd he (hweF hn' (some fs)), hfb.2⟩))⟩, hb,
      fun _ => Ctx.Le.refl _, ?_, hbodyAb, .inl ⟨hbw2, (hbso.mono fun _ h' => by
        simp only [Bool.and_eq_true] at h'; exact h'.2).cons (fun hn own he => hweF hn own he), hbA⟩,
      hbodySus,
      hbnd.pushI (fun r he => absurd he (hweNR r)) (withEntry_reach_lt hbnd.2 hwe)⟩
    · exact hweR _ _
        (serves_handlerSig hnew rfl (hhn ▸ hfh) hcem (hceh.trans hhn.symm) hlen' hserv hok hgn hfc
          hcovN.2.1 hcovN.2.2)
    · rw [KTy]
      exact ⟨hH1, c, env, Γb, rfl, hwn, fun _ => ⟨e, rfl⟩, hOut Γb T bos (Out.ab ⟨T, (c, e) :: Γb, arr, bos⟩) hgb
        (fun hT => ⟨(hTwT hT).symm, (hj2 hT).trans hja'⟩) (fun _ _ hx => hx) (fun hT => by
          have h1 := hTwT hT
          subst h1
          exact kty_of_tyOs hkty')⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, hobjs ▸ h1, h2⟩
    have := hcnt o
    have hfo : fieldObjs ⟨.user h ids, h.effect, true, (h.fields.map (·.name)).zip (vs.map some),
        false, 0⟩ = vs.flatMap valObjs := fieldObjs_zip _ _ (by simp [hvlen])
    have h0 : instObjs ([] : List Inst) = [] := rfl
    simp only [heldObjs, modeObjs, frameObjs, List.flatMap_cons, instObjs_append, instObjs_cons,
      hfo, h0, List.count_append, List.append_nil, List.nil_append] at this ⊢
    omega
  · have hsc1 : ScopeInv { s with mode := .eval body env } :=
      inv_pop (s := { s with k := .args [] vs env (.with_ h c ids body) :: s.k, mode := .ret .unit })
        (push := []) rfl rfl rfl rfl (by simp [liveFree]) (by simp)
        (fun x hx => by rcases hx with hx | ⟨g, hg, -⟩ <;> simp_all [modeCaps, frameCaps])
        (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hsc
    refine inv_with (s := { s with mode := .eval body env }) (vs := vs) hsc1 rfl rfl rfl rfl rfl
      rfl rfl hvlen hnd (fun j q v hq hv => ?_) (fun x hx => hcaps x hx) (fun x hx => ?_)
      (Kept.of_eq rfl rfl)
    · obtain ⟨tj, h1, h2⟩ := hvs j v hv
      rw [List.getElem?_map, hq] at h1; cases h1
      rw [hp]
      refine vty_mono ?_ h2
      exact ObjsLe.of_objs rfl (Nat.le_refl _) (by simp [State.store])
    · simp only [modeCaps, envCaps, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr hx

omit hle in
/-- `abort(v)` in a `fallible` clause: the operand runs above an `abort` frame; its value has the
type of the clause's own `with`, and the unwind to that `with` crosses what the operand leaves
(decision 62). -/
theorem eval_abort {ln : Nat} {x : Expr} (hchk : chk p C Γ (.abort ln x) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.abort ln x)) (hcc : Ctx.Bnd Γ)
    (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.abort ln x) env) { s with line := l } (Post p C) := by
  have hxw2 : CodeIn p Γ x := by
    have := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
    exact ⟨by simpa only [W4.exprInW4m] using this.1,
      this.2.1.mono fun _ h' => by simpa [W4.finInM] using h', by simpa [W4.argsIn] using this.2.2⟩
  simp only [eval]
  split
  next i hl =>
    rw [wp_bind]; refine wp_push _ ?_
    rw [wp_pure]
    refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
      (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
    have hsus' := susOK_push (X := [.abort i]) (freshWB_of (by simp)) hsus
    simp only [chk] at hchk
    -- `self` is a clause's: `.other`, or `.selfS _ none` in a handler with fields
    split at hchk
    rotate_right
    · contradiction
    all_goals
      split at hchk
      · contradiction
      rename_i ox hx
      split at hchk
      · rename_i hnv
        cases hchk
        refine ⟨Γ, ox.ctx, ox, w, n, hreal, henv, hw, hnI, hfb.cons _, hx, fun h => absurd hnv h, ?_,
          abOK_push (fun _ _ h => by rw [UTy]; exact h) habok, .inl hxw2, hsus',
          hcc⟩
        rw [KTy]; exact ⟨fun h => absurd hnv h, PinWalk.below hwf.scope rfl (kty_pinWalk hkty)⟩
      split at hchk
      · contradiction
      split at hchk
      · rename_i hnv hos hf
        cases hchk
        have hr := habok.2 ⟨"self", ox.ctx, ox.ty, []⟩ (by simp)
        refine ⟨Γ, ox.ctx, ox, w, n, hreal, henv, hw, hnI, hfb.cons _, hx, fun _ => Ctx.Le.refl _, ?_,
          abOK_push (fun _ _ h => by rw [UTy]; exact h)
            (abOKw_sub (fun _ h => List.mem_append_left _ h) habok), .inl hxw2, hsus',
          hcc⟩
        rw [KTy]
        exact ⟨fun _ => ⟨hr.1 hnv i hl, hr.2 ox.ctx (chk_gle x hx) (Ctx.Le.refl _) hf i
          (.inr ⟨i, hl, rfl⟩), fun hrt => by simpa [tyOs, hrt] using hos⟩,
          PinWalk.below hwf.scope rfl (kty_pinWalk hkty)⟩
      · contradiction
  next => exact wp_ill _

end

section
variable {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node}
  {ab : Bool} {w n : Nat}

/-- The `with` body completed: its capability ends. -/
theorem ret_withBody {i : Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .withBody i :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.withBody i :: k)) :
    WP (retFrame (.withBody i) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨-, x, env0, Γ0, rfl, -, hΓ, hk2⟩ := hkty
  obtain ⟨e, rfl⟩ := hΓ (vty_ne_never hv.vty)
  simp only [retFrame, wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ0, env0, T, os, ab, w, n,
    hreal.uncons (fun _ h => by cases h),
    ⟨by simpa [cellsOf] using henv.1, fun c hc => henv.2 c (by simpa [cellsOf] using hc)⟩,
    hw, hn, ⟨(FinAll.cons_iff.mp hfb.1).2, (FinAll.cons_iff.mp hfb.2).2⟩,
    hv.uncons (hreal.uncons fun _ h => by cases h),
    hk2⟩, ?_, ?_, hwf.frozen, hwf.noalias, hwf.acts,
    hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h, hwf.pend.pop1 hk []⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    simp [heldObjs, hm, hk, frameObjs, modeObjs]
  · exact inv_pop (s := s) (push := []) rfl hm hk rfl (by simp [liveFree]) (by simp)
      (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps]) (Kept.of_eq rfl rfl)
      (fun _ _ _ h => nomatch h) (by simp) hwf.scope

/-- The `with` exits: `finally` runs above a `finally` frame holding the `with`'s value, or the
instance is deactivated and the value goes on. -/
theorem ret_withOuter {i : Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .withOuter i :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.withOuter i :: k)) :
    WP (retFrame (.withOuter i) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨⟨inst, h, caps, ce, hi, hkind, hgce, hfind, hce, hceh, hlen, hserv, hfcw, Γa, hΓa, hfa,
    Γk, abk, hle, hk2⟩, hbody, hni, hsi, hwn, hso⟩ := hkty
  have hTn := vty_ne_never hv.vty
  -- `finally` runs above what `check₂` left after its use (`finUse`, decision 684)
  obtain ⟨hla, hfc⟩ := hΓa hTn
  have hleK : Ctx.Le p Γ Γk := hla.trans (hle hTn)
  obtain ⟨h', hf', hok, hfbo⟩ := certOk_spec ((check₂_spec hwf.checked).2.2.2 ce hce)
  rw [hceh, hfind] at hf'; cases hf'
  have hfrh := frag_handler hwf.frag (List.mem_of_find?_eq_some hfind)
  simp only [retFrame]
  refine wp_exitWith (inst := inst) v hi hkind (fun hnf => ?_) (fun fb hb => ?_)
  · have hmd := (certOk_state ((check₂_spec hwf.checked).2.2.2 ce hce)
      (by rw [hceh]; exact hfind)).1 hnf
    refine wp_finishWith p hi hwf.prog
      (finish_dropOK_all hwf.prog hwf.scope.fields hi hkind hmd g) ?_
    have hle' : InstsLe (s.store g) ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes,
        s.acts, s.parent, s.writeVia⟩ :=
      instsLe_upd (f := finishInst) (fun _ => rfl) rfl rfl
    have hag : ∀ S, StoreAgree S (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ :=
      fun S => storeAgree_insts rfl rfl hle' rfl
    have hP : PresKeep p (· = i) (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ := PresKeep.upd_at rfl
    have hce' : ∀ {Γ' : Ctx} {env' : Env}, RefEnt Γ' env' (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ := (entAll_finish s g i).ref
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env, T, os, abk, w, n,
      realW_mono (hag _) (SelfKeep.of_pres hP hsi fun j hj => by subst hj; exact Nat.le_refl _) hce'
        (realW_le hleK hreal), henv, hw,
      (by show n ≤ (upd s.insts i _).length; rw [length_upd]; exact hn),
      FinOK.le hleK hfb,
      (hv.mono_cells (hag (fun _ => True)).objs (hag (fun _ => True)).insts
        (fun _ _ => rfl) (fun _ _ => rfl) ((hag (fun _ => True)).hops_grow fun _ _ => trivial)
        ⟨[], rfl, fun _ h => nomatch h⟩
        (SelfKeep.of_pres hP hsi fun j hj => by subst hj; exact Nat.le_refl _)
        hreal.real (entAll_finish s g i).val).pw
        (Ctx.Pw.weaker_of_le hleK)
        (realW_mono (hag _) (SelfKeep.of_pres hP hsi fun j hj => by subst hj; exact Nat.le_refl _)
          hce' (realW_le hleK hreal)),
      kty_mono ⟨hag _, instsAgreeE_finish rfl⟩ hP (fun j hj => by subst hj; exact hni)
        (PendFz.of_same rfl rfl) hk2
        (fun j hj => .inr (by subst hj; exact hni))⟩, ?_, ?_, hwf.frozen, hwf.noalias,
      hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ _ => rfl),
      hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) rfl fun a h => h,
      hwf.pend.pop1 hk []⟩
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have := count_instObjs_upd o s.insts i finishInst inst hi
      simp only [heldObjs, hm, hk, frameObjs, modeObjs, List.flatMap_cons, List.count_append,
        List.count_nil, fieldObjs_finishInst] at this ⊢
      omega
    · exact inv_finish (top := .withOuter i) (push := []) hwf.scope hk (.inl rfl) rfl rfl
        (by simp) (by simp) rfl (Kept.of_eq rfl rfl)
  · obtain ⟨o, ho, hoab, homd, harr⟩ := hfbo fb hb
    have hrealA := realW_le hla hreal
    have hreal' := realW_le (hle hTn) hrealA
    have hbelow : ∀ y ∈ caps, y < i := hwf.scope.below i inst h caps hi hkind
    have hsoA : SelfOK p Γa (! ·) := (hso hTn).le hla
    have hfbS : h.finBody.isSome = true := by simp [hb]
    obtain ⟨inst2, h2, caps2, ce2, e1, e2, e3, hmo, hlo, -⟩ := id hfc
    rw [hi] at e1; cases e1
    rw [hkind] at e2; simp only [InstKind.user.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
    rw [hgce] at e3; cases e3
    have hnest : ∀ j, Enters (s.store g) i j →
        CapEnters (s.store g) env j ∨ (n ≤ j ∧ SelfLt env j) := fun j hj =>
      (hwn.2.2 j hj).elim (fun h => by subst h; exact .inr ⟨hwn.1, hwn.2.1⟩) .inl
    have hunder : Under (s.store g) Γa env n (finEnv i h caps) :=
      under_of_inst hi hkind hbelow (instEnvOf_finEnv i h caps) hnest
        (avoid_of_fin hrealA hsoA hi hkind hfbS hfc hwn fun _ hj => hj)
    have hunderK : Under (s.store g) Γk env n (finEnv i h caps) :=
      ⟨hunder.nest, hunder.old, hunder.avoid.pw (Ctx.Pw.weaker_of_le (hle hTn))⟩
    -- the `with`'s value was handed to `finally`'s use, which may enter none of what it borrows
    have hvaA : ValAvoid (s.store g) Γa v os (EntersEnv (s.store g) (finEnv i h caps)) := by
      cases hT : isRefTy T
      · intro i' f ep wr hvl hl' _ _
        obtain ⟨u, hu⟩ : ∃ u, T = .ref u := by
          rcases hvl with h | ⟨_, _, h⟩ <;> exact hv.ref_ty h
            (by rw [(Ctx.Pw.weaker_of_le hla).length]; exact hl') (by simp)
        rw [hu] at hT; simp [isRefTy] at hT
      · have hfc' : FinCover p (s.store g) i Γa env os := by simpa [tyOs, hT] using hfc
        exact valAvoid_of_fin hrealA (hv.pw (Ctx.Pw.weaker_of_le hla) hrealA) hsoA hi hkind hfbS
          hfc' hwn fun j hj => entersEnv_inst hi hkind hbelow (instEnvOf_finEnv i h caps) hj
    have hlenK : Γk.length = Γa.length := (Ctx.GLe.of_le (hle hTn)).length
    have hsl := (handlerOk_spec hok).1
    have hrfW : RealW p C (s.store g) (finCtxW p C h ce.sigs) (finEnv i h caps) s.cells.length :=
      real_finEnvW hi hkind hfind hce hceh hlen hserv hsl hok hgce hfcw
        (entryReal_finSelf hwf.checked hwf.frag hwf.scope (by rw [hk]; exact List.mem_cons_self) hi
          hkind hfind (by rw [hb]; rfl)) hbelow hmo hlo
        (fun hg x hx => by
          rcases hwn.2.2 x hx with hxi | ⟨l, c, hl, hen⟩
          · intro inst2 hd2 caps2 hi2 hk2 q hq _
            rw [hxi] at hi2
            obtain rfl : inst = inst2 := Option.some.inj (hi.symm.trans hi2)
            rw [hkind] at hk2; cases hk2
            have hfi := hwf.scope.fields i inst hi
            rw [hkind] at hfi
            exact hfi.2.2.2.2.1 (by rw [hk]; exact List.mem_cons_self) q hq
          · exact clausePres_withSite hrealA hsoA hg hl hen)
    have hfw : CodeIn p (finCtxW p C h ce.sigs) fb :=
      ⟨(hfrh.2 fb hb).1, selfOK_fin hfind (hfrh.2 fb hb).2,
        frag_fin_argsIn hwf.frag (List.mem_of_find?_eq_some hfind) hb⟩
    have hpf := plain_finCtx (p := p) h ce.sigs
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, finCtxW p C h ce.sigs, o.ctx, o, s.cells.length,
      i, hrfW, ⟨by simp [cellsOf_finEnv], by simp [cellsOf_finEnv]⟩, Nat.le_refl _,
      Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi).1,
      ⟨FinAll.finCtxW rfl, FinAll.finCtxW ⟨_, List.mem_cons_self⟩⟩, ho,
      fun _ => Ctx.Le.refl _, ?_, ⟨real_envCaps hrfW.real, fun r hr => ?_⟩, .inl hfw,
      susOK_asCap.mp (susOK_unSelf.mp (by
        rw [finCtxW_unSelf]
        exact susOK_push (X := [.finally i v]) (freshWB_of (by simp))
          (susOK_fin hi hkind hgce hsl hlen hbody))),
        Ctx.NoRef.bnd (finCtxW_noRef h ce.sigs) (finCtxW_instBnd h ce.sigs hsl)⟩, ?_, ?_, hwf.frozen,
          hwf.noalias, hwf.acts,
      NaBnd.step (pop := [_]) (push := [.finally i v]) hwf.nabnd hk rfl (by simp [Frame.params?])
        (by simp [Frame.params?]) (NaFw.of_eq rfl rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩,
      hwf.pend.pop1 hk [.finally i v]⟩
    · rw [KTy]
      exact ⟨homd, ⟨inst, hi⟩, Nat.le_refl _, fun hT => finDone_end hi hkind (chk_gle fb ho)
        ((certOk_state ((check₂_spec hwf.checked).2.2.2 ce hce) (by rw [hceh]; exact hfind)).2
          fb o hb ho hT), Γk, env, w, n,
        T, os, abk, hreal', hunderK, henv,
        real_cells_lt hreal.real, hw, hsi, hni, FinOK.le hleK hfb,
        hv.pw (Ctx.Pw.weaker_of_le hleK) hreal',
        fun i' f ep _ hvl hl hx hE => hvaA i' f ep hvl (hlenK ▸ hl) hx hE,
        hk2⟩
    · -- an abort from `finally` goes through a capability of the handler its pair lists
      obtain ⟨hcr, hfc⟩ := harr r hr
      rcases clauseArrOk_cases hcr with ⟨h1, -⟩ | ⟨hval, hesc⟩
      · cases h1
      refine ⟨fun hv' => absurd hval hv', fun Γf hga _ hfa' t ht => ?_⟩
      have hF : FinAb h ce = true := by
        have hab : o.ab = true := by
          cases ha : o.arr with
          | nil => rw [ha] at hr; cases hr
          | cons => simp [Out.ab, ha]
        simp [FinAb, hb, hoab hab]
      obtain ⟨hmd, hU⟩ := hfa hF hTn
      dsimp only
      rw [UTy]
      refine ⟨Nat.le_refl _, ⟨inst, hi⟩,
        finDone_abort hi hkind hga (capEsc_ne_self hesc) hfc hfa', Γa, env, w, n, T, hrealA,
        hunder, henv, real_cells_lt hrealA.real, hw,
        hsi, hni, FinOK.le hla hfb, hv.vty, hmd, hU t ?_⟩
      rcases ht with ⟨x, sg, hl, hfs, hca, htg⟩ | ⟨j, hl, -⟩
      · have hfs0 : Ctx.capSig (finCtx p h ce.sigs) r.cap = some sg := by
          rw [← finCtxW_unSelf (C := C), Ctx.capSig_unSelf, Ctx.capSig_asCap]; exact hfs
        replace hfs := Ctx.find_cap_of_capSig hpf.2 hfs0
        have hfs' : Ctx.find (("self", Entry.other) :: capsCtx h.caps ce.sigs) r.cap =
            some (.cap sg) := by
          unfold finCtx at hfs
          cases hfcap : h.finallyCap with
          | none => simpa [hfcap] using hfs
          | some c' =>
            have hne : (c' == r.cap) = false := by
              simpa using fun h' => hfc (by rw [hfcap, h'])
            simpa [hfcap, Ctx.find, hne] using hfs
        exact EscVia.imp (fun _ _ _ _ hQ o' ho' => finOps_mem (hQ o' ho'))
          (escVia_of_capEsc (E := fun ce => finOps ce.finEscs) hi hkind hgce hbelow hsl hlen hesc
            hfs' (lookup_finEnv hl hfc) hca htg)
      · rcases lookup_instEnv (lookup_finEnv hl hfc) with ⟨hs, -⟩ | ⟨-, j, q, c, -, -, -, hx⟩
        · exact absurd hs (capEsc_ne_self hesc)
        · cases hx
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      simp only [heldObjs, hm, hk, frameObjs, modeObjs, List.flatMap_cons, List.count_append,
        List.count_nil]
      omega
    · exact inv_fin (push := []) hwf.scope hk rfl hi hkind rfl (by simp) (by simp)
        (fun x hx => envCaps_finEnv hx) (Kept.of_eq rfl rfl)

/-- `finally` completed: its value is dropped, the instance's present fields too (`finally` is
done with them: `FinDone`), and the `with`'s value goes on. -/
theorem ret_finally {i : Nat} {r : Value} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .finally i r :: k) (hreal : RealW p C (s.store g) Γ env w)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.finally i r :: k)) (hw : w ≤ s.cells.length)
    (hn : n ≤ s.insts.length) :
    WP (retFrame (.finally i r) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨hmdv, -, hni, hfd, Γc, envc, wc, nl, Tw, osw, abw, hrc, -, henvc, hltc, hwc, hsl, hnl,
    hfbc, hr, -, hk2⟩ := hkty
  obtain ⟨-, -, -, -, inst, h, caps, hi, hkind, -⟩ := hwf.scope.top hk
    (plainF_other (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h))
  simp only [retFrame]
  rw [wp_bind]
  refine wp_dropped p _ v hwf.prog (dropOK_of_vty hv.vty (hmdv (vty_ne_never hv.vty))) ?_
  rw [wp_bind]
  refine wp_finishWith p hi hwf.prog (finish_dropOK_fin' hwf.prog hwf.scope.fields hreal.real
    (hfd (vty_ne_never hv.vty)) hi hkind) ?_
  rw [wp_pure]
  have hle' : InstsLe (s.store g) ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes,
      s.acts, s.parent, s.writeVia⟩ :=
    instsLe_upd (f := finishInst) (fun _ => rfl) rfl rfl
  have hag : ∀ S, StoreAgree S (s.store g)
      ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
        s.writeVia⟩ :=
    fun S => storeAgree_insts rfl rfl hle' rfl
  have hP : PresKeep p (· = i) (s.store g)
      ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
        s.writeVia⟩ := PresKeep.upd_at rfl
  have hce' : ∀ {Γ' : Ctx} {env' : Env}, RefEnt Γ' env' (s.store g)
      ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
        s.writeVia⟩ := (entAll_finish s g i).ref
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γc, envc, Tw, osw, abw, wc, nl,
    realW_mono (hag _) (SelfKeep.of_pres hP hsl fun j hj => by subst hj; exact hni) hce' hrc, henvc,
    Nat.le_trans hwc hw, (by show nl ≤ (upd s.insts i _).length; rw [length_upd]; omega),
    hfbc, hr.mono_cells (hag (fun _ => True)).objs (hag (fun _ => True)).insts (fun _ _ => rfl)
      (fun _ _ => rfl) ((hag (fun _ => True)).hops_grow fun _ _ => trivial)
      ⟨[], rfl, fun _ h => nomatch h⟩
      (SelfKeep.of_pres hP hsl fun j hj => by subst hj; exact hni) hrc.real
      (entAll_finish s g i).val,
    kty_mono ⟨hag _, instsAgreeE_finish rfl⟩ hP (fun j hj => by subst hj; omega)
      (PendFz.of_same rfl rfl) hk2
      (fun j hj => .inr (by subst hj; omega))⟩, ?_, ?_, hwf.frozen, hwf.noalias,
      hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ _ => rfl),
      hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) rfl fun a h => h,
      hwf.pend.pop1 hk []⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have := count_instObjs_upd o s.insts i finishInst inst hi
    simp only [heldObjs, hm, hk, frameObjs, modeObjs, List.flatMap_cons, List.count_append,
      fieldObjs_finishInst, List.count_nil] at this ⊢
    omega
  · exact inv_finish (top := .finally i r) (push := []) hwf.scope hk (.inr ⟨r, rfl⟩) rfl rfl
      (by simp) (by simp) rfl (Kept.of_eq rfl rfl)

/-- A clause's exit: its cells end and its exclusive handler's loan is given back. A clause that
suspended returns only once it resumed: its scope ends are inert then. -/
theorem ret_clause {i : Nat} {op : String} {cs : List Nat} {ex : Bool} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = .clause i op cs ex :: k)
    (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length)
    (hfb : FinOK Γ env n k) (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.clause i op cs ex :: k)) :
    WP (retFrame (.clause i op cs ex) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  have hTn := vty_ne_never hv.vty
  -- what the value returns to, and the cells the clause's exit ends
  obtain ⟨Γ', env', T', os', ab', w', n', hex, hsafe, hcs, hr', he', hw', hn', hfb', hfr, hv', hk2⟩ :
      ∃ Γ' env' T' os' ab' w' n',
      ExOK (s.store g) i ex ∧ (∀ c ∈ cs, CellSafe p (s.store g) c) ∧
      (∀ c ∈ cs, w' ≤ c ∧ c ∉ cellsOf env') ∧
      RealW p C (s.store g) Γ' env' w' ∧ EnvOK w' env' ∧ w' ≤ s.cells.length ∧
      n' ≤ s.insts.length ∧ FinOK Γ' env' n' k ∧
      (∀ F, ¬ FreshAt s (.clause i op cs ex) F) ∧ ValW p (s.store g) Γ' env' w' v T' os' ∧
      KTy p C (s.store g) Γ' env' T' os' ab' w' n' k := by
    rcases hkty with ⟨-, hex, hi, hk0⟩ | ⟨hex, -, hcs, -, hns, hsp⟩
    · exact ⟨Γ, env, T, os, ab, w, n, hex, fun c hc => (hi c hc).1,
        fun c hc => ⟨(hi c hc).2.1, (hi c hc).2.2⟩, hreal, henv, hw, hn, hfb, not_freshAt_inert hi,
        hv, hk0⟩
    · by_cases hsusp : SuspAt (s.store g).insts i op
      · exact absurd (hsp hsusp).1 hTn
      obtain ⟨hfree, Γc, envc, wc, nl, abc, osc, hrc, -, henvc, hltc, hwc, -, hnl, hfbc, hch, hk0⟩ :=
        hns hsusp
      -- the value: not a borrow, or one of the hops the clause reached through its parameters,
      -- which are rooted at the perform site (5c-op-b)
      have hvc : ValW p (s.store g) Γc envc wc v T osc := by
        obtain ⟨-, hfr⟩ := hfree hTn
        cases hr : isRefTy T
        · exact ValW.move (ObjsLe.refl _) hr hv
        obtain ⟨hho, hhr⟩ := hfr hr
        obtain ⟨hcH, hrr⟩ := hch hr
        -- no `&mut` value leaves a clause: one is of a cell of the clause's own (`MutW`), which
        -- its origins, no local's (`HandOs`), cannot root, and no parameter's referent either
        -- (`ExtOK` asks a cell below the clause's watermark, which its own cells are not)
        have hmuT : isMutRef T = false := by
          cases hmu : isMutRef T
          · rfl
          exfalso
          obtain ⟨u, rfl⟩ : ∃ u, T = .refMut u := by cases T <;> simp [isMutRef] at hmu ⊢
          obtain ⟨-, -, hx, -, -, hmw, -⟩ := hv.wr u rfl
          obtain ⟨m, c, ep, -, hce, rfl⟩ := hmw hho.1
          have hwc := henv.2 c (envAt_cell_mem hce)
          rcases hx _ _ u rfl rfl hho.1 with h | ⟨-, h⟩ | h
          · rcases h with ⟨m', -, hm', -⟩ | ⟨_, _, _, _, _, -, -, hl, -⟩ |
              ⟨_, _, _, -, -, hl, -⟩ | ⟨_, _, _, _, _, -, -, hl, -⟩ |
              ⟨_, _, _, _, _, _, _, _, -, -, hl, -⟩
            · exact hho.2.1 m' hm'
            all_goals cases hl
          · simp only [ExtOK, ExtR] at h; exact absurd h.1 (by omega)
          · obtain ⟨⟨-, -, ⟨_, _, _, hl⟩, -⟩, -⟩ := h; cases hl
        exact ValW.mk' hv.vty
          (valExt_of_hand hreal.real hv.vty hv.ext hho hhr (fun _ h => h) hr hcH hrr)
          (fun _ => hv.epoch hho.1 hmuT) hrc hmuT
      refine ⟨Γc, envc, T, osc, abc, wc, nl, hex,
        fun c hc => cellSafe_of_real hreal.real (hfree hTn).1 c (hcs c hc),
        fun c hc => ?_, hrc, henvc, by omega, by omega, hfbc, not_freshAt_notSusp hsusp,
        hvc, hk0⟩
      have := henv.2 c (hcs c hc)
      exact ⟨by omega, fun h => by have := hltc c h; omega⟩
  simp only [retFrame]
  rw [wp_bind]
  refine wp_endCells cs hwf.prog hsafe ?_
  refine wp_exitLoan i ex _ ?_
  let σ' : Store :=
    ⟨killCells s.cells cs.reverse, s.objs, upd s.insts i (exitInst ex), g, s.conts, s.writes,
      s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩
  have hag : ∀ S : Nat → Prop, (∀ c, S c → c ∉ cs.reverse) → StoreAgree S (s.store g) σ' :=
    fun S hS => (storeAgree_kill_safe (σ := s.store g) hS fun c hc =>
      hsafe c (List.mem_reverse.mp hc)).trans (storeAgree_insts rfl rfl
        (instsLe_upd (σ := ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
          s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩)
          (σ' := σ') (f := exitInst ex) (fun _ => rfl) rfl rfl) rfl)
  have hagw := hag (· < w') fun c h hc => by have := (hcs c (List.mem_reverse.mp hc)).1; omega
  have hag0 := hag (· ∈ cellsOf env') fun c h hc => (hcs c (List.mem_reverse.mp hc)).2 h
  have hag1 := hag (fun c => c ∈ cellsOf env' ∨ c < w') fun c h hc => h.elim
    (fun h => (hcs c (List.mem_reverse.mp hc)).2 h)
    (fun h => by have := (hcs c (List.mem_reverse.mp hc)).1; omega)
  have hkeep : ∀ j, InstKeep p (s.store g) σ' j :=
    InstKeep.of_upd (σ := s.store g) (σ' := σ') rfl (fun _ => ⟨rfl, rfl⟩)
  have hce' : ∀ {Γ' : Ctx} {env' : Env}, RefEnt Γ' env' (s.store g) σ' :=
    (FldAll.of_upd (σ := s.store g) (σ' := σ') (f := exitInst ex) rfl
      fun _ => ⟨rfl, fun _ => .inl rfl⟩).ref
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, ?_⟩, ?_, ?_, hwf.frozen, hwf.noalias,
    hwf.acts.filter rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ hx => hx),
    hwf.nabnd.popClause hk rfl
      ((NaFw.kill (s' := { s with cells := killCells s.cells cs.reverse }) rfl
        (fun c hc => hsafe c (List.mem_reverse.mp hc)) rfl rfl).trans
        (NaFw.upd rfl (fun _ => rfl) rfl rfl)) hsafe rfl,
    hwf.pend.pop1 hk []⟩
  · exact ⟨Γ', env', T', os', ab', w', n', realW_mono hag1 (SelfKeep.of_keep hkeep) hce' hr', he',
      by show w' ≤ (killCells s.cells cs.reverse).length; rw [length_killCells]; omega,
      (by show n' ≤ (upd s.insts i _).length; rw [length_upd]; exact hn'),
      hfb',
      hv'.mono_cells hag0.objs hag0.insts hag0.cells hagw.cells (hagw.hops_grow fun _ hc => hc)
        ⟨[], rfl, fun _ h => nomatch h⟩ (SelfKeep.of_keep hkeep) hr'.real
        (FldAll.of_upd (σ := s.store g) (σ' := σ') (f := exitInst ex) rfl
          fun _ => ⟨rfl, fun _ => .inl rfl⟩).val,
      kty_mono_keep ⟨hagw, .upd_state (i := i)
        (f := exitInst ex) (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩ hkeep (PendFz.of_killCells rfl rfl) hk2⟩
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    have := count_cellObjs_kill o cs.reverse s.cells
    simp only [heldObjs, hm, hk, modeObjs, frameObjs, List.flatMap_cons, List.count_append,
      List.nil_append, instObjs_upd_same (f := exitInst ex) (fun _ => rfl)]
    omega
  · exact inv_exit hwf.scope hk hex.shared_eq rfl rfl rfl hfr (Kept.of_agree (g := g) hagw)

/-- Nothing returns to a `terminal` marker: the clause above it has type `!` (terminal-return). -/
theorem ret_terminal {op : String} (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.terminal op :: k)) :
    WP (retFrame (.terminal op) v) { s with k := k } (Post p C) := by
  simp only [KTy] at hkty
  exact absurd hkty.1 (vty_ne_never hv.vty)

/-- `abort(v)`'s operand returned: the unwind to the clause's `with` carries `v` at its type. -/
theorem ret_abort {i : Nat} (hwf : WfState p C s) (hm : s.mode = .ret v)
    (hk : s.k = .abort i :: k) (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hn : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.abort i :: k)) :
    WP (retFrame (.abort i) v) { s with k := k } (Post p C) := by
  simp only [KTy] at hkty
  obtain ⟨⟨inst, h, caps, ce, h1, h2, h0, h3, h4, h5, h6, h7, h8, hT⟩, hu⟩ :=
    hkty.1 (vty_ne_never hv.vty)
  simp only [retFrame]
  rw [wp_pure]
  refine ⟨hwf.prog, hwf.checked, hwf.frag,
    ⟨g, ⟨inst, h, caps, ce, h1, h2, h0, h3, h4, h5, h6, h7, h8, show VTy p (s.store g) v _ from hT ▸ hv.vty,
      hT ▸ hv.nonRef_of_nil hu.2⟩,
      Γ, env, w, n, hreal, henv, hw, hn, hfb, hu.1⟩, ?_,
    inv_pop (s := s) (push := []) (by rfl) hm hk (by rfl) (by simp [liveFree])
      (by simp [frameInst]) (by rintro x (hx | ⟨g, hg, hx⟩) <;> simp_all [modeCaps])
      (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp) hwf.scope, hwf.frozen,
      hwf.noalias, hwf.acts, hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) rfl fun a h => h,
    hwf.pend.pop1 hk []⟩
  refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  simp only [heldObjs, hm, hk, modeObjs, payObjs, frameObjs, List.flatMap_cons,
    List.count_append, List.nil_append]
  omega

end

end KW.Soundness
