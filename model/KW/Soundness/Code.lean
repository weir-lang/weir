/-
What the transition proofs share about the code a configuration runs (W₃): a frame or mode whose
code is a tail of a suspending clause's body keeps finding that clause below it (`TailK`,
`CodeOK`), and the capabilities code holds keep finding their delimiters (`SusOK`). Also the two
shapes of a transition that leaves the store alone and pushes a frame or returns a value.
-/
module

public import KW.Soundness.ArmCells

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

theorem fieldTy_spec {hn f : String} {t : Ty} (h : fieldTy p hn f = some t) :
    ∃ hd q, findHandler p hn = some hd ∧ q ∈ hd.fields ∧ q.name = f ∧ q.ty = t := by
  unfold fieldTy at h
  obtain ⟨hd, hfh, hq⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hq
  exact ⟨hd, q, hfh, List.mem_of_find?_eq_some hq', by simpa using List.find?_some hq', rfl⟩

theorem Enters.trans {σ : Store} : ∀ {a b c : Nat}, Enters σ a b → Enters σ b c → Enters σ a c
  | _, _, _, .refl _, h => h
  | _, _, _, .cap h1 h2 h3 h4 h5, h => .cap h1 h2 h3 h4 (Enters.trans h5 h)

/-- A borrow leaving a clause of instance `i` (`HandOs`, `HandRoot`: a clause's value or a
`resume` operand) is rooted where the clause was entered under the origins `osc` the result goes
on with: a cell it reached through its parameters is a hop (`CallHops`, 5c-op-b), a field of
handler state it may hand back (`M`, as the pair's flags `S`, `I` allow) is rooted there
(`ResRoot`, 5c-op-c). -/
theorem valExt_of_hand {σ : Store} {Γ Γc : Ctx} {env envc : Env} {w wc i : Nat} {v : Value}
    {T : Ty} {os osc : List Node} {S I : Prop} {M : Nat → Prop} (hreal : Real p C σ Γ env)
    (hvt : VTy p σ v T) (hxe : ValExt p σ w Γ env v T os) (hho : HandOs Γ.length os)
    (hhr : HandRoot σ i S I Γ env os) (hM : ∀ j, (j = i ∧ S) ∨ (j ≠ i ∧ I) → M j)
    (hr : isRefTy T = true) (hch : CallHops p σ w Γc envc wc osc)
    (hrr : ResRoot p σ i M Γc envc osc) :
    ValExt p σ wc Γc envc v T osc := by
  obtain ⟨hlive, hnl0, hvo, hnv⟩ := hho
  -- at `&mut u` `ValExt` asks nothing
  by_cases hmu : ∃ u, T = .refMut u
  · obtain ⟨u, rfl⟩ := hmu; intro _ _ _ _ _ ht _; cases ht
  obtain ⟨u, rfl⟩ : ∃ u, T = .ref u := by cases T <;> simp [isRefTy] at hr hmu ⊢
  obtain ⟨l, ep, wr, rfl⟩ : ∃ l ep wr, v = .ref l ep wr := by cases v <;> simp [VTy] at hvt ⊢
  -- a field `f` of `j`, which the clause may hand back, is rooted at the perform site
  have key : ∀ j f, Enters σ i j → M j → FieldOf p σ j f u → W4.fieldB p f = true →
      ValExt p σ wc Γc envc (.ref (.field j f) ep wr) (.ref u) osc := fun j f hj hm hf hfb => by
    obtain ⟨hsh, m', hm', hst⟩ := hrr j f u hj hm hf
    exact fun l' ep' u' _ hv ht _ => by
      simp only [Value.ref.injEq, Ty.ref.injEq] at hv ht
      obtain ⟨rfl, rfl, rfl⟩ := hv; subst ht
      exact .inl (.inr (.inr (.inl ⟨m', j, f, hm', hst, rfl, hf, hsh, hfb⟩)))
  have hmay : ∀ m c, Node.state m ∈ os → envInst env m = some c → ∀ j, (j = c ∨
      Γ.param m = true ∧ Enters σ c j) → Enters σ i j ∧ M j := fun m c hm hc j hj => by
    obtain ⟨h1, h2, h3⟩ := hhr m c hm hc
    by_cases hci : c = i
    · subst hci
      obtain ⟨hp, hS⟩ := h2 rfl
      rcases hj with rfl | ⟨hp', -⟩
      · exact ⟨h1, hM _ (.inl ⟨rfl, hS⟩)⟩
      · rw [hp] at hp'; cases hp'
    · have hlt : c < i := Nat.lt_of_le_of_ne (enters_le h1) hci
      have hji : Enters σ i j := by
        rcases hj with rfl | ⟨-, hj⟩
        · exact h1
        · exact h1.trans hj
      have hjc : j ≤ c := by
        rcases hj with rfl | ⟨-, hj⟩
        · exact Nat.le_refl _
        · exact enters_le hj
      exact ⟨hji, hM _ (.inr ⟨by omega, h3 hci⟩)⟩
  rcases hxe l ep u rfl rfl hlive with
    (⟨m, c, hm, -⟩ | ⟨m, i', hn', own, f, ⟨hfm, hsm⟩, h1, rfl, h3, -, hfty, hfb⟩ |
      ⟨m, j, f, hsm, ⟨c, hc, hjc⟩, rfl, hfo, -, hfb⟩ | ⟨m, c, -, -, -, ⟨hm, -⟩, -⟩ |
      ⟨m, _, _, _, f, _, _, _, ⟨-, -, hvm⟩, -⟩) | ⟨-, hx⟩ | ⟨⟨-, hvo', -⟩, -⟩
  · exact absurd hm (hnl0 m)
  · obtain ⟨inst, hd, caps, hi1, hi2, -, hfh⟩ := real_self hreal h3 h1
    obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hfty
    rw [hfh] at hfh'; cases hfh'
    have hfo : FieldOf p σ i' f u :=
      ⟨inst, hd, caps, q, hi1, hi2, by rw [findHandler_name hfh]; exact hfh, hq, hqn, hqt⟩
    obtain ⟨hji, hmj⟩ := hmay m i' hsm (by unfold envInst; rw [h1]) i' (.inl rfl)
    exact key i' f hji hmj hfo hfb
  · obtain ⟨hji, hmj⟩ := hmay m c hsm hc j hjc
    exact key j f hji hmj hfo hfb
  · exact absurd hm (hnl0 m)
  · exact absurd hvm (hnv m _)
  · obtain ⟨c, -, -, hR, -⟩ := extR_loc hx
    exact hch _ u ep hR.2 (frozenOK_of_extR hx) (by
      rcases extR_ref hx with ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;>
        exact h)
  · exact absurd hvo' hvo

/-! ## Names -/

/-- A context below `Δ` (`chk` only consumes) has `Δ`'s locals at the same types. -/
theorem Ctx.GLe.find_loc : ∀ {Γ Δ : Ctx} {n : String} {t : Ty} {o : Bool}, Ctx.GLe p Γ Δ →
    Δ.find n = some (.loc t o) → ∃ o', Γ.find n = some (.loc t o')
  | [], [], _, _, _, _, h => by simp [Ctx.find] at h
  | (x, a) :: Γ, (y, b) :: Δ, n, t, o, ⟨hxy, hab, hg⟩, h => by
    subst hxy
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h
      cases a with
      | loc t' o' =>
        obtain ⟨rfl, -⟩ := hab
        exact ⟨o', by simp_all⟩
      | _ => simp only [Entry.GLe] at hab
    · obtain ⟨o', h'⟩ := Ctx.GLe.find_loc hg h
      exact ⟨o', by simp_all⟩
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => absurd h id

theorem find_cons_ne {x n : String} {e : Entry} {Γ : Ctx} (h : x ≠ n) :
    Ctx.find ((x, e) :: Γ) n = Ctx.find Γ n := by
  have : (x == n) = false := by simpa using h
  simp [Ctx.find, this]

theorem lookup_skip {x n : String} {b : Bind} {env : Env} (h : x ≠ n) :
    lookup ((x, b) :: env) n = lookup env n := by
  have : (x == n) = false := by simpa using h
  simp [lookup, this]

/-! ## Levels -/

/-- The binding `find` sees is the one at the name's level, realized by the binding `lookup`
sees there. -/
theorem real_find_at {σ : Store} {x : String} {e : Entry} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find x = some e →
      ∃ n b, Γ.lvl x = some n ∧ Γ.ent n = some e ∧ envAt env n = some b ∧
        lookup env x = some b ∧ EntryReal p C σ e b
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e') :: Γ, (y', b') :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    have hl := real_length hr
    by_cases hyx : y = x
    · subst hyx
      simp only [Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨Γ.length, b', by rw [Ctx.lvl_cons]; simp, by rw [Ctx.ent_cons]; simp,
        by rw [envAt_cons]; simp [hl], by simp [lookup], he⟩
    · have hf : Ctx.find Γ x = some e := by simpa [Ctx.find, hyx] using h
      obtain ⟨n, b, h1, h2, h3, h4, h5⟩ := real_find_at hr hf
      have hn : n < Γ.length := Ctx.ent_lt h2
      refine ⟨n, b, by rw [Ctx.lvl_cons]; simp [hyx, h1], by rw [Ctx.ent_cons]; simp [hn, h2],
        by rw [envAt_cons]; simp [← hl, hn, h3], by rw [lookup_skip hyx]; exact h4, h5⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem find_pushOwnB {kn : String} (o : Bool) :
    ∀ (Bs : List ABind) (Γ : Ctx), (∀ b ∈ Bs, b.1 ≠ kn) → (pushOwnB o Bs Γ).find kn = Γ.find kn
  | [], _, _ => rfl
  | b :: Bs, Γ, h => by
    show (pushOwnB o Bs ((b.1, .loc b.2.1 o) :: Γ)).find kn = _
    rw [find_pushOwnB o Bs _ fun b' hb' => h b' (List.mem_cons_of_mem _ hb'),
      find_cons_ne (h b List.mem_cons_self)]

theorem lookup_envOfB {kn : String} :
    ∀ (Bs : List ABind) (env : Env), (∀ b ∈ Bs, b.1 ≠ kn) → lookup (envOfB Bs env) kn = lookup env kn
  | [], _, _ => rfl
  | b :: Bs, env, h => by
    show lookup (envOfB Bs ((b.1, .cell b.2.2) :: env)) kn = _
    rw [lookup_envOfB Bs _ fun b' hb' => h b' (List.mem_cons_of_mem _ hb'),
      lookup_skip (h b List.mem_cons_self)]

/-! ## Delimiters -/

/-- Code whose capability names mean in `Γ'`, `env'` what they mean in `Γ`, `env` holds no other
capability. -/
theorem susOK_of {σ : Store} {Γ Γ' : Ctx} {env env' : Env} {k : List Frame}
    (h : SusOK σ Γ env k) (hc : ∀ x i s, lookup env' x = some (.cap i) →
      Ctx.capSig Γ' x = some s → lookup env x = some (.cap i) ∧ Ctx.capSig Γ x = some s) :
    SusOK σ Γ' env' k :=
  fun x i s hl hf => h x i s (hc x i s hl hf).1 (hc x i s hl hf).2

/-- A new local's cell names no capability. -/
theorem susOK_cell {σ : Store} {Γ : Ctx} {env : Env} {k : List Frame} {x : String} {e : Entry}
    {c : Nat} (h : SusOK σ Γ env k) : SusOK σ ((x, e) :: Γ) ((x, .cell c) :: env) k :=
  susOK_of h fun y i s hl hf => by
    obtain ⟨hne, hl'⟩ := lookup_cons_ne hl (by simp)
    have hb : (x == y) = false := by simpa using hne
    exact ⟨hl', by simpa [Ctx.capSig_cons, hb] using hf⟩

/-- Nor do a `match` arm's binders. -/
theorem susOK_binds {σ : Store} {k : List Frame} (o : Bool) :
    ∀ (Bs : List ABind) {Γ : Ctx} {env : Env}, SusOK σ Γ env k →
      SusOK σ (pushOwnB o Bs Γ) (envOfB Bs env) k
  | [], _, _, h => h
  | _ :: Bs, _, _, h => susOK_binds o Bs (susOK_cell h)

/-- A capability seen at a bound its signature satisfies (R-Bound) finds its delimiter for the
bound's ops. -/
theorem inBodyS_sat {σ : Store} {i : Nat} {s b : Sig} {k : List Frame} (h : InBodyS σ i s k)
    (hs : s.sat b = true) : InBodyS σ i b k := by
  cases h with
  | mk hex h2 =>
    refine .mk hex fun op kd hl hsp => ?_
    simp only [Sig.sat, Bool.and_eq_true, List.all_eq_true] at hs
    have := hs.2 _ (lookup_mem hl)
    simp only at this
    cases hs' : s.kinds.lookup op with
    | none => simp [hs'] at this
    | some ks => exact h2 op ks hs' hsp

/-! ## Scope -/

/-- What the frame on top of the stack names is an active instance. -/
theorem ScopeInv.active_top {s : State} {f : Frame} {k : List Frame} (h : ScopeInv s)
    (hk : s.k = f :: k) (hf : PlainF s f) :
    ∀ x ∈ frameCaps f, ∃ inst, s.insts[x]? = some inst ∧ inst.active = true := by
  obtain ⟨L, hE, hV, -⟩ := h
  rw [hk] at hE
  obtain ⟨Lb, rfl, -⟩ := expand_cons_plain hE hf
  intro x hx
  exact hV.ambient.active x (live_append (pre := [f]) (hV.ambient.stack.1 x hx))

section
variable {σ : Store} {Γ Γ' : Ctx} {env : Env} {kn : String} {canc : Bool} {k : List Frame}

/-- `TailK` reads only the binder's type of the context. -/
theorem tailK_ctx (hf : ∀ t o, Γ.find kn = some (.loc t o) → ∃ o', Γ'.find kn = some (.loc t o'))
    (h : TailK p C σ Γ env kn canc k) : TailK p C σ Γ' env kn canc k := by
  obtain ⟨CP, i, op, cs, rest, b, inst, hd, caps, cl, od, hk, hCP, h1, h2, h3, h4, h5, h6, ⟨o, h7⟩,
    h8, h9, h10, h11⟩ := h
  exact ⟨CP, i, op, cs, rest, b, inst, hd, caps, cl, od, hk, hCP, h1, h2, h3, h4, h5, h6,
    hf _ _ h7, h8, h9, h10, h11⟩

theorem tailK_gle (hg : Ctx.GLe p Γ' Γ) (h : TailK p C σ Γ env kn canc k) :
    TailK p C σ Γ' env kn canc k :=
  tailK_ctx (fun _ _ hf => hg.find_loc hf) h

theorem tailK_cons {x : String} {e : Entry} (hx : x ≠ kn) (h : TailK p C σ Γ env kn canc k) :
    TailK p C σ ((x, e) :: Γ) env kn canc k :=
  tailK_ctx (fun _ o hf => ⟨o, by rw [find_cons_ne hx]; exact hf⟩) h

/-- A tail that may not cancel where another may. -/
theorem tailK_canc {canc' : Bool} (hc : canc' = true → canc = true)
    (h : TailK p C σ Γ env kn canc k) : TailK p C σ Γ env kn canc' k := by
  obtain ⟨CP, i, op, cs, rest, b, inst, hd, caps, cl, od, hk, hCP, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12⟩ := h
  exact ⟨CP, i, op, cs, rest, b, inst, hd, caps, cl, od, hk, hCP, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, fun h => h11 (hc h), h12⟩

/-- The scope end of new locals, other than the binder, joins the clause's scope ends; the
environment gains cells only. -/
theorem tailK_push {env' : Env} {cs : List Nat} (hl : lookup env' kn = lookup env kn)
    (hc : ∀ c ∈ cellsOf env, c ∈ cellsOf env') (hcs : ∀ c ∈ cs, c ∈ cellsOf env')
    (hb : ∀ y b, (y, b) ∈ env' → (∃ c, b = .cell c) ∨ (y, b) ∈ env)
    (h : TailK p C σ Γ env kn canc k) : TailK p C σ Γ env' kn canc (.cells cs :: k) := by
  obtain ⟨CP, i, op, cs', rest, b, inst, hd, caps, cl, od, rfl, hCP, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12⟩ := h
  refine ⟨.cells cs :: CP, i, op, cs', rest, b, inst, hd, caps, cl, od, rfl, ?_, h1, h2, h3, h4,
    h5, h6, h7, by rw [hl]; exact h8, h9, fun c hc' => ?_, h11, fun y c hm => h12 y c ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨cs, rfl⟩
    · exact hCP f hf
  · simp only [framesCells, List.append_assoc, List.mem_append] at hc'
    rcases hc' with hc' | hc'
    · exact hcs c hc'
    · exact hc c (h10 c (List.mem_append.mpr hc'))
  · rcases hm with hm | hm
    · rcases hb _ _ hm with ⟨_, he⟩ | hm
      · cases he
      · exact .inl hm
    · rcases hb _ _ hm with ⟨_, he⟩ | hm
      · cases he
      · exact .inr hm

/-- A `let`'s local, not the binder, in its own scope. -/
theorem tailK_cell {x : String} {c : Nat} (hx : x ≠ kn) (h : TailK p C σ Γ env kn canc k) :
    TailK p C σ Γ ((x, .cell c) :: env) kn canc (.cells [c] :: k) :=
  tailK_push (lookup_skip hx) (fun c' hc' => by simp [cellsOf, hc'])
    (fun c' hc' => by simp at hc'; simp [cellsOf, hc'])
    (fun y b hm => by
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact .inl ⟨c, rfl⟩
      · exact .inr hm) h

theorem mem_envOfB : ∀ (Bs : List ABind) (env : Env) {y : String} {b : Bind},
    (y, b) ∈ envOfB Bs env → (∃ c, b = .cell c) ∨ (y, b) ∈ env
  | [], _, _, _, h => .inr h
  | B :: Bs, env, y, b, h => by
    have h' : (y, b) ∈ envOfB Bs ((B.1, .cell B.2.2) :: env) := h
    rcases mem_envOfB Bs _ h' with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact .inl ⟨_, rfl⟩
      · exact .inr h

/-- 5b's code predicate on code run where `Γ` is: `W4.exprInW4b`, of the form `W4.finIn` says
where `Γ` binds an exclusive handler's `finally`'s `self` (`SelfOK`), with its calls' operands
after the first borrow operand atomic (`W4.argsIn`, 5c-res-b). -/
abbrev CodeIn (p : Program) (Γ : Ctx) (e : Expr) : Prop :=
  W4.exprInW4m (matchOk p) e = true ∧ SelfOK p Γ (W4.finInM (matchOk p) · e) ∧ W4.argsIn (W4.sigOf p) e = true

theorem CodeIn.gle {Γ' : Ctx} {e : Expr} (hg : Ctx.GLe p Γ' Γ) (h : CodeIn p Γ e) : CodeIn p Γ' e :=
  ⟨h.1, h.2.1.gle hg, h.2.2⟩

/-- Code that is no tail form is 5b's W₄ code (`CodeIn`). -/
theorem codeOK_w4 {e : Expr} (h : CodeOK p C σ Γ env k e)
    (hne : ∀ kn, W4.tailInW4m (matchOk p) kn e = W4.exprInW4m (matchOk p) e ∧ ∀ fb, W4.finTailM (matchOk p) fb kn e = W4.finInM (matchOk p) fb e) :
    CodeIn p Γ e :=
  h.elim id fun ⟨kn, ht, hs, ha, _⟩ =>
    ⟨(hne kn).1 ▸ ht, hs.mono fun fb h => (hne kn).2 fb ▸ h, ha⟩

theorem codeOK_let {ln : Nat} {x : String} {ann : Option Ty} {a b : Expr}
    (h : CodeOK p C σ Γ env k (.let_ ln x ann a b)) :
    CodeIn p Γ a ∧ ∀ Γ' e, Ctx.GLe p Γ' Γ → (∀ hn own, e ≠ .selfS hn own) →
      CodeLet p C σ ((x, e) :: Γ') env k x b := by
  rcases h with ⟨h, hs, hA⟩ | ⟨kn, ht, hs, hA, hk⟩
  · simp only [W4.exprInW4m, Bool.and_eq_true] at h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    refine ⟨⟨h.1.2, hs.mono fun _ h' => by simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1.2,
      hA.1⟩,
      fun Γ' e hg he => .inl ⟨h.2, ((hs.gle hg).cons he).mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.2, hA.2⟩⟩
  · simp only [W4.tailInW4m, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨⟨⟨hx, -⟩, ha⟩, hb⟩ := ht
    refine ⟨⟨ha, hs.mono fun _ h' => by simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.1.2,
      hA.1⟩,
      fun Γ' e hg he => .inr ⟨kn, hb, ((hs.gle hg).cons he).mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.2, hA.2, hx, ?_⟩⟩
    have := tailK_cons (e := e) hx (tailK_gle hg hk)
    simpa only [cancels] using this

theorem codeOK_seq {ln : Nat} {a b : Expr} (h : CodeOK p C σ Γ env k (.seq ln a b)) :
    CodeIn p Γ a ∧ ∀ Γ', Ctx.GLe p Γ' Γ → CodeOK p C σ Γ' env k b := by
  rcases h with ⟨h, hs, hA⟩ | ⟨kn, ht, hs, hA, hk⟩
  · simp only [W4.exprInW4m, Bool.and_eq_true] at h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    exact ⟨⟨h.1, hs.mono fun _ h' => by simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1,
      hA.1⟩,
      fun _ hg => .inl ⟨h.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.2, hA.2⟩⟩
  · simp only [W4.tailInW4m, Bool.and_eq_true] at ht
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    refine ⟨⟨ht.1, hs.mono fun _ h' => by simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.1,
      hA.1⟩,
      fun Γ' hg => .inr ⟨kn, ht.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.2, hA.2, ?_⟩⟩
    have := tailK_gle hg hk
    simpa only [cancels] using this

theorem codeOK_if {ln : Nat} {c t e : Expr} (h : CodeOK p C σ Γ env k (.if_ ln c t e)) :
    CodeIn p Γ c ∧
      ∀ Γ', Ctx.GLe p Γ' Γ → CodeOK p C σ Γ' env k t ∧ CodeOK p C σ Γ' env k e := by
  rcases h with ⟨h, hs, hA⟩ | ⟨kn, ht, hs, hA, hk⟩
  · simp only [W4.exprInW4m, Bool.and_eq_true] at h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    exact ⟨⟨h.1.1, hs.mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1.1, hA.1.1⟩,
      fun _ hg => ⟨.inl ⟨h.1.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1.2, hA.1.2⟩,
        .inl ⟨h.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.2, hA.2⟩⟩⟩
  · simp only [W4.tailInW4m, Bool.and_eq_true] at ht
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    refine ⟨⟨ht.1.1, hs.mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.1.1, hA.1.1⟩,
      fun Γ' hg => ⟨.inr ⟨kn, ht.1.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.1.2, hA.1.2, ?_⟩,
        .inr ⟨kn, ht.2, (hs.gle hg).mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.2, hA.2, ?_⟩⟩⟩
    · exact tailK_canc (fun h => by simp [cancels, h]) (tailK_gle hg hk)
    · exact tailK_canc (fun h => by simp [cancels, h]) (tailK_gle hg hk)

theorem argsIns_get {sig : W4.Sigs} : ∀ {es : List Expr} {j : Nat} {e : Expr},
    W4.argsIns sig es = true → es[j]? = some e → W4.argsIn sig e = true
  | [], _, _, _, h => by simp at h
  | e :: es, 0, _, h, hj => by
    simp only [W4.argsIns, Bool.and_eq_true] at h
    simp at hj; subst hj; exact h.1
  | e :: es, j + 1, _, h, hj => by
    simp only [W4.argsIns, Bool.and_eq_true] at h
    exact argsIns_get h.2 (by simpa using hj)

theorem finsIn_get {fb : Bool} : ∀ {es : List Expr} {j : Nat} {e : Expr}, W4.finsInM (matchOk p) fb es = true →
    es[j]? = some e → W4.finInM (matchOk p) fb e = true
  | [], _, _, _, h => by simp at h
  | e :: es, 0, _, h, hj => by
    simp only [W4.finsInM, Bool.and_eq_true] at h
    simp at hj; subst hj; exact h.1
  | e :: es, j + 1, _, h, hj => by
    simp only [W4.finsInM, Bool.and_eq_true] at h
    exact finsIn_get h.2 (by simpa using hj)

theorem exprsInW4b_get : ∀ {es : List Expr} {j : Nat} {e : Expr}, W4.exprsInW4m (matchOk p) es = true →
    es[j]? = some e → W4.exprInW4m (matchOk p) e = true
  | [], _, _, _, h => by simp at h
  | e :: es, 0, _, h, hj => by
    simp only [W4.exprsInW4m, Bool.and_eq_true] at h
    simp at hj; subst hj; exact h.1
  | e :: es, j + 1, _, h, hj => by
    simp only [W4.exprsInW4m, Bool.and_eq_true] at h
    exact exprsInW4b_get h.2 (by simpa using hj)

theorem finTails_get {fb : Bool} {kn : String} : ∀ {es : List Expr} {j : Nat} {e : Expr},
    W4.finTailsM (matchOk p) fb kn es = true → es[j]? = some e → W4.finTailM (matchOk p) fb kn e = true
  | [], _, _, _, h => by simp at h
  | e :: es, 0, _, h, hj => by
    simp only [W4.finTailsM, Bool.and_eq_true] at h
    simp at hj; subst hj; exact h.1
  | e :: es, j + 1, _, h, hj => by
    simp only [W4.finTailsM, Bool.and_eq_true] at h
    exact finTails_get h.2 (by simpa using hj)

theorem tailsInW4b_get {kn : String} : ∀ {es : List Expr} {j : Nat} {e : Expr},
    W4.tailsInW4m (matchOk p) kn es = true → es[j]? = some e → W4.tailInW4m (matchOk p) kn e = true ∧
      (cancels e = true → cancelsAny es = true)
  | [], _, _, _, h => by simp at h
  | e :: es, 0, _, h, hj => by
    simp only [W4.tailsInW4m, Bool.and_eq_true] at h
    simp at hj; subst hj; exact ⟨h.1, fun hc => by simp [cancelsAny, hc]⟩
  | e :: es, j + 1, _, h, hj => by
    simp only [W4.tailsInW4m, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := tailsInW4b_get h.2 (by simpa using hj)
    exact ⟨h1, fun hc => by simp [cancelsAny, h2 hc]⟩

theorem codeOK_match {ln : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr}
    (h : CodeOK p C σ Γ env k (.match_ ln none x pats bodies)) :
    CodeIn p Γ x ∧ ∀ Γ', Ctx.GLe p Γ' Γ → CodeArms p C σ Γ' env k pats bodies := by
  rcases h with ⟨h, hs, hA⟩ | ⟨kn, ht, hs, hA, hk⟩
  · simp only [W4.exprInW4m, Bool.and_eq_true] at h
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    refine ⟨⟨h.1.2, hs.mono fun _ h' => by
        simp only [W4.finInM, Bool.and_eq_true] at h'; exact h'.1.2, hA.1⟩,
      fun _ hg j pat e _ he => .inl ⟨exprsInW4b_get h.2 he, (hs.gle hg).mono fun _ h' => ?_,
        argsIns_get hA.2 he⟩⟩
    simp only [W4.finInM, Bool.and_eq_true] at h'; exact finsIn_get h'.2 he
  · simp only [W4.tailInW4m, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq] at ht
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    obtain ⟨⟨⟨-, hx⟩, hpb⟩, hts⟩ := ht
    refine ⟨⟨hx, hs.mono fun _ h' => by
        simp only [W4.finTailM, Bool.and_eq_true] at h'; exact h'.1.1.2, hA.1⟩,
      fun Γ' hg j pat e hp he => .inr ⟨kn, (tailsInW4b_get hts he).1, (hs.gle hg).mono fun _ h' => ?_,
      argsIns_get hA.2 he, fun b hb hbk => hpb pat (List.mem_of_getElem? hp) b hb hbk, ?_⟩⟩
    · simp only [W4.finTailM, Bool.and_eq_true] at h'; exact finTails_get h'.2 he
    · exact tailK_canc (fun hc => by simpa [cancels] using (tailsInW4b_get hts he).2 hc)
        (tailK_gle hg hk)

end

/-! ## Transitions that leave the store alone -/

/-- A step that leaves the store and stack alone and returns a value holding no object. -/
theorem post_ret_plain {s s' : State} {v : Value} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node}
    {ab : Bool} {w n : Nat} (hwf : WfState p C s) (_hmo : modeObjs s.mode = [])
    (hp : s'.prog = s.prog) (hc : s'.cells = s.cells) (ho : s'.objs = s.objs)
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) (hk : s'.k = s.k)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnl : n ≤ s.insts.length) (hfb : FinOK Γ env n s.k)
    (hv : ValW p (s.store g) Γ env w v T os) (hvo : valObjs v = [])
    (hkty : KTy p C (s.store g) Γ env T os ab w n s.k)
    (hwr : s'.writes = s.writes := by rfl) (hfz : s'.frozen = s.frozen := by rfl)
    (hna : s'.noalias = s.noalias := by rfl) (hac : s'.acts = s.acts := by rfl)
    (hpa : s'.parent = s.parent := by rfl) (hwv : s'.writeVia = s.writeVia := by rfl) :
    Post p C (.ret v) s' := by
  have hcnt : ∀ o, (heldObjs { s' with mode := .ret v }).count o ≤ (heldObjs s).count o := by
    intro o
    simp only [heldObjs, modeObjs, hvo, hc, hk, hn, hi, List.count_append, List.count_nil]
    omega
  have hsc := inv_ret (s := s) (s' := { s' with mode := .ret v }) hi hk rfl
    (Kept.of_eq hc hn hp fun _ ob h => ⟨ob, by show s'.objs[_]? = _; rw [ho]; exact h, rfl⟩)
    hwf.scope
  have hps : PendShape { s' with mode := .ret v } :=
    hwf.pend.notEval hk hn fun _ _ h => nomatch h
  cases s'; cases s
  simp only at hp hc ho hi hn hk hwr hfz hpa hwv hac
  subst hp hc ho hi hn hk hwr hfz hpa hwv hac
  exact ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, env, T, os, ab, w, n, hreal, henv, hw, hnl,
    hfb, hv, hkty⟩,
    objInv_le hwf.objects hcnt fun o _ ob h1 h2 => ⟨ob, h1, h2⟩, hsc, hwf.frozen,
    (by simp only at hna; subst hna; exact hwf.noalias), hwf.acts,
    NaBnd.same hwf.nabnd rfl (NaFw.of_eq rfl rfl rfl) rfl, hps⟩

/-- A step that pushes a frame holding no object and evaluates `e` in the same store. -/
theorem post_eval {s s' : State} {e : Expr} {env : Env} {f : Frame} (hwf : WfState p C s)
    (_hmo : modeObjs s.mode = []) (hp : s'.prog = s.prog) (hc : s'.cells = s.cells)
    (ho : s'.objs = s.objs) (hi : s'.insts = s.insts) (hn : s'.conts = s.conts)
    (hk : s'.k = f :: s.k) (hf : frameObjs f = []) (hfi : frameInst f = [])
    (hfR : ∀ i l cn, f ≠ .resumeRet i l cn) (hfc : ∀ x ∈ frameCaps f, x ∈ envCaps env)
    (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode)
    (hcfg : ∃ Γ Γk o w n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧ w ≤ s.cells.length ∧
      n ≤ s.insts.length ∧ FinOK Γ env n (f :: s.k) ∧ chk p C Γ e = some o ∧
      (o.ty ≠ .never → Ctx.Le p o.ctx Γk) ∧
      KTy p C (s.store g) Γk env o.ty o.os o.ab w n (f :: s.k) ∧
      AbOK p C (s.store g) o.arr Γ env w n (f :: s.k) ∧ CodeOK p C (s.store g) Γ env (f :: s.k) e ∧
      SusOK (s.store g) Γ env (f :: s.k) ∧ Ctx.Bnd Γ)
    (hph : ∀ f', s.k.head? = some f' → ¬ PendRef f') (hfp : ¬ PendRef f := by simp [PendRef])
    (hwr : s'.writes = s.writes := by rfl) (hfz : s'.frozen = s.frozen := by rfl)
    (hna : s'.noalias = s.noalias := by rfl) (hac : s'.acts = s.acts := by rfl)
    (hfa : f.params? = none := by simp [Frame.params?])
    (hpa : s'.parent = s.parent := by rfl) (hwv : s'.writeVia = s.writeVia := by rfl) :
    Post p C (.eval e env) s' := by
  have hcnt : ∀ o, (heldObjs { s' with mode := .eval e env }).count o ≤ (heldObjs s).count o := by
    intro o
    simp only [heldObjs, modeObjs, hc, hk, hf, hn, hi, List.flatMap_cons, List.count_append,
      List.nil_append]
    omega
  have hsc := inv_step (s := s) (s' := { s' with mode := .eval e env }) (pop := []) (push := [f])
    (base := s.k) hi rfl hk (by simp) (by simpa using hfi)
    (fun x hx => by
      simp only [modeCaps, List.mem_singleton, exists_eq_left] at hx
      exact .inl (hcap x (hx.elim id (hfc x))))
    (Kept.of_eq hc hn hp fun _ ob h => ⟨ob, by show s'.objs[_]? = _; rw [ho]; exact h, rfl⟩)
    (by simp) (by simpa using hfR) hwf.scope
  have hps : PendShape { s' with mode := .eval e env } :=
    hwf.pend.frames (pop := []) (push := [f]) (base := s.k) rfl hk (by simpa using hfp) hph hn
  cases s'; cases s
  simp only at hp hc ho hi hn hk hwr hfz hpa hwv hac
  subst hp hc ho hi hn hk hwr hfz hpa hwv hac
  obtain ⟨Γ, Γk, o, w, n, h1, h2, h3, h4, rest⟩ := hcfg
  exact ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, Γk, o, w, n, h1, h2, h3, h4, rest⟩,
    objInv_le hwf.objects hcnt fun o _ ob h1 h2 => ⟨ob, h1, h2⟩, hsc, hwf.frozen,
    (by simp only at hna; subst hna; exact hwf.noalias), hwf.acts,
    NaBnd.step (pop := []) (push := [f]) hwf.nabnd rfl rfl (by simp)
      (by simpa using hfa) (NaFw.of_eq rfl rfl rfl) fun a h => ⟨a, h, rfl, rfl⟩, hps⟩

theorem lookup_cap_inj {env : Env} {x : String} {i j : Nat} (h1 : lookup env x = some (.cap i))
    (h2 : lookup env x = some (.cap j)) : i = j := by
  rw [h1] at h2; cases h2; rfl

/-- `self` of a handler with fields is bound to an instance its realization describes. -/
theorem real_find_self {σ : Store} {hn : String} {own : Option (List (String × Bool))} :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Γ.find "self" = some (.selfS hn own) →
      ∃ i, lookup env "self" = some (.selfInst i) ∧ SelfReal p σ hn own i
  | [], [], _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, (y', b) :: env, ⟨hy, he, hr⟩, h => by
    subst hy
    simp only [Ctx.find] at h
    by_cases hyx : y = "self"
    · subst hyx
      simp at h; subst h
      cases b <;> simp only [EntryReal] at he <;> try contradiction
      exact ⟨_, by simp [lookup], he⟩
    · have hb : (y == "self") = false := by simpa using hyx
      simp only [hb] at h
      obtain ⟨i, h1, h2⟩ := real_find_self hr h
      exact ⟨i, by simp [lookup, hyx] at h1 ⊢; exact h1, h2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

end KW.Soundness
