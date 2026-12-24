/-
Preservation and progress for a state in unwind mode: each frame `UTy` admits is crossed without
a monitor, and the rest of the stack can still be crossed. A guard starts its block as cleanup; an
unwind that reaches its own `with` delivers an `abort(v)` value there or runs the `raise` clause.
Entering a clause (`wp_enterClause`) is shared with the perform that enters a `tail`, `fallible`
or `terminal` clause.
-/
module

public import KW.Soundness.Handler
public import KW.Soundness.Locals

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Footprints and clause entry counts (5b-excl, decision W4k-1) -/

theorem envAt_cap_mem : ∀ {env : Env} {n c : Nat}, envAt env n = some (.cap c) → c ∈ envCaps env
  | [], _, _, h => by simp [envAt] at h
  | (y, b) :: env, n, c, h => by
    rw [envAt_cons] at h
    split at h
    · have := envAt_cap_mem h
      cases b <;> simp [envCaps, this]
    · split at h
      · cases h; simp [envCaps]
      · cases h

theorem envCaps_envAt : ∀ {env : Env} {c : Nat}, c ∈ envCaps env → ∃ n, envAt env n = some (.cap c)
  | [], _, h => by simp [envCaps] at h
  | (y, b) :: env, c, h => by
    have key : ∀ {n : Nat}, envAt env n = some (.cap c) → envAt ((y, b) :: env) n = some (.cap c) :=
      fun hn => by rw [envAt_cons, ite_eq_left (envAt_lt hn)]; exact hn
    cases b with
    | cap c' =>
      simp only [envCaps, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨env.length, by rw [envAt_cons]; simp⟩
      · obtain ⟨n, hn⟩ := envCaps_envAt h; exact ⟨n, key hn⟩
    | _ => obtain ⟨n, hn⟩ := envCaps_envAt (by simpa [envCaps] using h); exact ⟨n, key hn⟩

theorem envInst_mem {env : Env} {n i : Nat} (h : envInst env n = some i) :
    i ∈ envCaps env ∨ i ∈ envSelfs env := by
  unfold envInst at h
  split at h
  · rename_i hb; cases h; exact .inl (envAt_cap_mem hb)
  · rename_i hb; cases h; exact .inr (envAt_self_mem hb)
  · cases h

theorem envSelfs_bindLoop : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat),
    envSelfs (bindLoop l n env cs).1 = envSelfs env
  | [], _, _, _ => rfl
  | (q, _) :: l, n, env, cs => by simp [bindLoop, envSelfs_bindLoop l (n + 1), envSelfs]

/-- What an environment enters: what a capability or a `self` it binds enters. -/
theorem entersEnv_lists {σ : Store} {env : Env} {j : Nat} (h : EntersEnv σ env j) :
    (∃ c ∈ envCaps env, Enters σ c j) ∨ ∃ i ∈ envSelfs env, Enters σ i j := by
  obtain ⟨n, i, h1, h2⟩ := h
  exact (envInst_mem h1).imp (fun h => ⟨i, h, h2⟩) (fun h => ⟨i, h, h2⟩)

theorem capEnters_of_mem {σ : Store} {env : Env} {c j : Nat} (hc : c ∈ envCaps env)
    (he : Enters σ c j) : CapEnters σ env j := by
  obtain ⟨n, hn⟩ := envCaps_envAt hc; exact ⟨n, c, hn, he⟩

/-- No capability of an environment enters its clause `self`s when they are all newer than its
capabilities, all existing (a clause's entry environment). -/
theorem selfFree_of_lt {σ : Store} {Γ : Ctx} {env : Env}
    (hc : ∀ c ∈ envCaps env, c < σ.insts.length)
    (hs : ∀ c ∈ envCaps env, ∀ i ∈ envSelfs env, c < i) : SelfFree σ Γ env :=
  fun _ _ i _ hb _ c hce => ⟨hc c (envAt_cap_mem hce), fun he =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs c (envAt_cap_mem hce) i (envAt_self_mem hb))
      (enters_le he))⟩

/-- A context that binds no clause `self` (a function's, `finally`'s). -/
theorem SelfFree.of_noClause {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ x ∈ Γ, ∀ hn, x.2 ≠ .selfS hn none) : SelfFree σ Γ env := fun m hn _ he => by
  obtain ⟨y, hy⟩ := Ctx.ent_mem he
  exact absurd rfl (h _ hy hn)

theorem EntAll.of_upd {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f) (hf : ∀ x, (f x).entries = x.entries) : EntAll σ σ' :=
  fun j inst hj => by
    rw [h]
    by_cases hji : j = i
    · subst hji; exact ⟨f inst, by rw [getElem?_upd]; simp [hj], hf inst⟩
    · exact ⟨inst, by rw [getElem?_upd]; simp [hji, hj], rfl⟩

theorem EntAll.of_append {σ σ' : Store} {new : List Inst} (h : σ'.insts = σ.insts ++ new) :
    EntAll σ σ' := fun _ inst hi =>
  ⟨inst, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, rfl⟩

/-- Updating instance `i` by an `f` that keeps its entry count and keeps or empties each field
keeps every field payload borrow (step 6d). -/
theorem FldAll.of_upd {σ σ' : Store} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f)
    (hf : ∀ x, (f x).entries = x.entries ∧ ∀ g, FieldAt (f x) g = FieldAt x g ∨ FieldAt (f x) g = none) :
    FldAll σ σ' :=
  fun j g inst hj => by
    rw [h]
    by_cases hji : j = i
    · subst hji; exact ⟨f inst, by rw [getElem?_upd]; simp [hj], (hf inst).1, (hf inst).2 g⟩
    · exact ⟨inst, by rw [getElem?_upd]; simp [hji, hj], rfl, .inl rfl⟩

theorem FldAll.of_append {σ σ' : Store} {new : List Inst} (h : σ'.insts = σ.insts ++ new) :
    FldAll σ σ' := fun _ _ inst hi =>
  ⟨inst, by rw [h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, rfl,
    .inl rfl⟩

/-- `finishWith` keeps every clause-entry count, and empties every field. -/
theorem entAll_finish (s : State) (g : Ghost) (i : Nat) :
    FldAll (s.store g) ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts,
      s.parent, s.writeVia⟩ :=
  FldAll.of_upd (σ := s.store g) (f := finishInst) rfl fun x => ⟨rfl, fun g => .inr (fieldAt_finishInst x g)⟩

/-- A store change that keeps the clause-entry count and the fields (or empties them) of every
instance outside `E` keeps those of every exclusive instance a live borrow of a context avoiding
`E` holds. -/
theorem RefEnt.of_avoid {σ σ' : Store} {Γ : Ctx} {env : Env} {E : Nat → Prop}
    (h : ∀ j, ¬ E j → ∀ g, FldSame σ σ' j g) (ha : Avoid σ Γ env E) : RefEnt Γ env σ σ' :=
  ⟨fun n r c cell i f ep _ hn hl hce hcell hv hx =>
    (h i (ha n r c cell i f ep hn hl hce hcell (.inl hv) hx) "").ent,
   fun n r c cell i f x j ep _ hn hl hce hcell hv hx =>
    h i (ha n r c cell i f ep hn hl hce hcell (.inr ⟨x, j, hv⟩) hx) f⟩

/-- A realized context's live borrows are of its `self`s' state: none of an instance at least the
bound its `self`s are below. -/
theorem avoid_of_selfLt {σ : Store} {Γ : Ctx} {env : Env} {w n : Nat} (hr : RealW p C σ Γ env w)
    (hs : SelfLt env n) : Avoid σ Γ env (n ≤ ·) := by
  intro m r c cell i f ep wr hn hl hce hcell hv _ hni
  obtain ⟨u, hu⟩ := real_ent_ref hr.real hn
  have hlt : i < n := by
    rcases hv with hv | ⟨x, j, hv⟩
    · exact valRooted_field_lt (hr.rooted.val m r c cell _ hn hce hcell hv) (.inl rfl) hu hl hs
    · exact valRooted_field_lt (hr.rooted.val m r c cell _ hn hce hcell hv) (.inr ⟨x, j, rfl⟩) hu
        hl hs
  exact absurd hlt (Nat.not_lt.mpr hni)

/-- A capability of a realized context is no clause `self` of it (`SelfFree`, `Enters.refl`). -/
theorem SelfFree.cap_ne {σ : Store} {Γ : Ctx} {env : Env} (h : SelfFree σ Γ env) {n c : Nat}
    (hc : envAt env n = some (.cap c)) :
    ∀ m hn j, Γ.ent m = some (.selfS hn none) → envAt env m = some (.selfInst j) → j ≠ c :=
  fun m hn j he hb hj => (h m hn j he hb n c hc).2 (hj ▸ .refl _)

theorem envInst_bind {env : Env} {n i : Nat} (h : envInst env n = some i) :
    envAt env n = some (.cap i) ∨ envAt env n = some (.selfInst i) := by
  unfold envInst at h
  split at h
  · rename_i hb; cases h; exact .inl hb
  · rename_i hb; cases h; exact .inr hb
  · cases h

theorem envAt_mem {env : Env} {n : Nat} {b : Bind} (h : envAt env n = some b) :
    ∃ y, (y, b) ∈ env := by
  unfold envAt at h
  obtain ⟨⟨y, b'⟩, hyb, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ⟨y, List.mem_reverse.mp (List.mem_of_getElem? hyb)⟩

theorem mem_bindLoop : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat)
    {y : String} {b : Bind}, (y, b) ∈ (bindLoop l n env cs).1 → (∃ c, b = .cell c) ∨ (y, b) ∈ env
  | [], _, _, _, _, _, h => .inr h
  | (q, _) :: l, n, env, cs, y, b, h => by
    rcases mem_bindLoop l (n + 1) _ _ h with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact .inl ⟨n, rfl⟩
      · exact .inr h

theorem mem_instEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {y : String} {b : Bind}
    (hm : (y, b) ∈ instEnv i h caps) : b = .selfInst i ∨ ∃ c ∈ caps, b = .cap c := by
  simp only [instEnv, capEnv_foldl, List.append_nil, List.mem_cons, List.mem_reverse,
    List.mem_map] at hm
  rcases hm with hm | ⟨⟨q, c⟩, hqc, hm⟩
  · cases hm; exact .inl rfl
  · cases hm; exact .inr ⟨c, (List.of_mem_zip hqc).2, rfl⟩

/-- What a clause's entry environment (its parameters' cells over `instEnv`) enters, its instance
enters: its `self`, and its handler's capabilities, which are older. -/
theorem entersEnv_clauseEnv {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {l : List (Param × Value)} {n : Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hb : ∀ y ∈ caps, y < i) {j : Nat}
    (he : EntersEnv σ (bindLoop l n (instEnv i h caps) []).1 j) : Enters σ i j := by
  obtain ⟨m, x, h1, h2⟩ := he
  have key : ∀ b, envAt (bindLoop l n (instEnv i h caps) []).1 m = some b →
      b = .cap x ∨ b = .selfInst x → Enters σ i j := fun b hb' hx => by
    obtain ⟨y, hy⟩ := envAt_mem hb'
    rcases mem_bindLoop l n _ [] hy with ⟨c, rfl⟩ | hy
    · rcases hx with hx | hx <;> cases hx
    · rcases mem_instEnv hy with rfl | ⟨c, hc, rfl⟩
      · rcases hx with hx | hx <;> cases hx; exact h2
      · rcases hx with hx | hx <;> cases hx
        exact .cap hi hk hc (hb _ hc) h2
  rcases envInst_bind h1 with h3 | h3
  · exact key _ h3 (.inl rfl)
  · exact key _ h3 (.inr rfl)

/-- The instances a clause's entry environment names: its own, and its handler's capabilities. -/
theorem envInst_clauseEnv {i : Nat} {h : HandlerDecl} {caps : List Nat}
    {l : List (Param × Value)} {n m x : Nat}
    (hx : envInst (bindLoop l n (instEnv i h caps) []).1 m = some x) : x = i ∨ x ∈ caps := by
  have key : ∀ b, envAt (bindLoop l n (instEnv i h caps) []).1 m = some b →
      b = .cap x ∨ b = .selfInst x → x = i ∨ x ∈ caps := fun b hb' hbx => by
    obtain ⟨y, hy⟩ := envAt_mem hb'
    rcases mem_bindLoop l n _ [] hy with ⟨c, rfl⟩ | hy
    · rcases hbx with hbx | hbx <;> cases hbx
    · rcases mem_instEnv hy with rfl | ⟨c, hc, rfl⟩
      · rcases hbx with hbx | hbx <;> cases hbx; exact .inl rfl
      · rcases hbx with hbx | hbx <;> cases hbx; exact .inr hc
  rcases envInst_bind hx with h3 | h3
  · exact key _ h3 (.inl rfl)
  · exact key _ h3 (.inr rfl)

/-- A clause's entry environment binds capabilities older than its `self`, so none enters it. -/
theorem selfFree_clauseEnv {σ : Store} {Γ : Ctx} {i : Nat} {h : HandlerDecl} {caps : List Nat}
    {l : List (Param × Value)} {n : Nat} (hlt : i < σ.insts.length) (hb : ∀ y ∈ caps, y < i) :
    SelfFree σ Γ (bindLoop l n (instEnv i h caps) []).1 := by
  have hcaps : ∀ c ∈ envCaps (bindLoop l n (instEnv i h caps) []).1, c ∈ caps := fun c hc => by
    rw [envCaps_bindLoop] at hc; exact envCaps_instEnv hc
  have hselfs : ∀ x ∈ envSelfs (bindLoop l n (instEnv i h caps) []).1, x = i := fun x hx => by
    rw [envSelfs_bindLoop] at hx
    obtain ⟨y, hy⟩ := envSelfs_mem hx
    rcases mem_instEnv hy with hy | ⟨c, -, hy⟩ <;> cases hy; rfl
  exact selfFree_of_lt (fun c hc => Nat.lt_trans (hb c (hcaps c hc)) hlt)
    (fun c hc x hx => by rw [hselfs x hx]; exact hb c (hcaps c hc))

/-- An environment whose bindings are cells, instance `i` (as a capability or as `self`) and
capabilities among `caps`: a clause's or `finally`'s of `i`, `caps` its handler's. -/
def InstEnvOf (i : Nat) (caps : List Nat) (env : Env) : Prop :=
  ∀ y b, (y, b) ∈ env → (∃ c, b = .cell c) ∨ b = .cap i ∨ b = .selfInst i ∨ ∃ c ∈ caps, b = .cap c

/-- What an environment of `i` (a clause's or `finally`'s) may enter, `i` enters. -/
theorem entersEnv_inst {σ : Store} {env : Env} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hb : ∀ y ∈ caps, y < i) (henv : InstEnvOf i caps env) {j : Nat}
    (he : EntersEnv σ env j) : Enters σ i j := by
  obtain ⟨m, x, h1, h2⟩ := he
  have hcase : ∀ b, envAt env m = some b → b = .cap x ∨ b = .selfInst x → x = i ∨ x ∈ caps :=
    fun b hb' hbx => by
      obtain ⟨y, hy⟩ := envAt_mem hb'
      rcases henv y b hy with ⟨c, rfl⟩ | rfl | rfl | ⟨c, hc, rfl⟩ <;>
        rcases hbx with hbx | hbx <;> cases hbx
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr hc
  have key : x = i ∨ x ∈ caps := by
    rcases envInst_bind h1 with h3 | h3
    · exact hcase _ h3 (.inl rfl)
    · exact hcase _ h3 (.inr rfl)
  rcases key with rfl | hx
  · exact h2
  · exact .cap hi hk hx (hb x hx) h2

/-- The boundary below an activation of `i` (a clause or `finally`): what it may enter is what
`i` enters, which the activation below may (`hn`), and avoids (`ha`). -/
theorem under_of_inst {σ : Store} {Γc : Ctx} {envc env : Env} {nl i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hb : ∀ y ∈ caps, y < i) (henv : InstEnvOf i caps env)
    (hn : ∀ j, Enters σ i j → CapEnters σ envc j ∨ (nl ≤ j ∧ SelfLt envc j))
    (ha : Avoid σ Γc envc (Enters σ i)) :
    Under σ Γc envc nl env := by
  have hlt : i < σ.insts.length := (List.getElem?_eq_some_iff.mp hi).1
  have key : ∀ m x, envInst env m = some x → x = i ∨ x ∈ caps := fun m x h1 => by
    have hcase : ∀ b, envAt env m = some b → b = .cap x ∨ b = .selfInst x → x = i ∨ x ∈ caps :=
      fun b hb' hbx => by
        obtain ⟨y, hy⟩ := envAt_mem hb'
        rcases henv y b hy with ⟨c, rfl⟩ | rfl | rfl | ⟨c, hc, rfl⟩ <;>
          rcases hbx with hbx | hbx <;> cases hbx
        · exact .inl rfl
        · exact .inl rfl
        · exact .inr hc
    rcases envInst_bind h1 with h3 | h3
    · exact hcase _ h3 (.inl rfl)
    · exact hcase _ h3 (.inr rfl)
  refine ⟨fun j he => hn j (entersEnv_inst hi hk hb henv he), fun m x h1 => ?_,
    ha.sub fun j he => entersEnv_inst hi hk hb henv he⟩
  rcases key m x h1 with rfl | hx
  · exact hlt
  · exact Nat.lt_trans (hb x hx) hlt

theorem instEnvOf_finEnv (i : Nat) (h : HandlerDecl) (caps : List Nat) :
    InstEnvOf i caps (finEnv i h caps) := fun y b hm => by
  unfold finEnv at hm
  rcases List.mem_append.mp hm with hm | hm
  · cases hfc : h.finallyCap with
    | none => simp [hfc] at hm
    | some c => simp [hfc] at hm; obtain ⟨-, rfl⟩ := hm; exact .inr (.inl rfl)
  · rcases mem_instEnv hm with rfl | ⟨c, hc, rfl⟩
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨c, hc, rfl⟩))

/-- An environment of instance `i` (a clause's or `finally`'s) has `PresEnv` if what `i` may enter
has the fields its clauses name (step 6d). -/
theorem presEnv_of_inst {σ : Store} {Γ : Ctx} {env : Env} {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hb : ∀ y ∈ caps, y < i) (henv : InstEnvOf i caps env)
    (hP : FinGuard p → ∀ x, Enters σ i x → ClausePres p σ x) : PresEnv p σ Γ env :=
  fun hg x n j hn hen _ => hP hg x (entersEnv_inst hi hk hb henv ⟨n, j, hn, hen⟩)

/-! ## Unit-entry contexts: no borrow local -/

/-- Capability parameters: no borrow local, W₂/W₃ entries. -/
theorem plain_caps (cps : List CapParam) (sigs : List Sig) :
    Ctx.NoRef (capsCtx cps sigs) ∧ Ctx.Old (capsCtx cps sigs) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · simp only [capsCtx, List.mem_map, List.mem_reverse] at hx
    obtain ⟨_, -, rfl⟩ := hx
    rfl

theorem plain_append {Γ Δ : Ctx} (h1 : Ctx.NoRef Γ ∧ Ctx.Old Γ) (h2 : Ctx.NoRef Δ ∧ Ctx.Old Δ) :
    Ctx.NoRef (Γ ++ Δ) ∧ Ctx.Old (Γ ++ Δ) :=
  ⟨h1.1.append h2.1, Ctx.Old.append h1.2 h2.2⟩

theorem plain_cons {y : String} {e : Entry} {Γ : Ctx} (he : Entry.noRef e = true ∧ e.old = true)
    (h : Ctx.NoRef Γ ∧ Ctx.Old Γ) : Ctx.NoRef ((y, e) :: Γ) ∧ Ctx.Old ((y, e) :: Γ) :=
  ⟨Ctx.NoRef.cons he.1 h.1, Ctx.Old.cons he.2 h.2⟩

/-- The context `finally` runs in. -/
theorem plain_finCtx (h : HandlerDecl) (sigs : List Sig) :
    Ctx.NoRef (finCtx p h sigs) ∧ Ctx.Old (finCtx p h sigs) := by
  unfold finCtx
  refine plain_append ?_ (plain_cons ⟨rfl, rfl⟩ (plain_caps _ _))
  cases h.finallyCap <;> refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp_all [Entry.noRef, Entry.old]

/-! ## `self` at unit entry (W₄: a handler with fields)

`check₂` binds a clause's or `finally`'s `self` as `selfE` (`.selfS` of a handler with fields).
As capabilities (`Ctx.asCap`) and with `self` as `.other` (`Ctx.unSelf`) the unit contexts are
W₂'s (`clauseCtx`, `finCtx`), whose capability signatures they share; their realization is built
with `self` in place (`real_instEnvE`, `real_finEnvE`). -/

/-- `self` as a W₂ context binds it. -/
def Entry.unSelf : Entry → Entry
  | .selfS _ _ => .other
  | e => e

def Ctx.unSelf (Γ : Ctx) : Ctx := Γ.map fun ye => (ye.1, Entry.unSelf ye.2)

@[simp] theorem Ctx.unSelf_cons (y : String) (e : Entry) (Γ : Ctx) :
    Ctx.unSelf ((y, e) :: Γ) = (y, Entry.unSelf e) :: Ctx.unSelf Γ := rfl

theorem Ctx.unSelf_append (Γ Δ : Ctx) : Ctx.unSelf (Γ ++ Δ) = Ctx.unSelf Γ ++ Ctx.unSelf Δ :=
  List.map_append ..

theorem Ctx.unSelf_old {Γ : Ctx} (h : Ctx.Old Γ) : Ctx.unSelf Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons ye Γ ih =>
    obtain ⟨y, e⟩ := ye
    rw [Ctx.unSelf_cons, ih h.tail]
    have := h.head
    cases e <;> simp_all [Entry.old, Entry.unSelf]

theorem Ctx.find_unSelf : ∀ (Γ : Ctx) (x : String),
    (Ctx.unSelf Γ).find x = (Γ.find x).map Entry.unSelf
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    rw [Ctx.unSelf_cons]
    by_cases hy : (y == x) = true
    · simp [Ctx.find, hy]
    · simp only [Ctx.find, hy, Bool.false_eq_true, ite_false]
      exact Ctx.find_unSelf Γ x

theorem Ctx.capSig_unSelf (Γ : Ctx) (x : String) :
    Ctx.capSig (Ctx.unSelf Γ) x = Ctx.capSig Γ x := by
  unfold Ctx.capSig
  rw [Ctx.find_unSelf]
  cases Γ.find x with
  | none => rfl
  | some e => cases e <;> rfl

theorem susOK_unSelf {σ : Store} {Γ : Ctx} {env : Env} {k : List Frame} :
    SusOK σ (Ctx.unSelf Γ) env k ↔ SusOK σ Γ env k := by
  unfold SusOK; simp only [Ctx.capSig_unSelf]

theorem selfE_unSelf (h : HandlerDecl) (fin : Bool) : Entry.unSelf (selfE p h fin) = .other := by
  unfold selfE; split <;> rfl

theorem selfE_asCap (h : HandlerDecl) (fin : Bool) : Entry.asCap (selfE p h fin) = selfE p h fin := by
  unfold selfE; split <;> rfl

theorem selfE_noRef (h : HandlerDecl) (fin : Bool) : Entry.noRef (selfE p h fin) = true := by
  unfold selfE; split <;> rfl

/-- A clause's `self` owns no field. -/
theorem selfE_clause_cases (h : HandlerDecl) :
    selfE p h false = .other ∨ selfE p h false = .selfS h.name none := by
  unfold selfE; split
  · exact .inl rfl
  · exact .inr (by simp)

/-- A clause's `self` is realized by its instance, active and of its handler. -/
theorem entryReal_selfE_clause {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hact : inst.active = true) :
    EntryReal p C σ (selfE p h false) (.selfInst i) := by
  rcases selfE_clause_cases (p := p) h with he | he <;> rw [he]
  · exact ⟨inst, hi, hact⟩
  · refine ⟨inst, h, caps, hi, hk, hf, hact, ?_, ?_⟩
    · intro fs hfs; cases hfs
    · intro h'; cases h'

theorem lookup_allTrue {f : String} : ∀ {l : List (String × Bool)}, (∀ x ∈ l, x.2 = true) →
    (∃ x ∈ l, x.1 = f) → l.lookup f = some true
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | (a, b) :: l, hl, ⟨x, hx, hxf⟩ => by
    by_cases hfa : f = a
    · subst hfa
      have hb : b = true := hl (f, b) List.mem_cons_self
      simp [List.lookup, hb]
    · have hb : (f == a) = false := by simpa using hfa
      simp only [List.lookup, hb]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxf.symm hfa
      · exact lookup_allTrue (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hxf⟩

/-- `finally`'s `self` is realized by its instance, still active with every field present (its
`withOuter` was just popped), owning the non-copy ones; a copy field needs no destruction. -/
theorem entryReal_selfE_fin {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hact : inst.active = true)
    (hnames : inst.fields.map (·.1) = h.fields.map (·.name))
    (hall : ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v)
    (hmd : ∀ q ∈ h.fields, copyTy p q.ty = true → md p q.ty = false)
    (hfb : h.finBody.isSome = true) :
    EntryReal p C σ (selfE p h true) (.selfInst i) := by
  unfold selfE
  split
  · exact ⟨inst, hi, hact⟩
  refine ⟨inst, h, caps, hi, hk, hf, hact, fun fs hfs => ?_, fun _ => hfb⟩
  simp only [ite_true, Option.some.injEq] at hfs
  subst hfs
  have hT : ∀ x ∈ (h.fields.filter fun q => !copyTy p q.ty).map (fun q => (q.name, true)),
      x.2 = true := fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; rfl
  refine ⟨fun f hf' => ?_, fun f hf' => ?_, fun f v hv => ?_, fun q hq hl => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf'
    exact ⟨q, (List.mem_filter.mp hq).1, rfl⟩
  · obtain ⟨q, hq, he⟩ := List.mem_map.mp (lookup_mem hf')
    simp only [Prod.mk.injEq] at he
    rw [← he.1]
    exact hall q (List.mem_filter.mp hq).1
  · obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.mp hv
    have hxm := List.mem_of_find?_eq_some hx
    have hxf : x.1 = f := by simpa using List.find?_some hx
    have hfn : f ∈ h.fields.map (·.name) := hnames ▸ List.mem_map.mpr ⟨x, hxm, hxf⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfn
    cases hc : copyTy p q.ty
    · exact .inl (lookup_allTrue hT ⟨(q.name, true),
        List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hc]⟩, rfl⟩, rfl⟩)
    · exact .inr ⟨q, hq, rfl, hmd q hq hc⟩
  · by_cases hc : copyTy p q.ty = true
    · exact hc
    · rw [lookup_allTrue hT ⟨(q.name, true),
        List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hc⟩, rfl⟩, rfl⟩] at hl
      cases hl

theorem real_instEnvE {σ : Store} {i : Nat} {h : HandlerDecl} {caps : List Nat} {sigs : List Sig}
    {e : Entry} (hl1 : sigs.length = h.caps.length) (hl2 : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c) (he : EntryReal p C σ e (.selfInst i)) :
    Real p C σ (("self", e) :: capsCtx h.caps sigs) (instEnv i h caps) := by
  refine ⟨rfl, he, ?_⟩
  have := real_reverse (real_caps (p := p) (C := C) (σ := σ) h.caps sigs caps hl1.symm hl2.symm hs)
  simp only [capEnv_foldl, List.append_nil, capsCtx, List.map_reverse]
  exact this

/-- `finally`'s context as `check₂` binds it, its own capability as a capability. -/
theorem finCtxW_asCapE (h : HandlerDecl) (sigs : List Sig) :
    Ctx.asCap (finCtxW p C h sigs) = (h.finallyCap.map fun c => (c, Entry.cap (finSig p h))).toList ++
      ("self", selfE p h true) :: capsCtx h.caps sigs := by
  unfold finCtxW
  simp only
  rw [Ctx.asCap_append, Ctx.asCap_cons, capsCtxW_asCap, selfE_asCap]
  congr 1
  cases h.finallyCap with
  | none => rfl
  | some c => split <;> rfl

theorem finCtxW_unSelf (h : HandlerDecl) (sigs : List Sig) :
    Ctx.unSelf (Ctx.asCap (finCtxW p C h sigs)) = finCtx p h sigs := by
  rw [finCtxW_asCapE]
  unfold finCtx
  rw [Ctx.unSelf_append, Ctx.unSelf_cons, selfE_unSelf, Ctx.unSelf_old (plain_caps _ _).2]
  congr 1
  cases h.finallyCap <;> rfl

/-- A unit's entry context owns its locals (its parameters). -/
theorem copyOwned_of {Γ : Ctx} (h : ∀ x ∈ Γ, ∀ t, x.2 ≠ .loc t false) : Ctx.CopyOwned p Γ :=
  Ctx.CopyOwned.of_owned fun _ t hm => h _ hm t rfl

theorem selfE_notLoc (h : HandlerDecl) (fin : Bool) (t : Ty) : selfE p h fin ≠ .loc t false := by
  unfold selfE; split <;> simp

theorem capsCtx_notLoc {cps : List CapParam} {sigs : List Sig} :
    ∀ x ∈ capsCtx cps sigs, ∀ t, x.2 ≠ .loc t false := by
  intro x hx t he
  simp only [capsCtx, List.mem_map] at hx
  obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he

theorem finCtxW_copyOwned (h : HandlerDecl) (sigs : List Sig) :
    Ctx.CopyOwned p (Ctx.asCap (finCtxW p C h sigs)) := by
  rw [finCtxW_asCapE]
  refine copyOwned_of fun x hx t he => ?_
  rcases List.mem_append.mp hx with hx | hx
  · cases hfc : h.finallyCap with
    | none => simp [hfc] at hx
    | some c =>
      simp only [hfc, Option.map_some, Option.toList_some, List.mem_singleton] at hx
      subst hx; cases he
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact selfE_notLoc h true t he
    · exact capsCtx_notLoc x hx t he

/-- `finally`'s context has no borrow local. -/
theorem finCtxW_noRef (h : HandlerDecl) (sigs : List Sig) : Ctx.NoRef (finCtxW p C h sigs) := by
  refine Ctx.NoRef.asCap_iff.mp ?_
  rw [finCtxW_asCapE]
  refine Ctx.NoRef.append ?_ (Ctx.NoRef.cons (selfE_noRef h true) (plain_caps _ _).1)
  cases h.finallyCap <;> intro x hx <;> simp_all [Entry.noRef]

theorem capsCtxW_length (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs : List Sig) : (capsCtxW p L M cps sigs).length = (cps.zip sigs).length := by
  unfold capsCtxW; split <;> simp [capsCtx]

/-- Capability parameters as `check₂` binds them bind no `self`. -/
theorem capsCtxW_noSelf {L : List (Nat × Nat)} {M : List Bool} {cps : List CapParam}
    {sigs : List Sig} {n : Nat} {e : Entry} (he : (capsCtxW p L M cps sigs).ent n = some e)
    (hn : String) (own : Option (List (String × Bool))) : e ≠ .selfS hn own := by
  intro hs; subst hs
  have h1 : (Ctx.asCap (capsCtxW p L M cps sigs)).ent n = some (.selfS hn own) := by
    rw [Ctx.ent_asCap, he]; rfl
  rw [capsCtxW_asCap] at h1
  obtain ⟨y, hy⟩ := Ctx.ent_mem h1
  simp only [capsCtx, List.mem_map] at hy
  obtain ⟨⟨c, s⟩, -, h⟩ := hy; cases h

/-- A unit's entry context binds its capabilities as parameters: their instance entries know
neither reach nor op results, and in a program with handler state every capability is one
(5c-op-c). -/
def UnitCaps (p : Program) (Γ : Ctx) : Prop :=
  ∀ x ∈ Γ, (∀ ie, x.2 = .inst ie → ie.reach = none ∧ ie.res = none) ∧
    (stateful p = true → ∀ s, x.2 ≠ .cap s)

theorem UnitCaps.append {Γ Δ : Ctx} (h1 : UnitCaps p Γ) (h2 : UnitCaps p Δ) :
    UnitCaps p (Γ ++ Δ) := fun x hx => (List.mem_append.mp hx).elim (h1 x) (h2 x)

theorem UnitCaps.cons {x : String} {e : Entry} {Γ : Ctx} (he : ∀ ie, e ≠ .inst ie)
    (hc : stateful p = true → ∀ s, e ≠ .cap s) (h : UnitCaps p Γ) : UnitCaps p ((x, e) :: Γ) :=
  fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun ie h' => absurd h' (he ie), hc⟩
  · exact h y hy

theorem UnitCaps.params (ps : List Param) (o : Node) : UnitCaps p (paramsCtx ps o) :=
  fun x hx => by
    unfold paramsCtx at hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨fun ie h => ?_, fun _ s h => ?_⟩ <;> revert h <;> unfold paramE <;> split <;> simp

theorem UnitCaps.capsW (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs : List Sig) : UnitCaps p (capsCtxW p L M cps sigs) := fun x hx => by
  unfold capsCtxW at hx
  split at hx
  · simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨⟨⟨c, s⟩, a⟩, -, rfl⟩ := hx
    exact ⟨fun ie h => (by simp only at h; cases h; exact ⟨rfl, rfl⟩),
      fun _ s h => (by simp only at h; cases h)⟩
  · rename_i hst
    simp only [capsCtx, List.mem_map] at hx
    obtain ⟨⟨c, s⟩, -, rfl⟩ := hx
    exact ⟨fun ie h => (by simp only at h; cases h), fun h => absurd h hst⟩

/-- Parameters and capability parameters are no `self` (step 6d, `Ctx.SelfU`). -/
theorem noSelf_params (ps : List Param) (o : Node) :
    ∀ x ∈ paramsCtx ps o, ∀ hn own, x.2 ≠ .selfS hn own := fun x hx hn own => by
  unfold paramsCtx at hx
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  unfold paramE; split <;> simp

theorem noSelf_capsW (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs : List Sig) : ∀ x ∈ capsCtxW p L M cps sigs, ∀ hn own, x.2 ≠ .selfS hn own :=
  fun x hx hn own => by
  unfold capsCtxW at hx
  split at hx
  · simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨⟨⟨c, s⟩, a⟩, -, rfl⟩ := hx
    simp
  · simp only [capsCtx, List.mem_map] at hx
    obtain ⟨⟨c, s⟩, -, rfl⟩ := hx
    simp

/-- A clause's, `finally`'s and a function's entry context binds at most one `self`. -/
theorem selfU_clauseCtxW (C : Cert) (h : HandlerDecl) (sigs : List Sig) (cl : Clause) :
    Ctx.SelfU (clauseCtxW p C h sigs cl) := by
  have hb : ∀ o, Ctx.SelfU (paramsCtx cl.params o ++
      ("self", selfE p h false) :: capsCtxW p (((findCert C h.name sigs).map (·.loans)).getD [])
        (((findCert C h.name sigs).map (·.modes)).getD []) h.caps sigs) := fun o =>
    Ctx.SelfU.append (noSelf_params _ _) (Ctx.SelfU.top (noSelf_capsW _ _ _ _))
  unfold clauseCtxW
  dsimp only
  generalize (if cl.kind == .raise then Node.stale else Node.frame) = o
  split
  · split
    · exact Ctx.SelfU.cons (hb o) fun _ _ h => by cases h
    · exact hb o
  · exact hb o

theorem selfU_finCtxW (C : Cert) (h : HandlerDecl) (sigs : List Sig) :
    Ctx.SelfU (finCtxW p C h sigs) := by
  unfold finCtxW
  refine Ctx.SelfU.append (fun x hx hn own => ?_) (Ctx.SelfU.top (noSelf_capsW _ _ _ _))
  cases hfc : h.finallyCap with
  | none => simp [hfc] at hx
  | some c =>
    simp only [hfc, Option.map_some, Option.toList_some, List.mem_singleton] at hx
    subst hx; dsimp only; split <;> simp

theorem selfU_fnCtxW (C : Cert) (fd : FnDecl) : Ctx.SelfU (fnCtxW p C fd) :=
  Ctx.SelfU.of_noSelf fun x hx => (List.mem_append.mp hx).elim (noSelf_params _ _ x)
    (noSelf_capsW _ _ _ _ x)

theorem selfE_notInst (h : HandlerDecl) (fin : Bool) (ie : InstE) : selfE p h fin ≠ .inst ie := by
  unfold selfE; split <;> simp

theorem selfE_notCap (h : HandlerDecl) (fin : Bool) (s : Sig) : selfE p h fin ≠ .cap s := by
  unfold selfE; split <;> simp

theorem UnitCaps.fnW (fd : FnDecl) : UnitCaps p (fnCtxW p C fd) :=
  (UnitCaps.params _ _).append (UnitCaps.capsW _ _ _ _)

theorem UnitCaps.clauseW (h : HandlerDecl) (sigs : List Sig) (cl : Clause) :
    UnitCaps p (clauseCtxW p C h sigs cl) := by
  have hb : UnitCaps p (paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
      ("self", selfE p h false) :: capsCtxW p ((((findCert C h.name sigs)).map (·.loans)).getD [])
        (((findCert C h.name sigs).map (·.modes)).getD []) h.caps sigs) :=
    (UnitCaps.params _ _).append ((UnitCaps.capsW _ _ _ _).cons (selfE_notInst h false)
      (fun _ => selfE_notCap h false))
  unfold clauseCtxW
  simp only
  split
  · split
    · exact hb.cons (fun _ h => by cases h) (fun _ _ h => by cases h)
    · exact hb
  · exact hb

/-- What a unit's entry context realizes of its capabilities (5c-op-c). -/
theorem UnitCaps.facts {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (hU : UnitCaps p Γ) : InstReach σ Γ env ∧ InstRes σ Γ env ∧ CapsInst p Γ env := by
  refine ⟨InstReach.of_none fun n ie he => ?_, InstRes.of_none fun n ie he => ?_,
    fun hst n c hc => ?_⟩
  · obtain ⟨y, hy⟩ := Ctx.ent_mem he; exact ((hU _ hy).1 ie rfl).1
  · obtain ⟨y, hy⟩ := Ctx.ent_mem he; exact (hU _ hy).1 ie rfl
  · obtain ⟨e, he, her⟩ := real_envAt hr hc
    cases e with
    | inst ie => exact ⟨ie, he⟩
    | cap s => obtain ⟨y, hy⟩ := Ctx.ent_mem he; exact absurd rfl ((hU _ hy).2 hst s)
    | _ => simp [EntryReal] at her

/-- `finally`'s context has the entry cover (5b-fin): its own capability is an instance entry
whose `reach` holds its `self`'s level (`finCtxW`); every other capability is older than its
instance (Δ_inst), so enters it not. -/
theorem finReach_finCtxW {σ : Store} {i : Nat} {h : HandlerDecl} {caps : List Nat}
    {sigs : List Sig} (hmem : h ∈ p.handlers) (hb : ∀ y ∈ caps, y < i)
    (hl1 : sigs.length = h.caps.length) (hl2 : caps.length = h.caps.length) :
    FinReach p σ (finCtxW p C h sigs) (finEnv i h caps) := by
  intro k hn fs x l c he hs hfb hkx hlc hen
  have hx : x = i := by
    obtain ⟨y, hy⟩ := envAt_mem hkx
    rcases instEnvOf_finEnv i h caps y _ hy with ⟨_, h1⟩ | h1 | h1 | ⟨_, _, h1⟩ <;> cases h1; rfl
  subst hx
  have hold : ∀ c ∈ caps, ¬ Enters σ c x := fun c hc hen' =>
    absurd (enters_le hen') (Nat.not_le.mpr (hb c hc))
  have hfields : h.fields ≠ [] := by
    intro hf
    obtain ⟨y, hy⟩ := Ctx.ent_mem he
    have := List.mem_map_of_mem (f := fun ye : String × Entry => (ye.1, Entry.asCap ye.2)) hy
    rw [show (finCtxW p C h sigs).map (fun ye : String × Entry => (ye.1, Entry.asCap ye.2)) =
      Ctx.asCap (finCtxW p C h sigs) from rfl, finCtxW_asCapE] at this
    rcases List.mem_append.mp this with hm | hm
    · cases hfc : h.finallyCap <;> simp [hfc] at hm
      exact absurd hm.2 (by simp [Entry.asCap])
    · rcases List.mem_cons.mp hm with hm | hm
      · simp only [selfE, hf, List.isEmpty_nil, ↓reduceIte, Prod.mk.injEq] at hm
        exact absurd hm.2 (by simp [Entry.asCap])
      · simp only [capsCtx, List.mem_map] at hm
        obtain ⟨⟨c', s⟩, -, hc⟩ := hm
        simp only [Prod.mk.injEq] at hc
        exact absurd hc.2 (by simp [Entry.asCap])
  have hst : stateful p = true := List.any_eq_true.mpr ⟨h, hmem, by
    simp [hfields]⟩
  have hCE : ((h.caps.zip caps).map fun (q, c) => (q.name, Bind.cap c)).reverse.length =
      h.caps.length := by simp [hl2]
  unfold finCtxW at he ⊢
  unfold finEnv instEnv at hlc
  rw [capEnv_foldl, List.append_nil] at hlc
  cases hfc : h.finallyCap with
  | none =>
    simp only [hfc, Option.map_none, Option.toList_none, List.nil_append] at he hlc
    rw [envAt_cons] at hlc
    split at hlc
    · obtain ⟨y, hy⟩ := envAt_mem hlc
      simp only [List.mem_reverse, List.mem_map] at hy
      obtain ⟨⟨q, c'⟩, hqc, hy⟩ := hy
      simp only [Prod.mk.injEq, Bind.cap.injEq] at hy
      exact absurd (hy.2 ▸ hen) (hold c' (List.of_mem_zip hqc).2)
    · split at hlc <;> simp at hlc
  | some cn =>
    simp only [hfc, Option.map_some, Option.toList_some, List.singleton_append] at he hlc ⊢
    rw [envAt_cons, envAt_cons] at hlc
    split at hlc
    · split at hlc
      · obtain ⟨y, hy⟩ := envAt_mem hlc
        simp only [List.mem_reverse, List.mem_map] at hy
        obtain ⟨⟨q, c'⟩, hqc, hy⟩ := hy
        simp only [Prod.mk.injEq, Bind.cap.injEq] at hy
        exact absurd (hy.2 ▸ hen) (hold c' (List.of_mem_zip hqc).2)
      · split at hlc <;> simp at hlc
    · rename_i hl0
      split at hlc
      · rename_i hl1'
        simp only [List.length_cons] at hl0 hl1'
        rw [Ctx.ent_cons, Ctx.ent_cons] at he
        rw [Ctx.ent_cons]
        have hcw := capsCtxW_length (p := p)
          (((findCert C h.name sigs).map (·.loans)).getD [])
          (((findCert C h.name sigs).map (·.modes)).getD []) h.caps sigs
        rw [List.length_zip, hl1, Nat.min_self] at hcw
        rw [hCE] at hl0 hl1'
        have hlv : l = h.caps.length + 1 := by omega
        subst hlv
        simp only [List.length_cons, hcw, Nat.lt_irrefl, ↓reduceIte, hst]
        refine ⟨_, rfl, ?_⟩
        split at he
        · split at he
          · exact absurd rfl (capsCtxW_noSelf he hn (some fs))
          · split at he
            · rename_i hk1; simp only [Option.getD_some, List.mem_cons]; exact .inl (hk1.trans hcw)
            · cases he
        · split at he
          · first | (cases he) | (revert he; split <;> simp)
          · cases he
      · cases hlc

theorem caps_mem_envCaps {x : Nat} : ∀ (l : List (CapParam × Nat)), (∃ q, (q, x) ∈ l) →
    x ∈ envCaps (l.map fun (q, c) => (q.name, Bind.cap c)).reverse
  | [], ⟨_, h⟩ => by simp at h
  | (q, c) :: l, ⟨q', h⟩ => by
    simp only [List.map_cons, List.reverse_cons, envCaps_append, List.mem_append, envCaps,
      List.mem_cons, List.not_mem_nil, or_false]
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h; exact .inr h.2
    · exact .inl (caps_mem_envCaps l ⟨q', h⟩)

theorem caps_envCaps_instEnv {i : Nat} {h : HandlerDecl} {caps : List Nat} {x : Nat}
    (hl : caps.length = h.caps.length) (hx : x ∈ caps) : x ∈ envCaps (instEnv i h caps) := by
  simp only [instEnv, envCaps, capEnv_foldl, List.append_nil]
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
  refine caps_mem_envCaps _ ⟨h.caps[a]'(by omega), ?_⟩
  have hz : a < (h.caps.zip caps).length := by simp only [List.length_zip]; omega
  have := List.getElem_mem hz
  rwa [List.getElem_zip] at this

/-- A context's capabilities are capability instance entries in a program with handler state when
it binds none as a plain capability. -/
theorem CapsInst.of_noCap {σ : Store} {Γ : Ctx} {env : Env} (hr : Real p C σ Γ env)
    (h : stateful p = true → ∀ x ∈ Γ, ∀ s, x.2 ≠ .cap s) : CapsInst p Γ env := by
  intro hst n c hc
  obtain ⟨e, he, her⟩ := real_envAt hr hc
  cases e with
  | inst ie => exact ⟨ie, he⟩
  | cap s => obtain ⟨y, hy⟩ := Ctx.ent_mem he; exact absurd rfl (h hst _ hy s)
  | _ => simp [EntryReal] at her

/-- What `finally`'s context realizes of its capabilities (5c-op-c): its own capability, an
instance entry whose reach is every level below it, knows its pair's op results (the pair the
certificate finds, `findCert`); the others are parameters. -/
theorem finCtxW_facts {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    {ce : HCert} (hr : Real p C σ (finCtxW p C h ce.sigs) (finEnv i h caps))
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps) (hb : ∀ y ∈ caps, y < i)
    (hl : caps.length = h.caps.length) (hsl : ce.sigs.length = h.caps.length)
    (hg : σ.pairs i = some ce) (hfc : findCert C h.name ce.sigs = some ce) :
    InstReach σ (finCtxW p C h ce.sigs) (finEnv i h caps) ∧
      InstRes σ (finCtxW p C h ce.sigs) (finEnv i h caps) ∧
      CapsInst p (finCtxW p C h ce.sigs) (finEnv i h caps) := by
  have hT : ∀ L M, UnitCaps p (("self", selfE p h true) :: capsCtxW p L M h.caps ce.sigs) :=
    fun L M => (UnitCaps.capsW _ _ _ _).cons (selfE_notInst h true) (fun _ => selfE_notCap h true)
  have hTl : ∀ L M, (("self", selfE p h true) :: capsCtxW p L M h.caps ce.sigs).length =
      h.caps.length + 1 := fun L M => by
    rw [List.length_cons, capsCtxW_length, List.length_zip, hsl, Nat.min_self]
  unfold finCtxW finEnv at hr ⊢
  simp only [hfc, Option.map_some, Option.getD_some] at hr ⊢
  cases hfin : h.finallyCap with
  | none =>
    simp only [hfin, Option.map_none, Option.toList_none, List.nil_append] at hr ⊢
    exact (hT _ _).facts hr
  | some cn =>
    simp only [hfin, Option.map_some, Option.toList_some, List.singleton_append] at hr ⊢
    obtain ⟨-, hown, hrT⟩ := hr
    have hlen := real_length hrT
    rw [hTl] at hlen
    by_cases hst : stateful p = true
    · simp only [hst, ↓reduceIte] at hown ⊢
      refine ⟨fun n ie ls i' he hrs hn j hj => ?_, fun n ie i' he hn => ?_,
        CapsInst.of_noCap ⟨rfl, hown, hrT⟩ fun _ x hx s => ?_⟩
      · rw [Ctx.ent_cons, hTl] at he
        split at he
        · obtain ⟨y, hy⟩ := Ctx.ent_mem he
          rw [((hT _ _ _ hy).1 ie rfl).1] at hrs; cases hrs
        · split at he
          · cases he
            simp only [Option.some.injEq] at hrs; subst hrs
            rename_i h2
            have hi' : i' = i := by
              unfold envInst at hn
              rw [envAt_cons, ← hlen, ite_eq_right (by omega), ite_eq_left h2] at hn
              simpa using hn.symm
            subst hi'
            cases hj with
            | refl => exact .inl rfl
            | cap h1 h2' h3 h4 h5 =>
              rename_i c inst0 h0 caps0
              rw [hi] at h1; cases h1
              rw [hk] at h2'; simp only [InstKind.user.injEq] at h2'; obtain ⟨rfl, rfl⟩ := h2'
              obtain ⟨n', hn'⟩ := envCaps_envAt (caps_envCaps_instEnv hl h3)
              have hn'l := envAt_lt hn'
              rw [← hlen] at hn'l
              have hfull : envAt ((cn, Bind.cap i') :: instEnv i' h caps) n' = some (.cap c) := by
                rw [envAt_cons, ite_eq_left (by omega)]; exact hn'
              refine .inr ⟨n', ?_, by omega, c, by unfold envInst; rw [hfull], .inr ⟨?_, h5⟩⟩
              · rcases Nat.lt_or_ge n' h.caps.length with h6 | h6
                · exact List.mem_cons_of_mem _ (List.mem_range.mpr h6)
                · rw [show n' = h.caps.length by omega]; exact List.mem_cons_self
              · obtain ⟨e', he', her'⟩ := real_envAt hrT hn'
                obtain ⟨y, hy⟩ := Ctx.ent_mem he'
                unfold Ctx.param
                rw [Ctx.ent_cons, hTl, ite_eq_left (by omega), he']
                cases e' with
                | inst ie' => simp [((hT _ _ _ hy).1 ie' rfl).1]
                | cap s => exact absurd rfl ((hT _ _ _ hy).2 hst s)
                | _ => simp [EntryReal] at her'
          · cases he
      · rw [Ctx.ent_cons, hTl] at he
        split at he
        · obtain ⟨y, hy⟩ := Ctx.ent_mem he
          obtain ⟨h1, h2⟩ := (hT _ _ _ hy).1 ie rfl
          exact ⟨by rw [h1, h2]; rfl, fun rs hr => by rw [h2] at hr; cases hr⟩
        · split at he
          · cases he
            rename_i h2
            have hi' : i' = i := by
              unfold envInst at hn
              rw [envAt_cons, ← hlen, ite_eq_right (by omega), ite_eq_left h2] at hn
              simpa using hn.symm
            subst hi'
            exact ⟨rfl, fun rs hr => by cases hr; exact ⟨ce, hg, rfl⟩⟩
          · cases he
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact (hT _ _ _ hx).2 hst s
    · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hown ⊢
      have hU : UnitCaps p ((cn, Entry.cap (finSig p h)) :: ("self", selfE p h true) ::
          capsCtxW p ce.loans ce.modes h.caps ce.sigs) :=
        (hT _ _).cons (fun _ h => by cases h) (fun h' => absurd h' hst)
      exact hU.facts ⟨rfl, hown, hrT⟩

/-! ### Entry contexts reach nothing below their instances (5c-op-b, `Ctx.InstBnd`) -/

theorem Ctx.InstBnd.of_noReach {Γ : Ctx} (h : ∀ x i, (x, Entry.inst i) ∈ Γ → i.reach = none) :
    Ctx.InstBnd Γ := fun n i hn m hm => by
  obtain ⟨y, hy⟩ := Ctx.ent_mem hn
  simp [h y i hy] at hm

/-- Capability parameters as `check₂` binds them are instances of unknown reach. -/
theorem capsCtxW_inst {L : List (Nat × Nat)} {M : List Bool} {cps : List CapParam}
    {sigs : List Sig} {x : String} {i : InstE} (hx : (x, Entry.inst i) ∈ capsCtxW p L M cps sigs) :
    i.reach = none := by
  unfold capsCtxW at hx
  split at hx
  · simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨⟨⟨c, s⟩, a⟩, -, h⟩ := hx
    simp only [Prod.mk.injEq, Entry.inst.injEq] at h
    rw [← h.2]
  · simp only [capsCtx, List.mem_reverse, List.mem_map] at hx
    obtain ⟨⟨c, s⟩, -, h⟩ := hx
    simp at h

theorem selfE_inst {h : HandlerDecl} {fin : Bool} {i : InstE} : selfE p h fin ≠ .inst i := by
  unfold selfE; split <;> simp

/-- `finally`'s own capability reaches its `self` and Δ_inst, below it. -/
theorem finCtxW_instBnd (h : HandlerDecl) (sigs : List Sig) (hl : sigs.length = h.caps.length) :
    Ctx.InstBnd (finCtxW p C h sigs) := by
  have hb : ∀ L M, Ctx.InstBnd (("self", selfE p h true) :: capsCtxW p L M h.caps sigs) :=
    fun L M => Ctx.InstBnd.of_noReach fun x i hx => by
      rcases List.mem_cons.mp hx with hx | hx
      · simp only [Prod.mk.injEq] at hx; exact absurd hx.2.symm selfE_inst
      · exact capsCtxW_inst hx
  unfold finCtxW
  dsimp only
  cases h.finallyCap with
  | none => exact hb _ _
  | some c =>
    simp only [Option.map_some, Option.toList_some, List.singleton_append]
    refine (hb _ _).push fun i hi m hm => ?_
    split at hi
    · cases hi
      simp only [Option.getD_some, List.mem_cons, List.mem_range] at hm
      simp only [List.length_cons, capsCtxW_length, List.length_zip, hl, Nat.min_self]
      omega
    · cases hi

/-- A context in which no `self` owns fields satisfies every `FinAll`. -/
theorem FinAll.of_noOwn {P : Nat → Prop} {Γ : Ctx} {env : Env}
    (h : ∀ x ∈ Γ, ∀ hn fs, x.2 ≠ .selfS hn (some fs)) : FinAll P Γ env := by
  induction Γ generalizing env with
  | nil => exact FinAll.nil_left
  | cons xe Γ ih =>
    obtain ⟨x, e⟩ := xe
    cases env with
    | nil => exact FinAll.nil_right
    | cons yb env =>
      obtain ⟨y, b⟩ := yb
      rw [FinAll.cons_iff]
      exact ⟨fun h' fs j he _ => absurd he (h (x, e) List.mem_cons_self h' fs),
        ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- `finally`'s own `self` is its instance `i`: what `FinAll` asks of `i` is all it asks. -/
theorem FinAll.finCtxW {P : Nat → Prop} {h : HandlerDecl} {sigs : List Sig} {i : Nat}
    {caps : List Nat} (hP : P i) : FinAll P (finCtxW p C h sigs) (finEnv i h caps) := by
  rw [← FinAll.asCap_iff, finCtxW_asCapE]
  have hself : FinAll P (("self", selfE p h true) :: capsCtx h.caps sigs) (instEnv i h caps) := by
    unfold instEnv
    rw [FinAll.cons_iff]
    exact ⟨fun _ _ j _ hb => by cases hb; exact hP, FinAll.of_old (plain_caps _ _).2⟩
  unfold finEnv
  cases h.finallyCap with
  | none => simpa using hself
  | some c =>
    simp only [Option.map_some, Option.toList_some, List.singleton_append]
    rw [FinAll.cons_iff]
    exact ⟨fun _ _ _ he _ => (by cases he), hself⟩

/-! ### Which code a unit's entry context runs (5b, `SelfOK`) -/

/-- `finBorrows` of a handler found by its name. -/
theorem finBorrows_of {h : HandlerDecl} (hf : findHandler p h.name = some h) :
    finBorrows p h.name = W4.finBm (matchOk p) h := by
  simp [finBorrows, hf]

/-- A context whose `self` entries are all handler `h`'s runs the code `b` says of `h` where `h`
is exclusive and the `self` is `finally`'s. -/
theorem selfOK_of {Γ : Ctx} {h : HandlerDecl} {b : Bool → Bool}
    (hf : findHandler p h.name = some h)
    (hs : ∀ x ∈ Γ, ∀ hn own, x.2 = .selfS hn own → hn = h.name)
    (hb : h.shared = false → b (W4.finBm (matchOk p) h) = true) : SelfOK p Γ b := fun y hn fs hm hsh => by
  rw [hs _ hm hn (some fs) rfl] at hsh ⊢
  simp only [handlerShared, hf, Option.any_some] at hsh
  rw [finBorrows_of hf]
  exact hb hsh

/-- A context binding no `finally`'s `self` runs any code (5b-excl: a clause's `self` is
borrowed through, `shared` or not). -/
theorem selfOK_noFin {Γ : Ctx} {b : Bool → Bool}
    (hs : ∀ x ∈ Γ, ∀ hn fs, x.2 ≠ .selfS hn (some fs)) : SelfOK p Γ b :=
  fun _ hn fs hm _ => absurd rfl (hs _ hm hn fs)

/-- The abort order keeps which `finally` `self`s a context binds, and their handlers. -/
theorem SelfOK.gle {Γ Γ' : Ctx} {b : Bool → Bool} (hg : Ctx.GLe p Γ' Γ) (h : SelfOK p Γ b) :
    SelfOK p Γ' b := by
  induction Γ' generalizing Γ with
  | nil => intro y hn fs hm; cases hm
  | cons ye Γ' ih =>
    cases Γ with
    | nil => exact absurd hg id
    | cons ye' Γ =>
      obtain ⟨y, e⟩ := ye
      obtain ⟨y', e'⟩ := ye'
      obtain ⟨hxy, hee, hg'⟩ := hg
      intro z hn fs hm hsh
      rcases List.mem_cons.mp hm with hm | hm
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        cases e' with
        | selfS g own' =>
          obtain ⟨rfl, h2, -⟩ := hee
          cases own' with
          | none => simp at h2
          | some fs' => exact h z hn fs' (by subst hxy; exact List.mem_cons_self) hsh
        | _ => simp [Entry.GLe] at hee
      · exact ih hg' (fun z hn fs hm hsh => h z hn fs (List.mem_cons_of_mem _ hm) hsh) z hn fs hm
          hsh

/-- A context the check's order puts above binds the same `finally` `self`s. -/
theorem SelfOK.le {Γ Δ : Ctx} {b : Bool → Bool} (hle : Ctx.Le p Γ Δ) (h : SelfOK p Γ b) :
    SelfOK p Δ b := by
  induction Δ generalizing Γ with
  | nil => intro y hn fs hm; cases hm
  | cons ye Δ ih =>
    cases Γ with
    | nil => exact absurd hle id
    | cons ye' Γ =>
      obtain ⟨y, e⟩ := ye
      obtain ⟨y', e'⟩ := ye'
      obtain ⟨hxy, hee, hle'⟩ := hle
      intro z hn fs hm hsh
      rcases List.mem_cons.mp hm with hm | hm
      · simp only [Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        cases e' with
        | selfS g own' =>
          obtain ⟨rfl, hn', -⟩ := hee
          cases own' with
          | none => simp at hn'
          | some fs' => exact h z _ fs' (by rw [hxy]; exact List.mem_cons_self) hsh
        | _ => simp [Entry.Le] at hee
      · exact ih hle' (fun z hn fs hm hsh => h z hn fs (List.mem_cons_of_mem _ hm) hsh) z hn fs hm
          hsh

theorem SelfOK.cons {Γ : Ctx} {x : String} {e : Entry} {b : Bool → Bool}
    (he : ∀ hn own, e ≠ .selfS hn own) (h : SelfOK p Γ b) : SelfOK p ((x, e) :: Γ) b :=
  fun y hn fs hm hsh => by
    rcases List.mem_cons.mp hm with hm | hm
    · simp only [Prod.mk.injEq] at hm; exact absurd hm.2.symm (he hn (some fs))
    · exact h y hn fs hm hsh

theorem SelfOK.mono {Γ : Ctx} {b b' : Bool → Bool} (hb : ∀ fb, b fb = true → b' fb = true)
    (h : SelfOK p Γ b) : SelfOK p Γ b' := fun y hn fs hm hsh => hb _ (h y hn fs hm hsh)

theorem Ctx.mem_asCap {Γ : Ctx} {y : String} {e : Entry} (h : (y, e) ∈ Γ) :
    (y, Entry.asCap e) ∈ Ctx.asCap Γ := List.mem_map.mpr ⟨(y, e), h, rfl⟩

theorem selfOK_asCap {Γ : Ctx} {b : Bool → Bool} (h : SelfOK p (Ctx.asCap Γ) b) :
    SelfOK p Γ b := fun y hn fs hm hsh => h y hn fs (Ctx.mem_asCap hm) hsh

/-- A context binding no `finally`'s `self` (as its capabilities) has the entry cover. -/
theorem finReach_of_noOwn {σ : Store} {Γ : Ctx} {env : Env}
    (h : ∀ x ∈ Ctx.asCap Γ, ∀ hn fs, x.2 ≠ .selfS hn (some fs)) : FinReach p σ Γ env :=
  FinReach.of_noFin fun _ hn fs he _ => by
    obtain ⟨y, hy⟩ := Ctx.ent_mem he
    exact absurd rfl (h _ (Ctx.mem_asCap hy) hn fs)

theorem selfE_selfS {h : HandlerDecl} {fin : Bool} {hn : String}
    {own : Option (List (String × Bool))} (he : selfE p h fin = .selfS hn own) : hn = h.name := by
  unfold selfE at he; split at he <;> cases he; rfl

/-- Code of every form runs in any context. -/
theorem selfOK_true {Γ : Ctx} {b : Bool → Bool} (h : ∀ fb, b fb = true) : SelfOK p Γ b :=
  fun _ _ _ _ _ => h _

/-- A clause's (or `finally`'s) context binds only its handler's `self`: its parameters, `self`
and capabilities, as capabilities. -/
theorem selfOK_unit {h : HandlerDecl} {fin : Bool} {b : Bool → Bool} {A : Ctx} {sigs : List Sig}
    (hf : findHandler p h.name = some h) (hA : ∀ x ∈ A, ∀ hn own, x.2 ≠ .selfS hn own)
    (hb : h.shared = false → b (W4.finBm (matchOk p) h) = true) :
    SelfOK p (A ++ ("self", selfE p h fin) :: capsCtx h.caps sigs) b := by
  refine selfOK_of hf (fun x hx hn own he => ?_) hb
  rcases List.mem_append.mp hx with hx | hx
  · exact absurd he (hA x hx hn own)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact selfE_selfS he
    · simp only [capsCtx, List.mem_map] at hx
      obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he

/-- A clause's `self` owns no field. -/
theorem selfE_clause_noFin (h : HandlerDecl) (hn : String) (fs : List (String × Bool)) :
    selfE p h false ≠ .selfS hn (some fs) := by
  rcases selfE_clause_cases (p := p) h with he | he <;> rw [he] <;> simp

theorem selfOK_fin {h : HandlerDecl} {sigs : List Sig} {b : Bool → Bool}
    (hf : findHandler p h.name = some h) (hb : h.shared = false → b (W4.finBm (matchOk p) h) = true) :
    SelfOK p (finCtxW p C h sigs) b := by
  refine selfOK_asCap ?_
  rw [finCtxW_asCapE]
  refine selfOK_unit hf (fun x hx hn own he => ?_) hb
  cases hfc : h.finallyCap with
  | none => simp [hfc] at hx
  | some c =>
    simp only [hfc, Option.map_some, Option.toList_some, List.mem_singleton] at hx
    subst hx; cases he

theorem Ctx.NoRef.of_cellsPre {P : Entry → Prop} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → Ctx.NoRef Γ → Ctx.NoRef Γ0
  | [], _, _, _, _, h, hw => h.2 ▸ hw
  | _ :: _, _, _, _, _, ⟨_, _, _, _, _, hΓ, _, h⟩, hw => by
    subst hΓ; exact Ctx.NoRef.of_cellsPre h hw.tail

theorem FinAll.of_cellsPre {P : Entry → Prop} {Q : Nat → Prop} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx},
      CellsPre P L env Γ env0 Γ0 → FinAll Q Γ env → FinAll Q Γ0 env0
  | [], _, _, _, _, h, hw => by obtain ⟨rfl, rfl⟩ := h; exact hw
  | _ :: _, _, _, _, _, ⟨_, _, _, _, he, hΓ, _, h⟩, hw => by
    subst hΓ; subst he; exact FinAll.of_cellsPre h ((FinAll.cons_iff).mp hw).2

theorem FinBound.of_cellsPre {P : Entry → Prop} {n : Nat} {L : List Nat} {env : Env} {Γ : Ctx}
    {env0 : Env} {Γ0 : Ctx} (h : CellsPre P L env Γ env0 Γ0) (hw : FinBound Γ env n) :
    FinBound Γ0 env0 n := FinAll.of_cellsPre h hw

theorem FinOK.of_cellsPre {P : Entry → Prop} {n : Nat} {k : List Frame} {L : List Nat} {env : Env}
    {Γ : Ctx} {env0 : Env} {Γ0 : Ctx} (h : CellsPre P L env Γ env0 Γ0) (hw : FinOK Γ env n k) :
    FinOK Γ0 env0 n k := ⟨FinAll.of_cellsPre h hw.1, FinAll.of_cellsPre h hw.2⟩

theorem realW_cellsPre {P : Entry → Prop} {σ : Store} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx} {w : Nat},
      CellsPre P L env Γ env0 Γ0 → RealW p C σ Γ env w → RealW p C σ Γ0 env0 w
  | [], _, _, _, _, _, h, hr => by obtain ⟨rfl, rfl⟩ := h; exact hr
  | _ :: _, _, _, _, _, _, ⟨_, _, _, _, he, hΓ, _, h⟩, hr => by
    subst hΓ; subst he; exact realW_cellsPre h (hr.uncons fun _ h => by cases h)

theorem valW_cellsPre {P : Entry → Prop} {σ : Store} {v : Value} {t : Ty} {os : List Node} :
    ∀ {L : List Nat} {env : Env} {Γ : Ctx} {env0 : Env} {Γ0 : Ctx} {w : Nat},
      CellsPre P L env Γ env0 Γ0 → RealW p C σ Γ env w → ValW p σ Γ env w v t os →
      ValW p σ Γ0 env0 w v t os
  | [], _, _, _, _, _, h, _, hv => by obtain ⟨rfl, rfl⟩ := h; exact hv
  | _ :: _, _, _, _, _, _, ⟨_, _, _, _, he, hΓ, _, h⟩, hr, hv => by
    subst hΓ; subst he
    exact valW_cellsPre h (hr.uncons fun _ h => by cases h) (hv.uncons (hr.uncons fun _ h => by cases h))

/-- A context of W₂/W₃ entries gives a capability's signature only through a `.cap` entry. -/
theorem Ctx.find_cap_of_capSig {Γ : Ctx} (ho : Ctx.Old Γ) {x : String} {s : Sig}
    (h : Ctx.capSig Γ x = some s) : Γ.find x = some (.cap s) := by
  unfold Ctx.capSig at h
  split at h
  · rename_i s' hf; cases h; exact hf
  · rename_i ie hf; have := Ctx.find_old ho hf; simp [Entry.old] at this
  · contradiction

/-! ## Names in a clause's environment -/

theorem lookup_bindLoop : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat)
    {x : String} {b : Bind}, lookup (bindLoop l n env cs).1 x = some b →
    (∃ c, b = .cell c) ∨ lookup env x = some b
  | [], _, _, _, _, _, h => .inr h
  | (q, _) :: l, n, env, cs, x, b, h => by
    rcases lookup_bindLoop l (n + 1) ((q.name, .cell n) :: env) (cs ++ [n]) h with h | h
    · exact .inl h
    · by_cases hb : b = .cell n
      · exact .inl ⟨n, hb⟩
      · exact .inr (lookup_cons_ne h hb).2

theorem lookup_mem_env : ∀ {env : Env} {n : String} {b : Bind}, lookup env n = some b → (n, b) ∈ env
  | [], _, _, h => by simp [lookup] at h
  | (y, b') :: env, n, b, h => by
    simp only [lookup, List.find?_cons] at h
    by_cases hyx : y = n
    · subst hyx; simp at h; subst h; simp
    · have hb : (y == n) = false := by simpa using hyx
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem_env (by simpa [lookup] using h))

theorem mem_capEnv {l : List (CapParam × Nat)} {x : String} {b : Bind}
    (hm : (x, b) ∈ (l.map fun (q, c) => (q.name, Bind.cap c)).reverse) :
    ∃ q c, (q, c) ∈ l ∧ q.name = x ∧ b = .cap c := by
  simp only [List.mem_reverse, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨⟨q, c⟩, hqc, rfl, rfl⟩ := hm
  exact ⟨q, c, hqc, rfl, rfl⟩

theorem mem_zip_idx {α β : Type} {l₁ : List α} {l₂ : List β} {a : α} {b : β} (h : (a, b) ∈ l₁.zip l₂) :
    ∃ j : Nat, l₁[j]? = some a ∧ l₂[j]? = some b := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  exact ⟨j, List.getElem?_zip_eq_some.mp hj⟩

/-- What a name means in a clause's environment: a parameter's cell, the clause's own `with`
(`self`), or one of the handler's capabilities. -/
theorem lookup_clauseEnv {l : List (Param × Value)} {n0 : Nat} {i : Nat} {h : HandlerDecl}
    {caps : List Nat} {x : String} {b : Bind}
    (hl : lookup (bindLoop l n0 (instEnv i h caps) []).1 x = some b) :
    (∃ c, b = .cell c) ∨ (x = "self" ∧ b = .selfInst i) ∨
      (x ≠ "self" ∧ ∃ (j : Nat) (q : CapParam) (c : Nat), h.caps[j]? = some q ∧ caps[j]? = some c ∧
        q.name = x ∧ b = .cap c) := by
  rcases lookup_bindLoop _ _ _ _ hl with h1 | h1
  · exact .inl h1
  · by_cases hx : x = "self"
    · subst hx
      simp [instEnv, lookup] at h1
      exact .inr (.inl ⟨rfl, h1.symm⟩)
    · obtain ⟨-, h2⟩ := lookup_cons_ne (b0 := .selfInst i) h1 (by
        intro hb; subst hb
        have := lookup_mem_env h1
        simp only [instEnv, capEnv_foldl, List.append_nil, List.mem_cons, Prod.mk.injEq] at this
        rcases this with ⟨h3, -⟩ | h3
        · exact hx h3
        · obtain ⟨q, c, -, -, h4⟩ := mem_capEnv h3; cases h4)
      have h3 := lookup_mem_env h2
      simp only [capEnv_foldl, List.append_nil] at h3
      obtain ⟨q, c, hqc, hqn, rfl⟩ := mem_capEnv h3
      obtain ⟨j, h4, h5⟩ := mem_zip_idx hqc
      exact .inr (.inr ⟨hx, j, q, c, h4, h5, hqn, rfl⟩)

theorem capEsc_ne_self {h : HandlerDecl} {E : Nat → List String} {n : String} {O : List String}
    (hc : capEsc h E n O = true) : n ≠ "self" := by
  intro hn; subst hn; simp [capEsc] at hc

/-- An escape that `Q` admits, read as one `Q'` admits. -/
theorem EscVia.imp {σ : Store} {Q Q' : HandlerDecl → HCert → Nat → List String → Prop} {i t : Nat}
    (hQ : ∀ h ce j O', Q h ce j O' → Q' h ce j O') (h : EscVia σ Q i t) : EscVia σ Q' i t := by
  obtain ⟨inst, hd, ids, ce, j, c, s, O', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨inst, hd, ids, ce, j, c, s, O', h1, h2, h3, hQ _ _ _ _ h4, h5, h6, h7, h8, h9⟩

/-- The same, where what `Q'` admits may read `i`'s handler. -/
theorem EscVia.imp_at {σ : Store} {Q Q' : HandlerDecl → HCert → Nat → List String → Prop}
    {i t : Nat} {inst : Inst} {h : HandlerDecl} {ids : List Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h ids) (hQ : ∀ ce j O', Q h ce j O' → Q' h ce j O')
    (he : EscVia σ Q i t) : EscVia σ Q' i t := by
  obtain ⟨inst', hd, ids', ce, j, c, s, O', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := he
  rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
  exact ⟨_, _, _, ce, j, c, s, O', hi, hk, h3, hQ _ _ _ h4, h5, h6, h7, h8, h9⟩

theorem mem_raiseOps {h : HandlerDecl} {cl : Clause} (hc : cl ∈ h.clauses) (hk : cl.kind = .raise) :
    cl.op ∈ raiseOps h :=
  List.mem_map.mpr ⟨cl, List.mem_filter.mpr ⟨hc, by rw [hk]; rfl⟩, rfl⟩

theorem escOps_single {escs : List (String × Nat × String)} {o o' : String} {j : Nat}
    (h : o' ∈ escOps escs [o] j) : (o, j, o') ∈ escs := by
  unfold escOps at h
  obtain ⟨⟨a, k, b⟩, hm, he⟩ := List.mem_filterMap.mp h
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Option.ite_none_right_eq_some,
    Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  exact hm

theorem finOps_mem {fs : List (Nat × String)} {o' : String} {j : Nat} (h : o' ∈ finOps fs j) :
    (j, o') ∈ fs := by
  unfold finOps at h
  obtain ⟨⟨k, b⟩, hm, he⟩ := List.mem_filterMap.mp h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hm

/-- An abort through a capability of `i`'s handler by ops that `i`'s pair lists among `E` for it,
seen at its signature in the handler's context and able to abort. -/
theorem escVia_of_capEsc {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    {ce : HCert} {E : HCert → Nat → List String} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hg : σ.pairs i = some ce) (hbelow : ∀ y ∈ caps, y < i)
    (hsl : ce.sigs.length = h.caps.length) (hcl : caps.length = h.caps.length)
    {n : String} {O : List String} (hn : capEsc h (E ce) n O = true) {s : Sig} {c t : Nat}
    (hf : Ctx.find (("self", Entry.other) :: capsCtx h.caps ce.sigs) n = some (.cap s))
    (hl : lookup (instEnv i h caps) n = some (.cap c)) (hca : CanAb σ s O c) (ht : Tgt σ c O t) :
    EscVia σ (fun _ ce j O' => ∀ o' ∈ O', o' ∈ E ce j) i t := by
  have hns := capEsc_ne_self hn
  have hf' : Ctx.find (capsCtx h.caps ce.sigs) n = some (.cap s) := by
    have : ("self" == n) = false := by simpa using Ne.symm hns
    simpa [Ctx.find, this] using hf
  unfold instEnv at hl
  obtain ⟨j, q, hq, hqn, hs, hc⟩ :=
    capsCtx_find_lookup hsl hcl hf' (lookup_cons_ne hl (by simp)).2
  simp only [capEsc, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hn
  have hj : j < h.caps.length := (List.getElem?_eq_some_iff.mp hq).1
  have h1 := hn.2 j hj
  simp only [hq, Option.map_some, hqn, bne_self_eq_false, Bool.false_or] at h1
  exact ⟨inst, h, caps, ce, j, c, s, O, hi, hk, hg,
    fun o' ho' => by simpa using List.all_eq_true.mp h1 o' ho', hc, hs,
    hca, hbelow c (List.mem_of_getElem? hc), ht⟩

theorem clauseArrOk_cases {h : HandlerDecl} {wty : Ty} {E : Nat → List String} {fal : Bool}
    {r : Arr} (hc : clauseArrOk h wty E fal r = true) :
    (fal = true ∧ r.cap = "self" ∧ (r.val = .never ∨ r.val = wty)) ∨
      (r.val = .never ∧ capEsc h E r.cap r.ops = true) := by
  unfold clauseArrOk at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hc
    exact .inl ⟨hc.1.1, hc.1.2, hc.2⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inr hc

/-! ## Scope ends an abort crosses on its way out of a body -/

/-- Capabilities and a `self` owning no field: whatever is below them owes nothing. -/
theorem mdFree_of_caps : ∀ {Cs Γa : Ctx},
    (∀ x ∈ Cs, x.2 = .other ∨ (∃ s, x.2 = .cap s) ∨ ∃ hn, x.2 = .selfS hn none) →
    Ctx.GLe p Γa Cs → Γa.mdFree p = true
  | [], [], _, _ => rfl
  | (y, e) :: Cs, (y', a) :: Γa, hc, ⟨_, ha, hg⟩ => by
    rw [Ctx.mdFree_cons, Bool.and_eq_true]
    refine ⟨?_, mdFree_of_caps (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hg⟩
    rcases hc (y, e) (List.mem_cons_self ..) with h | ⟨s, h⟩ | ⟨hn, h⟩ <;> simp only at h <;>
      subst h
    · cases a <;> simp_all [Entry.GLe, Entry.free]
    · cases a <;> simp_all [Entry.GLe, Entry.free]
    · cases a with
      | selfS g a0 =>
        simp only [Entry.GLe, Entry.SelfGLe] at ha
        obtain ⟨-, hm, -⟩ := ha
        cases a0 with
        | none => rfl
        | some _ => simp at hm
      | _ => simp [Entry.GLe] at ha
  | [], _ :: _, _, h | _ :: _, [], _, h => absurd h id

/-- A body's context is its parameters (locals) above capabilities. An abort point in it that owes
nothing unguarded down to the binding its abort goes through, which is no parameter, owes nothing
at the body's exit: every parameter lies above that binding. -/
theorem mdFree_of_abortFreeTo {σ : Store} : ∀ {Ps Cs Γa : Ctx} {env : Env} {n : String} {b : Bind},
    (∀ x ∈ Ps, ∃ t o, x.2 = .loc t o) →
    (∀ x ∈ Cs, x.2 = .other ∨ (∃ s, x.2 = .cap s) ∨ ∃ hn, x.2 = .selfS hn none) →
    Real p C σ (Ps ++ Cs) env → Ctx.GLe p Γa (Ps ++ Cs) → lookup env n = some b →
    (∀ c, b ≠ .cell c) → Γa.abortFreeTo p n = true → Γa.mdFree p = true
  | [], _, _, _, _, _, _, hc, _, hg, _, _, _ => mdFree_of_caps hc hg
  | (y, e) :: Ps, Cs, (y', a) :: Γa, (y'', bd) :: env, n, b, hp, hc, ⟨hy, he, hr⟩,
      ⟨hy', ha, hg⟩, hl, hb, hf => by
    obtain ⟨t, o, he0⟩ := hp (y, e) (List.mem_cons_self ..)
    simp only at he0
    subst he0
    cases bd with
    | cell c =>
      obtain ⟨hne, hl'⟩ := lookup_cons_ne hl (hb c)
      have hne' : (y' == n) = false := by simpa [hy', hy] using hne
      simp only [Ctx.abortFreeTo, hne', Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
      rw [Ctx.mdFree_cons, Bool.and_eq_true]
      refine ⟨?_, mdFree_of_abortFreeTo (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc hr hg
        hl' hb hf.2⟩
      cases a <;> simp_all [Entry.GLe, Entry.free, Entry.guarded]
    | _ => simp [EntryReal] at he
  | _ :: _, _, [], _, _, _, _, _, _, hg, _, _, _ => absurd hg id
  | _ :: _, _, _ :: _, [], _, _, _, _, hr, _, _, _, _ => absurd hr id

/-! ## Instances installed from a certificate pair -/

theorem withInst_at {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    {P : HandlerDecl → HCert → Prop} (hw : WithInst p C σ i P) (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) :
    ∃ ce, σ.pairs i = some ce ∧ findHandler p h.name = some h ∧ ce ∈ C.handlers ∧
      ce.handler = h.name ∧ caps.length = h.caps.length ∧
      (∀ (j : Nat) (s : Sig) (c : Nat), ce.sigs[j]? = some s → caps[j]? = some c →
        Serves p C σ s c) ∧ findCert C h.name ce.sigs = some ce ∧ P h ce := by
  obtain ⟨inst', h', caps', ce, h1, h2, hg, h3, h4, h5, h6, h7, h8, h9⟩ := hw
  rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
  exact ⟨ce, hg, h3, h4, h5, h6, h7, h8, h9⟩

/-- A chain below one watermark is below any higher one. -/
theorem extR_le {σ : Store} {w w' : Nat} {R : Loc → Ty → Prop} (hw : w ≤ w') :
    ∀ {t : Ty} {v : Value}, ExtR p σ w R t v → ExtR p σ w' R t v := by
  intro t
  induction t with
  | ref u ih =>
    intro v h
    cases v with
    | ref l ep =>
      rcases extR_ref h with ⟨c, rfl, hc, hr, hnc, hmr, hf, hie, v', hl, hvt, hx⟩ |
        ⟨c, x, j, rfl, hc, hr, hpu, hpl, hf, hie, hh⟩
      · exact ⟨Nat.lt_of_lt_of_le hc hw, hr, hnc, hmr, hf, hie, v', hl, hvt, ih hx⟩
      · exact ⟨Nat.lt_of_lt_of_le hc hw, hr, hpu, hpl, hf, hie, hh⟩
    | _ => simp [ExtR]
  | _ => intro v _; cases v <;> simp [ExtR]

theorem extR_of_noRef {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {t : Ty} {v : Value}
    (h : isRefTy t = false) : ExtR p σ w R t v := by
  cases t <;> cases v <;> simp_all [isRefTy, ExtR]

theorem extOK_of_noRef {σ : Store} {w : Nat} {t : Ty} {v : Value} (h : isRefTy t = false) :
    ExtOK p σ w t v := extR_of_noRef h

/-! ### Hops (5c-res) -/

theorem locHolds_cell_unique {σ : Store} {c : Nat} {v v' : Value} (h : LocHolds σ (.cell c) v)
    (h' : LocHolds σ (.cell c) v') : v = v' := by
  obtain ⟨cell, h1, -, h3⟩ := h
  obtain ⟨cell', h1', -, h3'⟩ := h'
  rw [h1] at h1'; cases h1'; rw [h3] at h3'; cases h3'; rfl

/-- A hop is of a borrow chain. -/
theorem Hop.ref_ty {σ : Store} {L : Nat} {t : Ty} {v : Value} {l : Loc} {u : Ty}
    (h : Hop σ L t v l u) : ∃ u0, t = .ref u0 := by
  cases h <;> exact ⟨_, rfl⟩

/-- Hops read only the cells below their watermark. -/
theorem Hop.mono {σ σ' : Store} {L : Nat} (hw : ∀ c < L, σ'.cells[c]? = σ.cells[c]?)
    {t : Ty} {v : Value} {l : Loc} {u : Ty} (h : Hop σ L t v l u) : Hop σ' L t v l u := by
  induction h with
  | here hc => exact .here hc
  | pay hc => exact .pay hc
  | next hc hl _ ih =>
    obtain ⟨cell, h1, h2, h3⟩ := hl
    exact .next hc ⟨cell, by rw [hw _ hc]; exact h1, h2, h3⟩ ih

/-- A hop is a cell below its watermark, or a payload of one. -/
theorem Hop.lt {σ : Store} {L : Nat} {t : Ty} {v : Value} {l : Loc} {u : Ty}
    (h : Hop σ L t v l u) : ∃ c, (l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j) ∧ c < L := by
  induction h with
  | here hc => exact ⟨_, .inl rfl, hc⟩
  | pay hc => exact ⟨_, .inr ⟨_, _, rfl⟩, hc⟩
  | next _ _ _ ih => exact ih

/-- A chain's hops start chains: each is a chain's first hop (5c-res), for a borrow of it calm
since its epoch and recording no instance. -/
theorem extR_hop {σ : Store} {w L : Nat} {R : Loc → Ty → Prop} {t : Ty} {v : Value} {l : Loc}
    {u : Ty} (hh : Hop σ L t v l u) (h : ExtR p σ w R t v) (ep : Access) (wr : Bool)
    (hf : FrozenOK σ (.ref l ep wr)) (hie : ep.inst = []) :
    ExtR p σ w R (.ref u) (.ref l ep wr) := by
  induction hh with
  | here _ =>
    rcases extR_ref h with ⟨c0, he, h1, h2, h3, h3', -, -, h4⟩ | ⟨_, _, _, he, -⟩
    · cases he
      exact ⟨h1, h2, h3, h3', hf, hie, h4⟩
    · cases he
  | pay _ =>
    rcases extR_ref h with ⟨_, he, -⟩ | ⟨c0, x0, j0, he, h1, h2, h3, h4, -, -, h5⟩
    · cases he
    · cases he
      exact ⟨h1, h2, h3, h4, hf, hie, h5⟩
  | next _ hl _ ih =>
    rcases extR_ref h with ⟨c0, he, -, -, -, -, -, -, v'', hl', -, hx⟩ | ⟨_, _, _, he, -⟩
    · cases he
      rw [locHolds_cell_unique hl' hl] at hx
      exact ih hx hf
    · cases he

/-- A chain below `w` whose hops are all in `R` is a chain through `R`. -/
theorem extR_of_hops {σ : Store} {w : Nat} {R : Loc → Ty → Prop} :
    ∀ {t : Ty} {v : Value}, ExtS p σ w t v → (∀ l u, Hop σ w t v l u → R l u) →
      ExtR p σ w R t v := by
  intro t
  induction t with
  | ref u ih =>
    intro v h hh
    cases v with
    | ref l ep =>
      rcases extR_ref h with ⟨c, rfl, hc, -, hnc, hmr, hf, hie, v', hl, hvt, hx⟩ |
        ⟨c, x, j, rfl, hc, -, hpu, hpl, hf, hie, hv⟩
      · exact ⟨hc, hh _ u (.here hc), hnc, hmr, hf, hie, v', hl, hvt,
          ih hx fun l' u' h' => hh l' u' (.next hc hl h')⟩
      · exact ⟨hc, hh _ u (.pay hc), hpu, hpl, hf, hie, hv⟩
    | _ => simp [ExtR]
  | _ => intro v _ _; cases v <;> simp [ExtR]

/-! ### A function's entry context with a borrow parameter (5c-param) -/

theorem paramsCtx_mem {ps : List Param} {o : Node} {x : String × Entry} (h : x ∈ paramsCtx ps o) :
    ∃ q ∈ ps, x = (q.name, paramE q.ty o) := by
  unfold paramsCtx at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q, List.mem_reverse.mp hq, rfl⟩

theorem paramE_cases (t : Ty) (o : Node) :
    (paramE t o = .loc t true ∧ isRefTy t = false) ∨
      (paramE t o = .ref ⟨t, [o], false, false⟩ ∧ isRefTy t = true) := by
  unfold paramE; cases h : isRefTy t <;> simp

theorem paramsCtx_inst {ps : List Param} {o : Node} {x : String} {i : InstE}
    (hx : (x, Entry.inst i) ∈ paramsCtx ps o) : False := by
  obtain ⟨q, -, hq⟩ := paramsCtx_mem hx
  simp only [Prod.mk.injEq] at hq
  rcases paramE_cases q.ty o with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hq <;> simp at hq

theorem fnCtxW_instBnd (fd : FnDecl) : Ctx.InstBnd (fnCtxW p C fd) :=
  Ctx.InstBnd.of_noReach fun x i hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (paramsCtx_inst hx).elim
    · exact capsCtxW_inst hx

theorem clauseCtxW_instBnd (h : HandlerDecl) (sigs : List Sig) (cl : Clause) :
    Ctx.InstBnd (clauseCtxW p C h sigs cl) := by
  refine Ctx.InstBnd.of_noReach fun x i hx => ?_
  have base : ∀ {o : Node} {L : List (Nat × Nat)} {M : List Bool},
      (x, Entry.inst i) ∈ paramsCtx cl.params o ++ ("self", selfE p h false) ::
        capsCtxW p L M h.caps sigs → i.reach = none := by
    intro o L M hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (paramsCtx_inst hx).elim
    · rcases List.mem_cons.mp hx with hx | hx
      · simp only [Prod.mk.injEq] at hx; exact absurd hx.2.symm selfE_inst
      · exact capsCtxW_inst hx
  unfold clauseCtxW at hx
  dsimp only at hx
  split at hx
  · split at hx
    · rcases List.mem_cons.mp hx with hx | hx
      · simp at hx
      · exact base hx
    · exact base hx
  · exact base hx

theorem paramsCtx_snoc (ps : List Param) (q : Param) (o : Node) :
    paramsCtx (ps ++ [q]) o = (q.name, paramE q.ty o) :: paramsCtx ps o := by
  simp [paramsCtx]

/-- A function's entry context as its capabilities: its parameters (a borrow one pointing into
`ext`) above its capabilities. -/
theorem fnCtxW_asCapP {fd : FnDecl} :
    Ctx.asCap (fnCtxW p C fd) = paramsCtx fd.params .ext ++ capsCtx fd.caps (fnSigs p C fd) := by
  unfold fnCtxW
  rw [Ctx.asCap_append, capsCtxW_asCap]
  congr 1
  unfold Ctx.asCap paramsCtx
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply]
  rcases paramE_cases q.ty .ext with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl

/-- A W₄ type is not `&mut _` (`tyW4` admits shared borrows only). -/
theorem isMutRef_of_tyW4 {t : Ty} (h : W4.tyW4 t = true) : isMutRef t = false := by
  cases t <;> simp_all [W4.tyW4, tyW2, isMutRef]

/-- Parameters' borrow entries are realized, given no parameter is `&mut _` (a W₄ signature's,
`isMutRef_of_tyW4`): `EntryReal` asks a `.ref` entry's type `&u`, and `paramE` records `q.ty`. -/
theorem real_paramsE {σ : Store} {o : Node} {X : Ctx} : ∀ (L : List Param) {env : Env},
    (∀ q ∈ L, isMutRef q.ty = false) →
    Real p C σ (L.map (fun q => (q.name, Entry.loc q.ty true)) ++ X) env →
      Real p C σ (L.map (fun q => (q.name, paramE q.ty o)) ++ X) env
  | [], _, _, h => h
  | q :: L, [], _, h => by simp [Real] at h
  | q :: L, (y, b) :: env, hL, h => by
    simp only [List.map_cons, List.cons_append, Real] at h ⊢
    obtain ⟨hy, he, hr⟩ := h
    refine ⟨hy, ?_, real_paramsE L (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')) hr⟩
    rcases paramE_cases q.ty o with ⟨h, -⟩ | ⟨h, hr'⟩ <;> rw [h]
    · exact he
    · cases b with
      | cell c =>
        refine ⟨?_, he⟩
        have hm := hL q List.mem_cons_self
        cases h' : q.ty with
        | ref u => exact ⟨u, rfl⟩
        | refMut u => rw [h'] at hm; simp [isMutRef] at hm
        | _ => rw [h'] at hr'; simp [isRefTy] at hr'
      | _ => simp [EntryReal] at he

theorem capSig_paramsE {o : Node} {X : Ctx} (x : String) : ∀ L : List Param,
    Ctx.capSig (L.map (fun q => (q.name, paramE q.ty o)) ++ X) x =
      Ctx.capSig (L.map (fun q => (q.name, Entry.loc q.ty true)) ++ X) x
  | [] => rfl
  | q :: L => by
    have ih := capSig_paramsE (o := o) (X := X) x L
    unfold Ctx.capSig at ih ⊢
    simp only [List.map_cons, List.cons_append, Ctx.find]
    by_cases hx : (q.name == x) = true
    · simp only [hx, ite_true]
      rcases paramE_cases q.ty o with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · simp only [hx, Bool.false_eq_true, ite_false]; exact ih

/-- `mdFree_of_abortFreeTo` with borrow parameters among the locals above the capabilities. -/
theorem mdFree_of_abortFreeToE {σ : Store} :
    ∀ {Ps Cs Γa : Ctx} {env : Env} {n : String} {b : Bind},
    (∀ x ∈ Ps, (∃ t o, x.2 = .loc t o) ∨ ∃ r, x.2 = .ref r) →
    (∀ x ∈ Cs, x.2 = .other ∨ (∃ s, x.2 = .cap s) ∨ ∃ hn, x.2 = .selfS hn none) →
    Real p C σ (Ps ++ Cs) env → Ctx.GLe p Γa (Ps ++ Cs) → lookup env n = some b →
    (∀ c, b ≠ .cell c) → Γa.abortFreeTo p n = true → Γa.mdFree p = true
  | [], _, _, _, _, _, _, hc, _, hg, _, _, _ => mdFree_of_caps hc hg
  | (y, e) :: Ps, Cs, (y', a) :: Γa, (y'', bd) :: env, n, b, hp, hc, ⟨hy, he, hr⟩,
      ⟨hy', ha, hg⟩, hl, hb, hf => by
    have hcell : ∃ c, bd = .cell c := by
      rcases hp (y, e) List.mem_cons_self with ⟨t, o, he0⟩ | ⟨r, he0⟩ <;> simp only at he0 <;>
        subst he0 <;> cases bd <;> first | exact ⟨_, rfl⟩ | simp [EntryReal] at he
    obtain ⟨c, rfl⟩ := hcell
    obtain ⟨hne, hl'⟩ := lookup_cons_ne hl (hb c)
    have hne' : (y' == n) = false := by simpa [hy', hy] using hne
    simp only [Ctx.abortFreeTo, hne', Bool.false_eq_true, ite_false, Bool.and_eq_true] at hf
    rw [Ctx.mdFree_cons, Bool.and_eq_true]
    refine ⟨?_, mdFree_of_abortFreeToE (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc hr hg
      hl' hb hf.2⟩
    rcases hp (y, e) List.mem_cons_self with ⟨t, o, he0⟩ | ⟨r, he0⟩ <;> simp only at he0 <;>
      subst he0 <;> cases a <;> simp_all [Entry.GLe, Entry.free, Entry.guarded]
  | _ :: _, _, [], _, _, _, _, _, _, hg, _, _, _ => absurd hg id
  | _ :: _, _, _ :: _, [], _, _, _, _, hr, _, _, _, _ => absurd hr id

/-- A unit's entry context whose borrow locals point into `o` (a function's parameters into
`ext`, a clause's into `frame`, a `raise` clause's are `stale`) and, unless dead, hold `ExtOK`
values, without other borrows, owning its copy locals, with the capability facts of
`RealW.of_noRef` (5c-param, 5c-op-a). -/
theorem RealW.of_outer {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {o : Node}
    (hoo : o = .ext ∨ o = .frame ∨ o = .stale) (hr : Real p C σ Γ env)
    (hE : ∀ x ∈ Γ, Entry.noRef x.2 = true ∨ ∃ t, x.2 = .ref ⟨t, [o], false, false⟩)
    (hco : Ctx.CopyOwned p Γ) (hfree : SelfFree σ Γ env) (hfin : FinReach p σ Γ env)
    (hU : UnitCaps p Γ) (hcov : Cover p σ Γ env) (hsu : Ctx.SelfU Γ) (hpres : PresEnv p σ Γ env)
    (hx : o ≠ .stale → ∀ n r c cell v, Γ.ent n = some (.ref r) → envAt env n = some (.cell c) →
      σ.cells[c]? = some cell → cell.val = some v → ExtOK p σ w r.ty v) :
    RealW p C σ Γ env w := by
  have ho : ∀ n r, Γ.ent n = some (.ref r) → r = ⟨r.ty, [o], false, false⟩ := fun n r hn => by
    obtain ⟨y, hy⟩ := Ctx.ent_mem hn
    rcases hE _ hy with h | ⟨t, h⟩
    · simp [Entry.noRef] at h
    · simp only at h; cases h; rfl
  -- live origins are `ext` or `frame`
  have hlv : ∀ n r, Γ.ent n = some (.ref r) → OsLive Γ.length r.os → o ≠ .stale ∧ OuterIn r.os :=
    fun n r hn hl => by
      rw [ho n r hn] at hl ⊢
      have hne : o ≠ .stale := fun h => hl.1 (by simp [h])
      refine ⟨hne, ?_⟩
      rcases hoo with rfl | rfl | rfl
      · exact .inl (by simp)
      · exact .inr (by simp)
      · exact absurd rfl hne
  have hrefTy : ∀ n r, Γ.ent n = some (.ref r) → ∃ u, r.ty = .ref u := fun n r hn => by
    obtain ⟨b, hb, her⟩ := real_ent hr hn
    cases b with
    | cell c => exact her.1
    | _ => simp [EntryReal] at her
  have hc : CellRooted p σ Γ env := by
    refine ⟨fun n r c cell v hn hce hcell hv => ?_, fun n e t hn ht hr' => ?_,
      fun n r c cell v hn hm => (by
        have h1 := congrArg RefE.mu (ho n r hn)
        simp only at h1; rw [h1] at hm; cases hm),
      fun n e t c hn ht hcp hce => ?_,
      fun n r c cell v hn _ hl hce hcell hv => ?_,
      fun n r c cell v hn hm => (by
        have h1 := congrArg RefE.mu (ho n r hn)
        simp only at h1; rw [h1] at hm; cases hm),
      fun n r c cell v hn hm => (by
        have h1 := congrArg RefE.mu (ho n r hn)
        simp only at h1; rw [h1] at hm; cases hm),
      hfree, hfin, (hU.facts hr).1, (hU.facts hr).2.1,
      (hU.facts hr).2.2, hcov, hsu, hpres⟩
    · intro l ep u wr hv' ht hl
      obtain ⟨hne, hout⟩ := hlv n r hn hl
      have := hx hne n r c cell v hn hce hcell hv
      rw [hv', ht] at this
      obtain ⟨c', hl', -⟩ := extR_loc this
      exact .inr (.inl ⟨hout, c', hl'⟩)
    · obtain ⟨y, hy⟩ := Ctx.ent_mem hn
      rcases hE _ hy with h | ⟨t', h⟩
      · simp only at h
        cases e <;> simp_all [Entry.ty?, Entry.noRef]
      · simp only at h; exact ⟨_, h⟩
    · obtain ⟨b, hb, her⟩ := real_ent hr hn
      rw [hce] at hb; cases hb
      have key : ∀ {o : Bool} {t' : Ty}, CellReal p σ c t' o → o = true →
          ∃ cell, σ.cells[c]? = some cell ∧ cell.val.isSome = true := fun hcr hot => by
        obtain ⟨cell, h1, -, h3, -⟩ := hcr; exact ⟨cell, h1, h3 hot⟩
      cases e with
      | loc t0 o =>
        simp only [Entry.ty?, Option.some.injEq] at ht; subst ht
        cases o
        · obtain ⟨y, hy⟩ := Ctx.ent_mem hn
          rw [hco y t0 hy] at hcp; cases hcp
        · exact key her rfl
      | held t0 => exact key her rfl
      | ref r => exact key her.2 rfl
      | _ => simp [Entry.ty?] at ht
    · have hxv := hx (hlv n r hn hl).1 n r c cell v hn hce hcell hv
      obtain ⟨u, hu⟩ := hrefTy n r hn
      rw [hu] at hxv
      have hfz : FrozenOK σ v := frozenOK_of_extR hxv
      refine ⟨fun i f ep _ hv' _ => ?_, fun c' x j ep _ hv' => ?_,
        FVarOK.of_not fun i f x j ep _ hv' => ?_, fun l ep hv' => ?_, hfz,
        fun l ep wr hv' => by
          rw [hv'] at hxv; exact InstsRoot.of_nil (extR_inst hxv) l ep wr rfl, ?_⟩
      · rw [hv'] at hxv; simp [ExtR] at hxv
      · rw [hv'] at hxv
        obtain ⟨-, -, -, -, -, -, v', hh, -⟩ := hxv
        exact variant_of_locHolds hh
      · rw [hv'] at hxv; simp [ExtR] at hxv
      · intro i f hr'
        rw [hv'] at hxv
        obtain ⟨c', hl', -⟩ := extR_loc hxv
        rw [Loc.root_of_cases hl'] at hr'; cases hr'
      · intro l ep i f hv' hr'
        rw [hv'] at hxv
        obtain ⟨c', hl', -⟩ := extR_loc hxv
        rw [Loc.root_of_cases hl'] at hr'; cases hr'
  exact RealW.mk' hr hc fun n r c cell v hn hce hcell hv l ep u _ _ _ hl =>
    .inr (.inl ⟨(hlv n r hn hl).2, hx (hlv n r hn hl).1 n r c cell v hn hce hcell hv⟩)

theorem bindLoop_snoc (q : Param) (v : Value) : ∀ (l : List (Param × Value)) (n : Nat) (env : Env)
    (cs : List Nat), bindLoop (l ++ [(q, v)]) n env cs =
      ((q.name, .cell (n + l.length)) :: (bindLoop l n env cs).1,
        (bindLoop l n env cs).2 ++ [n + l.length])
  | [], n, env, cs => by simp [bindLoop]
  | (q', v') :: l, n, env, cs => by
    simp only [List.cons_append, bindLoop, bindLoop_snoc q v l (n + 1), List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1 l.length]

/-- The parameters' cells bind the levels above the environment's, in the parameters' order. -/
theorem bindLoop_reverse : ∀ (l : List (Param × Value)) (n : Nat) (env : Env) (cs : List Nat),
    (bindLoop l n env cs).1.reverse =
      env.reverse ++ l.mapIdx fun i qv => (qv.1.name, Bind.cell (n + i))
  | [], _, _, _ => by simp [bindLoop]
  | (q, v) :: l, n, env, cs => by
    simp only [bindLoop, bindLoop_reverse l (n + 1), List.reverse_cons, List.mapIdx_cons,
      List.append_assoc, List.singleton_append, Nat.add_zero]
    congr 2
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx]
    congr 2
    omega

/-- A borrow parameter's entry and the cell its level binds in the callee are the same
parameter's (5c-res-b: several borrow parameters). -/
theorem param_at {ps : List Param} {vs : List Value} {X : Ctx} {cenv : Env} {L : Nat} {o : Node}
    (hc : ∀ y c, (y, Bind.cell c) ∉ cenv) (hl : X.length = cenv.length) {n c : Nat} {rr : RefE}
    (hn : (paramsCtx ps o ++ X).ent n = some (.ref rr))
    (hce : envAt (bindLoop (ps.zip vs) L cenv []).1 n = some (.cell c)) :
    ∃ j q, ps[j]? = some q ∧ c = L + j ∧ rr = ⟨q.ty, [o], false, false⟩ ∧
      isRefTy q.ty = true := by
  unfold envAt at hce
  rw [bindLoop_reverse] at hce
  unfold Ctx.ent at hn
  rw [List.reverse_append] at hn
  have hpr : (paramsCtx ps o).reverse = ps.map fun q => (q.name, paramE q.ty o) := by
    simp [paramsCtx]
  rw [hpr] at hn
  by_cases hlt : n < cenv.length
  · rw [List.getElem?_append_left (by simpa using hlt)] at hce
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hce
    have := List.mem_of_getElem? hx
    rw [List.mem_reverse] at this
    obtain ⟨y, b⟩ := x
    simp only at hxe; subst hxe
    exact absurd this (hc y c)
  · rw [List.getElem?_append_right (by simp; omega)] at hce
    rw [List.getElem?_append_right (by simp; omega)] at hn
    simp only [List.length_reverse] at hce hn
    rw [hl] at hn
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hce
    rw [List.getElem?_mapIdx] at hx
    obtain ⟨⟨q, v⟩, hqv, hx'⟩ := Option.map_eq_some_iff.mp hx
    subst hx'
    simp only [Bind.cell.injEq] at hxe
    obtain ⟨hq, -⟩ := List.getElem?_zip_eq_some.mp hqv
    rw [List.getElem?_map, hq] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    refine ⟨n - cenv.length, q, hq, hxe.symm, ?_⟩
    unfold paramE at hn
    split at hn
    · rename_i hr; cases hn; exact ⟨rfl, hr⟩
    · cases hn

/-! ### A clause's entry context with borrow parameters (5c-op-a) -/

/-- What a clause's borrow parameters point into as `check₂` binds them (`clauseCtxW`): the
perform site's frame, or, for a `raise` clause, which runs after the unwind, nothing. -/
def clauseOrigin (cl : Clause) : Node := if cl.kind == .raise then .stale else .frame

theorem clauseOrigin_cases (cl : Clause) :
    (cl.kind ≠ .raise ∧ clauseOrigin cl = .frame) ∨ (cl.kind = .raise ∧ clauseOrigin cl = .stale) := by
  unfold clauseOrigin
  cases h : cl.kind <;> simp <;> rfl

theorem paramsCtx_asCap (ps : List Param) (o : Node) : Ctx.asCap (paramsCtx ps o) = paramsCtx ps o := by
  unfold Ctx.asCap paramsCtx
  rw [List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply]
  rcases paramE_cases q.ty o with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl

private theorem clauseBase_asCap {h : HandlerDecl} {sigs : List Sig} {cl : Clause} :
    Ctx.asCap (paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
      ("self", selfE p h false) ::
        capsCtxW p (((findCert C h.name sigs).map (·.loans)).getD [])
          (((findCert C h.name sigs).map (·.modes)).getD []) h.caps sigs) =
      paramsCtx cl.params (clauseOrigin cl) ++ ("self", selfE p h false) :: capsCtx h.caps sigs := by
  rw [Ctx.asCap_append, Ctx.asCap_cons, capsCtxW_asCap, paramsCtx_asCap, selfE_asCap]
  rfl

/-- A clause's context as `check₂` binds it (one that does not suspend), its capability instances
as capabilities: borrow parameters into `clauseOrigin cl` (5c-op-a). -/
theorem clauseCtxW_asCapP {h : HandlerDecl} {sigs : List Sig} {cl : Clause}
    (hns : kindS cl.kind = false) :
    Ctx.asCap (clauseCtxW p C h sigs cl) =
      paramsCtx cl.params (clauseOrigin cl) ++ ("self", selfE p h false) :: capsCtx h.caps sigs := by
  unfold clauseCtxW
  simp only
  cases cl.cont with
  | none => exact clauseBase_asCap
  | some k =>
    cases findOp p h.effect cl.op with
    | none => exact clauseBase_asCap
    | some od => simp only [hns, Bool.false_eq_true, ite_false]; exact clauseBase_asCap

/-- A suspending clause's context as `check₂` binds it: its `cont` binder on top (5c-op-a). -/
theorem clauseCtxW_asCapP_s {h : HandlerDecl} {sigs : List Sig} {cl : Clause} {kn : String}
    {od : OpDecl} (hcont : cl.cont = some kn) (hfo : findOp p h.effect cl.op = some od)
    (hks : kindS cl.kind = true) :
    Ctx.asCap (clauseCtxW p C h sigs cl) = (kn, .loc (.cont od.ret cl.kind) true) ::
      (paramsCtx cl.params (clauseOrigin cl) ++ ("self", selfE p h false) :: capsCtx h.caps sigs) := by
  unfold clauseCtxW
  simp only [hcont, hfo, hks, ite_true]
  rw [Ctx.asCap_cons, clauseBase_asCap]
  rfl

theorem Ctx.capSig_cons_congr {Γ Γ' : Ctx} (ye : String × Entry) {x : String}
    (h : Ctx.capSig Γ x = Ctx.capSig Γ' x) : Ctx.capSig (ye :: Γ) x = Ctx.capSig (ye :: Γ') x := by
  obtain ⟨y, e⟩ := ye
  unfold Ctx.capSig at h ⊢
  by_cases hy : (y == x) = true
  · simp only [Ctx.find, hy, ite_true]
  · simp only [Ctx.find, hy, Bool.false_eq_true, ite_false]; exact h

/-- A clause's capability signatures as `check₂` binds it are `clauseCtx`'s (W₂'s binding). -/
theorem clauseCtxW_capSig {h : HandlerDecl} {sigs : List Sig} {cl : Clause} (x : String) :
    Ctx.capSig (clauseCtxW p C h sigs cl) x = Ctx.capSig (clauseCtx p h sigs cl) x := by
  have hbase : Ctx.capSig (paramsCtx cl.params (clauseOrigin cl) ++ ("self", selfE p h false) ::
      capsCtx h.caps sigs) x = Ctx.capSig (cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
        ("self", Entry.other) :: capsCtx h.caps sigs) x := by
    rw [show paramsCtx cl.params (clauseOrigin cl) =
      cl.params.reverse.map (fun q => (q.name, paramE q.ty (clauseOrigin cl))) from rfl,
      capSig_paramsE, ← Ctx.capSig_unSelf, Ctx.unSelf_append, Ctx.unSelf_cons, selfE_unSelf,
      Ctx.unSelf_old (plain_caps _ _).2, Ctx.unSelf_old (fun y hy => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy; rfl)]
  rw [← Ctx.capSig_asCap]
  cases hks : kindS cl.kind
  · rw [clauseCtxW_asCapP hks, hbase, clauseCtx_of_kindS hks]
  · unfold clauseCtx
    cases hc : cl.cont with
    | none =>
      unfold clauseCtxW
      simp only [hc]
      rw [clauseBase_asCap, hbase]
    | some kn =>
      cases hfo : findOp p h.effect cl.op with
      | none =>
        unfold clauseCtxW
        simp only [hc, hfo]
        rw [clauseBase_asCap, hbase]
      | some od =>
        rw [clauseCtxW_asCapP_s hc hfo hks]
        simp only [hks, ite_true]
        exact Ctx.capSig_cons_congr _ hbase

/-- A clause's context binds no `finally`'s `self` (5c-op-a: whatever its parameters). -/
theorem selfOK_clauseP {h : HandlerDecl} {sigs : List Sig} {cl : Clause} {b : Bool → Bool} :
    SelfOK p (clauseCtxW p C h sigs cl) b := by
  refine selfOK_asCap ?_
  have hbase : ∀ x ∈ paramsCtx cl.params (clauseOrigin cl) ++ ("self", selfE p h false) ::
      capsCtx h.caps sigs, ∀ hn fs, x.2 ≠ .selfS hn (some fs) := by
    intro x hx hn fs he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
      rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1] at he <;>
        cases he
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact selfE_clause_noFin h hn fs he
      · simp only [capsCtx, List.mem_map] at hx
        obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he
  cases hks : kindS cl.kind
  · rw [clauseCtxW_asCapP hks]; exact selfOK_noFin hbase
  · cases hc : cl.cont with
    | none =>
      unfold clauseCtxW; simp only [hc]; rw [clauseBase_asCap]; exact selfOK_noFin hbase
    | some kn =>
      cases hfo : findOp p h.effect cl.op with
      | none =>
        unfold clauseCtxW; simp only [hc, hfo]; rw [clauseBase_asCap]; exact selfOK_noFin hbase
      | some od =>
        rw [clauseCtxW_asCapP_s hc hfo hks]
        refine selfOK_noFin fun x hx hn fs he => ?_
        rcases List.mem_cons.mp hx with rfl | hx
        · cases he
        · exact hbase x hx hn fs he

/-- A unit's entry context as its capabilities whose borrow locals point into `o`: realized with
origins (`RealW.of_outer` through `Ctx.asCap`, as `RealW.of_noRefAsCap`). -/
theorem RealW.of_outerAsCap {σ : Store} {Γ : Ctx} {env : Env} {w : Nat} {o : Node}
    (hoo : o = .ext ∨ o = .frame ∨ o = .stale) (hr : Real p C σ (Ctx.asCap Γ) env)
    (hE : ∀ x ∈ Ctx.asCap Γ, Entry.noRef x.2 = true ∨ ∃ t, x.2 = .ref ⟨t, [o], false, false⟩)
    (hco : Ctx.CopyOwned p (Ctx.asCap Γ)) (hfree : SelfFree σ (Ctx.asCap Γ) env)
    (hfin : FinReach p σ Γ env) (hU : UnitCaps p Γ) (hcov : Cover p σ Γ env) (hsu : Ctx.SelfU Γ)
    (hpres : PresEnv p σ Γ env)
    (hx : o ≠ .stale → ∀ n r c cell v, (Ctx.asCap Γ).ent n = some (.ref r) →
      envAt env n = some (.cell c) → σ.cells[c]? = some cell → cell.val = some v →
      ExtOK p σ w r.ty v) :
    RealW p C σ Γ env w := by
  refine RealW.of_outer hoo (real_asCap.mp hr) (fun x hx => ?_)
    (fun y t hm => hco y t (by
      simpa [Ctx.asCap, Entry.asCap] using
        List.mem_map_of_mem (f := fun ye : String × Entry => (ye.1, Entry.asCap ye.2)) hm))
    (fun m hn i he hb => hfree m hn i (by rw [Ctx.ent_asCap, he]; rfl) hb) hfin hU hcov hsu hpres
    (fun hne n r c cell v hn hce hc hv =>
      hx hne n r c cell v (by rw [Ctx.ent_asCap, hn]; rfl) hce hc hv)
  obtain ⟨y, e⟩ := x
  rcases hE _ (Ctx.mem_asCap hx) with h | ⟨t, h⟩
  · left; revert h; cases e <;> simp [Entry.asCap, Entry.noRef]
  · right; refine ⟨t, ?_⟩; revert h; cases e <;> simp [Entry.asCap]

/-- What every transition proof establishes of the state it reaches. -/
abbrev Post (p : Program) (C : Cert) : Mode → State → Prop := fun m s' => WfState p C { s' with mode := m }

/-- A read's access note (`naNote _ _ _ false`) keeps what a transition establishes. -/
theorem post_naNote_read {m : Mode} {s : State} {l : Loc} {via : Nat} (h : Post p C m s) :
    Post p C m (naNote s l via false) := by
  have hc : ({ naNote s l via false with mode := m } : State) = naNote { s with mode := m } l via false := by
    unfold naNote; split <;> rfl
  show WfState p C { naNote s l via false with mode := m }
  rw [hc]; exact wfState_naNote_read h

/-- `post_naNote_read` with a fresh copy appended to the objects. -/
theorem post_naNote_read_objs {m : Mode} {s : State} {l : Loc} {via : Nat} {objs : List Obj}
    (h : Post p C m { s with objs }) : Post p C m { naNote s l via false with objs } := by
  have hc : ({ naNote s l via false with objs } : State) = naNote { s with objs } l via false := by
    unfold naNote; split <;> rfl
  rw [hc]; exact post_naNote_read h

/-- The store a clause entered from `s0` runs in: its parameters' cells, and its instance having
counted the entry (holding the loan if exclusive, `ex`). -/
def clauseStore (s0 : State) (g : Ghost) (i : Nat) (ex : Bool)
    (l : List (Param × Value)) : Store :=
  ⟨s0.cells ++ newCells l, s0.objs, upd s0.insts i (enterInst ex), g, s0.conts, s0.writes, s0.acts,
    s0.parent, s0.writeVia⟩

/-- A clause's parameters, of their types, hold no continuation. -/
theorem newCells_noCont {σ : Store} {ps : List Param} {vs : List Value}
    (hvs : ∀ (j : Nat) v, vs[j]? = some v → ∃ tj, (ps.map (·.ty))[j]? = some tj ∧ VTy p σ v tj) :
    ∀ cell ∈ newCells (ps.zip vs), ∀ k, cell.val ≠ some (.cont k) := by
  intro cell hc k hv
  simp only [newCells, List.mem_map] at hc
  obtain ⟨⟨q, v⟩, hqv, rfl⟩ := hc
  obtain ⟨j, -, hj⟩ := mem_zip_idx hqv
  obtain ⟨tj, -, htj⟩ := hvs j v hj
  exact vty_ne_cont htj k (by simpa using hv)

theorem clauseStore_agree {s0 : State} {i : Nat} {ex : Bool} {l : List (Param × Value)}
    (hnew : ∀ cell ∈ newCells l, ∀ k, cell.val ≠ some (.cont k)) :
    StoreAgree (· < s0.cells.length) (s0.store g) (clauseStore s0 g i ex l) :=
  (storeAgree_append (newCells l) s0.objs s0.insts g s0.conts (fun c hc => hc) hnew).trans
    (storeAgree_insts rfl rfl (instsLe_upd (σ := ⟨s0.cells ++ newCells l, s0.objs, s0.insts, g,
      s0.conts, s0.writes, s0.acts, s0.parent, s0.writeVia⟩) (σ' := clauseStore s0 g i ex l)
      (f := enterInst ex) (fun _ => rfl) rfl
      rfl) rfl)

/-- Entering a clause of instance `i` changes `i`'s state only (its clause-entry count; its
fields, of their declared types, are kept). -/
theorem clauseStore_agreeE {s0 : State} {i : Nat} {ex : Bool} {l : List (Param × Value)}
    (hnew : ∀ cell ∈ newCells l, ∀ k, cell.val ≠ some (.cont k))
    (hft : ∀ inst, s0.insts[i]? = some inst → FieldsTy p (clauseStore s0 g i ex l) inst) :
    StoreAgreeE p (· < s0.cells.length) (· = i) (s0.store g) (clauseStore s0 g i ex l) :=
  ⟨clauseStore_agree hnew, InstsAgreeE.upd rfl fun inst hi => hft inst hi⟩

/-- A clause's entry that also records the clause's hops `H` at its watermark (5c-op-a): agreement
on cells `S` below the watermark, where `S` covering every cell below it means the hops were
there (a perform site without cells of its own hands no hop). -/
theorem clauseStore_agreeH {s0 : State} {i : Nat} {ex : Bool} {l : List (Param × Value)}
    {H : Loc → Ty → Prop} {S : Nat → Prop}
    (hnew : ∀ cell ∈ newCells l, ∀ k, cell.val ≠ some (.cont k))
    (hS : ∀ c, S c → c < s0.cells.length)
    (hR : (∀ c, c < s0.cells.length → S c) → ∀ c u, H c u → g.hops s0.cells.length c u) :
    StoreAgree S (s0.store g) (clauseStore s0 (g.setHops s0.cells.length H) i ex l) :=
  ((clauseStore_agree hnew).weaken hS).setHops s0.cells.length H fun hx =>
    ⟨hR hx, fun hl => absurd hl (Nat.lt_irrefl _)⟩

/-- `clauseStore_agreeE` for a clause store that records hops (5c-op-a). -/
theorem clauseStore_agreeEH {s0 : State} {i : Nat} {ex : Bool} {l : List (Param × Value)}
    {H : Loc → Ty → Prop} {S : Nat → Prop}
    (h : StoreAgree S (s0.store g) (clauseStore s0 (g.setHops s0.cells.length H) i ex l))
    (hft : ∀ inst, s0.insts[i]? = some inst →
      FieldsTy p (clauseStore s0 (g.setHops s0.cells.length H) i ex l) inst) :
    StoreAgreeE p S (· = i) (s0.store g) (clauseStore s0 (g.setHops s0.cells.length H) i ex l) :=
  ⟨h, InstsAgreeE.upd rfl fun inst hi => hft inst hi⟩

/-- `FieldInv`'s instance `i` holds field values of their types in the store a clause entry
leaves (`ss`: a state with `s0`'s store, whose stack may differ). -/
theorem clauseStore_fieldsTy {s0 ss : State} (hp : ss.prog = p) (hf : FieldInv ss)
    (hi : ss.insts = s0.insts) (ho : ss.objs = s0.objs) (hc : ss.cells = s0.cells) {i : Nat}
    {ex : Bool} {l : List (Param × Value)} :
    ∀ inst, s0.insts[i]? = some inst → FieldsTy p (clauseStore s0 g i ex l) inst := by
  intro inst hx
  have h := fieldsTy_of_fieldInv (x := i) hf (ObjsLe.of_objs (σ := ss.store Ghost.none)
    (σ' := clauseStore s0 g i ex l) (by simp [clauseStore, State.store, ho])
    (by simp [clauseStore, State.store, hc]) (by simp [clauseStore, State.store, length_upd, hi]))
    (by rw [hi]; exact hx)
  rw [hp] at h
  exact h

/-- Entering a clause keeps every instance's activity and fields. -/
theorem clauseStore_keep {g' : Ghost} (s0 : State) (i : Nat) (ex : Bool) (l : List (Param × Value))
    (j : Nat) : InstKeep p (s0.store g) (clauseStore s0 g' i ex l) j :=
  InstKeep.of_upd (i := i) (f := enterInst ex) rfl (fun _ => ⟨rfl, rfl⟩) j

theorem clauseStore_insts_length (s0 : State) (i : Nat) (ex : Bool) (l : List (Param × Value)) :
    (clauseStore s0 g i ex l).insts.length = s0.insts.length :=
  length_upd _ _ _

/-- A handler capability's name means, in the clause's context and its environment, the
signature and the instance at the same index. -/
theorem instEnv_cap {i : Nat} {h : HandlerDecl} {caps : List Nat} {sigs : List Sig}
    (hsl : sigs.length = h.caps.length) (hcl : caps.length = h.caps.length) {n : String} {s : Sig}
    {c : Nat} (hf : Ctx.find (("self", Entry.other) :: capsCtx h.caps sigs) n = some (.cap s))
    (hl : lookup (instEnv i h caps) n = some (.cap c)) :
    ∃ j : Nat, sigs[j]? = some s ∧ caps[j]? = some c := by
  have hns : n ≠ "self" := by intro h; subst h; simp [Ctx.find] at hf
  have hf' : Ctx.find (capsCtx h.caps sigs) n = some (.cap s) := by
    have : ("self" == n) = false := by simpa using Ne.symm hns
    simpa [Ctx.find, this] using hf
  unfold instEnv at hl
  obtain ⟨j, q, -, -, hs, hc⟩ := capsCtx_find_lookup hsl hcl hf' (lookup_cons_ne hl (by simp)).2
  exact ⟨j, hs, hc⟩

/-- A clause's capabilities find their delimiters below where its instance's do. -/
theorem susOK_clause {σ : Store} {k : List Frame} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hg : σ.pairs i = some ce) (hsl : ce.sigs.length = h.caps.length)
    (hcl : caps.length = h.caps.length) (hb : InBodyH σ k i) {Γp : Ctx}
    (hP : ∀ x ∈ Γp, x.2 = .other ∨ ∃ t o, x.2 = .loc t o) (l : List (Param × Value)) (n0 : Nat) :
    SusOK σ (Γp ++ ("self", Entry.other) :: capsCtx h.caps ce.sigs)
      (bindLoop l n0 (instEnv i h caps) []).1 k := by
  intro x c s hl hf
  rcases lookup_bindLoop _ _ _ _ hl with ⟨c', hc⟩ | hl'
  · cases hc
  have hold : Ctx.Old (Γp ++ ("self", Entry.other) :: capsCtx h.caps ce.sigs) :=
    Ctx.Old.append (fun y hy => by rcases hP y hy with h | ⟨t, o, h⟩ <;> simp [h, Entry.old])
      (Ctx.Old.cons rfl (plain_caps _ _).2)
  obtain ⟨j, hs, hc⟩ := instEnv_cap hsl hcl (find_append_cap hP (Ctx.find_cap_of_capSig hold hf)) hl'
  cases hb with
  | mk _ h1 h2 =>
    exact ⟨h1 inst h caps ce j c s hi hk hg hs hc, h2 inst h caps c hi hk (List.mem_of_getElem? hc)⟩

/-- `finally`'s own capability is at a signature without suspending ops. -/
theorem finSig_noSusp {h : HandlerDecl} {op : String} {kd : Kind} {cl : Clause}
    (hl : (finSig p h).kinds.lookup op = some kd) (hf : h.clauses.find? (·.op == op) = some cl) :
    kindS cl.kind = false := by
  have hm := lookup_mem hl
  simp only [finSig, handlerSig, List.mem_filter, List.mem_map, Bool.not_eq_true'] at hm
  obtain ⟨⟨od, -, he⟩, hk⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [hf] at hk
  simpa using hk

/-- `finally`'s capabilities find their delimiters below where its instance's do; its own
capability has no suspending op. -/
theorem susOK_fin {σ : Store} {k : List Frame} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hg : σ.pairs i = some ce) (hsl : ce.sigs.length = h.caps.length)
    (hcl : caps.length = h.caps.length) (hb : InBodyH σ k i) :
    SusOK σ (finCtx p h ce.sigs) (finEnv i h caps) k := by
  intro x c s hl hf
  replace hf := Ctx.find_cap_of_capSig (plain_finCtx (p := p) h ce.sigs).2 hf
  have hcase : (h.finallyCap = some x ∧ c = i ∧ s = finSig p h) ∨
      (lookup (instEnv i h caps) x = some (.cap c) ∧
        Ctx.find (("self", Entry.other) :: capsCtx h.caps ce.sigs) x = some (.cap s)) := by
    cases hfc : h.finallyCap with
    | none => exact .inr ⟨by simpa [finEnv, hfc] using hl, by simpa [finCtx, hfc] using hf⟩
    | some fc =>
      by_cases hx : fc = x
      · subst hx
        simp [finEnv, hfc, lookup] at hl
        simp [finCtx, hfc, Ctx.find] at hf
        exact .inl ⟨rfl, hl.symm, hf.symm⟩
      · have hb : (fc == x) = false := by simpa using hx
        exact .inr ⟨by simpa [finEnv, hfc, lookup, hb] using hl,
          by simpa [finCtx, hfc, Ctx.find, hb] using hf⟩
  cases hb with
  | mk hex h1 h2 =>
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨hl', hf'⟩
    · refine ⟨.mk hex fun op kd hkd hs => ?_, .mk hex h1 h2⟩
      obtain ⟨inst', h', caps', cl, e1, e2, e3, e4⟩ := hs
      rw [hi] at e1; cases e1; rw [hk] at e2; cases e2
      rw [finSig_noSusp hkd e3] at e4; cases e4
    · obtain ⟨j, hs, hc⟩ := instEnv_cap hsl hcl hf' hl'
      exact ⟨h1 inst h caps ce j c s hi hk hg hs hc, h2 inst h caps c hi hk (List.mem_of_getElem? hc)⟩

/-- A `with` body's instance is active: its `withOuter` is below its `withBody`. -/
theorem ScopeInv.active_withBody {s : State} {i : Nat} {k : List Frame} {inst : Inst}
    (h : ScopeInv s) (hk : s.k = .withBody i :: k) (hi : s.insts[i]? = some inst) :
    inst.active = true := by
  obtain ⟨L, hE, hV, -⟩ := h
  rw [hk] at hE
  obtain ⟨Lb, rfl, -⟩ := expand_cons_plain hE
    (plainF_of (.inr (by simp [liveFree])) (fun _ _ _ h => nomatch h))
  have hmem : Frame.withOuter i ∈ Lb := hV.ambient.stack.2.1
  obtain ⟨inst', h1, h2⟩ := hV.ambient.active i (.inr (.inl (List.mem_cons_of_mem _ hmem)))
  change s.insts[i]? = some inst' at h1
  rw [hi] at h1; cases h1; exact h2

/-- A `with` body's instance has every field: its `withOuter` is below its `withBody`. -/
theorem ScopeInv.fields_withBody {s : State} {i : Nat} {k : List Frame} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hsc : ScopeInv s) (hk : s.k = .withBody i :: k)
    (hi : s.insts[i]? = some inst) (hkd : inst.kind = .user h caps) :
    ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v := by
  obtain ⟨L, hE, hV, -⟩ := hsc
  rw [hk] at hE
  obtain ⟨Lb, rfl, -⟩ := expand_cons_plain hE
    (plainF_of (.inr (by simp [liveFree])) (fun _ _ _ h => nomatch h))
  have hmem : Frame.withOuter i ∈ Lb := hV.ambient.stack.2.1
  have hfi := hV.fields i inst hi
  simp only [hkd] at hfi
  exact hfi.2.2.2.2.1 (List.mem_cons_of_mem _ hmem)

/-- An instance whose `withOuter` is on the stack is active. -/
theorem ScopeInv.active_withOuter {s : State} {i : Nat} {inst : Inst} (h : ScopeInv s)
    (hm : Frame.withOuter i ∈ s.k) (hi : s.insts[i]? = some inst) : inst.active = true := by
  obtain ⟨L, hE, hV, -⟩ := h
  obtain ⟨inst', h1, h2⟩ := hV.ambient.active i (.inr (.inl (expand_withOuter hE hm)))
  change s.insts[i]? = some inst' at h1
  rw [hi] at h1; cases h1; exact h2

/-- `finally`'s `self`, as its `withOuter` leaves: the instance is active with every field
(`FieldInv`), so `finally` owns its non-copy ones (`selfE p h true`). -/
theorem entryReal_finSelf {s : State} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    (hck : check₂ p C = true) (hfr : Frag p) (hsc : ScopeInv s)
    (hm : Frame.withOuter i ∈ s.k) (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hfb : h.finBody.isSome = true) :
    EntryReal p C (s.store g) (selfE p h true) (.selfInst i) := by
  have hfi := hsc.fields i inst hi
  rw [hk] at hfi
  obtain ⟨hnames, -, -, -, hall, -⟩ := hfi
  exact entryReal_selfE_fin hi hk hf (hsc.active_withOuter hm hi) hnames (hall hm)
    (fun q _ hc => md_of_copyTy hck hfr hc) hfb

/-- A clause's entry environment binds its handler's capabilities at the levels below its `self`. -/
theorem envAt_clauseEnv_cap {l : List (Param × Value)} {n i : Nat} {h : HandlerDecl}
    {caps : List Nat} (hl : caps.length = h.caps.length) {m : Nat} (hm : m < caps.length) :
    envAt (bindLoop l n (instEnv i h caps) []).1 m = some (.cap caps[m]) := by
  unfold envAt
  rw [bindLoop_reverse]
  simp only [instEnv, capEnv_foldl, List.append_nil, List.reverse_cons, List.reverse_reverse,
    List.append_assoc]
  rw [List.getElem?_append_left (by simp [hl]; omega)]
  simp [List.getElem?_map, List.getElem?_zip_eq_some, hm, hl ▸ hm]

/-- A clause's entry environment binds its `self` at the level of its handler's capability count. -/
theorem envAt_clauseEnv_self {l : List (Param × Value)} {n i : Nat} {h : HandlerDecl}
    {caps : List Nat} (hl : caps.length = h.caps.length) :
    envAt (bindLoop l n (instEnv i h caps) []).1 h.caps.length = some (.selfInst i) := by
  unfold envAt
  rw [bindLoop_reverse]
  simp only [instEnv, capEnv_foldl, List.append_nil, List.reverse_cons, List.reverse_reverse,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp [hl])]
  simp [hl]

/-- A clause's entry environment binds its handler's capabilities below its `self`, cells above. -/
theorem envAt_clauseEnv_cases {l : List (Param × Value)} {n i : Nat} {h : HandlerDecl}
    {caps : List Nat} (hl : caps.length = h.caps.length) {m : Nat} {b : Bind}
    (hb : envAt (bindLoop l n (instEnv i h caps) []).1 m = some b) :
    (∃ c, caps[m]? = some c ∧ b = .cap c) ∨ (m = h.caps.length ∧ b = .selfInst i) ∨
      ∃ c, b = .cell c := by
  by_cases hm : m < caps.length
  · rw [envAt_clauseEnv_cap hl hm] at hb; cases hb
    exact .inl ⟨_, List.getElem?_eq_getElem hm, rfl⟩
  by_cases hk : m = h.caps.length
  · subst hk; rw [envAt_clauseEnv_self hl] at hb; cases hb; exact .inr (.inl ⟨rfl, rfl⟩)
  refine .inr (.inr ?_)
  unfold envAt at hb
  rw [bindLoop_reverse] at hb
  simp only [instEnv, capEnv_foldl, List.append_nil, List.reverse_cons, List.reverse_reverse,
    List.append_assoc] at hb
  rw [List.getElem?_append_right (by simp [hl]; omega)] at hb
  rw [List.getElem?_append_right (by simp; omega)] at hb
  simp only [List.getElem?_mapIdx, Option.map_map] at hb
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨_, rfl⟩

/-- A function's entry environment binds its capability arguments below its parameters' cells. -/
theorem envAt_fnEnv_cases {l : List (Param × Value)} {n : Nat} {cps : List CapParam}
    {ids : List Nat} (hl : ids.length = cps.length) {m : Nat} {b : Bind}
    (hb : envAt (bindLoop l n ((cps.zip ids).foldl (fun e (q, c) => (q.name, Bind.cap c) :: e) [])
      []).1 m = some b) :
    (∃ c, ids[m]? = some c ∧ b = .cap c) ∨ ∃ c, b = .cell c := by
  unfold envAt at hb
  rw [bindLoop_reverse, capEnv_foldl] at hb
  simp only [List.append_nil, List.reverse_reverse] at hb
  by_cases hm : m < ids.length
  · rw [List.getElem?_append_left (by simp [hl]; omega)] at hb
    simp only [List.getElem?_map, Option.map_map, Function.comp_def, Option.map_eq_some_iff] at hb
    obtain ⟨⟨q, c⟩, hz, rfl⟩ := hb
    exact .inl ⟨c, (List.getElem?_zip_eq_some.mp hz).2, rfl⟩
  · rw [List.getElem?_append_right (by simp [hl]; omega)] at hb
    simp only [List.getElem?_mapIdx, Option.map_map, Function.comp_def,
      Option.map_eq_some_iff] at hb
    obtain ⟨x, -, rfl⟩ := hb
    exact .inr ⟨_, rfl⟩

/-- In a program with handler state, capability parameter `m` is bound at level `m` at its
`capWE` entry. -/
theorem capsCtxW_ent (hst : stateful p = true) {L : List (Nat × Nat)} {M : List Bool}
    {cps : List CapParam} {sigs : List Sig} {m : Nat} (hm : m < (cps.zip sigs).length) :
    ∃ s, (capsCtxW p L M cps sigs).ent m = some (capWE L M s m) := by
  refine ⟨(cps.zip sigs)[m].2, ?_⟩
  unfold Ctx.ent capsCtxW
  simp [hst, List.getElem?_zipIdx, capWE]
  exact ⟨cps[m]'(by simp at hm; omega), by rw [List.getElem?_eq_getElem hm]; simp⟩

/-- A clause's entry cover: its capabilities are `capsCtxW`'s parameters, its `self` is newer
than them (`InstModes`, `InstLoans` of its instance; 5c-op-c-excl). -/
theorem cover_clauseEnv {σ : Store} {i : Nat} {h : HandlerDecl} {caps : List Nat} {ce : HCert}
    {l : List (Param × Value)} {n : Nat} {fin : Bool} (pend : Ctx)
    (hcl : caps.length = h.caps.length)
    (hsl : ce.sigs.length = h.caps.length) (hb : ∀ y ∈ caps, y < i)
    (hbnd : Ctx.InstBnd (pend ++ ("self", selfE p h fin) ::
      capsCtxW p ce.loans ce.modes h.caps ce.sigs))
    (hmo : InstModes p σ caps ce) (hlo : InstLoans p σ caps ce) :
    Cover p σ (pend ++ ("self", selfE p h fin) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs)
      (bindLoop l n (instEnv i h caps) []).1 := by
  cases hst : stateful p
  · exact Cover.of_stateless hbnd hst
  have hK : (capsCtxW p ce.loans ce.modes h.caps ce.sigs).length = h.caps.length := by
    rw [capsCtxW_length, List.length_zip, hsl, Nat.min_self]
  have hentC : ∀ m, m < h.caps.length → ∃ s,
      (pend ++ ("self", selfE p h fin) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs).ent m =
        some (capWE ce.loans ce.modes s m) := by
    intro m hm
    rw [← List.singleton_append, ← List.append_assoc, Ctx.ent_pend _ (by rw [hK]; exact hm)]
    exact capsCtxW_ent hst (by simp [hsl]; omega)
  have hentS : (pend ++ ("self", selfE p h fin) ::
      capsCtxW p ce.loans ce.modes h.caps ce.sigs).ent h.caps.length = some (selfE p h fin) := by
    rw [Ctx.ent_pend _ (by simp [hK]), Ctx.ent_cons, hK, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  refine Cover.of_capsW hbnd (fun m c hm => ?_) (fun m x hx => ?_) hmo.2 hlo
  · rcases envAt_clauseEnv_cases hcl hm with ⟨c', h1, h2⟩ | ⟨h0, h2⟩ | ⟨c', h2⟩ <;> cases h2
    exact ⟨h1, hentC m (hcl ▸ (List.getElem?_eq_some_iff.mp h1).1)⟩
  · rcases envInst_bind hx with h3 | h3 <;>
      rcases envAt_clauseEnv_cases hcl h3 with ⟨c', h1, h2⟩ | ⟨rfl, h2⟩ | ⟨c', h2⟩ <;> cases h2
    · exact .inl ⟨h1, hentC m (hcl ▸ (List.getElem?_eq_some_iff.mp h1).1)⟩
    · refine .inr ⟨?_, hb⟩
      unfold Ctx.param; rw [hentS]
      cases hf : h.fields.isEmpty <;> simp [selfE, hf]

/-- `finally`'s entry cover (decision 684): its handler's context is covered as a clause's (`InstModes`,
`InstLoans` of its instance), and its own capability, bound to the instance itself, enters every
level below (`Cover.finPush`). -/
theorem cover_finEnv {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    {ce : HCert} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hcl : caps.length = h.caps.length)
    (hsl : ce.sigs.length = h.caps.length) (hb : ∀ y ∈ caps, y < i)
    (hfc : findCert C h.name ce.sigs = some ce)
    (hmo : InstModes p σ caps ce) (hlo : InstLoans p σ caps ce) :
    Cover p σ (finCtxW p C h ce.sigs) (finEnv i h caps) := by
  cases hst : stateful p
  · exact Cover.of_stateless (finCtxW_instBnd h ce.sigs hsl) hst
  have hbnd : Ctx.InstBnd (("self", selfE p h true) ::
      capsCtxW p ce.loans ce.modes h.caps ce.sigs) :=
    Ctx.InstBnd.of_noReach fun x ie hx => by
      rcases List.mem_cons.mp hx with hx | hx
      · simp only [Prod.mk.injEq] at hx; exact absurd hx.2.symm selfE_inst
      · exact capsCtxW_inst hx
  have hbase : Cover p σ (("self", selfE p h true) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs)
      (instEnv i h caps) :=
    cover_clauseEnv (l := []) (n := 0) [] hcl hsl hb hbnd hmo hlo
  have hK : (capsCtxW p ce.loans ce.modes h.caps ce.sigs).length = h.caps.length := by
    rw [capsCtxW_length, List.length_zip, hsl, Nat.min_self]
  -- the instance's environment: `self` at level `h.caps.length`, its capabilities below
  have hcases : ∀ {m : Nat} {b : Bind}, envAt (instEnv i h caps) m = some b →
      (∃ c, caps[m]? = some c ∧ b = .cap c) ∨ (m = h.caps.length ∧ b = .selfInst i) :=
    fun {m b} hm => by
      rcases envAt_clauseEnv_cases (l := []) (n := 0) hcl hm with h1 | h1 | ⟨c, rfl⟩
      · exact .inl h1
      · exact .inr h1
      · obtain ⟨y, hy⟩ := envAt_mem hm
        rcases mem_instEnv hy with h2 | ⟨c', -, h2⟩ <;> cases h2
  have hcapl : ∀ a c, envAt (instEnv i h caps) a = some (.cap c) → c < i := fun a c ha => by
    rcases hcases ha with ⟨c', h1, h2⟩ | ⟨-, h2⟩ <;> cases h2
    exact hb c (List.mem_of_getElem? h1)
  have hentS : Ctx.ent (("self", selfE p h true) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs)
      h.caps.length = some (selfE p h true) := by
    rw [Ctx.ent_cons, hK, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  have hlenE : (instEnv i h caps).length = h.caps.length + 1 := by
    simp [instEnv, hcl]
  unfold finCtxW finEnv
  simp only [hfc, Option.map_some, Option.getD_some, hst, ↓reduceIte]
  cases hfin : h.finallyCap with
  | none => simpa using hbase
  | some cn =>
    simp only [Option.map_some, Option.toList_some, List.singleton_append]
    refine Cover.finPush (by rw [hlenE]; simp [hK]) hbase rfl (fun a => ?_)
      (fun inst' hd caps' h1 h2 => ?_) (fun m k hm => ?_) hcapl (fun m f u hm => ?_)
      (fun j hj => ?_)
    · simp only [List.mem_cons, List.mem_range, List.length_cons, hK]; omega
    · rw [hi] at h1; cases h1
      rw [hk] at h2; simp only [InstKind.user.injEq] at h2; obtain ⟨rfl, -⟩ := h2; rfl
    · rcases envInst_bind hm with h3 | h3 <;> rcases hcases h3 with ⟨c, h1, h2⟩ | ⟨-, h2⟩ <;>
        cases h2
      · exact Nat.le_of_lt (hb _ (List.mem_of_getElem? h1))
      · exact Nat.le_refl _
    · rcases envInst_bind hm with h3 | h3 <;> rcases hcases h3 with ⟨c, h1, h2⟩ | ⟨rfl, h2⟩ <;>
        cases h2
      · exact absurd (hb _ (List.mem_of_getElem? h1)) (Nat.lt_irrefl _)
      · refine ⟨by unfold Ctx.param; rw [hentS]; cases hf' : h.fields.isEmpty <;> simp [selfE, hf'],
          fun hfo hx => ?_⟩
        obtain ⟨inst1, hd1, caps1, q, e1, e2, e3, e4, -⟩ := hfo
        rw [hi] at e1; cases e1
        rw [hk] at e2; simp only [InstKind.user.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
        obtain ⟨inst2, hd2, caps2, x1, x2, x3⟩ := hx
        rw [hi] at x1; cases x1
        rw [hk] at x2; simp only [InstKind.user.injEq] at x2; obtain ⟨rfl, rfl⟩ := x2
        have hne : h.fields.isEmpty = false := by
          cases he : h.fields.isEmpty
          · rfl
          · rw [List.isEmpty_iff.mp he] at e4; cases e4
        unfold Ctx.excl; rw [hentS]; simp [selfE, hne, handlerShared, hf, x3]
    · cases hj with
      | refl => exact .inl rfl
      | cap h1 h2 h3 _ h5 =>
        rw [hi] at h1; cases h1
        rw [hk] at h2; simp only [InstKind.user.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨n', hn'⟩ := envCaps_envAt (caps_envCaps_instEnv hcl h3)
        exact .inr ⟨n', _, hn', h5⟩

/-- `finally`'s environment realizes `finCtxW`, as `certOk` checks `finally` (W₄), given its
`self` (`entryReal_selfE_fin`): its own capability, an instance, is realized as the capability at
`finSig`; the instance's modes and loans (decision 684: `FinCover`) give its entry cover. -/
theorem real_finEnvW {σ : Store} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} {w : Nat} (hi : σ.insts[i]? = some inst)
    (hk : inst.kind = .user h caps)
    (hf : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hl : caps.length = h.caps.length)
    (hs : ∀ (j : Nat) (s' : Sig) (c : Nat), ce.sigs[j]? = some s' → caps[j]? = some c →
      Serves p C σ s' c)
    (hsl : ce.sigs.length = h.caps.length) (hok : handlerOk p C h ce.sigs ce.wty ce.escs = true)
    (hg : σ.pairs i = some ce) (hfc : findCert C h.name ce.sigs = some ce)
    (he : EntryReal p C σ (selfE p h true) (.selfInst i))
    (hb : ∀ y ∈ caps, y < i) (hmo : InstModes p σ caps ce) (hlo : InstLoans p σ caps ce)
    (hP : FinGuard p → ∀ x, Enters σ i x → ClausePres p σ x) :
    RealW p C σ (finCtxW p C h ce.sigs) (finEnv i h caps) w := by
  have hrA : Real p C σ (Ctx.asCap (finCtxW p C h ce.sigs)) (finEnv i h caps) := by
    rw [finCtxW_asCapE]
    have hr := real_instEnvE (p := p) (C := C) (σ := σ) (i := i) hsl hl hs he
    unfold finEnv
    cases h.finallyCap with
    | none => simpa using hr
    | some c =>
      exact ⟨rfl, serves_handlerSub hi hk hf hce hceh hl hs hok hg hfc hmo
        hlo rfl (fun x hx => (List.mem_filter.mp hx).1), hr⟩
  obtain ⟨hF1, hF2, hF3⟩ := finCtxW_facts (real_asCap.mp hrA) hi hk hb hl hsl hg hfc
  refine RealW.of_noRefAsCap hrA ?_ (finCtxW_copyOwned h ce.sigs) ?_
    (finReach_finCtxW (List.mem_of_find?_eq_some hf) hb hsl hl) hF1 hF2 hF3
    (cover_finEnv hi hk hf hl hsl hb hfc hmo hlo) (selfU_finCtxW C h ce.sigs)
    (presEnv_of_inst hi hk hb (instEnvOf_finEnv i h caps) hP)
  · rw [finCtxW_asCapE]
    refine Ctx.NoRef.append ?_ (Ctx.NoRef.cons (selfE_noRef h true) (plain_caps _ _).1)
    cases h.finallyCap <;> intro x hx <;> simp_all [Entry.noRef]
  · refine SelfFree.of_noClause fun x hx hn he => ?_
    rw [finCtxW_asCapE] at hx
    rcases List.mem_append.mp hx with hx | hx
    · cases hfc : h.finallyCap with
      | none => simp [hfc] at hx
      | some c => simp [hfc] at hx; rw [hx] at he; cases he
    · rcases List.mem_cons.mp hx with rfl | hx
      · revert he; unfold selfE; split <;> simp
      · simp only [capsCtx, List.mem_map] at hx
        obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he

/-- A level `chk` leaves bound to no capability instance is no parameter. -/
theorem Ctx.GLe.param_false {Γ Δ : Ctx} (h : Ctx.GLe p Γ Δ) {n : Nat}
    (hn : ∀ ie, Δ.ent n ≠ some (.inst ie)) : Γ.param n = false := by
  unfold Ctx.param
  cases ha : Γ.ent n with
  | none => rfl
  | some a =>
    cases a with
    | inst ie =>
      obtain ⟨b, hb, hab⟩ := (h.toPw.ent).1 _ ha
      cases b <;> simp only [Entry.GLe] at hab
      subst hab; exact absurd hb (hn _)
    | _ => rfl

/-! ## Tags (`Access.via`): what `naEnter` changes of the store

`naEnter` re-tags the borrow a marked parameter's cell holds (`Access.via`); the configuration
typing reads no tag, so it survives (`TagStore`). -/

/-- `v'` is `v`, or the same borrow under another tag. -/
def TagEq (v v' : Value) : Prop :=
  v' = v ∨ ∃ l a w t, v = .ref l a w ∧ v' = .ref l { a with via := t } w

theorem TagEq.refl (v : Value) : TagEq v v := .inl rfl

theorem TagEq.symm {v v' : Value} (h : TagEq v v') : TagEq v' v := by
  rcases h with rfl | ⟨l, a, w, t, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨l, { a with via := t }, w, a.via, rfl, by cases a; rfl⟩

/-- A borrow `v'` is `v` but for its tag. -/
theorem TagEq.ref {v v' : Value} (h : TagEq v v') {l : Loc} {a' : Access} {w : Bool}
    (hv : v' = .ref l a' w) : ∃ a t, v = .ref l a w ∧ a' = { a with via := t } := by
  rcases h with rfl | ⟨l0, a, w0, t, rfl, rfl⟩
  · exact ⟨a', a'.via, hv, by cases a'; rfl⟩
  · cases hv; exact ⟨a, t, rfl, rfl⟩

/-- A borrow's retagging is a borrow of the same place. -/
theorem TagEq.ref' {v v' : Value} (h : TagEq v v') {l : Loc} {a : Access} {w : Bool}
    (hv : v = .ref l a w) : ∃ a', v' = .ref l a' w := by
  rcases h with rfl | ⟨l0, a0, w0, t, rfl, rfl⟩
  · exact ⟨a, hv⟩
  · cases hv; exact ⟨_, rfl⟩

/-- What is no borrow is only itself. -/
theorem TagEq.eq {v v' : Value} (h : TagEq v v') (hn : ∀ l a w, v ≠ .ref l a w) : v' = v := by
  rcases h with h | ⟨l, a, w, t, rfl, -⟩
  · exact h
  · exact absurd rfl (hn _ _ _)

theorem TagEq.trans {v v' v'' : Value} (h1 : TagEq v v') (h2 : TagEq v' v'') : TagEq v v'' := by
  rcases h1 with rfl | ⟨l, a, w, t, rfl, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨l', a', w', t', h, rfl⟩
    · exact .inr ⟨l, a, w, t, rfl, rfl⟩
    · cases h; exact .inr ⟨l, a, w, t', rfl, rfl⟩

/-- Cell `y` is `x`, or `x` holding the same borrow under another tag. -/
def CellTag (x y : Cell) : Prop :=
  y = x ∨ ∃ l a w t, x.val = some (.ref l a w) ∧
    y = { x with val := some (.ref l { a with via := t } w) }

theorem CellTag.refl (x : Cell) : CellTag x x := .inl rfl

theorem CellTag.trans {x y z : Cell} (h1 : CellTag x y) (h2 : CellTag y z) : CellTag x z := by
  rcases h1 with rfl | ⟨l, a, w, t, hx, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨l', a', w', t', hy, rfl⟩
    · exact .inr ⟨l, a, w, t, hx, rfl⟩
    · simp only [Option.some.injEq, Value.ref.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact .inr ⟨l, a, w, t', hx, rfl⟩

theorem CellTag.symm {x y : Cell} (h : CellTag x y) : CellTag y x := by
  rcases h with rfl | ⟨l, a, w, t, hx, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨l, { a with via := t }, w, a.via, rfl, ?_⟩
    obtain ⟨n, v, lv⟩ := x
    simp only at hx; subst hx
    cases a; rfl

theorem CellTag.live {x y : Cell} (h : CellTag x y) : y.live = x.live := by
  rcases h with rfl | ⟨l, a, w, t, -, rfl⟩ <;> rfl

theorem CellTag.val {x y : Cell} (h : CellTag x y) {v : Value} (hv : x.val = some v) :
    ∃ v', y.val = some v' ∧ TagEq v v' := by
  rcases h with rfl | ⟨l, a, w, t, hx, rfl⟩
  · exact ⟨v, hv, .refl v⟩
  · rw [hx] at hv; cases hv; exact ⟨_, rfl, .inr ⟨l, a, w, t, rfl, rfl⟩⟩

theorem CellTag.isSome {x y : Cell} (h : CellTag x y) : y.val.isSome = x.val.isSome := by
  rcases h with rfl | ⟨l, a, w, t, hx, rfl⟩
  · rfl
  · simp [hx]

/-- What a retagged cell holds that is no borrow, it held. -/
theorem CellTag.val_eq {x y : Cell} (h : CellTag x y) {v : Value} (hv : y.val = some v)
    (hn : ∀ l a w, v ≠ .ref l a w) : x.val = some v := by
  obtain ⟨v0, h0, ht⟩ := h.symm.val hv
  rw [h0, ht.eq hn]

/-- Cell lists that agree but for their values' tags. -/
inductive CellsTag : List Cell → List Cell → Prop
  | nil : CellsTag [] []
  | cons {x y : Cell} {xs ys : List Cell} : CellTag x y → CellsTag xs ys → CellsTag (x :: xs) (y :: ys)

theorem CellsTag.refl : ∀ (xs : List Cell), CellsTag xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (CellsTag.refl xs)

theorem CellsTag.symm {xs ys : List Cell} (h : CellsTag xs ys) : CellsTag ys xs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1.symm ih

theorem CellsTag.trans {xs ys zs : List Cell} (h1 : CellsTag xs ys) (h2 : CellsTag ys zs) :
    CellsTag xs zs := by
  induction h1 generalizing zs with
  | nil => exact h2
  | cons h ht ih =>
    cases h2 with
    | cons h' ht' => exact .cons (h.trans h') (ih ht')

theorem CellsTag.length {xs ys : List Cell} (h : CellsTag xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem CellsTag.get {xs ys : List Cell} (h : CellsTag xs ys) :
    ∀ {c : Nat} {x : Cell}, xs[c]? = some x → ∃ y, ys[c]? = some y ∧ CellTag x y := by
  induction h with
  | nil => intro c x hx; simp at hx
  | cons h1 _ ih =>
    intro c x hx
    cases c with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ⊢; subst hx; exact ⟨_, rfl, h1⟩
    | succ c => simp only [List.getElem?_cons_succ] at hx ⊢; exact ih hx

theorem CellsTag.upd {xs : List Cell} {c : Nat} {f : Cell → Cell}
    (hf : ∀ x, xs[c]? = some x → CellTag x (f x)) : CellsTag xs (upd xs c f) := by
  induction xs generalizing c with
  | nil => exact .nil
  | cons x xs ih =>
    cases c with
    | zero => exact .cons (hf x rfl) (.refl xs)
    | succ c => exact .cons (.refl x) (ih fun y hy => hf y (by simpa using hy))

theorem cellObjs_tag {xs ys : List Cell} (h : CellsTag xs ys) : cellObjs ys = cellObjs xs := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [cellObjs, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    rcases h1 with rfl | ⟨l, a, w, t, hx, rfl⟩
    · rfl
    · simp [cellValObjs, hx, valObjs]

/-- `σ'` is `σ` with cells that agree but for their values' tags. -/
def TagStore (σ σ' : Store) : Prop := ∃ X, σ' = { σ with cells := X } ∧ CellsTag σ.cells X

theorem TagStore.symm {σ σ' : Store} (h : TagStore σ σ') : TagStore σ' σ := by
  obtain ⟨X, rfl, hX⟩ := h
  exact ⟨σ.cells, rfl, hX.symm⟩

theorem TagStore.cell {σ σ' : Store} (h : TagStore σ σ') {c : Nat} {x : Cell}
    (hx : σ.cells[c]? = some x) : ∃ y, σ'.cells[c]? = some y ∧ CellTag x y := by
  obtain ⟨X, rfl, hX⟩ := h
  exact hX.get hx

/-- A cell of `σ'` is one of `σ` retagged. -/
theorem TagStore.cell' {σ σ' : Store} (h : TagStore σ σ') {c : Nat} {y : Cell}
    (hy : σ'.cells[c]? = some y) : ∃ x, σ.cells[c]? = some x ∧ CellTag x y := by
  obtain ⟨x, hx, hxy⟩ := h.symm.cell hy
  exact ⟨x, hx, hxy.symm⟩

theorem TagStore.length {σ σ' : Store} (h : TagStore σ σ') : σ'.cells.length = σ.cells.length := by
  obtain ⟨X, rfl, hX⟩ := h
  exact hX.length

theorem TagStore.instsLe {σ σ' : Store} (h : TagStore σ σ') : InstsLe σ σ' := by
  obtain ⟨X, rfl, -⟩ := h; exact InstsLe.refl σ

theorem TagStore.objsLe {σ σ' : Store} (h : TagStore σ σ') : ObjsLe σ σ' := by
  obtain ⟨X, rfl, hX⟩ := h
  exact ObjsLe.of_objs rfl (Nat.le_of_eq hX.length.symm) (Nat.le_refl _)

theorem TagStore.insts {σ σ' : Store} (h : TagStore σ σ') : σ'.insts = σ.insts := by
  obtain ⟨X, rfl, -⟩ := h; rfl

theorem TagStore.writes {σ σ' : Store} (h : TagStore σ σ') : σ'.writes = σ.writes := by
  obtain ⟨X, rfl, -⟩ := h; rfl

theorem TagStore.gh {σ σ' : Store} (h : TagStore σ σ') : σ'.gh = σ.gh := by
  obtain ⟨X, rfl, -⟩ := h; rfl

/-! ### Values and places -/

theorem vty_tag {σ : Store} {v v' : Value} {t : Ty} (h : TagEq v v') (hv : VTy p σ v t) :
    VTy p σ v' t := by
  rcases h with rfl | ⟨l, a, w, t', rfl, rfl⟩
  · exact hv
  · cases t <;> exact hv

theorem vtyC_tag {σ : Store} {v v' : Value} {t : Ty} (h : TagEq v v') (hv : VTyC p σ v t) :
    VTyC p σ v' t := by
  rcases h with rfl | ⟨l, a, w, t', rfl, rfl⟩
  · exact hv
  · cases t <;> exact hv

theorem noWr_tag {v v' : Value} (h : TagEq v v') (hv : NoWr v) : NoWr v' := by
  intro l ep he
  obtain ⟨a, t, hva, rfl⟩ := h.ref he
  exact hv l a hva

theorem locHolds_tag {σ σ' : Store} (h : TagStore σ σ') :
    ∀ {l : Loc} {v : Value}, LocHolds σ l v → ∃ v', LocHolds σ' l v' ∧ TagEq v v'
  | .cell c, v, ⟨cell, h1, h2, h3⟩ => by
    obtain ⟨y, hy, hxy⟩ := h.cell h1
    obtain ⟨v', hv', ht⟩ := hxy.val h3
    exact ⟨v', ⟨y, hy, hxy.live.trans h2, hv'⟩, ht⟩
  | .field i f, v, hl => by
    obtain ⟨X, rfl, -⟩ := h
    exact ⟨v, hl, .refl v⟩
  | .payload b x j, v, ⟨ty, ps, h1, h2⟩ => by
    obtain ⟨v', h1', ht⟩ := locHolds_tag h (l := b) h1
    rw [ht.eq (fun _ _ _ h => nomatch h)] at h1'
    exact ⟨v, ⟨ty, ps, h1', h2⟩, .refl v⟩
  | .member b _, v, ⟨o, fs, j, h1, h2⟩ => by
    obtain ⟨v', h1', ht⟩ := locHolds_tag h (l := b) h1
    rw [ht.eq (fun _ _ _ h => nomatch h)] at h1'
    exact ⟨v, ⟨o, fs, j, h1', h2⟩, .refl v⟩
  | .obj _, _, h' | .box _, _, h' => (h' : False).elim

theorem frozenOK_tag {σ : Store} {v v' : Value} (h : TagEq v v') (hv : FrozenOK σ v) :
    FrozenOK σ v' :=
  ⟨noWr_tag h hv.1, fun l ep he hf hn => by
    obtain ⟨a, t, hva, rfl⟩ := h.ref he
    exact hv.2.1 l a hva hf hn, fun l ep i f he hr hp hx hs => by
    obtain ⟨a, t, hva, rfl⟩ := h.ref he
    exact hv.2.2 l a i f hva hr hp hx hs⟩

theorem frozenOK_store {σ σ' : Store} (h : TagStore σ σ') {v : Value} (hv : FrozenOK σ v) :
    FrozenOK σ' v := by
  have hb := h.symm
  obtain ⟨X, rfl, -⟩ := h
  refine ⟨hv.1, fun l ep he hf hn => ⟨(hv.2.1 l ep he hf hn).1, fun u hu => ?_⟩, hv.2.2⟩
  obtain ⟨u0, hu0, ht⟩ := locHolds_tag hb hu
  exact noWr_tag ht.symm ((hv.2.1 l ep he hf hn).2 u0 hu0)

theorem varOK_store {σ σ' : Store} (h : TagStore σ σ') {v : Value} (hv : VarOK σ v) :
    VarOK σ' v := by
  intro c x j ep wr he cell ty y ps h1 h2
  obtain ⟨x0, h0, hxy⟩ := h.cell' h1
  exact hv c x j ep he x0 ty y ps h0 (hxy.val_eq h2 fun _ _ _ h => nomatch h)

theorem varOK_tag {σ : Store} {v v' : Value} (h : TagEq v v') (hv : VarOK σ v) : VarOK σ v' := by
  intro c x j ep wr he
  obtain ⟨a, t, hva, rfl⟩ := h.ref he
  exact hv c x j a hva

theorem instsRoot_tag {v v' : Value} (h : TagEq v v') (hv : InstsRoot v) : InstsRoot v' := by
  intro l ep wr he
  obtain ⟨a, t, hva, rfl⟩ := h.ref he
  exact hv l a wr hva

theorem epochOK_tag {σ : Store} {v v' : Value} (h : TagEq v v') (hv : EpochOK σ v) :
    EpochOK σ v' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨fun i f ep wr he hx => ?_, varOK_tag h h2, fun i f x j ep wr he hx => ?_,
    fun l ep he i f hr => ?_, frozenOK_tag h h5, instsRoot_tag h h6, fun l ep i f he hr => ?_⟩
  · obtain ⟨a, t, hva, rfl⟩ := h.ref he; exact h1 i f a hva hx
  · obtain ⟨a, t, hva, rfl⟩ := h.ref he; exact h3 i f x j a hva hx
  · obtain ⟨a, t, hva, rfl⟩ := h.ref he; exact h4 l a hva i f hr
  · obtain ⟨a, t, hva, rfl⟩ := h.ref he; exact h7 l a i f hva hr

theorem epochOK_store {σ σ' : Store} (h : TagStore σ σ') {v : Value} (hv : EpochOK σ v) :
    EpochOK σ' v := by
  have hfz := frozenOK_store h hv.2.2.2.2.1
  have hvar := varOK_store h hv.2.1
  obtain ⟨X, rfl, -⟩ := h
  exact ⟨hv.1, hvar, hv.2.2.1, hv.2.2.2.1, hfz, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩

theorem locOK_store {σ σ' : Store} (h : TagStore σ σ') {l : Loc} {ep : Access} {u : Ty}
    (hv : LocOK p σ l ep u) : LocOK p σ' l ep u := by
  refine ⟨fun i f hr => by rw [h.insts]; exact hv.1 i f hr, fun hn => ?_⟩
  obtain ⟨v, h1, h2⟩ := hv.2 hn
  obtain ⟨v', h1', ht⟩ := locHolds_tag h h1
  exact ⟨v', h1', vty_mono h.objsLe (vty_tag ht h2)⟩

theorem refReal_tag {σ σ' : Store} (h : TagStore σ σ') {Γ : Ctx} {env : Env} {w : Nat}
    {v v' : Value} {t : Ty} {os : List Node} (ht : TagEq v v') (hv : RefReal p σ Γ env w v t os) :
    RefReal p σ' Γ env w v' t os := by
  intro l ep u wr he hty hal
  obtain ⟨a, t', hva, rfl⟩ := ht.ref he
  obtain ⟨⟨o, ho, hn⟩, hok⟩ := hv l a u hva hty hal
  exact ⟨⟨o, ho, nodeRoot_mono h.instsLe hn⟩, locOK_store h hok⟩

theorem valRooted_tag {σ σ' : Store} (h : TagStore σ σ') {Γ : Ctx} {env : Env} {v v' : Value}
    {t : Ty} {os : List Node} (ht : TagEq v v') (hv : ValRooted p σ Γ env v t os) :
    ValRooted p σ' Γ env v' t os := by
  intro l ep u wr he hty hl
  obtain ⟨a, t', hva, rfl⟩ := ht.ref he
  exact (hv l a u hva hty hl).imp (LocRooted.mono h.instsLe) id

theorem extR_tag {σ σ' : Store} (h : TagStore σ σ') {w : Nat} {R : Loc → Ty → Prop} :
    ∀ {t : Ty} {v v' : Value}, TagEq v v' → ExtR p σ w R t v → ExtR p σ' w R t v' := by
  intro t
  induction t with
  | ref u ih =>
    intro v v' ht hv
    cases v with
    | ref l ep wr =>
      obtain ⟨a', rfl⟩ := ht.ref' rfl
      obtain ⟨a, t', hva, rfl⟩ := ht.ref rfl
      cases hva
      rcases extR_ref hv with ⟨c, rfl, hc, hR, hnc, hmr, hf, hie, v0, hl, hvt, hx⟩ |
        ⟨c, x, j, rfl, hc, hR, hpu, hpl, hf, hie, v0, hh, hvt⟩
      · obtain ⟨v1, hl1, ht1⟩ := locHolds_tag h hl
        exact ⟨hc, hR, hnc, hmr, frozenOK_store h (frozenOK_tag ht hf), hie, v1, hl1,
          vty_mono h.objsLe (vty_tag ht1 hvt), ih ht1 hx⟩
      · obtain ⟨v1, hl1, ht1⟩ := locHolds_tag h hh
        exact ⟨hc, hR, hpu, hpl, frozenOK_store h (frozenOK_tag ht hf), hie, v1, hl1,
          vty_mono h.objsLe (vty_tag ht1 hvt)⟩
    | _ =>
      rw [ht.eq (fun _ _ _ h => nomatch h)]
      exact hv
  | _ =>
    intro v v' ht hv
    rcases ht with rfl | ⟨l, a, w, t, rfl, rfl⟩ <;> exact hv

theorem extOK_tag {σ σ' : Store} (h : TagStore σ σ') {w : Nat} {t : Ty} {v v' : Value}
    (ht : TagEq v v') (hv : ExtOK p σ w t v) : ExtOK p σ' w t v' :=
  extR_sub (fun _ _ hh => ⟨h.length ▸ hh.1, h.gh ▸ hh.2⟩) (extR_tag h ht hv)

theorem outPay_store {σ σ' : Store} (h : TagStore σ σ') {w : Nat} {l : Loc} {u : Ty}
    {os : List Node} (hv : OutPay p σ w l u os) : OutPay p σ' w l u os := by
  obtain ⟨hs, hlt, hwl, v, hh, hvt⟩ := hv
  obtain ⟨v1, hh1, ht1⟩ := locHolds_tag h hh
  exact ⟨hs, hlt, h.length ▸ hwl, v1, hh1, vty_mono h.objsLe (vty_tag ht1 hvt)⟩

theorem valExt_tag {σ σ' : Store} (h : TagStore σ σ') {w : Nat} {Γ : Ctx} {env : Env}
    {v v' : Value} {t : Ty} {os : List Node} (ht : TagEq v v') (hv : ValExt p σ w Γ env v t os) :
    ValExt p σ' w Γ env v' t os := by
  intro l ep u wr he hty hl
  obtain ⟨a, t', hva, rfl⟩ := ht.ref he
  exact (hv l a u hva hty hl).imp (LocRooted.mono h.instsLe) fun h' => h'.imp
    (fun ⟨hx, he'⟩ => ⟨hx, extOK_tag h (hva ▸ ht) he'⟩) (outPay_store h)

/-! ### Realisation -/

theorem cellReal_tag {σ σ' : Store} (h : TagStore σ σ') {c : Nat} {t : Ty} {o : Bool}
    (hv : CellReal p σ c t o) : CellReal p σ' c t o := by
  obtain ⟨cell, h1, h2, h3, h4, h5⟩ := hv
  obtain ⟨y, hy, hxy⟩ := h.cell h1
  refine ⟨y, hy, hxy.live.trans h2, fun ho => hxy.isSome.trans (h3 ho), fun v hv => ?_,
    fun v hv => ?_⟩
  · obtain ⟨v0, h0, ht⟩ := hxy.symm.val hv
    exact vtyC_mono h.objsLe (vtyC_tag ht.symm (h4 v0 h0))
  · obtain ⟨v0, h0, -⟩ := hxy.symm.val hv
    exact h5 v0 h0

theorem entryReal_tag {σ σ' : Store} (h : TagStore σ σ') {e : Entry} {b : Bind}
    (hv : EntryReal p C σ e b) : EntryReal p C σ' e b := by
  have hi := h.instsLe
  cases e <;> cases b <;> simp only [EntryReal] at hv ⊢ <;> try trivial
  case other.selfInst => rw [h.insts]; exact hv
  case ref.cell => exact ⟨hv.1, cellReal_tag h hv.2⟩
  case inst.cap => exact serves_mono hi hv
  case selfS.selfInst => exact selfReal_mono hi (InstKeep.of_insts h.insts _) hv
  all_goals first | exact cellReal_tag h hv | exact serves_mono hi hv

theorem real_tag {σ σ' : Store} (h : TagStore σ σ') :
    ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env → Real p C σ' Γ env
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hxy, he, hr⟩ => ⟨hxy, entryReal_tag h he, real_tag h hr⟩
  | [], _ :: _, hv | _ :: _, [], hv => absurd hv id

theorem realW_tag {σ σ' : Store} (h : TagStore σ σ') {Γ : Ctx} {env : Env} {w : Nat}
    (hv : RealW p C σ Γ env w) : RealW p C σ' Γ env w := by
  have hi := h.instsLe
  have hb := h.symm.instsLe
  -- each borrow local's cell holds what it held, retagged
  have back : ∀ {c : Nat} {cell : Cell} {v : Value}, σ'.cells[c]? = some cell →
      cell.val = some v → ∃ x v0, σ.cells[c]? = some x ∧ x.val = some v0 ∧ TagEq v0 v :=
    fun hc hv' => by
      obtain ⟨x, hx, hxy⟩ := h.cell' hc
      obtain ⟨v0, h0, ht⟩ := hxy.symm.val hv'
      exact ⟨x, v0, hx, h0, ht.symm⟩
  obtain ⟨hreal, horg, hroot, hext⟩ := hv
  refine ⟨real_tag h hreal, fun n r c cell v hn hce hc hv' => ?_, ?_,
    fun n r c cell v hn hce hc hv' => ?_⟩
  · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
    exact refReal_tag h ht (horg n r c x v0 hn hce hx h0)
  · refine ⟨fun n r c cell v hn hce hc hv' => ?_, hroot.refTy,
      fun n r c cell v hn hmu hl hce hc hv' => ?_, fun n e t c hn he ht hce => ?_,
      fun n r c cell v hn hmu hl hce hc hv' => ?_, fun n r c cell v hn hmu hl hce hc hv' => ?_,
      fun n r c cell v hn hmu hce hc hv' => ?_, SelfFree.mono hi hroot.free,
      fun k hn fs x l c he hs hb' hk hl hen => hroot.fin k hn fs x l c he hs hb' hk hl
        (enters_mono hb hen),
      fun n ie ls i he hr hn j hj => (hroot.reach n ie ls i he hr hn j (enters_mono hb hj)).imp_right
        fun ⟨l, hl, hln, hs⟩ => ⟨l, hl, hln, hs.mono hi⟩,
      fun n ie i he hn => by unfold Store.pairs; rw [h.gh]; exact hroot.res n ie i he hn,
      hroot.capI, ?_,
      hroot.selfU, fun hg x n i hn hen hnf => ?_⟩
    · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
      exact valRooted_tag h ht (hroot.val n r c x v0 hn hce hx h0)
    · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
      obtain ⟨m, c', ep, hm, hce', hor⟩ := hroot.mu n r c x v0 hn hmu hl hce hx h0
      rcases hor with ⟨rfl, hu⟩ | ⟨y, j, rfl⟩
      · obtain ⟨ep', rfl⟩ := ht.ref' rfl
        exact ⟨m, c', ep', hm, hce', .inl ⟨rfl, hu⟩⟩
      · obtain ⟨ep', rfl⟩ := ht.ref' rfl
        exact ⟨m, c', ep', hm, hce', .inr ⟨y, j, rfl⟩⟩
    · obtain ⟨cell, h1, h2⟩ := hroot.copy n e t c hn he ht hce
      obtain ⟨y, hy, hxy⟩ := h.cell h1
      exact ⟨y, hy, hxy.isSome.trans h2⟩
    · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
      exact epochOK_store h (epochOK_tag ht (hroot.epoch n r c x v0 hn hmu hl hce hx h0))
    · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
      exact varOK_store h (varOK_tag ht (hroot.muVar n r c x v0 hn hmu hl hce hx h0))
    · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
      exact instsRoot_tag ht (hroot.muInst n r c x v0 hn hmu hce hx h0)
    · refine ⟨hroot.cover.1, fun hor m j l c f u hs hfo hx hl hen => ?_⟩
      exact hroot.cover.2 hor m j l c f u (hs.mono hb) (hfo.mono hb) (excl_mono hb hx) hl
        (enters_mono hb hen)
    · have := hroot.pres hg x n i hn (enters_mono hb hen) hnf
      rw [ClausePres, h.insts] at *
      exact this
  · obtain ⟨x, v0, hx, h0, ht⟩ := back hc hv'
    exact valExt_tag h ht (hext n r c x v0 hn hce hx h0)

/-! ### The configuration -/

/-- Retagging cells of the running activation's own (`env`'s) keeps the configuration typing: the
cells below its watermark are kept, so the stack's typing moves by `kty_monoW`, and its own
realisation by `realW_tag`; the new activations and tag tree are read by no typing predicate
(`config_store`). -/
theorem post_tag {s : State} {X : List Cell} {P : List Nat} {A : List Act} {e : Expr} {env : Env}
    {f : Frame} (h : WfState p C { s with k := f :: s.k, mode := .eval e env })
    (hX : CellsTag s.cells X) (hout : ∀ c, c ∉ cellsOf env → X[c]? = s.cells[c]?)
    (hok : NaOK { s with cells := X, parent := P, acts := A })
    (hnb : NaBnd { s with cells := X, parent := P, acts := A, k := f :: s.k }) :
    WfState p C
      { s with cells := X, parent := P, acts := A, k := f :: s.k, mode := .eval e env } := by
  obtain ⟨g, Γ, Γk, o, w, n, hr, he, hw, hn, hfb, hchk, hle, hk, hab, hcode, hsus, hbnd⟩ := h.config
  let σ' : Store := { s.store g with cells := X }
  have hσ : TagStore (s.store g) σ' := ⟨X, rfl, hX⟩
  have hi := hσ.instsLe
  have hWE : StoreAgreeWE p (· < w) (fun _ => False) (s.store g) σ' :=
    ⟨⟨fun c hc => hout c fun hm => absurd (he.2 c hm) (by omega), hσ.objsLe, hi,
      fun c cell hc => by
        obtain ⟨y, hy, hxy⟩ := hσ.cell hc
        refine ⟨y, hy, ?_⟩
        rcases hxy with rfl | ⟨l, a, w', t, -, rfl⟩
        · exact .inl rfl
        · exact .inr (.inr ⟨_, rfl, ⟨trivial, by simp [holdsBox]⟩, fun _ h => nomatch h⟩),
      fun _ ob h => ⟨ob, h, id, id⟩, rfl, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
      ⟨[], rfl, fun _ h => nomatch h⟩⟩, InstsAgreeE.of_eq rfl⟩
  have hP : PresKeep p (fun _ => False) (s.store g) σ' := PresKeep.of_insts rfl
  have hpend : PendFz (s.store g) σ' (f :: s.k) := fun _ _ _ hv => frozenOK_store hσ hv
  have hU : ∀ t Γa, UTy p C (s.store g) t Γa env w n (f :: s.k) →
      UTy p C σ' t Γa env w n (f :: s.k) :=
    fun _ _ hu => uty_monoW hWE hP (fun _ h => h.elim) (fun _ h => h.elim) hpend hu
  have hcfg : Config p C { s with cells := X, k := f :: s.k, mode := .eval e env } :=
    ⟨g, Γ, Γk, o, w, n, realW_tag hσ hr, he,
      (by show w ≤ X.length; rw [hX.length]; exact hw), hn, hfb, hchk, hle,
      kty_monoW hWE hP (fun _ h => h.elim) (fun _ h => h.elim) hpend hk, abOKw_mono hi hU hab,
      codeOK_mono hi hcode, susOK_mono hi hsus, hbnd⟩
  refine ⟨h.prog, h.checked, h.frag, config_store hcfg rfl rfl rfl rfl rfl rfl rfl, ?_, ?_,
    h.frozen, h.noalias, hok, hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl, h.pend⟩
  · exact objInv_le h.objects
      (fun o => Nat.le_of_eq (by simp only [heldObjs, cellObjs_tag hX]))
      fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
  · refine inv_same (s := { s with k := f :: s.k, mode := .eval e env }) rfl rfl (fun _ h => h)
      ⟨rfl, fun c cell k hc hv _ => ?_, fun c cell' k hc hv => ?_,
      Nat.le_of_eq hX.length.symm, rfl, fun _ ob h => ⟨ob, h, rfl⟩⟩ h.scope
    · obtain ⟨y, hy, hxy⟩ := hX.get hc
      rcases hxy with rfl | ⟨l, a, w', t, hx, -⟩
      · exact hy
      · rw [hv] at hx; cases hx
    · obtain ⟨x, hx, hxy⟩ := hσ.cell' hc
      exact ⟨x, hx, (hxy.val_eq hv fun _ _ _ h => nomatch h).trans hv.symm⟩

/-- `naEnter` retags cells it is given only. -/
private theorem wp_naEnter_cells {who : String} {s0 : State} {S : Nat → Prop} :
    ∀ {ps : List Param} {cs : List Nat} {s : State}, (∀ c ∈ cs, S c) →
      CellsTag s0.cells s.cells → (∀ c, ¬ S c → s.cells[c]? = s0.cells[c]?) →
      WP (naEnter who ps cs) s fun _ s' => CellsTag s0.cells s'.cells ∧
        ∀ c, ¬ S c → s'.cells[c]? = s0.cells[c]?
  | [], _, _, _, h1, h2 => by unfold naEnter; exact ⟨h1, h2⟩
  | _ :: _, [], _, _, h1, h2 => by unfold naEnter; exact ⟨h1, h2⟩
  | q :: ps, c :: cs, s, hS, h1, h2 => by
    have ih := @wp_naEnter_cells who s0 S ps cs
    have hS' : ∀ c ∈ cs, S c := fun c' h => hS c' (List.mem_cons_of_mem _ h)
    unfold naEnter
    rw [wp_bind, wp_get]
    dsimp only
    split
    · rw [wp_bind]
      refine wp_cellAt c fun cell hc => ?_
      split
      · rename_i l a w hv
        unfold naFresh
        rw [wp_bind, wp_modifyGet, wp_bind]
        refine wp_modifyCell _ _ ?_
        rw [wp_bind, wp_modify]
        refine ih hS' (h1.trans (CellsTag.upd fun x hx => ?_)) (fun c' hc' => ?_)
        · have hx' : s.cells[c]? = some x := hx
          rw [hc] at hx'; cases hx'
          exact .inr ⟨l, a, w, _, hv, rfl⟩
        · have hne : c' ≠ c := fun h => hc' (h ▸ hS c List.mem_cons_self)
          exact (getElem?_upd_ne _ _ hne).trans (h2 c' hc')
      · exact ih hS' h1 h2
    · exact ih hS' h1 h2

/-- A clause of `Frag` has no `&mut` parameter (`tyW4`), so `naEnter` marks only `noalias
readonly` ones (`frag_fn_noRefMut` of a function's). -/
theorem frag_clause_noRefMut (hf : Frag p) {h : HandlerDecl} (hh : h ∈ p.handlers) {cl : Clause}
    (hcl : cl ∈ h.clauses) : ∀ q ∈ cl.params, ∀ u, q.ty ≠ .refMut u := by
  intro q hq u he
  have := (frag_clause hf hh hcl).1 q hq
  rw [he] at this; simp [W4.tyW4, tyW2] at this

/-- An activation's entry keeps what a call's transition establishes: `naEnter` changes only the
marked parameters' cells' tags (`Access.via`), `parent` and `acts` (`naOK_enter`), and the cells it
retags are the activation's own (`hcs`). -/
theorem wp_naEnter_post {s1 : State} {who : String} {ps : List Param} {cs : List Nat} {e : Expr}
    {env : Env} {f : Frame} (hps : ∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u)
    (hcs : ∀ c ∈ cs, c ∈ cellsOf env)
    (hl : ParamsRoot s1 cs) (hf : f.Ends s1 cs)
    (hr : ∀ c ∈ cs, ∀ cell l ep w, s1.cells[c]? = some cell → cell.val = some (.ref l ep w) →
      ∀ r, l.root = .cell r → ∀ c' ∈ cs, r < c')
    (h : Post p C (.eval e env) { s1 with k := f :: s1.k }) :
    WP (naEnter who ps cs) s1 fun _ s' => Post p C (.eval e env) { s' with k := f :: s'.k } := by
  have hc := wp_naEnter_cells (who := who) (s0 := s1) (S := (· ∈ cs)) (ps := ps) (s := s1)
    (fun _ hc => hc) (CellsTag.refl _) (fun _ _ => rfl)
  unfold WP at hc ⊢
  cases hrun : naEnter who ps cs s1 with
  | error err => rw [hrun] at hc; cases err <;> exact hc
  | ok r =>
    obtain ⟨u, s'⟩ := r
    rw [hrun] at hc
    obtain ⟨hX, hout⟩ := hc
    obtain ⟨hok, -, hs'⟩ := naOK_enter (s := s1) hps hl h.acts h.noalias hrun
    have hok' : NaOK { s1 with cells := s'.cells, parent := s'.parent, acts := s'.acts } := by
      rw [← hs']; exact hok
    have hnb := naBnd_enter (h.nabnd.same rfl (NaFw.of_eq rfl rfl rfl) rfl) hf hr hrun
    rw [hs'] at hnb
    rw [hs']
    exact post_tag h hX (fun c hc => hout c fun hm => hc (hcs c hm)) hok'
      (hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl)

/-- The parameters' new cells hold the arguments, so their referents are the arguments'. -/
theorem paramsRoot_new {s : State} {cells0 : List Cell} {ps : List Param} {vs : List Value}
    {cs : List Nat} (hcells : s.cells = cells0 ++ newCells (ps.zip vs))
    (hcs : ∀ c ∈ cs, cells0.length ≤ c)
    (h : ∀ v ∈ vs, ∀ l ep w, v = .ref l ep w → NaRoot s l) : ParamsRoot s cs := by
  intro c hc cell l ep w hcell hv
  rw [hcells, List.getElem?_append_right (hcs c hc)] at hcell
  obtain ⟨⟨q, v⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hcell)
  simp only [Option.some.injEq] at hv
  exact h v (List.of_mem_zip hm).2 l ep w hv

/-- A parameter's referent (5c-param) is a cell below the activation or a payload of one. -/
theorem extR_cellRoot {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {u : Ty} {l : Loc} {ep : Access}
    {wr : Bool} (h : ExtR p σ w R (.ref u) (.ref l ep wr)) :
    ∃ c, l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j := by
  rcases extR_ref h with ⟨c, rfl, -⟩ | ⟨c, x, j, rfl, -⟩
  · exact ⟨c, .inl rfl⟩
  · exact ⟨c, .inr ⟨x, j, rfl⟩⟩

/-- Arguments of parameters that are no `&mut` one: those of `&T` ones that are parameters'
referents (`ExtR`, 5c-param) are rooted at cells; there are no others where `hx` is vacuous for
every borrow parameter (`hno`: a `raise` clause's, `frag_raise_noRef`). -/
theorem argsRoot_of_extR {s : State} {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {ps : List Param}
    {vs : List Value} (hps : ∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v → ∃ tj, (ps.map (·.ty))[j]? = some tj ∧ VTy p σ v tj)
    (hx : ∀ (j : Nat) v u, vs[j]? = some v → (ps.map (·.ty))[j]? = some (.ref u) →
      ExtR p σ w R (.ref u) v) :
    ∀ v ∈ vs, ∀ l ep wr, v = .ref l ep wr → NaRoot s l := by
  intro v hv l ep wr rfl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨tj, htj, hty⟩ := hvs j _ hj
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ ps, q.ty = tj := by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at htj
    obtain ⟨q, hq, rfl⟩ := htj
    exact ⟨q, List.mem_of_getElem? hq, rfl⟩
  cases hqt : q.ty with
  | ref u =>
    rw [hqt] at htj
    obtain ⟨c, hc⟩ := extR_cellRoot (hx j _ u hj htj)
    exact .inl ⟨c, hc⟩
  | refMut u => exact absurd hqt (hps q hq u)
  | _ => rw [hqt] at hty; simp [VTy] at hty

/-- `argsRoot_of_extR`'s referents lie in cells below `w` (`ExtR`, 5c-param). -/
theorem argsLt_of_extR {σ : Store} {w : Nat} {R : Loc → Ty → Prop} {ps : List Param}
    {vs : List Value} (hps : ∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v → ∃ tj, (ps.map (·.ty))[j]? = some tj ∧ VTy p σ v tj)
    (hx : ∀ (j : Nat) v u, vs[j]? = some v → (ps.map (·.ty))[j]? = some (.ref u) →
      ExtR p σ w R (.ref u) v) :
    ∀ v ∈ vs, ∀ l ep wr, v = .ref l ep wr → ∀ r, l.root = .cell r → r < w := by
  intro v hv l ep wr rfl r hr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨tj, htj, hty⟩ := hvs j _ hj
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ ps, q.ty = tj := by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at htj
    obtain ⟨q, hq, rfl⟩ := htj
    exact ⟨q, List.mem_of_getElem? hq, rfl⟩
  cases hqt : q.ty with
  | ref u =>
    rw [hqt] at htj
    rcases extR_ref (hx j _ u hj htj) with ⟨c, rfl, hc, -⟩ | ⟨c, x, j', rfl, hc, -⟩
    · simp only [Loc.root, Loc.cell.injEq] at hr; omega
    · simp only [Loc.root, Loc.cell.injEq] at hr; omega
  | refMut u => exact absurd hqt (hps q hq u)
  | _ => rw [hqt] at hty; simp [VTy] at hty

/-- The parameters' new cells hold the arguments, whose referents' roots lie below every new
cell. -/
theorem paramsLt_new {s : State} {cells0 : List Cell} {ps : List Param} {vs : List Value}
    {cs : List Nat} (hcells : s.cells = cells0 ++ newCells (ps.zip vs))
    (hcs : ∀ c ∈ cs, cells0.length ≤ c)
    (h : ∀ v ∈ vs, ∀ l ep w, v = .ref l ep w → ∀ r, l.root = .cell r → r < cells0.length) :
    ∀ c ∈ cs, ∀ cell l ep w, s.cells[c]? = some cell → cell.val = some (.ref l ep w) →
      ∀ r, l.root = .cell r → ∀ c' ∈ cs, r < c' := by
  intro c hc cell l ep w hcell hv r hr c' hc'
  rw [hcells, List.getElem?_append_right (hcs c hc)] at hcell
  obtain ⟨⟨q, v⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hcell)
  simp only [Option.some.injEq] at hv
  exact Nat.lt_of_lt_of_le (h v (List.of_mem_zip hm).2 l ep w hv r hr) (hcs c' hc')

/-- Entering clause `cl` of instance `i`, installed from pair `ce`, with arguments of its parameter
types: the clause body runs under a `clause` frame above `pre ++ base`. In `ss` the frame `top`
above `base` names `i` or belongs to it. The clause's value goes on into `pre ++ base` (`hval`);
its aborts end at its own `with` (`self`; a `fallible` clause only, `fal`) or leave through the
capabilities the certificate lists as escaping (`hU`). -/
theorem wp_enterClause {s0 ss sx : State} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} {ce : HCert} {cl : Clause} {vs : List Value} {top : Frame}
    {pre base : List Frame} {o : Out} {fal : Bool}
    (hp : s0.prog = p) (hchk : check₂ p C = true) (hfr : Frag p) (hfz : s0.frozen = none)
    (hna : s0.noalias = none) (hacts : NaOK s0)
    (hsc : ScopeInv ss) (hpd : PendShape ss) (hssk : ss.k = top :: base)
    (hssi : ss.insts = s0.insts)
    (hssc : ss.cells = s0.cells) (hssn : ss.conts = s0.conts) (hssp : ss.prog = s0.prog)
    (hsso : ss.objs = s0.objs)
    (htopR : ∀ j l cn, top ≠ .resumeRet j l cn)
    (htop : liveFree top = true) (hit : i ∈ frameCaps top ++ frameInst top)
    (hpre : ∀ g ∈ pre, frameInst g = [] ∧ frameCaps g = [] ∧ frameObjs g = [])
    (hpreR : ∀ g ∈ pre, ∀ j l cn, g ≠ .resumeRet j l cn) (hpreP : ∀ g ∈ pre, ¬ PendRef g)
    (hbody : InBodyH (s0.store g) (pre ++ base) i)
    (hi : s0.insts[i]? = some inst) (hkind : inst.kind = .user h caps) (hact : inst.active = true)
    (hfind : findHandler p h.name = some h) (hce : ce ∈ C.handlers) (hceh : ce.handler = h.name)
    (hcl : caps.length = h.caps.length) (hgi : g.pairs i = some ce)
    (hfc : findCert C h.name ce.sigs = some ce)
    (hcaps : ∀ (j : Nat) (s : Sig) (c : Nat), ce.sigs[j]? = some s → caps[j]? = some c →
      Serves p C (s0.store g) s c)
    (hmo : InstModes p (s0.store g) caps ce) (hlo : InstLoans p (s0.store g) caps ce)
    (hpresI : FinGuard p → ∀ x, Enters (s0.store g) i x → ClausePres p (s0.store g) x)
    (ho : chk p C (clauseCtxW p C h ce.sigs cl) cl.body = some o)
    (hfcl : h.clauses.find? (·.op == cl.op) = some cl) (hns : kindS cl.kind = false)
    (harr : ∀ r ∈ o.arr, clauseArrOk h ce.wty (escOps ce.escs [cl.op]) fal r = true)
    (hfree : o.ty ≠ .never → o.ctx.mdFree p = true)
    (hplen : cl.params.length = vs.length)
    (hvs : ∀ (j : Nat) v, vs[j]? = some v → ∃ tj, (cl.params.map (·.ty))[j]? = some tj ∧
      VTy p (s0.store g) v tj)
    {H : Loc → Ty → Prop} (hHL : ∀ l u, H l u → ∃ c, l.root = .cell c ∧ c < s0.cells.length)
    (hH : cl.kind ≠ .raise → ∀ (j : Nat) v tj, vs[j]? = some v → (cl.params.map (·.ty))[j]? = some tj →
      ExtR p (s0.store g) s0.cells.length H tj v)
    (hval : ∃ Γc envc wc nl abc osc,
      RealW p C (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs))
        Γc envc wc ∧
      (∀ j, Enters (s0.store g) i j → CapEnters (s0.store g) envc j ∨ (nl ≤ j ∧ SelfLt envc j)) ∧
      Avoid (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) Γc envc
        (Enters (s0.store g) i) ∧
      EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < s0.cells.length) ∧ wc ≤ s0.cells.length ∧
      nl ≤ s0.insts.length ∧ FinOK Γc envc nl (pre ++ base) ∧
      (isRefTy o.ty = true → CallHops p
        (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs))
        s0.cells.length Γc envc wc osc ∧
        ResRoot p (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) i
          (OpMay (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) i
            cl.op) Γc envc osc) ∧
      KTy p C (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) Γc
        envc o.ty osc abc wc nl (pre ++ base))
    (hU : ∀ t, o.arr ≠ [] → (fal = true ∧ t = i) ∨
        Esc (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) cl.op i t →
      ∃ Γc envc wc nl,
        RealW p C (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs))
          Γc envc wc ∧
        (∀ j, Enters (s0.store g) i j → CapEnters (s0.store g) envc j ∨
          (nl ≤ j ∧ SelfLt envc j)) ∧
        Avoid (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) Γc
          envc (Enters (s0.store g) i) ∧
        EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < s0.cells.length) ∧ wc ≤ s0.cells.length ∧
        nl ≤ s0.insts.length ∧ FinOK Γc envc nl (pre ++ base) ∧
        UTy p C (clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) (cl.params.zip vs)) t Γc
          envc wc nl (pre ++ base))
    (hobj : ObjInv sx) (hobjs : s0.objs = sx.objs)
    (hcnt : ∀ o, (vs.flatMap valObjs ++ cellObjs s0.cells ++ (pre ++ base).flatMap frameObjs ++
      contsObjs s0.conts ++ instObjs s0.insts).count o ≤ (heldObjs sx).count o)
    (hnb : NaBnd ss) (hssa : ss.acts = s0.acts) (htopP : top.params? = none)
    (hpreN : ∀ g ∈ pre, g.params? = none)
    (hactsLt : ∀ a ∈ s0.acts, ∀ r, a.loc.root = .cell r → r < s0.cells.length) :
    WP (callClause i h cl vs none) { s0 with k := pre ++ base } (Post p C) := by
  obtain ⟨h', hf', hok, -⟩ := certOk_spec ((check₂_spec hchk).2.2.2 ce hce)
  rw [hceh, hfind] at hf'; cases hf'
  obtain ⟨hsl, -, hcls'⟩ := handlerOk_spec hok
  have hmem : h ∈ p.handlers := List.mem_of_find?_eq_some hfind
  have hcwP := clauseCtxW_asCapP (p := p) (C := C) (h := h) (sigs := ce.sigs) hns
  -- the clause's parameters, as `.loc` entries (W₂'s binding)
  let PL : Ctx := cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true))
  let X : Ctx := ("self", selfE p h false) :: capsCtx h.caps ce.sigs
  have hnbox : (∀ v ∈ vs, ∀ o, v ≠ .box o) ∧ ∀ v ∈ vs, holdsBox v = false := by
    constructor <;> intro v hv <;> obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv <;>
      obtain ⟨tj, -, hty⟩ := hvs j v hj
    · exact vty_ne_box hty
    · exact holdsBox_of_vty hty
  refine wp_callClause (inst := inst) hi hkind
    (fun hsh => loan_free hsc hssk htop htopR hit (hssi ▸ hi) hkind hsh) hplen hnbox ?_
  have hcc := clauseCtx_of_kindS (p := p) (h := h) (sigs := ce.sigs) hns
  have hbw : W4.exprInW4m (matchOk p) cl.body = true ∧
      SelfOK p (clauseCtxW p C h ce.sigs cl) (W4.finInM (matchOk p) · cl.body) := by
    exact ⟨(frag_clause hfr hmem (List.mem_of_find?_eq_some hfcl)).2.1 hns, selfOK_clauseP⟩
  let l := cl.params.zip vs
  let r := bindLoop l s0.cells.length (instEnv i h caps) []
  -- the clause's store records its hops `H` (5c-op-a)
  let σ' := clauseStore s0 (g.setHops s0.cells.length H) i (!h.shared) l
  have hag : StoreAgree (fun _ => False) (s0.store g) σ' :=
    ((clauseStore_agree (newCells_noCont hvs)).weaken fun _ h => h.elim).setHops
      s0.cells.length H fun hx => ⟨fun l u hcu => absurd (hx _ (hHL l u hcu).choose_spec.2) id,
        fun hl => absurd hl (Nat.lt_irrefl _)⟩
  have hagc : ∀ c, c < s0.cells.length → σ'.cells[c]? = s0.cells[c]? := fun c hc => by
    show (s0.cells ++ newCells l)[c]? = _
    exact List.getElem?_append_left hc
  have hcellsr : cellsOf r.1 = (List.range' s0.cells.length l.length).reverse := by
    simp only [r, cellsOf_bindLoop, cellsOf_instEnv, List.append_nil]
  have hcs : ∀ c ∈ r.2, c ∈ cellsOf r.1 := fun c hc => by
    simp only [r, bindLoop_cells, List.nil_append] at hc
    rw [hcellsr, List.mem_reverse]; exact hc
  have hi' : σ'.insts[i]? = some (enterInst (!h.shared) inst) := by
    show (upd s0.insts i (enterInst (!h.shared)))[i]? = _
    rw [getElem?_upd]; simp [hi]
  have hbelow : ∀ y ∈ caps, y < i := hsc.below i inst h caps (hssi ▸ hi) hkind
  have hlt0 : i < s0.insts.length := (List.getElem?_eq_some_iff.mp hi).1
  have hlt' : i < σ'.insts.length := (List.getElem?_eq_some_iff.mp hi').1
  have hunder : ∀ {Γc : Ctx} {envc : Env} {nl : Nat}, (∀ j, Enters (s0.store g) i j →
      CapEnters (s0.store g) envc j ∨ (nl ≤ j ∧ SelfLt envc j)) →
      Avoid σ' Γc envc (Enters (s0.store g) i) → Under σ' Γc envc nl r.1 :=
    fun hn ha => ⟨fun j hj => (hn j (enters_back hag.insts hlt0
        (entersEnv_clauseEnv hi' (by exact hkind) hbelow hj))).imp_left (CapEnters.mono hag.insts),
      fun m x hx => by
        rcases envInst_clauseEnv hx with rfl | hx
        · exact hlt'
        · exact Nat.lt_trans (hbelow x hx) hlt',
      ha.sub fun j hj => enters_back hag.insts hlt0
        (entersEnv_clauseEnv hi' (by exact hkind) hbelow hj)⟩
  have hrealL : Real p C σ' (PL ++ X) r.1 := by
    have hbase := real_instEnvE (p := p) (C := C) (σ := σ') (i := i) hsl hcl
      (fun j b c h1 h2 => serves_mono hag.insts (hcaps j b c h1 h2))
      (entryReal_selfE_clause hi' hkind hfind (by simpa using hact))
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
  have hrealS : Real p C σ' (Ctx.asCap (clauseCtxW p C h ce.sigs cl)) r.1 := by
    rw [hcwP]
    exact real_paramsE (X := X) cl.params.reverse (fun q hq => isMutRef_of_tyW4
      ((frag_clause hfr hmem (List.mem_of_find?_eq_some hfcl)).1 q (List.mem_reverse.mp hq))) hrealL
  -- the clause's entry context: no borrow but the parameters', which point into the frame
  have hE0 : ∀ x ∈ Ctx.asCap (clauseCtxW p C h ce.sigs cl), Entry.noRef x.2 = true ∨
      ∃ t, x.2 = .ref ⟨t, [clauseOrigin cl], false, false⟩ := by
    rw [hcwP]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
      rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, hr⟩ | ⟨h1, -⟩ <;> simp only [h1]
      · exact .inl (by simp [Entry.noRef, hr])
      · exact .inr ⟨_, rfl⟩
    · exact .inl ((Ctx.NoRef.cons (selfE_noRef h false) (plain_caps _ _).1) x hx)
  have hownS : ∀ x ∈ Ctx.asCap (clauseCtxW p C h ce.sigs cl), ∀ hn fs,
      x.2 ≠ .selfS hn (some fs) := by
    rw [hcwP]
    intro x hx hn fs he
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
      rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1] at he <;>
        cases he
    · rcases List.mem_cons.mp hx with rfl | hx
      · rcases selfE_clause_cases (p := p) h with h1 | h1 <;> simp only at he <;> rw [h1] at he <;>
          cases he
      · simp only [capsCtx, List.mem_map] at hx
        obtain ⟨⟨c, s⟩, -, rfl⟩ := hx; cases he
  have hns' : ¬ SuspAt σ'.insts i cl.op := by
    rintro ⟨inst2, h2, caps2, cl2, e1, e2, e3, e4⟩
    rw [hi'] at e1; cases e1
    rw [show (enterInst (!h.shared) inst).kind = inst.kind from rfl, hkind] at e2; cases e2
    rw [hfcl] at e3; cases e3
    rw [hns] at e4; cases e4
  have hsus : SusOK σ' (clauseCtxW p C h ce.sigs cl) r.1
      (.clause i cl.op r.2 (!h.shared) :: pre ++ base) := by
    have hsusC : SusOK σ' (clauseCtx p h ce.sigs cl) r.1
        (.clause i cl.op r.2 (!h.shared) :: pre ++ base) := by
      rw [hcc]
      refine susOK_clause hi' hkind hgi hsl hcl
        (inBodyH_push (X := [.clause i cl.op r.2 (!h.shared)]) (freshWB_of (by simp))
          (inBodyH_mono hag.insts hbody))
        (fun x hx => ?_) l s0.cells.length
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact .inr ⟨q.ty, true, rfl⟩
    exact fun x c s hl hf => hsusC x c s hl (by rw [← clauseCtxW_capSig]; exact hf)
  have hold : Ctx.Old (clauseCtx p h ce.sigs cl) := by
    rw [hcc]
    exact Ctx.Old.append (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx; rfl)
      (Ctx.Old.cons rfl (plain_caps _ _).2)
  -- each borrow parameter holds its operand, a chain below the clause through the hops recorded
  -- for it (5c-op-a)
  have hcen : ∀ y c, (y, Bind.cell c) ∉ instEnv i h caps := fun y c hm => by
    rcases mem_instEnv hm with he | ⟨c', -, he⟩ <;> cases he
  have hxE : clauseOrigin cl ≠ .stale → ∀ n rr c cell v,
      (Ctx.asCap (clauseCtxW p C h ce.sigs cl)).ent n = some (.ref rr) →
      envAt r.1 n = some (.cell c) → σ'.cells[c]? = some cell → cell.val = some v →
      ExtOK p σ' s0.cells.length rr.ty v := by
    intro hst n rr c cell v hn hce hcell hv
    have hnr : cl.kind ≠ .raise := by
      rcases clauseOrigin_cases cl with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd h2 hst
    rw [hcwP] at hn
    obtain ⟨j, q, hqj, rfl, rfl, hqr⟩ := param_at (ps := cl.params) (vs := vs) hcen
      (by simp [instEnv, capsCtx, hsl, hcl]) hn hce
    have hj : j < l.length := by
      have := (List.getElem?_eq_some_iff.mp hqj).1
      simp [l, List.length_zip]; omega
    obtain ⟨⟨pj, vj⟩, hlj⟩ : ∃ x, l[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    have hcj : σ'.cells[s0.cells.length + j]? = some ⟨pj.name, some vj, true⟩ := by
      show (s0.cells ++ newCells l)[s0.cells.length + j]? = _
      rw [List.getElem?_append_right (by simp)]
      simp [newCells, hlj]
    rw [hcj] at hcell; cases hcell
    simp only [Option.some.injEq] at hv; subst hv
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hlj
    obtain rfl : pj = q := by rw [h1] at hqj; exact Option.some.inj hqj
    have hlt : s0.cells.length < σ'.cells.length := by
      show s0.cells.length < (s0.cells ++ newCells l).length
      simp [newCells]; omega
    refine extR_sub (fun c u hcu => ⟨hlt, ?_⟩)
      (extR_mono (F := fun _ _ => False) hag.objs hagc ⟨[], rfl, by simp⟩
        (hH hnr j vj pj.ty h2 (by simp [h1])))
    show (g.setHops s0.cells.length H).hops s0.cells.length c u
    simp only [Ghost.setHops]
    exact hcu
  have hcov : Cover p σ' (clauseCtxW p C h ce.sigs cl) r.1 := by
    have hcwE : clauseCtxW p C h ce.sigs cl =
        paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
          ("self", selfE p h false) :: capsCtxW p ce.loans ce.modes h.caps ce.sigs := by
      unfold clauseCtxW; simp only [hfc, Option.map_some, Option.getD_some]; split <;> simp [hns]
    rw [hcwE]
    exact cover_clauseEnv _ hcl hsl hbelow (hcwE ▸ clauseCtxW_instBnd h ce.sigs cl)
      (InstModes.mono hag.insts hmo) (InstLoans.mono hag.insts hmo.1 hlo)
  have hrealW : RealW p C σ' (clauseCtxW p C h ce.sigs cl) r.1 s0.cells.length := by
    refine RealW.of_outerAsCap (o := clauseOrigin cl) ?_ hrealS hE0 ?_
      (by rw [hcwP]; exact selfFree_clauseEnv hlt' hbelow) (finReach_of_noOwn hownS)
      (UnitCaps.clauseW h ce.sigs cl) hcov (selfU_clauseCtxW C h ce.sigs cl)
      (fun hg x n j hn hen _ => by
        have hlt0 : i < s0.insts.length := (List.getElem?_eq_some_iff.mp hi).1
        have hx := enters_back hag.insts hlt0
          (entersEnv_clauseEnv hi' (by exact hkind) hbelow ⟨n, j, hn, hen⟩)
        exact ClausePres.mono hag.insts (clauseStore_keep s0 i _ _ x) (enters_lt hx hlt0)
          (hpresI hg x hx)) hxE
    · rcases clauseOrigin_cases cl with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp
    · rw [hcwP]
      refine copyOwned_of fun x hx t he => ?_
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
  -- a borrow value has live origins that are no local's (5c-op-b): what `clauseOsOk` lists; the
  -- handler state it names is its own where the pair says `state`, Δ_inst's where `inst` (5c-op-c)
  have hgi' : σ'.pairs i = some ce := hgi
  have hfree' : o.ty ≠ .never → o.ctx.mdFree p = true ∧
      (isRefTy o.ty = true → HandOs o.ctx.length o.os ∧
        HandRoot σ' i (OpS σ' i cl.op) (OpI σ' i cl.op) o.ctx r.1 o.os) := fun hT => by
    refine ⟨hfree hT, fun hr => ?_⟩
    have hos := clauseOk_os (hcls' cl (List.mem_of_find?_eq_some hfcl)) ho
    by_cases hk : cl.kind = .raise
    · rw [clauseOsOk_raise hos hk hr]; exact ⟨HandOs.nil _, HandRoot.nil⟩
    · have hb := (chk_bnd hfr cl.body ho (frag_clause_argsIn hfr hmem (List.mem_of_find?_eq_some hfcl))
        hcodeC).2
      rw [← (chk_gle cl.body ho).length] at hb
      refine ⟨clauseOsOk_handOs hos hr hb, fun m c hm hc => ?_⟩
      have hnr : ¬ RaiseAt σ'.insts i cl.op := by
        rintro ⟨inst2, h2, caps2, cl2, e1, e2, e3, e4⟩
        rw [hi'] at e1; cases e1
        rw [show (enterInst (!h.shared) inst).kind = inst.kind from rfl, hkind] at e2; cases e2
        rw [hfcl] at e3; cases e3
        exact hk e4
      have hst := clauseOsOk_state hos hr hm
      rw [hfc] at hst
      simp only [Option.map_some, Option.getD_some] at hst
      rcases hst with ⟨rfl, hS⟩ | ⟨hlt, hI⟩
      · have hci : c = i := by
          unfold envInst at hc; rw [envAt_clauseEnv_self hcl] at hc; simpa using hc.symm
        subst hci
        refine ⟨.refl _, fun _ => ⟨?_, ce, hgi', hS, hnr⟩, fun h' => absurd rfl h'⟩
        refine (chk_gle cl.body ho).param_false fun ie he => ?_
        obtain ⟨e, he', her⟩ := real_envAt hrealW.real (envAt_clauseEnv_self hcl)
        rw [he] at he'; cases he'
        simp [EntryReal] at her
      · have hlt' : m < caps.length := by omega
        have hcc : c = caps[m] := by
          unfold envInst at hc; rw [envAt_clauseEnv_cap hcl hlt'] at hc; simpa using hc.symm
        have hcm : c ∈ caps := hcc ▸ List.getElem_mem hlt'
        have hci : c < i := hbelow c hcm
        exact ⟨.cap hi' (by exact hkind) hcm hci (.refl _), fun h' => absurd h' (Nat.ne_of_lt hci),
          fun _ => ⟨ce, hgi', hI, hnr⟩⟩
  have hslt : ∀ {Γc : Ctx} {envc : Env}, Real p C σ' Γc envc → SelfLt envc s0.insts.length :=
    fun h => clauseStore_insts_length (g := g.setHops s0.cells.length H) s0 i _ l ▸ real_selfs_lt h
  have hexo : ExOK σ' i (!h.shared) := ⟨_, h, caps, hi', hkind, rfl⟩
  suffices hpost : Post p C
      (.eval cl.body (bindLoop (cl.params.zip vs) ({ s0 with k := pre ++ base } : State).cells.length
        (instEnv i h caps) []).1)
      { ({ s0 with k := pre ++ base } : State) with
        insts := upd ({ s0 with k := pre ++ base } : State).insts i (enterInst (!h.shared)),
        cells := ({ s0 with k := pre ++ base } : State).cells ++ newCells (cl.params.zip vs),
        k := .clause i cl.op
          (bindLoop (cl.params.zip vs) ({ s0 with k := pre ++ base } : State).cells.length
            (instEnv i h caps) []).2 (!h.shared) :: ({ s0 with k := pre ++ base } : State).k } by
    have hclm : cl ∈ h.clauses := List.mem_of_find?_eq_some hfcl
    have hps := frag_clause_noRefMut hfr hmem hclm
    split
    · have hcs0 : ∀ c ∈ r.2, s0.cells.length ≤ c := fun c hc => by
        have := hcs c hc
        rw [hcellsr, List.mem_reverse, List.mem_range'_1] at this
        exact this.1
      have hlt : ∀ v ∈ vs, ∀ l ep w, v = .ref l ep w → ∀ r, l.root = .cell r →
          r < s0.cells.length := by
        by_cases hk : cl.kind = .raise
        · -- a `raise` clause takes no borrow (`frag_raise_noRef`)
          refine argsLt_of_extR (σ := s0.store g) (R := fun _ _ => True) hps hvs
            fun j v u _ ht => ?_
          exfalso
          simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
          obtain ⟨q, hq, hqt⟩ := ht
          have := frag_raise_noRef hfr hmem hclm hk q (List.mem_of_getElem? hq)
          rw [hqt] at this; cases this
        · exact argsLt_of_extR hps hvs fun j v u hj ht => hH hk j v _ hj ht
      refine wp_naEnter_post hps hcs (paramsRoot_new (cells0 := s0.cells) rfl hcs0 ?_)
        ⟨rfl, _, h, caps, cl, hi', by exact hkind, hfcl, hns⟩
        (paramsLt_new (cells0 := s0.cells) rfl hcs0 hlt) hpost
      by_cases hk : cl.kind = .raise
      · -- a `raise` clause takes no borrow (`frag_raise_noRef`)
        refine argsRoot_of_extR (σ := s0.store g) (w := 0) (R := fun _ _ => True) hps hvs
          fun j v u _ ht => ?_
        exfalso
        simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
        obtain ⟨q, hq, hqt⟩ := ht
        have := frag_raise_noRef hfr hmem hclm hk q (List.mem_of_getElem? hq)
        rw [hqt] at this; cases this
      · exact argsRoot_of_extR hps hvs fun j v u hj ht => hH hk j v _ hj ht
    · rw [wp_pure]; exact hpost
  have hfw : NaFw ss { ({ s0 with k := pre ++ base } : State) with
      insts := upd s0.insts i (enterInst (!h.shared)), cells := s0.cells ++ newCells l,
      k := .clause i cl.op r.2 (!h.shared) :: (pre ++ base) } := by
    refine ⟨fun j inst0 hj => ?_, fun b c ⟨cell, hb, hv⟩ => ?_, fun c F j hc => by
      rw [hssn] at hc; exact hc, fun g' F hF => ?_⟩
    · rw [hssi] at hj
      show ∃ inst', (upd s0.insts i _)[j]? = some inst' ∧ inst'.kind = inst0.kind
      rw [getElem?_upd, hj]
      split
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · rw [hssc] at hb
      exact ⟨cell, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb,
        hv⟩
    · refine FreshAt.back (s := ss) (fun j inst' hj => ?_)
        (fun b c h => by rw [hssc]; exact holdsCont_app_back (newCells_noCont hvs) h)
        (fun c F j hc => by rw [hssn]; exact hc) hF
      rw [hssi]
      change (upd s0.insts i _)[j]? = some inst' at hj
      rw [getElem?_upd] at hj
      split at hj
      · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj
        exact ⟨x, hx, rfl⟩
      · exact ⟨inst', hj, rfl⟩
  have hnb' : NaBnd { ({ s0 with k := pre ++ base } : State) with
      insts := upd s0.insts i (enterInst (!h.shared)), cells := s0.cells ++ newCells l,
      k := .clause i cl.op r.2 (!h.shared) :: (pre ++ base) } := by
    refine NaBnd.stepA (pop := [top]) (push := .clause i cl.op r.2 (!h.shared) :: pre)
      (base := base) hnb hssk rfl (by simpa using htopP) hfw fun a' h' => .inl ⟨a', by
        rw [hssa]; exact h', rfl, rfl, fun x hx f hf cs' hcs' c hc => ?_, ?_⟩
    rotate_left
    · refine FreshAbove.of_not fun g' hg' F ⟨i', op', cs', ex', b', c', he, hsp, _⟩ => ?_
      rcases List.mem_cons.mp hg' with rfl | hg'
      · simp only [Frame.clause.injEq] at he
        obtain ⟨rfl, rfl, -, -⟩ := he
        obtain ⟨inst2, h2, caps2, cl2, e1, e2, e3, e4⟩ := hsp
        change (upd s0.insts i _)[i]? = _ at e1
        rw [getElem?_upd] at e1; simp only [↓reduceIte, hi, Option.map_some, Option.some.injEq] at e1
        subst e1
        rw [show (enterInst (!h.shared) inst).kind = inst.kind from rfl, hkind] at e2; cases e2
        rw [hfcl] at e3; cases e3
        rw [hns] at e4; cases e4
      · subst he; simpa [Frame.params?] using hpreN _ hg'
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [Frame.params?, Option.some.injEq] at hcs'
      subst hcs'
      have := hcs c hc
      rw [hcellsr, List.mem_reverse, List.mem_range'_1] at this
      exact Nat.lt_of_lt_of_le (hactsLt a' h' x hx) this.1
    · rw [hpreN f hf] at hcs'; cases hcs'
  have hpin : ∀ c, r.2.head? = some c → c ≤ s0.cells.length := fun c hc => by
    simp only [r, bindLoop_cells, List.nil_append] at hc
    cases hk : l.length with
    | zero => rw [hk] at hc; simp at hc
    | succ k => rw [hk, List.range'_succ] at hc; simp at hc; omega
  refine ⟨hp, hchk, hfr, ?_, ?_, ?_, hfz, hna,
    hacts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) (fun _ h => h)),
    hnb'.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
    hpd.frames (pop := [top]) (push := _ :: pre) hssk rfl
    (List.forall_mem_cons.mpr ⟨by simp [PendRef], hpreP⟩) (hpd.head_of_pop (pop := [top]) hssk
      (by simp)) hssn.symm⟩
  · refine ⟨g.setHops s0.cells.length H, clauseCtxW p C h ce.sigs cl, o.ctx, o, s0.cells.length,
      s0.insts.length, hrealW,
      ?_, by simp, by simp [length_upd],
      FinOK.asCap_iff.mp ⟨FinAll.of_noOwn hownS, FinAll.of_noOwn hownS⟩, ho,
      fun _ => Ctx.Le.refl _, ?_, ?_,
      .inl ⟨hbw.1, hbw.2, frag_clause_argsIn hfr hmem (List.mem_of_find?_eq_some hfcl)⟩, hsus,
      hcodeC⟩
    · refine ⟨?_, fun c hc => ?_⟩
      · rw [hcellsr, List.pairwise_reverse]
        exact List.pairwise_lt_range' 1 (by omega)
      · rw [hcellsr, List.mem_reverse, List.mem_range'_1] at hc; exact hc.1
    · rw [KTy]
      obtain ⟨Γc, envc, wc, nl, abc, osc, h1, hn, ha, h2, h3, h4, hnl, hfb, h6, h5⟩ := hval
      exact .inr ⟨hexo, ⟨_, hi'⟩, hcs, hpin, fun _ => ⟨hfree', Γc, envc, wc, nl, abc, osc, h1,
        hunder hn ha,
        h2, h3, h4, hslt h1.real, hnl, hfb, h6, h5⟩, fun hs => absurd hs hns'⟩
    · refine ⟨fun x hx => ?_, fun ra hra => ⟨fun hv i' hli => ?_, fun Γa hg _ hf t ht => ?_⟩⟩
      · simp only [envCaps_bindLoop] at hx
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (envCaps_instEnv hx)
        have hjl : j < ce.sigs.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; omega
        exact serves_inst (serves_mono hag.insts
          (hcaps j ce.sigs[j] x (List.getElem?_eq_getElem hjl) hj))
      · -- an `abort(v)` operand has its own `with`'s type
        have hca := harr ra hra
        rcases lookup_clauseEnv hli with ⟨c, hc⟩ | ⟨-, hc⟩ | ⟨-, j, q, c, -, -, -, hc⟩
        · cases hc
        · cases hc
          rcases clauseArrOk_cases hca with ⟨-, -, hv' | hv'⟩ | ⟨hv', -⟩
          · exact absurd hv' hv
          · exact ⟨enterInst _ inst, h, caps, ce, hi', hkind, hgi, hfind, hce, hceh, hcl,
              fun j s c h1 h2 => serves_mono hag.insts (hcaps j s c h1 h2), hfc, hv'⟩
          · exact absurd hv' hv
        · cases hc
      · -- the abort leaves the clause: its parameters are consumed, then it goes on
        have hca := harr ra hra
        have hne : o.arr ≠ [] := List.ne_nil_of_mem hra
        have hcase : (fal = true ∧ t = i) ∨ Esc σ' cl.op i t := by
          rcases ht with ⟨c, s, hlc, hfc, hca', htc⟩ | ⟨i', hli, rfl⟩
          · rcases lookup_bindLoop _ _ _ _ hlc with ⟨c', hc⟩ | hlc'
            · cases hc
            rcases clauseArrOk_cases hca with ⟨-, hs, -⟩ | ⟨-, he⟩
            · rw [hs] at hlc'; simp [instEnv, lookup] at hlc'
            · refine .inr (EscVia.imp (fun _ _ _ _ hQ o' ho' => escOps_single (hQ o' ho'))
                (escVia_of_capEsc (E := fun ce => escOps ce.escs [cl.op]) hi' hkind hgi hbelow hsl
                  hcl he ?_ hlc' hca' htc))
              have hfc' : Ctx.capSig (clauseCtx p h ce.sigs cl) ra.cap = some s := by
                rw [← clauseCtxW_capSig]; exact hfc
              refine find_append_cap (fun x hx => ?_) (hcc ▸ Ctx.find_cap_of_capSig hold hfc')
              obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
              exact .inr ⟨q.ty, true, rfl⟩
          · rcases lookup_clauseEnv hli with ⟨c, hc⟩ | ⟨hs, hc⟩ | ⟨-, j, q, c, -, -, -, hc⟩
            · cases hc
            · cases hc
              rcases clauseArrOk_cases hca with ⟨hf, -, -⟩ | ⟨-, he⟩
              · exact .inl ⟨hf, rfl⟩
              · exact absurd hs (capEsc_ne_self he)
            · cases hc
        obtain ⟨Γc, envc, wc, nl, h1, hn, ha, h2, h3, h4, hnl, hfb, h5⟩ := hU t hne hcase
        have hlb : ∃ b, lookup r.1 ra.cap = some b ∧ ∀ c, b ≠ .cell c := by
          rcases ht with ⟨c, s, hlc, -⟩ | ⟨i', hli, -⟩
          · exact ⟨_, hlc, fun _ h => by cases h⟩
          · exact ⟨_, hli, fun _ h => by cases h⟩
        obtain ⟨b, hlb, hbc⟩ := hlb
        dsimp only; rw [UTy]
        refine .inr ⟨hns', ⟨_, hi'⟩, hexo, ?_, hcs, hpin, Γc, envc, wc, nl, h1, hunder hn ha, h2, h3,
          h4,
          hslt h1.real, hnl, hfb, h5⟩
        have hg' : Ctx.GLe p (Ctx.asCap Γa) (Ctx.asCap (clauseCtxW p C h ce.sigs cl)) := hg.asCap
        have hf' : (Ctx.asCap Γa).abortFreeTo p ra.cap = true := by
          rw [Ctx.abortFreeTo_asCap]; exact hf
        rw [← Ctx.mdFree_asCap]
        have hrealS' := hrealS
        rw [hcwP] at hrealS' hg'
        refine mdFree_of_abortFreeToE (fun x hx => ?_) (fun x hx => ?_) hrealS' hg' hlb hbc hf'
        · obtain ⟨q, -, rfl⟩ := paramsCtx_mem hx
          rcases paramE_cases q.ty (clauseOrigin cl) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp only [h1]
          · exact .inl ⟨q.ty, true, rfl⟩
          · exact .inr ⟨_, rfl⟩
        · simp only [List.mem_cons, capsCtx, List.mem_map] at hx
          rcases hx with rfl | ⟨⟨c, s⟩, -, rfl⟩
          · rcases selfE_clause_cases (p := p) h with h1 | h1
            · exact .inl h1
            · exact .inr (.inr ⟨_, h1⟩)
          · exact .inr (.inl ⟨s, rfl⟩)
  · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, hobjs ▸ h1, h2⟩
    have := hcnt o
    have hpo : pre.flatMap frameObjs = [] := by
      simp only [List.flatMap_eq_nil_iff]; exact fun g hg => (hpre g hg).2.2
    simp only [heldObjs, modeObjs, frameObjs, cellObjs_append,
      cellObjs_newCells _ _ hplen, List.flatMap_cons, List.flatMap_append, hpo,
      instObjs_upd_same (f := enterInst _) (fun _ => rfl),
      List.count_append, List.nil_append] at this ⊢
    omega
  · refine inv_enter (s := ss) (top := top) (base := base) (push := pre) hsc hssk htop htopR hit
      (hssi ▸ hi) hkind (by rw [hssi]) rfl (fun g hg => ⟨(hpre g hg).1, (hpre g hg).2.1⟩)
      hpreR (fun x hx => ?_) hns' (fun c hc => ?_) ⟨hssn.symm, fun c cell k hc hv hk =>
        hag.contc c cell k (by show s0.cells[c]? = _; rw [← hssc]; exact hc) hv
          (by show k < s0.conts.length; rw [← hssn]; exact hk), fun c cell' k hc hv => ?_,
        by show ss.cells.length ≤ (s0.cells ++ newCells l).length; rw [hssc]; simp,
        hssp.symm, fun o ob h => ⟨ob, by rw [← hsso]; exact h, rfl⟩⟩
    · simp only [modeCaps, envCaps_bindLoop] at hx
      exact envCaps_instEnv hx
    · have := hcs c hc
      rw [hcellsr, List.mem_reverse, List.mem_range'_1] at this
      show c < (s0.cells ++ newCells l).length
      simp [newCells]; omega
    · obtain ⟨cell, h1, h2⟩ := hag.holds c cell' k hc hv
      exact ⟨cell, hssc ▸ h1, h2⟩

theorem real_envCaps {σ : Store} : ∀ {Γ : Ctx} {env : Env}, Real p C σ Γ env →
    ∀ i ∈ envCaps env, ∃ inst, σ.insts[i]? = some inst
  | [], [], _, _, h => by simp [envCaps] at h
  | (_, e) :: Γ, (_, b) :: env, ⟨_, he, hr⟩, i, h => by
    cases b with
    | cap j =>
      simp only [envCaps, List.mem_cons] at h
      rcases h with rfl | h
      · cases e <;> simp only [EntryReal] at he
        · exact serves_inst he
        · exact serves_inst he
      · exact real_envCaps hr i h
    | _ => exact real_envCaps hr i (by simpa [envCaps] using h)
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => absurd h id

theorem payOK_store {σ σ' : Store} {u : Unwind} (ho : σ'.objs = σ.objs) (hi : σ'.insts = σ.insts)
    (hp : σ'.pairs = σ.pairs) (hc : σ.cells.length ≤ σ'.cells.length) (h : PayOK p C σ u) :
    PayOK p C σ' u :=
  payOK_mono (InstsLe.of_eq hi hp) (ObjsLe.of_objs ho hc (by rw [hi]; exact Nat.le_refl _)) h

/-! ## Crossing a frame -/

/-- A clause frame whose cells hold nothing that must be destroyed holds no fresh continuation. -/
theorem not_freshAt_inert {s : State} {i : Nat} {op : String} {cs : List Nat} {ex : Bool}
    {w : Nat} {env : Env} (h : InertCells p (s.store g) w env cs) :
    ∀ F, ¬ FreshAt s (.clause i op cs ex) F := by
  rintro F ⟨i', op', cs', ex', b, c, he, -, hb, ⟨cell, hc, hv⟩, -⟩
  cases he
  obtain ⟨⟨cell', h1, h2⟩, -⟩ := h b (List.mem_of_getLast? hb)
  change s.cells[b]? = some cell' at h1
  rw [hc] at h1; cases h1
  exact (h2 _ hv).1

/-- The frame of a clause that does not suspend holds no continuation. -/
theorem not_freshAt_notSusp {s : State} {i : Nat} {op : String} {cs : List Nat} {ex : Bool}
    (h : ¬ SuspAt s.insts i op) : ∀ F, ¬ FreshAt s (.clause i op cs ex) F := by
  rintro F ⟨i', op', cs', ex', b, c, he, hs, -⟩
  cases he; exact h hs

/-- A frame that is not a clause's or a `resumeRet` is kept by the logical stack. -/
theorem plainF_other {s : State} {f : Frame} (h1 : ∀ i l cn, f ≠ .resumeRet i l cn)
    (h2 : ∀ i op cs ex, f ≠ .clause i op cs ex) : PlainF s f :=
  ⟨h1, fun _ ⟨i, op, cs, ex, _, _, he, _⟩ => h2 i op cs ex he⟩

/-- Without `finally` (`certOk`: no field needs destruction), `finishWith` drops every present
field without a monitor. -/
theorem finish_dropOK_all {s : State} (hp : s.prog = p) (hf : FieldInv s) {i : Nat} {inst : Inst}
    {h : HandlerDecl} {caps : List Nat} (hi : s.insts[i]? = some inst)
    (hk : inst.kind = .user h caps) (hmd : ∀ q ∈ h.fields, md p q.ty = false)
    (g : Ghost) : ∀ n v, (n, some v) ∈ inst.fields → DropOK p (s.store g) v := by
  subst hp
  refine finish_dropOK hf hi hk (fun f v hv => ?_) g
  have hm := fieldAt_name hv
  have hfi := hf i inst hi
  simp only [hk] at hfi
  rw [hfi.1] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  exact ⟨q, hq, rfl, hmd q hq⟩

/-- After `finally` (`FinDone`), `finishWith` drops every present field without a monitor. -/
theorem finish_dropOK_fin' {s : State} (hp : s.prog = p) (hf : FieldInv s) {Γ : Ctx} {env : Env}
    {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    (hr : Real p C (s.store g) Γ env) (hd : FinDone p (s.store g) Γ env i)
    (hi : s.insts[i]? = some inst) (hk : inst.kind = .user h caps) :
    ∀ n v, (n, some v) ∈ inst.fields → DropOK p (s.store g) v := by
  subst hp; exact finish_dropOK_fin hf hr hd hi hk

/-- A handler without fields: `finally` is done with them. -/
theorem finDone_nil {σ : Store} {Γ : Ctx} {env : Env} {i : Nat} {inst : Inst} {h : HandlerDecl}
    {caps : List Nat} (hi : σ.insts[i]? = some inst) (hk : inst.kind = .user h caps)
    (hnil : h.fields = []) : FinDone p σ Γ env i := fun inst' h' caps' hi' hk' hne => by
  rw [hi] at hi'; cases hi'
  rw [hk] at hk'; cases hk'
  exact absurd hnil hne

/-- Ending cells that hold nothing that must be destroyed. -/
theorem storeAgree_kill_safe {S : Nat → Prop} {σ : Store} {l : List Nat} {acts' : List Act}
    {par' wv' : List Nat} (h : ∀ c, S c → c ∉ l) (hl : ∀ c ∈ l, CellSafe p σ c) :
    StoreAgree S σ ⟨killCells σ.cells l, σ.objs, σ.insts, σ.gh, σ.conts, σ.writes, acts', par', wv'⟩ :=
  storeAgree_kill σ.cells l σ.objs σ.insts σ.gh σ.conts h fun c hc => cellSafe_noCont (hl c hc)

/-- A step that pops the head frame `f` and pushes `push`, none holding a pending borrow, keeping
the continuations: the new stack holds none, whatever the mode. -/
theorem PendShape.pop1 {s s' : State} {f : Frame} {k : List Frame} (h : PendShape s)
    (hk : s.k = f :: k) (push : List Frame) (hk' : s'.k = push ++ k := by rfl)
    (hpush : ∀ g ∈ push, ¬ PendRef g := by first | exact List.forall_mem_nil _ | simp [PendRef])
    (hc : s'.conts = s.conts := by rfl) : PendShape s' :=
  h.frames (pop := [f]) hk hk' hpush (h.head_of_pop (pop := [f]) hk (by simp)) hc

set_option maxHeartbeats 400000 in
theorem wp_unwind {s : State} {u : Unwind} {f : Frame} {k : List Frame} (hwf : WfState p C s)
    (hm : s.mode = .unwind u) (hk : s.k = f :: k) :
    WP (unwindFrame f u) { s with k := k } fun m s' => WfState p C { s' with mode := m } := by
  have hc := hwf.config
  simp only [Config, hm, hk] at hc
  obtain ⟨g, hpay, Γ, env, w, n, hreal, henv, hw, hn, hfb, hu⟩ := hc
  have hobj := hwf.objects
  have hfbk : FinOK Γ env n (f :: k) := hk ▸ hfb
  have hck := check₂_spec hwf.checked
  have hp : ({ s with k := k } : State).prog = p := hwf.prog
  -- The unwind goes on below `f` from `Γ'`, in a store that agrees on `env'`'s cells.
  have fin : ∀ (cells' : List Cell) (acts' : List Act) (Γ' : Ctx) (env' : Env) (w' n' : Nat),
      liveFree f = true → (∀ a ∈ acts', a ∈ s.acts) →
      (∀ i l cn, f ≠ .resumeRet i l cn) →
      Kept s { s with k := k, cells := cells', acts := acts', mode := .unwind u } →
      (∀ o, (heldObjs { s with k := k, cells := cells', acts := acts', mode := .unwind u }).count o ≤
        (heldObjs s).count o) →
      RealW p C ⟨cells', s.objs, s.insts, g, s.conts, s.writes, acts', s.parent, s.writeVia⟩ Γ' env' w' →
      EnvOK w' env' →
      w' ≤ cells'.length → n' ≤ s.insts.length → FinOK Γ' env' n' k →
      UTy p C ⟨cells', s.objs, s.insts, g, s.conts, s.writes, acts', s.parent, s.writeVia⟩ u.target
        Γ' env' w' n' k →
      NaBnd { s with k := k, cells := cells', acts := acts' } →
      WfState p C { s with k := k, cells := cells', acts := acts', mode := .unwind u } := by
    intro cells' acts' Γ' env' w' n' hpl hac hpR hkept hcnt hr he hw' hn' hfb' hk' hnb
    have hinv := inv_step (s := s)
      (s' := { s with k := k, cells := cells', acts := acts', mode := .unwind u })
      (pop := [f]) (push := []) rfl (by rw [hk]; rfl) rfl (by simpa using hpl) (by simp)
      (by intro x hx; simp [modeCaps] at hx) hkept (by simpa using hpR) (by simp) hwf.scope
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ?_,
      objInv_le hobj hcnt fun o _ ob h1 h2 => ⟨ob, h1, h2⟩, hinv, hwf.frozen, hwf.noalias,
      fun a ha => hwf.acts a (hac a ha), hnb.same rfl (NaFw.of_eq rfl rfl rfl) rfl,
      hwf.pend.pop1 hk []⟩
    exact ⟨g, payOK_store (σ := (s.store g)) rfl rfl rfl hkept.len hpay, Γ', env', w', n', hr, he,
      hw', hn', hfb', hk'⟩
  have hpwU : PinWalk (s.store g) s.k w := by rw [hk]; exact uty_pinWalk hu
  cases f <;> simp only [UTy] at hu <;> try exact absurd hu id
  all_goals simp only [unwindFrame]
  -- frames that hold nothing
  case let_ | seq | if_ | binR | binL | event | abort | match_ | resume | assign =>
    rw [wp_pure]
    refine fin s.cells s.acts Γ env w n rfl (fun _ h => h) (fun _ _ _ h => nomatch h)
      (Kept.of_eq rfl rfl) (fun o => ?_)
      hreal henv hw hn (hfbk.pop fun _ _ h => nomatch h) hu
      (hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) (by simp [Frame.params?]) fun _ h => h)
    simp [heldObjs, hk, frameObjs, hm, modeObjs]
  -- A scope's end, or an inert one of a clause that resumed: its cells hold nothing to destroy.
  case cells cs =>
    obtain ⟨Γ0, env0, hsafe, hcs, hr0, he0, hfb0, hu0⟩ : ∃ Γ0 env0,
        (∀ c ∈ cs, CellSafe p (s.store g) c) ∧ (∀ c ∈ cs, w ≤ c ∧ c ∉ cellsOf env0) ∧
        RealW p C (s.store g) Γ0 env0 w ∧ EnvOK w env0 ∧ FinOK Γ0 env0 n k ∧
        UTy p C (s.store g) u.target Γ0 env0 w n k := by
      rcases hu with ⟨env0, Γ0, hpre, hk0⟩ | ⟨hi, hk0⟩
      · obtain ⟨hpw, hwle⟩ := henv
        have hcells := cellsPre_cellsOf hpre
        rw [hcells] at hpw
        refine ⟨Γ0, env0, fun c hc => cellsPre_safe (P := fun e => e.free p = true)
          (σ := s.store g) (fun e c' he hf => cellSafe_of_entry he hf) hpre hreal.real c
          (by simpa using hc), fun c hc => ⟨hwle c (by rw [hcells]; simpa using .inl hc), fun h =>
          Nat.lt_irrefl c ((List.pairwise_append.1 hpw).2.2 c (by simpa using hc) c h)⟩,
          realW_cellsPre hpre hreal, ⟨(List.pairwise_append.1 hpw).2.1,
          fun c hc => hwle c (by rw [hcells]; exact List.mem_append_right _ hc)⟩,
          FinOK.of_cellsPre hpre (hfbk.pop fun _ _ h => nomatch h), hk0⟩
      · exact ⟨Γ, env, fun c hc => (hi c hc).1, fun c hc => ⟨(hi c hc).2.1, (hi c hc).2.2⟩, hreal,
          henv, (hfbk.pop fun _ _ h => nomatch h), hk0⟩
    rw [wp_bind]
    refine wp_endCells cs hp hsafe ?_
    rw [wp_pure]
    have hag : ∀ S : Nat → Prop, (∀ c, S c → c ∉ cs.reverse) → StoreAgree S (s.store g)
        ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
          s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩ := fun S hS =>
      storeAgree_kill_safe hS fun c hc => hsafe c (List.mem_reverse.mp hc)
    have hagw := hag (· < w) fun c h hc => by have := (hcs c (List.mem_reverse.mp hc)).1; omega
    have hag0 := hag (fun c => c ∈ cellsOf env0 ∨ c < w) fun c h hc => h.elim
      (fun h => (hcs c (List.mem_reverse.mp hc)).2 h)
      (fun h => by have := (hcs c (List.mem_reverse.mp hc)).1; omega)
    refine fin _ _ Γ0 env0 w n rfl (fun _ h => (List.mem_filter.mp h).1) (fun _ _ _ h => nomatch h)
      (Kept.of_agree hagw) (fun o => ?_)
      (realW_mono hag0 (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hr0) he0
      (by simpa [length_killCells] using hw)
      hn hfb0 (uty_mono_keep (hagw.e0 rfl) (InstKeep.of_insts rfl) (PendFz.of_killCells rfl rfl) hu0)
      (hwf.nabnd.pop0 hk rfl (NaFw.kill (g := g) rfl (fun c hc => hsafe c (List.mem_reverse.mp hc))
        rfl rfl) (by simp [Frame.params?]) fun _ h => (List.mem_filter.mp h).1)
    have := count_cellObjs_kill o cs.reverse s.cells
    simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.count_append, List.nil_append,
      List.flatMap_cons]
    omega
  case call cs =>
    obtain ⟨hmd, hcs, -, Γc, envc, wc, nl, hrc, -, henvc, hltc, hwc, -, hnl, hfbc, hk0⟩ := hu
    have hsafe : ∀ c ∈ cs, CellSafe p (s.store g) c := fun c hc =>
      cellSafe_of_real hreal.real hmd c (hcs c hc)
    rw [wp_bind]
    refine wp_endCells cs hp hsafe ?_
    rw [wp_pure]
    have hagree : StoreAgree (· < w) (s.store g)
        ⟨killCells s.cells cs.reverse, s.objs, s.insts, g, s.conts, s.writes,
          s.acts.filter fun a => !cs.contains a.cell, s.parent, s.writeVia⟩ :=
      storeAgree_kill_safe (fun c h hc => by
        have := henv.2 c (hcs c (by simpa using hc)); omega) fun c hc => hsafe c (by simpa using hc)
    refine fin _ _ Γc envc wc nl rfl (fun _ h => (List.mem_filter.mp h).1)
      (fun _ _ _ h => nomatch h) (Kept.of_agree hagree) (fun o => ?_)
      (realW_mono (hagree.weaken (cellsOr_lt hltc hwc)) (SelfKeep.of_insts rfl) (FldAll.of_insts rfl).ref hrc)
      henvc
      (by show wc ≤ (killCells s.cells cs.reverse).length; rw [length_killCells]; omega)
      (Nat.le_trans hnl hn) hfbc
      (uty_mono_keep ((hagree.weaken fun c h => Nat.lt_of_lt_of_le h hwc).e0 rfl)
        (InstKeep.of_insts rfl) (PendFz.of_killCells rfl rfl) hk0)
      (hwf.nabnd.popCall hk rfl (NaFw.kill (g := g) rfl
        (fun c hc => hsafe c (List.mem_reverse.mp hc)) rfl rfl) rfl)
    have := count_cellObjs_kill o cs.reverse s.cells
    simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.count_append, List.nil_append,
      List.flatMap_cons]
    omega
  case args rest done env' t =>
    obtain ⟨hdone, hk0⟩ := hu
    rw [wp_bind]
    refine wp_dropAll (g := g) _ done hp (fun v hv => ?_) ?_
    · obtain ⟨t, h1, h2⟩ := hdone v hv
      exact dropOK_of_vty h1 h2
    rw [wp_pure]
    refine fin s.cells s.acts Γ env w n rfl (fun _ h => h) (fun _ _ _ h => nomatch h)
      (Kept.of_eq rfl rfl) (fun o => ?_)
      hreal henv hw hn (hfbk.pop fun _ _ h => nomatch h) hk0
      (hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) (by simp [Frame.params?]) fun _ h => h)
    simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.count_append, List.flatMap_cons]
    omega
  -- A clause left by an abort, or an inert one that resumed, ends its cells and gives an
  -- exclusive handler's loan back.
  case clause i op cs ex =>
    obtain ⟨Γ', env', w', n', hex, hsafe, hcs, hr', he', hw', hn', hfb', hfr, hu'⟩ : ∃ Γ' env' w' n',
        ExOK (s.store g) i ex ∧
        (∀ c ∈ cs, CellSafe p (s.store g) c) ∧ (∀ c ∈ cs, w' ≤ c ∧ c ∉ cellsOf env') ∧
        RealW p C (s.store g) Γ' env' w' ∧ EnvOK w' env' ∧ w' ≤ s.cells.length ∧
        n' ≤ s.insts.length ∧ FinOK Γ' env' n' k ∧ (∀ F, ¬ FreshAt s (.clause i op cs ex) F) ∧
        UTy p C (s.store g) u.target Γ' env' w' n' k := by
      rcases hu with ⟨-, hex, hi, hk0⟩ |
          ⟨hns, -, hex, hmd, hcs, -, Γc, envc, wc, nl, hrc, -, henvc, hltc, hwc, -, hnl, hfbc, hk0⟩
      · exact ⟨Γ, env, w, n, hex, fun c hc => (hi c hc).1,
          fun c hc => ⟨(hi c hc).2.1, (hi c hc).2.2⟩, hreal, henv, hw, hn,
          (hfbk.pop fun _ _ h => nomatch h),
          not_freshAt_inert hi, hk0⟩
      · refine ⟨Γc, envc, wc, nl, hex, fun c hc => cellSafe_of_real hreal.real hmd c (hcs c hc),
          fun c hc => ?_, hrc, henvc, by omega, by omega, hfbc, not_freshAt_notSusp hns, hk0⟩
        have := henv.2 c (hcs c hc)
        exact ⟨by omega, fun h => by have := hltc c h; omega⟩
    rw [wp_bind]
    refine wp_endCells cs hp hsafe ?_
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
    have hag0 := hag (fun c => c ∈ cellsOf env' ∨ c < w') fun c h hc => h.elim
      (fun h => (hcs c (List.mem_reverse.mp hc)).2 h)
      (fun h => by have := (hcs c (List.mem_reverse.mp hc)).1; omega)
    have hkeep : ∀ j, InstKeep p (s.store g) σ' j :=
      InstKeep.of_upd (σ := s.store g) (σ' := σ') rfl (fun _ => ⟨rfl, rfl⟩)
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, payOK_mono hagw.insts hagw.objs hpay, Γ', env', w',
      n', realW_mono hag0 (SelfKeep.of_keep hkeep)
        (FldAll.of_upd (σ := s.store g) (σ' := σ') (f := exitInst ex) rfl
          fun _ => ⟨rfl, fun _ => .inl rfl⟩).ref hr',
      he',
      (by show w' ≤ (killCells s.cells cs.reverse).length; rw [length_killCells]; omega),
      (by show n' ≤ (upd s.insts i _).length; rw [length_upd]; exact hn'),
      hfb',
      uty_mono_keep ⟨hagw, .upd_state (i := i) (f := exitInst ex)
        (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩ hkeep (PendFz.of_killCells rfl rfl) hu'⟩, ?_, ?_, hwf.frozen,
        hwf.noalias, NaOK.filter hwf.acts rfl (NaKeep.upd rfl rfl (fun _ => rfl) (fun _ h => h)),
      hwf.nabnd.popClause (g := g) hk rfl
        ((NaFw.kill (s' := { s with cells := killCells s.cells cs.reverse }) (g := g) rfl
          (fun c hc => hsafe c (List.mem_reverse.mp hc)) rfl rfl).trans
          (NaFw.upd (s := { s with cells := killCells s.cells cs.reverse }) rfl (fun _ => rfl) rfl
            rfl)) hsafe rfl,
      hwf.pend.pop1 hk []⟩
    · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have := count_cellObjs_kill o cs.reverse s.cells
      simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.count_append, List.nil_append,
        List.flatMap_cons, instObjs_upd_same (f := exitInst ex) (fun _ => rfl)]
      omega
    · exact inv_exit hwf.scope hk hex.shared_eq rfl rfl rfl hfr (Kept.of_agree (g := g) hagw)
  -- Below resumed frames: the resuming clause gets its loan back, and the unwind goes on through
  -- its inert scope ends.
  case resumeRet i l cn =>
    rw [wp_bind]
    refine wp_modifyInst _ _ ?_
    rw [wp_pure]
    have hle : InstsLe (s.store g) ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g,
        s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
      instsLe_upd (f := fun x => { x with loan := l }) (fun _ => rfl) rfl rfl
    have hag : ∀ S, StoreAgree S (s.store g)
        ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts, s.writes, s.acts,
          s.parent, s.writeVia⟩ :=
      fun S => storeAgree_insts rfl rfl hle rfl
    have hkeep : ∀ j, InstKeep p (s.store g)
        ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts, s.writes, s.acts,
          s.parent, s.writeVia⟩ j :=
      InstKeep.of_upd rfl (fun _ => ⟨rfl, rfl⟩)
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, payOK_mono hle (hag fun _ => False).objs hpay, Γ,
      env, w, n, realW_mono (hag _) (SelfKeep.of_keep hkeep)
        (FldAll.of_upd (σ := s.store g)
          (σ' := ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts,
            s.writes, s.acts, s.parent, s.writeVia⟩)
          (f := fun x => { x with loan := l }) rfl fun _ => ⟨rfl, fun _ => .inl rfl⟩).ref
        hreal, henv, hw,
      (by show n ≤ (upd s.insts i _).length; rw [length_upd]; exact hn),
      (hfbk.pop fun _ _ h => nomatch h),
      uty_mono_keep ⟨hag _, .upd_state (i := i) (f := fun x => { x with loan := l })
        (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩ hkeep (PendFz.of_same rfl rfl) hu⟩, ?_, ?_, hwf.frozen,
        hwf.noalias, hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) (fun _ h => h)),
      hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) (by simp [Frame.params?])
        fun _ h => h,
      hwf.pend.pop1 hk []⟩
    · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      simp [heldObjs, hk, frameObjs, hm, modeObjs,
        instObjs_upd_same (f := fun x => { x with loan := l }) (fun _ => rfl)]
    · exact inv_bridge hwf.scope hk rfl rfl rfl (Kept.of_agree (g := g) (hag fun _ => False))
  -- W-GuardMoved: the guard runs on the abort's own context, its locals owned again; it runs as
  -- cleanup and must not abort.
  case guard gd env' =>
    obtain ⟨rfl, Γ0, A, og, hle, hchk, hab, hgle, hbnd, hw2, hsus, hty, hpb⟩ := hu
    rw [wp_bind]; refine wp_push _ ?_
    rw [wp_pure]
    have hinv := inv_step (s := s) (s' := { s with k := .cleanup u :: k, mode := .eval gd env' })
      (pop := [.guard gd env']) (push := [.cleanup u]) rfl (by rw [hk]; rfl) rfl (by simp [liveFree])
      (by simp [frameInst]) (by
        rintro x (hx | ⟨f, hf, hx⟩)
        · exact .inr ⟨_, List.mem_singleton_self _, by simpa [modeCaps, frameCaps] using hx⟩
        · simp at hf; subst hf; simp [frameCaps] at hx) (Kept.of_eq rfl rfl) (by simp) (by simp)
      hwf.scope
    have hog : og.arr = [] := by simpa [Out.ab] using hab
    -- the record the arrival is below, with the guard's locals given back and the borrows into
    -- the guarded code's ended blocks dead, is realized where the abort crosses the guard
    have hrA := realW_le hle hreal
    have hrv : RealW p C (s.store g) (Ctx.restore A Γ0).prune env' w :=
      realW_prune (RealW.pw (Ctx.Pw.weaker_restore A Γ0) (real_restore hrA.real) hrA)
    have hfbv : FinOK (Ctx.restore A Γ0).prune env' n (.cleanup u :: k) :=
      FinOK.cons _ ((FinOK.gle (Ctx.GLe.prune (p := p) _)).2 (finOK_restore
        (FinOK.le hle ⟨hfb.1, hfbk.2.pop fun _ _ h => nomatch h⟩)))
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ?_, ?_, hinv, hwf.frozen, hwf.noalias, hwf.acts,
      hwf.nabnd.step (pop := [.guard gd env']) (push := [.cleanup u]) (by rw [hk]; rfl) rfl
        (by simp [Frame.params?]) (by simp [Frame.params?]) (NaFw.of_eq rfl rfl rfl)
        fun a' h' => ⟨a', h', rfl, rfl⟩,
      hwf.pend.pop1 hk [.cleanup u]⟩
    · refine ⟨g, (Ctx.restore A Γ0).prune, og.ctx, og, w, n, hrv, henv, hw, hn, hfbv, hchk,
        fun _ => Ctx.Le.refl _, ?_, by rw [hog]; exact ⟨real_envCaps hrv.real,
          fun r hr => by simp at hr⟩, .inl ⟨hw2.1, hw2.2.1.gle hgle, hw2.2.2⟩,
        susOK_push (X := [.cleanup u]) (freshWB_of (by simp)) (susOK_gle hgle hsus), hbnd⟩
      rw [KTy]
      exact ⟨hab, hpay, hty, hpb⟩
    · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.flatMap_cons, List.count_append,
        List.nil_append]
      omega
  -- The `with` body's end: an unwind to another instance passes; one to this `with` delivers its
  -- `abort(v)` value or a cancel's `()`, or runs the `raise` clause there.
  case withBody i =>
    obtain ⟨⟨inst', h, caps, hi', hk'⟩, hbody, x, e0, env0, Γ0, rfl, rfl, hwn, hso, hpass,
      hhere⟩ := hu
    change s.insts[i]? = some inst' at hi'
    by_cases hti : u.target = i
    · have hne : (u.target != i) = false := by simp [hti]
      simp only [hne, Bool.false_eq_true, ite_false]
      obtain ⟨ce, hgce, hfind, hce, hceh, hcl, hcaps, hfcw, Γk, hle, hkk, hesc⟩ :=
        withInst_at (hhere hti) hi' hk'
      have hreal0 : RealW p C (s.store g) Γ0 env0 w :=
        hreal.uncons fun _ h => by cases h
      have hfb0 : FinOK Γ0 env0 n k :=
        ⟨(FinAll.cons_iff.mp hfb.1).2, (FinAll.cons_iff.mp (hfbk.2.pop fun _ _ h => nomatch h)).2⟩
      have henv0 : EnvOK w env0 := ⟨henv.1, fun c hc => henv.2 c hc⟩
      -- the `with` takes a value of its type (with no origins), from its body's stack
      have hdeliver : ∀ v : Value, VTy p (s.store g) v ce.wty → isRefTy ce.wty = false →
          valObjs v = payObjs u.payload → WfState p C { s with k := k, mode := .ret v } := by
        intro v hv hnr hvo
        refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γk, env0, ce.wty, [], false, w, n,
          realW_le hle hreal0, henv0, hw, hn, FinOK.le hle hfb0,
          ValW.of_vty hv hnr, hkk⟩, ?_, ?_, hwf.frozen, hwf.noalias, hwf.acts,
          hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) (by simp [Frame.params?]) fun _ h => h,
          hwf.pend.pop1 hk []⟩
        · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
          simp [heldObjs, hk, frameObjs, hm, modeObjs, hvo]
        · exact inv_pop (s := { s with mode := .ret v }) (push := []) rfl rfl hk rfl
            (by simp [liveFree]) (by simp) (by rintro x (hx | ⟨g, hg, -⟩) <;> simp_all [modeCaps])
            (Kept.of_eq rfl rfl) (fun _ _ _ h => nomatch h) (by simp)
            (inv_same (s := s) rfl rfl (by simp [modeCaps]) (Kept.of_eq rfl rfl) hwf.scope)
      unfold PayOK at hpay
      cases hpl : u.payload with
      | cancel =>
        rw [hpl] at hpay
        rw [hti] at hpay
        obtain ⟨ce', hgce', -, -, -, -, -, -, hv⟩ := withInst_at hpay hi' hk'
        have hce' : ce = ce' := by
          change g.pairs i = some ce at hgce; change g.pairs i = some ce' at hgce'
          rw [hgce] at hgce'; exact Option.some.inj hgce'
        subst hce'
        simp only
        rw [wp_pure]
        exact hdeliver .unit (by rw [hv]; trivial) (by rw [hv]; rfl) (by simp [valObjs, payObjs, hpl])
      | abort v =>
        rw [hpl] at hpay
        rw [hti] at hpay
        obtain ⟨ce', hgce', -, -, -, -, -, -, hv⟩ := withInst_at hpay hi' hk'
        have hce' : ce = ce' := by
          change g.pairs i = some ce at hgce; change g.pairs i = some ce' at hgce'
          rw [hgce] at hgce'; exact Option.some.inj hgce'
        subst hce'
        simp only
        rw [wp_pure]
        exact hdeliver v hv.1 hv.2 (by simp [payObjs, hpl])
      | raise op as =>
        rw [hpl] at hpay
        rw [hti] at hpay
        rcases hpay with ⟨inst2, e2, h2, h3⟩ | hpay
        · change s.insts[i]? = _ at h2
          rw [hi'] at h2; cases h2; rw [hk'] at h3; cases h3
        obtain ⟨ce', -, -, hce', hceh', -, -, -, cl, hfcl, hkcl, hclen, hvs⟩ := withInst_at hpay hi' hk'
        simp only
        rw [wp_bind]
        refine wp_instAt i fun inst2 hi2 => ?_
        change s.insts[i]? = some inst2 at hi2
        rw [hi'] at hi2; cases hi2
        rw [hk']
        simp only [hfcl]
        have hop : cl.op = op := by simpa using List.find?_some hfcl
        have hxk := hasRaise_of_raise (List.mem_of_find?_eq_some hfind)
          (List.mem_of_find?_eq_some hfcl) hkcl
        -- the `raise` clause runs above `withOuter`, its value is the `with`'s
        obtain ⟨h', hf', hok, -⟩ := certOk_spec (hck.2.2.2 ce hce)
        rw [hceh, hfind] at hf'; cases hf'
        obtain ⟨-, -, hcls'⟩ := handlerOk_spec hok
        obtain ⟨od, -, -, hpty, o, ho, hoout⟩ :=
          clauseOk_spec (hcls' cl (List.mem_of_find?_eq_some hfcl))
        rw [hkcl] at hoout
        simp only [clauseOutOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hoout
        obtain ⟨harr, hoty⟩ := hoout
        have hvs' : ∀ (j : Nat) v, as[j]? = some v → ∃ tj, (cl.params.map (·.ty))[j]? = some tj ∧
            VTy p (s.store g) v tj := by
          intro j v hj
          have hjl : j < cl.params.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; omega
          exact ⟨cl.params[j].ty, by simp [hjl], hvs j cl.params[j] v (by simp [hjl]) hj⟩
        -- a `raise` clause's parameters are dead: it records no hop
        let σ' := clauseStore s (g.setHops s.cells.length fun _ _ => False) i (!h.shared)
          (cl.params.zip as)
        have hag : StoreAgree (· < s.cells.length) (s.store g) σ' :=
          clauseStore_agreeH (s0 := s) (newCells_noCont hvs') (fun _ h => h) fun _ _ _ h => h.elim
        have hagw : StoreAgreeE p (· < w) (· = i) (s.store g) σ' :=
          (clauseStore_agreeEH (s0 := s) hag
            (clauseStore_fieldsTy (s0 := s) hwf.prog hwf.scope.fields rfl rfl rfl)).weaken
            fun c h => Nat.lt_of_lt_of_le h hw
        have hEi : ∀ j, (· = i) j → EntersEnv (s.store g) env0 j ∨ n ≤ j :=
          fun j hj => .inr (by subst hj; exact hwn.1)
        have hce0 : RefEnt Γ0 env0 (s.store g) σ' :=
          RefEnt.of_avoid (E := (· = i)) (fun j hne g inst hj => by
              obtain ⟨inst', h1, h3, h2, -⟩ := hagw.inE.same j inst hj hne
              exact ⟨inst', h1, h2, .inl (by simp [FieldAt, h3])⟩)
            ((avoid_of_selfLt hreal0 hwn.2.1).sub fun j hj => by subst hj; exact Nat.le_refl _)
        have hnest : ∀ j, Enters (s.store g) i j →
            CapEnters (s.store g) env0 j ∨ (n ≤ j ∧ SelfLt env0 j) := fun j hj =>
          (hwn.2.2 j hj).elim (fun h => by subst h; exact .inr ⟨hwn.1, hwn.2.1⟩) .inl
        refine wp_enterClause (s0 := { s with k := k }) (ss := s) (sx := s) (top := .withBody i)
          (pre := []) (base := k) (fal := false) hp hwf.checked hwf.frag hwf.frozen hwf.noalias
          hwf.acts hwf.scope hwf.pend hk rfl
          rfl rfl
          rfl rfl
          (fun _ _ _ h => nomatch h) (by simp [liveFree]) (by simp [frameInst, frameCaps])
          (by simp) (by simp) (by simp) hbody hi' hk' (ScopeInv.active_withBody hwf.scope hk hi')
          hfind hce
          hceh hcl hgce hfcw hcaps
          (InstModes.of_raise hwf.frag hxk fun c hc => Nat.lt_trans
            (hwf.scope.below i inst' h caps hi' hk' c hc) (List.getElem?_eq_some_iff.mp hi').1)
          (InstLoans.of_raise hwf.frag hxk)
          (fun hg x hx => by
            rcases hwn.2.2 x hx with hxi | ⟨l, c, hl, hen⟩
            · intro inst2 hd2 caps2 hi2 hk2 q hq _
              rw [hxi] at hi2
              have hi2' : s.insts[i]? = some inst2 := hi2
              rw [hi'] at hi2'; cases hi2'; rw [hk'] at hk2; cases hk2
              exact ScopeInv.fields_withBody hwf.scope hk hi' hk' q hq
            · exact clausePres_withSite hreal0 hso hg hl hen)
          ho (hop ▸ hfcl)
          (by rw [hkcl]; rfl) harr ?_ hclen hvs' (H := fun _ _ => False) (fun _ _ h => h.elim)
          (fun hr => absurd hkcl hr) ?_ ?_ hobj rfl ?_ hwf.nabnd rfl (by simp [Frame.params?])
          (by simp) fun a ha r hr => by
            obtain ⟨cs, hcs, hpos⟩ := hwf.nabnd a ha
            exact Nat.lt_of_lt_of_le (hpos.root_lt rfl rfl hcs hpwU r hr) hw
        · intro hT
          rcases hoty with h1 | ⟨-, h2⟩
          · exact absurd h1 hT
          · exact h2
        · have hr0 := realW_le hle (realW_mono (hag.weaken (cellsOr_lt (real_cells_lt hreal0.real) hw))
            (SelfKeep.of_keep (clauseStore_keep s i _ _)) hce0 hreal0)
          refine ⟨Γk, env0, w, n, false, [], hr0, hnest,
            avoid_of_nest hr0 (hso.le hle) hwf.frag hxk fun j hj => (hnest j hj).imp_left
              (CapEnters.mono hag.insts), henv0, real_cells_lt hreal0.real, hw, hn,
            FinOK.le hle hfb0, fun _ => ⟨fun c u ep _ hc => absurd
              (show (g.setHops s.cells.length fun _ _ => False).hops s.cells.length c u from hc)
              (by simp [Ghost.setHops]), fun j f u _ hm _ => ?_⟩, ?_⟩
          · -- a `raise` clause hands nothing back to the perform site
            have hra : RaiseAt (upd s.insts i (enterInst (!h.shared))) i cl.op :=
              ⟨enterInst (!h.shared) inst', h, caps, cl, by rw [getElem?_upd]; simp [hi'],
                by exact hk', hop ▸ hfcl, hkcl⟩
            rcases hm with ⟨-, -, -, -, hn⟩ | ⟨-, -, -, -, hn⟩ <;> exact absurd hra hn
          rcases hoty with h1 | ⟨h1, -⟩
          · rw [h1]; exact kty_never (kty_mono_keep hagw (clauseStore_keep s i _ _)
              (PendFz.of_append rfl rfl) hkk hEi)
          · rw [h1]; exact kty_mono_keep hagw (clauseStore_keep s i _ _) (PendFz.of_append rfl rfl)
              hkk hEi
        · intro t _ hcase
          rcases hcase with ⟨hf, -⟩ | hesc'
          · cases hf
          · have hr0 := realW_mono (hag.weaken (cellsOr_lt (real_cells_lt hreal0.real) hw))
              (SelfKeep.of_keep (clauseStore_keep s i _ _)) hce0 hreal0
            exact ⟨Γ0, env0, w, n, hr0, hnest,
              avoid_of_nest hr0 hso hwf.frag hxk fun j hj => (hnest j hj).imp_left (CapEnters.mono hag.insts),
              henv0, real_cells_lt hreal0.real, hw, hn, hfb0,
              uty_mono_keep hagw (clauseStore_keep s i _ _) (PendFz.of_append rfl rfl)
                (hesc t (EscVia.imp_at hi' hk'
                  (fun _ _ _ hQ => ⟨cl.op, mem_raiseOps (List.mem_of_find?_eq_some hfcl) hkcl, hQ⟩)
                  (escVia_back hag.insts ⟨_, hi'⟩ hesc'))) hEi⟩
        · intro o
          simp only [heldObjs, hk, frameObjs, hm, modeObjs, payObjs, hpl, List.flatMap_cons,
            List.count_append, List.nil_append]
          omega
    · have hne : (u.target != i) = true := by simp [hti]
      simp only [hne, ite_true]
      rw [wp_pure]
      refine fin s.cells s.acts Γ0 env0 w n (by simp [liveFree]) (fun _ h => h)
        (fun _ _ _ h => nomatch h)
        (Kept.of_eq rfl rfl) (fun o => ?_) (hreal.uncons fun _ h => by cases h)
        ⟨henv.1, fun c hc => henv.2 c hc⟩ hw hn
        ⟨(FinAll.cons_iff.mp hfb.1).2, (FinAll.cons_iff.mp (hfbk.2.pop fun _ _ h => nomatch h)).2⟩
        (hpass hti)
        (hwf.nabnd.pop0 hk rfl (NaFw.of_eq rfl rfl rfl) (by simp [Frame.params?]) fun _ h => h)
      simp [heldObjs, hk, frameObjs, hm, modeObjs]
  -- A crossed `with` runs its `finally` as cleanup; it cannot abort (cleanup-escape).
  case withOuter i =>
    obtain ⟨⟨inst', h, caps, ce, hi', hk', hgce, hfind, hce, hceh, hlen, hserv, hfcw, hfin⟩, hbody,
      hni, hsi, hwn, hso, Γa, hla, hfc, hk0⟩ := hu
    have hpbk : PinBelow (s.store g) k w := PinWalk.below_sub hwf.scope rfl
      (fun f hf => by rw [hk]; exact List.mem_cons_of_mem _ hf) (uty_pinWalk hk0)
    -- `finally` runs above what `check₂` left of the abort point after its use (`finArrs`)
    have hrealA : RealW p C (s.store g) Γa env w := realW_le hla hreal
    have hfbA : FinOK Γa env n (.cleanup u :: k) := FinOK.le hla ((hfbk.pop fun _ _ h => nomatch h).cons _)
    obtain ⟨h', hf', hok, hfbo⟩ := certOk_spec (hck.2.2.2 ce hce)
    rw [hceh, hfind] at hf'; cases hf'
    have hfrh := frag_handler hwf.frag (List.mem_of_find?_eq_some hfind)
    rw [wp_bind]; refine wp_push _ ?_
    refine wp_exitWith (inst := inst') .unit hi' hk' (fun hnf => ?_) (fun fb hb => ?_)
    · have hmd := (certOk_state (hck.2.2.2 ce hce) (by rw [hceh]; exact hfind)).1 hnf
      refine wp_finishWith p hi' hp
        (finish_dropOK_all hwf.prog hwf.scope.fields hi' hk' hmd g) ?_
      have hle : InstsLe (s.store g)
          ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
            s.writeVia⟩ :=
        instsLe_upd (f := finishInst) (fun _ => rfl) rfl rfl
      have hag : ∀ S, StoreAgree S (s.store g)
          ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
            s.writeVia⟩ :=
        fun S => storeAgree_insts rfl rfl hle rfl
      have hP : PresKeep p (· = i) (s.store g)
          ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
            s.writeVia⟩ := PresKeep.upd_at rfl
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γa, env, .unit, [], false, w, n,
        realW_mono (hag _) (SelfKeep.of_pres hP hsi fun j hj => by subst hj; exact Nat.le_refl _)
          (entAll_finish s g i).ref hrealA, henv, hw,
          (by show n ≤ (upd s.insts i _).length; rw [length_upd]; exact hn),
        hfbA, ValW.of_vty trivial rfl, ?_⟩, ?_, ?_, hwf.frozen, hwf.noalias,
        hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) (fun _ _ => rfl)),
        hwf.nabnd.step (pop := [.withOuter i]) (push := [.cleanup u]) (by rw [hk]; rfl) rfl
          (by simp [Frame.params?]) (by simp [Frame.params?])
          (NaFw.upd rfl (fun _ => rfl) rfl rfl) fun a' h' => ⟨a', h', rfl, rfl⟩,
        hwf.pend.pop1 hk [.cleanup u]⟩
      · rw [KTy]
        exact ⟨rfl, payOK_mono hle (hag fun _ => False).objs hpay,
          fun _ => ⟨rfl, uty_mono ⟨hag _, instsAgreeE_finish rfl⟩ hP
            (fun j hj => by subst hj; exact hni) (PendFz.of_same rfl rfl) hk0
            (fun j hj => .inr (by subst hj; exact hni))⟩,
          hpbk.back hle (Nat.le_refl _) fun _ _ _ h => h⟩
      · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
        have := count_instObjs_upd o s.insts i finishInst inst' hi'
        simp only [heldObjs, hk, frameObjs, hm, modeObjs, valObjs, List.flatMap_cons,
          List.count_append, List.nil_append, fieldObjs_finishInst, List.count_nil] at this ⊢
        omega
      · exact inv_finish (top := .withOuter i) (push := [.cleanup u]) hwf.scope hk (.inl rfl) rfl
          rfl (by simp [frameInst, frameCaps]) (by simp) rfl (Kept.of_eq rfl rfl)
    · obtain ⟨o, ho, hoab, homd, -⟩ := hfbo fb hb
      have hab0 : o.ab = false := by
        cases ha : o.ab
        · rfl
        · have := hfin (by simp [hb]); rw [hoab ha] at this; cases this
      have hoarr : o.arr = [] := by simpa [Out.ab] using hab0
      obtain ⟨inst2, h2, caps2, ce2, e1, e2, e3, hmo, hlo, -⟩ := id hfc
      rw [hi'] at e1; cases e1
      rw [hk'] at e2; simp only [InstKind.user.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
      rw [hgce] at e3; cases e3
      have hsl := (handlerOk_spec hok).1
      have hrfW : RealW p C (s.store g) (finCtxW p C h ce.sigs) (finEnv i h caps) s.cells.length :=
        real_finEnvW hi' hk' hfind hce hceh hlen hserv hsl hok hgce hfcw
          (entryReal_finSelf hwf.checked hwf.frag hwf.scope (by rw [hk]; exact List.mem_cons_self) hi' hk'
            hfind (by rw [hb]; rfl)) (hwf.scope.below i inst' h caps hi' hk') hmo hlo
          (fun hg x hx => by
            rcases hwn.2.2 x hx with hxi | ⟨l, c, hl, hen⟩
            · intro inst2 hd2 caps2 hi2 hk2 q hq _
              rw [hxi] at hi2
              have hi2' : (s.store g).insts[i]? = some inst2 := hi2
              rw [hi'] at hi2'; cases hi2'; rw [hk'] at hk2; cases hk2
              have hfi := hwf.scope.fields i inst' hi'
              rw [hk'] at hfi
              exact hfi.2.2.2.2.1 (by rw [hk]; exact List.mem_cons_self) q hq
            · exact clausePres_withSite hrealA (hso.le hla) hg hl hen)
      have hfw : W4.exprInW4m (matchOk p) fb = true ∧ SelfOK p (finCtxW p C h ce.sigs) (W4.finInM (matchOk p) · fb) ∧
          W4.argsIn (W4.sigOf p) fb = true :=
        ⟨(hfrh.2 fb hb).1, selfOK_fin hfind (hfrh.2 fb hb).2,
          frag_fin_argsIn hwf.frag (List.mem_of_find?_eq_some hfind) hb⟩
      refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, finCtxW p C h ce.sigs, o.ctx, o, s.cells.length,
        i, hrfW, ⟨by simp [cellsOf_finEnv], by simp [cellsOf_finEnv]⟩, Nat.le_refl _,
        Nat.le_of_lt (List.getElem?_eq_some_iff.mp hi').1,
        ⟨FinAll.finCtxW rfl, FinAll.finCtxW ⟨_, List.mem_cons_self⟩⟩,
        ho, fun _ => Ctx.Le.refl _, ?_,
        by rw [hoarr]; exact ⟨real_envCaps hrfW.real, fun r hr => by simp at hr⟩,
        .inl hfw, susOK_asCap.mp (susOK_unSelf.mp (by
          rw [finCtxW_unSelf]
          exact susOK_push (X := [.finally i .unit, .cleanup u]) (freshWB_of (by simp))
            (susOK_fin hi' hk' hgce hsl hlen hbody))),
          Ctx.NoRef.bnd (finCtxW_noRef h ce.sigs) (finCtxW_instBnd h ce.sigs hsl)⟩, ?_, ?_,
          hwf.frozen, hwf.noalias, hwf.acts,
          hwf.nabnd.step (pop := [.withOuter i]) (push := [.finally i .unit, .cleanup u])
            (by rw [hk]; rfl) rfl (by simp [Frame.params?]) (by simp [Frame.params?])
            (NaFw.of_eq rfl rfl rfl) fun a' h' => ⟨a', h', rfl, rfl⟩,
          hwf.pend.pop1 hk [.finally i .unit, .cleanup u]⟩
      · rw [KTy]
        refine ⟨homd, ⟨inst', hi'⟩, Nat.le_refl _, fun hT => finDone_end hi' hk' (chk_gle fb ho)
          ((certOk_state (hck.2.2.2 ce hce) (by rw [hceh]; exact hfind)).2 fb o hb ho hT), Γa, env, w, n,
          .unit, [], false, hrealA,
          under_of_inst hi' hk' (hwf.scope.below i inst' h caps hi' hk') (instEnvOf_finEnv i h caps)
            (fun j hj => (hwn.2.2 j hj).elim (fun h => by subst h; exact .inr ⟨hwn.1, hwn.2.1⟩)
              .inl)
            (avoid_of_fin hrealA (hso.le hla) hi' hk' (by simp [hb]) hfc hwn fun _ hj => hj),
          henv, real_cells_lt hrealA.real, hw, hsi, hni, hfbA,
          ValW.of_vty trivial rfl,
          ((fun _ _ _ _ h => by rcases h with h | ⟨_, _, h⟩ <;> cases h) :
            ValAvoid _ _ Value.unit _ _), ?_⟩
        rw [KTy]
        exact ⟨rfl, hpay, fun _ => ⟨rfl, hk0⟩, hpbk⟩
      · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
        simp only [heldObjs, hk, frameObjs, hm, modeObjs, valObjs, List.flatMap_cons,
          List.count_append, List.nil_append]
        omega
      · exact inv_fin (push := [.cleanup u]) hwf.scope hk rfl hi' hk' rfl
          (by simp [frameInst, frameCaps]) (by simp) (fun x hx => envCaps_finEnv hx)
          (Kept.of_eq rfl rfl)
  -- An abort out of `finally` drops the `with`'s value and deactivates the instance.
  case «finally» i v =>
    obtain ⟨hni, -, hfd, Γc, envc, wc, nl, Tw, hrc, -, henvc, hltc, hwc, hsl, hnl, hfbc, hv, hmdv,
      hk0⟩ := hu
    obtain ⟨-, -, -, -, inst', h, caps, hi', hk', -⟩ := hwf.scope.top hk
      (plainF_other (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h))
    rw [wp_bind]
    refine wp_dropped (g := g) p _ v hp (dropOK_of_vty hv hmdv) ?_
    rw [wp_bind]
    refine wp_finishWith p hi' hp
      (finish_dropOK_fin' hwf.prog hwf.scope.fields hreal.real hfd hi' hk') ?_
    rw [wp_pure]
    have hle : InstsLe (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ :=
      instsLe_upd (f := finishInst) (fun _ => rfl) rfl rfl
    have hag : ∀ S, StoreAgree S (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ :=
      fun S => storeAgree_insts rfl rfl hle rfl
    have hP : PresKeep p (· = i) (s.store g)
        ⟨s.cells, s.objs, upd s.insts i finishInst, g, s.conts, s.writes, s.acts, s.parent,
          s.writeVia⟩ := PresKeep.upd_at rfl
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, payOK_mono hle (hag fun _ => False).objs hpay, Γc,
      envc, wc, nl, realW_mono (hag _) (SelfKeep.of_pres hP hsl fun j hj => by subst hj; exact hni)
        (entAll_finish s g i).ref hrc, henvc, Nat.le_trans hwc hw,
      (by show nl ≤ (upd s.insts i _).length; rw [length_upd]; omega), hfbc,
      uty_mono ⟨hag _, instsAgreeE_finish rfl⟩ hP (fun j hj => by subst hj; omega)
        (PendFz.of_same rfl rfl) hk0
        (fun j hj => .inr (by subst hj; omega))⟩, ?_, ?_, hwf.frozen, hwf.noalias,
        hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) (fun _ _ => rfl)),
      hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) (by simp [Frame.params?])
        fun _ h => h,
      hwf.pend.pop1 hk []⟩
    · refine objInv_le hobj (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have := count_instObjs_upd o s.insts i finishInst inst' hi'
      simp only [heldObjs, hk, frameObjs, hm, modeObjs, List.flatMap_cons, List.count_append,
        fieldObjs_finishInst, List.count_nil] at this ⊢
      omega
    · exact inv_finish (top := .finally i v) (push := []) hwf.scope hk (.inr ⟨v, rfl⟩) rfl rfl
        (by simp) (by simp) rfl (Kept.of_eq rfl rfl)

end KW.Soundness
