/-
The units `check₂` checks, from weir's quiet instance checks (`Bridge.lean`): a function body
(`W2.fnOk`) and drop glue (`W2.glueOk`), each from the expression simulation `SimB` of its body
from the state the instance's preamble builds.
-/
module

public import KW.Refine.UnitsSide
public import KW.Refine.UnitsDecls
public import KW.Refine.SimCommon
public import KW.Refine.UnitsArr
public import KW.Refine.UnitsAbort
public import KW.Refine.FinConv
public import KW.Refine.SimCallSim

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary Bound)

/-! ## Specs of the preamble's actions -/

/-- The state after `newLocal l own os`. -/
def unitPush (s : St) (l : Local) (own : Bool) (os : List Nat) : St :=
  { s with ctx := { s.ctx with locals := s.ctx.locals.push l },
           flow := (s.flow.set s.ctx.locals.size own).setOrig s.ctx.locals.size os }

theorem unit_qs_newLocal {s : St} {l : Local} {own : Bool} {os : List Nat}
    {P : Nat → St → Prop} (h : P s.ctx.locals.size (unitPush s l own os)) :
    QS (Check.newLocal l own os) s P := fun _ => h

theorem unit_qs_freshUid {s : St} {P : Nat → St → Prop}
    (h : P s.nextUid { s with nextUid := s.nextUid + 1 }) : QS Check.freshUid s P := fun _ => h

/-- The state after `declare x t line` in a scope `sc :: rest`. -/
def unitDecl (s : St) (x : String) (t : CTy) (line : Nat) (sc : List (String × Binding))
    (rest : List (List (String × Binding))) : St :=
  let s1 := unitPush s ⟨x, .var, t, s.ctx.level, line⟩ true []
  { s1 with ctx := { s1.ctx with scopes := (sc ++ [(x, .loc s.ctx.locals.size)]) :: rest } }

theorem unit_qs_declare {s : St} {x : String} {t : CTy} {line : Nat} {sc : List (String × Binding)}
    {rest : List (List (String × Binding))} (hs : s.ctx.scopes = sc :: rest) {P : Nat → St → Prop}
    (h : P s.ctx.locals.size (unitDecl s x t line sc rest)) :
    QS (Check.declare x t line) s P := by
  intro _
  obtain ⟨_, _, _, _, _, ⟨_, scopes, _⟩, _⟩ := s
  dsimp only at hs
  subst hs
  exact h

/-- A loop over `L` whose every step continues and extends the invariant `I` by its element. -/
theorem unit_qs_forIn {γ β : Type} {f : γ → β → Check.M (ForInStep β)} (L : List γ)
    (I : List γ → β → St → Prop) (hfr : ∀ a b, Fr (f a b))
    (hstep : ∀ done a rest b st, done ++ a :: rest = L → I done b st →
      QS (f a b) st fun r st' => ∃ b', r = .yield b' ∧ I (done ++ [a]) b' st') :
    ∀ (xs done : List γ), done ++ xs = L → ∀ (b : β) (st : St), I done b st →
      QS (forIn xs b f) st fun r st' => I L r st' := by
  intro xs
  induction xs with
  | nil => intro done hL b st h; exact qs_pure (by simpa [← hL] using h)
  | cons a xs ih =>
    intro done hL b st h
    rw [List.forIn_cons]
    refine qs_bind' (hfr a b) (fun r => ?_) (qs_mono (hstep done a xs b st hL h)
      fun r st1 ⟨b', hr, hI⟩ _ _ => ?_)
    · cases r with
      | done => exact fr_pure _
      | yield => exact fr_forIn hfr
    · subst hr
      exact ih (done ++ [a]) (by simpa using hL) b' st1 hI

/-- What the preamble's actions change: they add locals (owned or not) and nothing else of what
`Inv` reads besides the scopes. -/
structure UnitGrow (s s' : St) : Prop where
  keeps : Keeps s s'
  level : s'.ctx.level = s.ctx.level
  withs : s'.ctx.withs = s.ctx.withs
  guards : s'.ctx.guards = s.ctx.guards
  pending : s'.ctx.pending = s.ctx.pending
  clause : s'.ctx.clause = s.ctx.clause
  locals : LocExt s s'
  aborted : s'.aborted = s.aborted
  dead : s'.flow.dead = s.flow.dead
  flowSz : s.flow.owned.size ≤ s.ctx.locals.size → s'.flow.owned.size ≤ s'.ctx.locals.size
  old : ∀ id < s.ctx.locals.size, s'.flow.get id = s.flow.get id
  frame : s'.ctx.frame = s.ctx.frame
  ownWrites : s'.ctx.ownWrites = s.ctx.ownWrites
  mutFree : ∀ p, MutFree p s.ctx → MutFree p s'.ctx
  /-- The unit's `self`, Δ_inst and loan-generation nodes (`FrameNode`, decision 2482). -/
  selfDeps : s'.ctx.selfDeps = s.ctx.selfDeps
  instStates : s'.ctx.instStates = s.ctx.instStates
  loanGens : s'.ctx.loanGens = s.ctx.loanGens
  /-- `WInv0.kb` at a unit's start (S1b). -/
  keepBlock : s'.ctx.keepBlock = s.ctx.keepBlock
  /-- `WInv0.loanK` at a unit's start (S1b): its setup takes no loan. -/
  loans : s'.ctx.loans = s.ctx.loans
  /-- `WInv0.varK` at a unit's start (S2): its setup makes no variant node. -/
  variants : s'.ctx.variants = s.ctx.variants
  /-- The unit's `self` state node (`FrameNode`, decision 3661). -/
  selfState : s'.ctx.selfState = s.ctx.selfState
  /-- The unit's answer node (`FrameNode`, decision 3662). -/
  answer : s'.ctx.answer = s.ctx.answer
  /-- How `self` is read and what fields it owns (`SelfRel`, slice B): set by `enterHandlerLocal`
  and `chkFinally` only. -/
  selfTy : s'.ctx.selfTy = s.ctx.selfTy
  selfFields : s'.ctx.selfFields = s.ctx.selfFields
  /-- A unit's setup makes no generation local (`WInv0.genU`, decision 6813). -/
  newK : ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size →
    (s'.ctx.locals.getD j default).kind ≠ .generation

theorem UnitGrow.refl (s : St) : UnitGrow s s :=
  ⟨Keeps.refl s, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id,
    fun _ _ => rfl, rfl, rfl, fun _ => id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem UnitGrow.trans {a b c : St} (h1 : UnitGrow a b) (h2 : UnitGrow b c) : UnitGrow a c :=
  ⟨h1.keeps.trans h2.keeps, h2.level.trans h1.level,
    h2.withs.trans h1.withs, h2.guards.trans h1.guards, h2.pending.trans h1.pending,
    h2.clause.trans h1.clause, h1.locals.trans h2.locals, h2.aborted.trans h1.aborted,
    h2.dead.trans h1.dead, fun h => h2.flowSz (h1.flowSz h),
    fun id hid => (h2.old id (Nat.lt_of_lt_of_le hid h1.locals.size)).trans (h1.old id hid),
    h2.frame.trans h1.frame, h2.ownWrites.trans h1.ownWrites,
    fun p h => h2.mutFree p (h1.mutFree p h), h2.selfDeps.trans h1.selfDeps,
    h2.instStates.trans h1.instStates, h2.loanGens.trans h1.loanGens, h2.keepBlock.trans h1.keepBlock,
    h2.loans.trans h1.loans, h2.variants.trans h1.variants, h2.selfState.trans h1.selfState,
    h2.answer.trans h1.answer, h2.selfTy.trans h1.selfTy, h2.selfFields.trans h1.selfFields,
    fun j ha hc => by
      by_cases hb : j < b.ctx.locals.size
      · rw [h2.locals.getD hb]; exact h1.newK j ha hb
      · exact h2.newK j (by omega) hc⟩

/-- `FrameNode` across a unit's setup (decision 2482). -/
theorem UnitGrow.frameNode {s s' : St} {f : Nat} (g : UnitGrow s s') (_hf : f < s.ctx.locals.size)
    (h : FrameNode s.ctx f) : FrameNode s'.ctx f :=
  h.of_ctx g.locals.size (fun _ hn => g.locals.getD hn) g.selfDeps g.instStates g.loanGens
    (fun t ht => .inl (by rw [← g.withs]; exact ht)) g.selfState g.answer

theorem unit_setAt_size {α} (a : Array α) (i : Nat) (v d : α) (h : a.size ≤ i) :
    (Check.setAt a i v d).size = i + 1 := by
  unfold Check.setAt
  rw [ite_eq_right (by omega)]
  simp; omega

theorem unitGrow_push (s : St) (l : Local) (own : Bool) (os : List Nat)
    (hk : l.kind ≠ .generation := by intro h; cases h) : UnitGrow s (unitPush s l own os) := by
  refine ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨by simp [unitPush], fun id l' h => ?_⟩, rfl, rfl, fun h => ?_,
    fun id hid => ?_, rfl, rfl, fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun j h1 h2 => ?_⟩
  · simp only [unitPush, Array.getElem?_push]
    rw [ite_eq_right (by have := (Array.getElem?_eq_some_iff.mp h).1; omega)]; exact h
  · simp only [unitPush, Flow.setOrig, Flow.set, Array.size_push]
    rw [unit_setAt_size _ _ _ _ h]; exact Nat.le_refl _
  · simp only [unitPush, Flow.get_setOrig, Flow.get_set, ite_eq_right (Nat.ne_of_lt hid)]
  · simp only [unitPush, Array.size_push] at h2 ⊢
    obtain rfl : j = s.ctx.locals.size := by omega
    simpa [Array.getD_eq_getD_getElem?] using hk

theorem unitGrow_decl (s : St) (x : String) (t : CTy) (line : Nat) (sc : List (String × Binding))
    (rest : List (List (String × Binding))) : UnitGrow s (unitDecl s x t line sc rest) := by
  have h := unitGrow_push s ⟨x, .var, t, s.ctx.level, line⟩ true []
  exact ⟨⟨h.keeps.diags, h.keeps.uid, h.keeps.mute, h.keeps.prog, h.keeps.known, h.keeps.diverging,
    h.keeps.reached⟩, h.level, h.withs, h.guards, h.pending, h.clause,
    ⟨h.locals.size, h.locals.same⟩, h.aborted, h.dead, h.flowSz, h.old, h.frame, h.ownWrites,
    fun q hm => MutFree.of_ctx (h.mutFree q hm), h.selfDeps, h.instStates, h.loanGens, h.keepBlock,
    h.loans, h.variants, h.selfState, h.answer, h.selfTy, h.selfFields, h.newK⟩

theorem unitGrow_uid (s : St) : UnitGrow s { s with nextUid := s.nextUid + 1 } :=
  ⟨⟨List.prefix_refl _, Nat.le_succ _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem unitGrow_unit (s : St) (u : Option (List Nat × Bool)) : UnitGrow s { s with unit := u } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- Two lists related entry by entry. -/
inductive UnitF2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : UnitF2 R [] []
  | cons {a b as bs} : R a b → UnitF2 R as bs → UnitF2 R (a :: as) (b :: bs)

theorem UnitF2.mono {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {as : List α} {bs : List β}, UnitF2 R as bs → UnitF2 R' as bs
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h _ _ h1) (UnitF2.mono h h2)

theorem UnitF2.mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, UnitF2 R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons h1 h2, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨a, ha, hr⟩ := h2.mem_right b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- A capability parameter's binding: its name, at its signature, at `OUTER`. -/
def CapRel (q : CapParam × CapSig) (b : String × Binding) : Prop :=
  b.1 = q.1.name ∧ ∃ ci, b.2 = .cap ci ∧ ci.sig = q.2 ∧ ci.level = Check.OUTER

qs_register unit_qs_newLocal
qs_register unit_qs_freshUid

/-- The uid of a capability binding (`0` for a local). -/
def unitCapUid (b : String × Binding) : Nat := match b.2 with
  | .cap c => c.uid
  | _ => 0

/-- `bindCaps`' loop after `done`: the bindings so far, at fresh consecutive uids, their
capabilities given no escapes, in the order of the parameters. -/
def BInv (s : St) (done : List (CapParam × CapSig))
    (b : List (String × Binding) × List (Nat × Nat)) (st : St) : Prop :=
  UnitF2 CapRel done.reverse b.1.reverse ∧ UnitGrow s st ∧ st.ctx.scopes = s.ctx.scopes ∧
    (∀ x ∈ b.1, ∀ ci, x.2 = .cap ci → ci.escapes = []) ∧
    b.2.map (·.1) = b.1.map unitCapUid ∧ b.1.map unitCapUid = List.range' s.nextUid done.length ∧
    (∀ (j : Nat) x, b.1[j]? = some x → ∃ q, done[j]? = some q ∧ x.1 = q.1.name) ∧
    st.nextUid = s.nextUid + done.length

theorem unit_qs_bindCaps' (cps : List CapParam) (sigs : List CapSig) (s : St) :
    QS (Check.bindCaps cps sigs) s fun r s' => BInv s (cps.zip sigs) r s' := by
  unfold Check.bindCaps
  dsimp only
  have h0 : BInv s [] ([], []) s := by
    refine ⟨.nil, UnitGrow.refl s, rfl, ?_, rfl, rfl, ?_, rfl⟩ <;> simp
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn (cps.zip sigs)
    (BInv s) (fun _ _ => by fr_tac) ?_ (cps.zip sigs) [] rfl ([], []) s h0)
    fun r s1 h _ _ => ?_)
  · intro done a _ b st _ ⟨hr, hg, hsc, hesc, hnodes, huids, hnames, hnext⟩
    obtain ⟨cp, sig⟩ := a
    have hlen : b.1.length = done.length := by
      have := congrArg List.length huids; simpa using this
    dsimp only
    qs_tac
    refine ⟨_, rfl, ?_, ?_, hsc, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      exact .cons ⟨rfl, _, rfl, rfl, rfl⟩ hr
    · exact hg.trans ((unitGrow_uid _).trans ((unitGrow_push _ _ _ _).trans (unitGrow_push _ _ _ _)))
    · intro x hx ci hci
      rcases List.mem_append.mp hx with hx | hx
      · exact hesc x hx ci hci
      · simp only [List.mem_singleton] at hx; subst hx; cases hci; rfl
    · simp [hnodes, unitCapUid]
    · simp only [List.map_append, huids, List.length_append, List.length_singleton]
      rw [List.range'_concat]
      simp [unitCapUid, hnext]
    · intro j x hx
      rcases Nat.lt_or_ge j b.1.length with hj | hj
      · rw [List.getElem?_append_left hj] at hx
        obtain ⟨q, hq, hx1⟩ := hnames j x hx
        exact ⟨q, by rw [List.getElem?_append_left (by rw [← hlen]; exact hj)]; exact hq, hx1⟩
      · rw [List.getElem?_append_right hj] at hx
        have hj0 : j - b.1.length = 0 := by
          rcases Nat.eq_zero_or_pos (j - b.1.length) with h0 | hpos
          · exact h0
          · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
        rw [hj0] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        refine ⟨(cp, sig), ?_, rfl⟩
        rw [List.getElem?_append_right (by omega), show j - done.length = 0 by omega]
        rfl
    · simp only [List.length_append, List.length_singleton]; rw [← Nat.add_assoc, ← hnext]; rfl
  · skip
    exact qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => qs_pure
      ⟨h.1, h.2.1.trans (unitGrow_unit _ _), h.2.2⟩)

theorem unit_qs_bindCaps (cps : List CapParam) (sigs : List CapSig) (s : St) :
    QS (Check.bindCaps cps sigs) s fun r s' =>
      UnitF2 CapRel (cps.zip sigs).reverse r.1.reverse ∧ UnitGrow s s' ∧
        s'.ctx.scopes = s.ctx.scopes :=
  qs_mono (unit_qs_bindCaps' cps sigs s) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem LocOK.size {s : St} {id : Nat} {t : Ty} (h : LocOK s id t) : id < s.ctx.locals.size := by
  obtain ⟨l, hl, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hl).1

theorem RefLocOK.size {s : St} {id : Nat} {t : Ty} (h : RefLocOK s id t) :
    id < s.ctx.locals.size := by
  obtain ⟨l, hl, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hl).1

/-- A unit parameter's local: a variable of its W₂ type, owned, or one of its borrow type
(decision 1161; `Corr.ref` reads neither ownership nor origins). -/
def ParLoc (s : St) (id : Nat) (t : Ty) : Prop :=
  (W2.isRefTy t = false ∧ LocOK s id t ∧ s.flow.get id = true) ∨ RefLocOK s id t

theorem ParLoc.size {s : St} {id : Nat} {t : Ty} (h : ParLoc s id t) : id < s.ctx.locals.size :=
  h.elim (fun h => h.2.1.size) RefLocOK.size

theorem ParLoc.grow {s s' : St} (hg : UnitGrow s s') {id : Nat} {t : Ty} (h : ParLoc s id t) :
    ParLoc s' id t := by
  rcases h with ⟨hr, ⟨l, hl, hk⟩, hf⟩ | ⟨l, hl, hk⟩
  · exact .inl ⟨hr, ⟨l, hg.locals.same id l hl, hk⟩,
      by rw [hg.old id (Array.getElem?_eq_some_iff.mp hl).1]; exact hf⟩
  · exact .inr ⟨l, hg.locals.same id l hl, hk⟩

/-- A parameter declared by the preamble: a variable of its W₂ type, owned, or of its borrow type. -/
theorem unit_parLoc {s : St} {x : String} {line : Nat} {sc : List (String × Binding)}
    {rest : List (List (String × Binding))} {q : Param} (hq : W4.tyW4 q.ty = true) :
    ParLoc (unitDecl s x (CTy.of q.ty) line sc rest) s.ctx.locals.size q.ty := by
  have hl : (unitDecl s x (CTy.of q.ty) line sc rest).ctx.locals[s.ctx.locals.size]? =
      some ⟨x, .var, CTy.of q.ty, s.ctx.level, line⟩ := by simp [unitDecl, unitPush]
  cases hr : W2.isRefTy q.ty
  · exact .inl ⟨hr, ⟨_, hl, rfl, rfl, .inl (tyW2_of_tyW4 hq hr)⟩,
      by simp [unitDecl, unitPush, Flow.get_setOrig, Flow.get_set]⟩
  · exact .inr ⟨_, hl, rfl, rfl, hr, hq⟩

/-- A value parameter's binding: its name, a variable of its type at level 0. -/
def ParRel (s : St) (q : Param) (b : String × Binding) : Prop :=
  b.1 = q.name ∧ ∃ id, b.2 = .loc id ∧ ParLoc s id q.ty ∧ lvlOf s id = 0

theorem ParRel.grow {s s' : St} (hg : UnitGrow s s') {q : Param} {b : String × Binding}
    (h : ParRel s q b) : ParRel s' q b := by
  obtain ⟨h1, id, h2, h3, h4⟩ := h
  exact ⟨h1, id, h2, h3.grow hg, by rw [LocExt.lvl hg.locals h3.size]; exact h4⟩

theorem unit_locIds_append (a b : List (String × Binding)) : locIds (a ++ b) = locIds a ++ locIds b := by
  induction a with
  | nil => rfl
  | cons x a ih => obtain ⟨n, bd⟩ := x; cases bd <;> simp [locIds, ih]

/-- The value parameters' loop after `done`: declared in the innermost scope `ps`, at level 0,
fresh. -/
def PInv (s0 : St) (rest : List (List (String × Binding))) (done : List Param) (ids : List Nat)
    (st : St) : Prop :=
  ∃ ps, st.ctx.scopes = ps :: rest ∧ UnitGrow s0 st ∧ UnitF2 (ParRel st) done.reverse ps.reverse ∧
    ids = locIds ps ∧ (∀ id ∈ ids, s0.ctx.locals.size ≤ id ∧ id < st.ctx.locals.size) ∧
    ids.Nodup ∧ st.ctx.level = 0

/-- The loop invariant survives what the preamble adds after a declaration (a borrow parameter's
referent node, its origins). -/
theorem PInv.grow {s0 st st' : St} {rest : List (List (String × Binding))} {done : List Param}
    {ids : List Nat} (h : PInv s0 rest done ids st) (hg : UnitGrow st st')
    (hsc : st'.ctx.scopes = st.ctx.scopes) : PInv s0 rest done ids st' := by
  obtain ⟨ps, hps, hg0, hr, hids, hb, hnd, hlv⟩ := h
  exact ⟨ps, hsc.trans hps, hg0.trans hg, hr.mono fun _ _ h => h.grow hg, hids,
    fun id hid => ⟨(hb id hid).1, Nat.lt_of_lt_of_le (hb id hid).2 hg.locals.size⟩, hnd,
    hg.level.trans hlv⟩

theorem unitGrow_setOrig (s : St) (i : Nat) (os : List Nat) :
    UnitGrow s { s with flow := s.flow.setOrig i os } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem unit_pinv_step {s0 st : St} {rest : List (List (String × Binding))} {done : List Param}
    {ids : List Nat} {q : Param} (line : Nat) (hq : W4.tyW4 q.ty = true)
    (h : PInv s0 rest done ids st) {ps : List (String × Binding)} (hps : st.ctx.scopes = ps :: rest) :
    PInv s0 rest (done ++ [q]) (ids ++ [st.ctx.locals.size])
      (unitDecl st q.name (CTy.of q.ty) line ps rest) := by
  obtain ⟨ps', hsc, hg, hr, hids, hb, hnd, hlv⟩ := h
  rw [hsc] at hps
  cases hps
  have hg1 := unitGrow_decl st q.name (CTy.of q.ty) line ps rest
  refine ⟨ps ++ [(q.name, .loc st.ctx.locals.size)], rfl, hg.trans hg1, ?_, ?_, ?_, ?_, hlv⟩
  · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    refine .cons ⟨rfl, _, rfl, unit_parLoc hq, ?_⟩ (hr.mono fun _ _ h => h.grow hg1)
    simp [lvlOf, unitDecl, unitPush, hlv]
  · rw [unit_locIds_append, hids]; rfl
  · intro id hid
    rcases List.mem_append.mp hid with hid | hid
    · have := hb id hid
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hg1.locals.size⟩
    · simp only [List.mem_singleton] at hid; subst hid
      exact ⟨hg.locals.size, by simp [unitDecl, unitPush]⟩
  · refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
    intro a ha b hb' e
    simp only [List.mem_singleton] at hb'
    have := (hb a ha).2
    omega

/-! ## The relation at a function's entry -/

/-- `capE` is a capability, or in a program with handler state an instance (decision 2483). -/
theorem capE_cases (p : Program) (s : W2.Sig) :
    capE p s = .cap s ∨ (W2.stateful p = true ∧ capE p s = .inst ⟨s, false, none, none, []⟩) := by
  unfold capE; split <;> simp_all

/-- `capE` at `s` is found at `s` (decision 2483). -/
theorem capSig_capE (p : Program) (s : W2.Sig) : capSig (some (capE p s)) = some s := by
  rcases capE_cases p s with h | ⟨-, h⟩ <;> rw [h] <;> rfl

/-- An instance `capE` makes is one of a program with handler state (decision 2483). -/
theorem capE_instIn {p : Program} {s : W2.Sig} : ∀ i, capE p s = .inst i → W2.stateful p = true := by
  intro i h
  rcases capE_cases p s with h' | ⟨hs, -⟩
  · rw [h'] at h; cases h
  · exact hs

/-- `capE` is a W₂ entry or an instance (decision 2483). -/
theorem capE_imm (P : W2.Node → Prop) (p : Program) (s : W2.Sig) :
    (capE p s).old = true ∨ (∃ r, capE p s = .ref r ∧ ImmRefP P r) ∨ ∃ i, capE p s = .inst i := by
  rcases capE_cases p s with h | ⟨-, h⟩ <;> rw [h]
  · exact .inl rfl
  · exact .inr (.inr ⟨_, rfl⟩)

/-- `capE` is no local, held local, borrow or `.other` (decision 2483). -/
theorem capE_ne (p : Program) (s : W2.Sig) :
    (∀ t o, capE p s ≠ .loc t o) ∧ (∀ t, capE p s ≠ .held t) ∧ (∀ r, capE p s ≠ .ref r) ∧
      capE p s ≠ .other := by
  rcases capE_cases p s with h | ⟨-, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun, nofun, nofun⟩

/-- An entry of `capsCtxE`: a parameter's `capE` at its signature (decision 2483). -/
theorem capsCtxE_mem {p : Program} {cps : List CapParam} {sigs : List W2.Sig} {e : String × W2.Entry}
    (he : e ∈ capsCtxE p cps sigs) : ∃ c s, (c, s) ∈ cps.zip sigs ∧ e = (c.name, capE p s) := by
  simp only [capsCtxE, List.mem_map, List.mem_reverse] at he
  obtain ⟨⟨c, s⟩, hm, rfl⟩ := he
  exact ⟨c, s, hm, rfl⟩

/-- `capsCtxE` is W₂ entries and instances (decision 2483). -/
theorem capsCtxE_imm {P : W2.Node → Prop} (p : Program) (cps : List CapParam) (sigs : List W2.Sig) :
    ImmCtxP P (capsCtxE p cps sigs) := by
  intro e he
  obtain ⟨c, s, -, rfl⟩ := capsCtxE_mem he
  rcases capE_imm P p s with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- `capsCtxE`'s instances are those of a program with handler state (decision 2483). -/
theorem capsCtxE_instIn (p : Program) (cps : List CapParam) (sigs : List W2.Sig) :
    InstIn p (capsCtxE p cps sigs) := by
  intro e he i hi
  obtain ⟨c, s, -, rfl⟩ := capsCtxE_mem he
  exact capE_instIn i hi

/-- A lookup in a context with its entries mapped is the mapped lookup. -/
theorem find_map_snd (g : W2.Entry → W2.Entry) :
    ∀ (Γ : W2.Ctx) (x : String), W2.Ctx.find (Γ.map fun y => (y.1, g y.2)) x = (Γ.find x).map g
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    simp only [List.map_cons, W2.Ctx.find]
    split
    · rfl
    · exact find_map_snd g Γ x

/-- Capabilities' entries relate under any level map (none is a borrow). -/
theorem unit_corr_caps {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {ν : Nat → Option Nat} :
    ∀ {cs : List (CapParam × CapSig)} {bs : List (String × Binding)}, UnitF2 CapRel cs bs →
      (∀ x ∈ cs, CapOK p x.2) →
      CorrN p s f G (fun _ => False) ν Check.OUTER bs (cs.map fun x => (x.1.name, capE p (toSig x.2)))
        (cs.map fun _ => false)
  | _, _, .nil, _ => .nil _
  | x :: _, (n, b) :: _, .cons ⟨h1, ci, h2, h3, h4⟩ h, hok => by
    dsimp only at h1 h2
    subst h1 h2
    simp only [List.map_cons]
    have hr : SigRel p (toSig ci.sig) ci.sig := ⟨h3 ▸ hok x List.mem_cons_self, SigLe.refl _⟩
    have ih := unit_corr_caps (s := s) (f := f) (G := G) (ν := ν) h
      fun y hy => hok y (List.mem_cons_of_mem _ hy)
    rw [← h3]
    rcases capE_cases p (toSig ci.sig) with he | ⟨hs, he⟩ <;> rw [he]
    · exact .cap (Int.le_refl _) (Int.le_of_eq h4) hr ih
    · exact .inst (Int.le_refl _) (Int.le_of_eq h4) hr hs (fun m hm => by simp at hm)
        (fun m hm => by simp at hm) ih

/-- Parameters' entries relate under any level map (a borrow parameter's origins are `[.ext]`). -/
theorem unit_corr_pars {p : Program} {s : St} {G : Nat → Prop} {ν : Nat → Option Nat}
    (hG : ∀ id, ¬ G id) (hcl : s.ctx.clause = none)
    {bsC : List (String × Binding)} {ΓC : W2.Ctx} {mkC : List Bool}
    (hc : CorrN p s s.flow G (fun _ => False) ν Check.OUTER bsC ΓC mkC) :
    ∀ {qs : List Param} {bs : List (String × Binding)}, UnitF2 (ParRel s) qs bs →
      CorrN p s s.flow G (fun _ => False) ν Check.OUTER (bs ++ bsC)
        (qs.map (fun q => (q.name, W2.paramE q.ty .ext)) ++ ΓC) (qs.map (fun _ => false) ++ mkC)
  | _, _, .nil => hc
  | q :: _, (n, b) :: _, .cons ⟨h1, id, h2, h3, h4⟩ h => by
    dsimp only at h1 h2
    subst h1 h2
    simp only [List.map_cons, List.cons_append]
    rcases h3 with ⟨hr, hl, hf⟩ | hl
    · rw [show W2.paramE q.ty .ext = .loc q.ty true by simp [W2.paramE, hr]]
      exact .loc hl (by rw [h4]; decide) ⟨fun _ => rfl, fun _ _ => hf⟩ (hG id) (fun _ => rfl)
        (unit_corr_pars hG hcl hc h)
    · have hrt : W2.isRefTy q.ty = true := by obtain ⟨-, -, -, -, hrt, -⟩ := hl; exact hrt
      rw [show W2.paramE q.ty .ext = .ref ⟨q.ty, [.ext], false, false⟩ by simp [W2.paramE, hrt]]
      exact .ref (RefLocM.of_ok hl rfl) (by rw [h4]; decide) (RefOK.of_live rfl (by simp [LiveNode]))
        ⟨fun hm => by simp at hm, fun _ => hcl, fun n hn => by simp [LvIn] at hn, fun _ hm => by simp at hm,
          fun hm => by simp at hm⟩
        (unit_corr_pars hG hcl hc h)

/-- A unit instance's state before its body: empty context besides scopes and locals. -/
structure Fresh (p : Program) (K : List (Check.Inst × Summary)) (s : St) : Prop where
  prog : s.prog = p
  mute : s.mute = 0
  known : s.known = K
  level : s.ctx.level = 0
  withs : s.ctx.withs = []
  guards : s.ctx.guards = []
  pending : s.ctx.pending = []
  clause : s.ctx.clause = none
  aborted : s.aborted = []
  dead : s.flow.dead = false
  flowSz : s.flow.owned.size ≤ s.ctx.locals.size
  frame : s.ctx.frame = none
  ownW : s.ctx.ownWrites = false
  mutFree : MutFree p s.ctx
  kb : s.ctx.keepBlock = false
  /-- No loan is in force (S1b: `WInv0.loanK`). -/
  loans : s.ctx.loans = []
  /-- No variant node is made (S2: `WInv0.varK`). -/
  variants : s.ctx.variants = []
  /-- No generation local is made (`WInv0.genU`, decision 6813). -/
  noGen : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind ≠ .generation

theorem Fresh.grow {p : Program} {K : List (Check.Inst × Summary)} {s s' : St} (h : Fresh p K s)
    (g : UnitGrow s s') : Fresh p K s' :=
  ⟨g.keeps.prog.trans h.prog, g.keeps.mute.trans h.mute, g.keeps.known.trans h.known,
    g.level.trans h.level, g.withs.trans h.withs, g.guards.trans h.guards,
    g.pending.trans h.pending, g.clause.trans h.clause, g.aborted.trans h.aborted,
    g.dead.trans h.dead, g.flowSz h.flowSz, g.frame.trans h.frame, g.ownWrites.trans h.ownW,
    g.mutFree _ h.mutFree, g.keepBlock.trans h.kb, g.loans.trans h.loans,
    g.variants.trans h.variants, fun j hj => by
      by_cases hs : j < s.ctx.locals.size
      · rw [g.locals.getD hs]; exact h.noGen j hs
      · exact g.newK j (by omega) hj⟩

theorem unitGrow_scopes (s : St) (sc : List (List (String × Binding))) :
    UnitGrow s { s with ctx := { s.ctx with scopes := sc } } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

theorem unit_qs_gen {α} {m : Check.M α} {s : St} {P : α → St → Prop}
    (h : ∀ s', s' = s → QS m s' P) : QS m s P := h s rfl

theorem unit_locIds_reverse : ∀ l : List (String × Binding), locIds l.reverse = (locIds l).reverse
  | [] => rfl
  | x :: l => by
    rw [List.reverse_cons, unit_locIds_append, unit_locIds_reverse l]
    obtain ⟨n, b⟩ := x; cases b <;> simp [locIds]

theorem unit_locIds_caps : ∀ {cs : List (CapParam × CapSig)} {bs : List (String × Binding)},
    UnitF2 CapRel cs bs → locIds bs = []
  | _, _, .nil => rfl
  | _, (n, b) :: _, .cons ⟨_, ci, h2, _⟩ h => by
    dsimp only at h2; subst h2; simp [locIds, unit_locIds_caps h]

theorem unit_mem_locIds : ∀ {bs : List (String × Binding)} {id : Nat}, id ∈ locIds bs →
    ∃ x, (x, Binding.loc id) ∈ bs
  | [], _, h => nomatch h
  | (n, b) :: bs, id, h => by
    cases b with
    | loc j =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨n, List.mem_cons_self⟩
      · obtain ⟨x, hx⟩ := unit_mem_locIds h; exact ⟨x, List.mem_cons_of_mem _ hx⟩
    | cap _ =>
      obtain ⟨x, hx⟩ := unit_mem_locIds (bs := bs) h; exact ⟨x, List.mem_cons_of_mem _ hx⟩

theorem unit_find_mem {bs : List (String × Binding)} {x : String} {b : Binding}
    (h : (bs.find? (·.1 == x)).map (·.2) = some b) : ∃ e ∈ bs, e.1 = x ∧ e.2 = b := by
  cases hf : bs.find? (·.1 == x) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩

theorem unit_maskOf_false : ∀ (Γ : W2.Ctx) (x : String),
    maskOf Γ (Γ.map fun _ => false) x = false
  | [], _ => rfl
  | (y, _) :: Γ, x => by
    simp only [List.map_cons, maskOf]
    split
    · rfl
    · exact unit_maskOf_false Γ x

/-- A unit's parameters as `check₂` binds them (`W2.paramsCtx`): a W₂ one an owned local, a borrow
an immortal borrow into `o`. -/
theorem paramsCtx_mem {ps : List Param} {o : W2.Node} {e : String × W2.Entry}
    (h : e ∈ W2.paramsCtx ps o) : ∃ q ∈ ps, e.1 = q.name ∧
      ((W2.isRefTy q.ty = false ∧ e.2 = .loc q.ty true) ∨
        (W2.isRefTy q.ty = true ∧ e.2 = .ref ⟨q.ty, [o], false, false⟩)) := by
  unfold W2.paramsCtx at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  refine ⟨q, List.mem_reverse.mp hq, rfl, ?_⟩
  unfold W2.paramE
  cases W2.isRefTy q.ty <;> simp

/-- A unit's parameters borrow only `o`. -/
theorem paramsCtx_imm {P : W2.Node → Prop} {ps : List Param} {o : W2.Node} (ho : P o) :
    ImmCtxP P (W2.paramsCtx ps o) := by
  intro e he
  obtain ⟨q, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := paramsCtx_mem he
  · exact .inl (by rw [h]; rfl)
  · exact .inr (.inl ⟨_, h, fun n hn => by rw [List.mem_singleton.mp hn]; exact ho⟩)

/-- A function's context at entry with its capabilities at `sgs`: `W2.fnCtxW` at the
certificate's signatures under no loan pairs and modes (decision 2483: instances where there is
handler state). -/
def fnCtxW (p : Program) (fd : FnDecl) (sgs : List W2.Sig) : W2.Ctx :=
  W2.paramsCtx fd.params .ext ++ capsCtxE p fd.caps sgs

/-- A function's context at entry borrows only `.ext`, its parameters' referents (decision 1511). -/
theorem fnCtxW_side (p : Program) (fd : FnDecl) (sgs : List W2.Sig) :
    ImmCtxP (SideNode .ext) (fnCtxW p fd sgs) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact paramsCtx_imm (.inl rfl) e he
  · exact capsCtxE_imm p fd.caps sgs e he

/-- A function's context at entry binds instances only where there is handler state (decision
2483). -/
theorem fnCtxW_instIn (p : Program) (fd : FnDecl) (sgs : List W2.Sig) : InstIn p (fnCtxW p fd sgs) := by
  intro e he i hi
  rcases List.mem_append.mp he with he | he
  · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem he <;> rw [he'] at hi <;> cases hi
  · exact capsCtxE_instIn p fd.caps sgs e he i hi

/-- `check₂`'s context of a function body under a certificate without loan pairs and modes
(`CertOK`, decision 2483). -/
theorem fnCtxW_eq {p : Program} {C : W2.Cert} {fd : FnDecl} (hL : C.loans = []) (hM : C.modes = []) :
    W2.fnCtxW p C fd = fnCtxW p fd (W2.fnSigs p C fd) := by
  simp only [W2.fnCtxW, fnCtxW, hL, hM, List.lookup, Option.getD_none, capsCtxW_nil]

/-- A function's context at entry, as weir's preamble orders it. -/
theorem unit_fnCtx {p : Program} {fd : FnDecl} {sigs : List CapSig} :
    fnCtxW p fd (sigs.map toSig) = fd.params.reverse.map (fun q => (q.name, W2.paramE q.ty .ext)) ++
      (fd.caps.zip sigs).reverse.map (fun x => (x.1.name, capE p (toSig x.2))) := by
  simp [fnCtxW, W2.paramsCtx, capsCtxE, List.zip_map_right, List.map_reverse, Function.comp_def]

theorem unit_find_mem_ctx : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ y, (y, e) ∈ Γ
  | [], _, _, h => nomatch h
  | (y, e') :: Γ, x, e, h => by
    simp only [W2.Ctx.find] at h
    split at h
    · cases h; exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨z, hz⟩ := unit_find_mem_ctx h; exact ⟨z, List.mem_cons_of_mem _ hz⟩

theorem unit_find_mem_name : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    (x, e) ∈ Γ
  | [], _, _, h => nomatch h
  | (y, e') :: Γ, x, e, h => by
    simp only [W2.Ctx.find] at h
    split at h
    · rename_i hy
      cases h
      rw [show x = y from (by simpa using hy : y = x).symm]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (unit_find_mem_name h)

/-- `capsCtxE` finds what `W2.capsCtx` finds, by signature (decision 2483). -/
theorem capSig_capsCtxE (p : Program) (cps : List CapParam) (sigs : List W2.Sig) (x : String) :
    capSig ((capsCtxE p cps sigs).find x) = capSig ((W2.capsCtx cps sigs).find x) := by
  let g : W2.Entry → W2.Entry := fun e => match e with
    | .cap s => capE p s
    | e => e
  have hm : capsCtxE p cps sigs = (W2.capsCtx cps sigs).map fun y => (y.1, g y.2) := by
    simp [capsCtxE, W2.capsCtx, List.map_map, Function.comp_def, g]
  rw [hm, find_map_snd]
  cases hf : (W2.capsCtx cps sigs).find x with
  | none => rfl
  | some e =>
    have hc : ∃ s, e = .cap s := by
      have := unit_find_mem_name hf
      simp only [W2.capsCtx, List.mem_map, List.mem_reverse] at this
      obtain ⟨⟨c, s⟩, -, he⟩ := this
      exact ⟨s, (Prod.mk.inj he).2.symm⟩
    obtain ⟨s, rfl⟩ := hc
    exact capSig_capE p s

theorem unit_fnCtx_held {p : Program} {fd : FnDecl} {sgs : List W2.Sig} (x : String) (t : Ty) :
    W2.Ctx.find (fnCtxW p fd sgs) x ≠ some (.held t) := by
  intro h
  obtain ⟨y, hy⟩ := unit_find_mem_ctx h
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hy <;> cases he
  · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
    exact (capE_ne p s).2.1 t (Prod.mk.inj he).2.symm

/-- A function binds no continuation (its parameters have W₂ types or are borrows). -/
theorem unit_fnCtx_cont {p : Program} {fd : FnDecl} {sgs : List W2.Sig}
    (hq : ∀ q ∈ fd.params, W4.tyW4 q.ty = true) (x : String) (T : Ty) (kd : Kind) (o : Bool) :
    W2.Ctx.find (fnCtxW p fd sgs) x ≠ some (.loc (.cont T kd) o) := by
  intro h
  obtain ⟨y, hy⟩ := unit_find_mem_ctx h
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, hq', -, ⟨hr, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hy
    · have := tyW2_of_tyW4 (hq q hq') hr
      simp only [W2.Entry.loc.injEq] at he
      rw [← he.1] at this; simp [W2.tyW2] at this
    · cases he
  · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
    exact (capE_ne p s).1 _ o (Prod.mk.inj he).2.symm

/-- A function's context at entry holds no `match &mut` binder. -/
theorem unit_fnCtx_mu {p : Program} {fd : FnDecl} {sgs : List W2.Sig} (x : String) (r : W2.RefE)
    (h : W2.Ctx.find (fnCtxW p fd sgs) x = some (.ref r)) : r.mu = false := by
  obtain ⟨y, hy⟩ := unit_find_mem_ctx h
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hy
    · cases he
    · cases he; rfl
  · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
    exact absurd (Prod.mk.inj he).2.symm ((capE_ne p s).2.2.1 r)

/-- A function's context at entry moves no local: its parameters are owned or borrows. -/
theorem unit_fnCtx_owned (p : Program) (fd : FnDecl) (sgs : List W2.Sig) :
    ∀ y ∈ fnCtxW p fd sgs, ∀ t, y.2 ≠ .loc t false := by
  intro y hy t he
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hy <;> rw [he'] at he <;> cases he
  · obtain ⟨c, s, -, rfl⟩ := capsCtxE_mem hy
    exact (capE_ne p s).1 t false he

/-- A function's context at entry holds no borrow of a local or its variant: its borrow parameters
borrow `.ext`. -/
theorem unit_fnCtx_noLoc (p : Program) (fd : FnDecl) (sgs : List W2.Sig) :
    ∀ y r, (y, W2.Entry.ref r) ∈ fnCtxW p fd sgs → ∀ n, ¬ LvIn n r.os := by
  intro y r hy n hn
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hy
    · cases he'
    · cases he'; simp [LvIn] at hn
  · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hy
    exact (capE_ne p s).2.2.1 r (Prod.mk.inj he).2.symm

/-- A capability in a function's context is at one of its signatures. -/
theorem unit_fnCtx_sig {p : Program} {fd : FnDecl} {sgs : List W2.Sig} {x : String} {sg : W2.Sig}
    (h : capSig (W2.Ctx.find (fnCtxW p fd sgs) x) = some sg) : sg ∈ sgs := by
  obtain ⟨e, h, hse⟩ := capSig_some h
  obtain ⟨y, hy⟩ := unit_find_mem_ctx h
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hy <;> (dsimp only at he; subst he; cases hse)
  · obtain ⟨c, s, hz, he⟩ := capsCtxE_mem hy
    rw [(Prod.mk.inj he).2, capSig_capE] at hse
    cases hse
    exact (List.of_mem_zip hz).2

/-! ## A clause's context -/

/-- Where a clause's borrow parameters point (`W2.clauseCtxW`): the perform site's frame, gone
before a `raise` clause runs. -/
def clauseNode (cl : Clause) : W2.Node := if cl.kind == .raise then .stale else .frame

theorem clauseNode_imm (cl : Clause) : ImmNode (clauseNode cl) := by
  unfold clauseNode; split <;> trivial

/-- A clause's `self`: `.other`, or for a handler with fields `.selfS` owning none (slice B). -/
theorem selfE_false_cases (p : Program) (h : HandlerDecl) :
    W2.selfE p h false = .other ∨ W2.selfE p h false = .selfS h.name none := by
  unfold W2.selfE; split <;> simp

/-- A clause's context as `check₂` checks it (`W2.clauseCtxW`), its pair without loan pairs and
modes: the `cont k` binder of a suspending clause innermost, the parameters (`W2.paramsCtx`,
borrows into `clauseNode`), `self` (`W2.selfE`: `.selfS` owning none for a handler with fields,
slice B), then the handler's capabilities (decision 2483: instances where there is handler
state). -/
def clauseCtxR (p : Program) (h : HandlerDecl) (sigs : List W2.Sig) (cl : Clause) : W2.Ctx :=
  let base := W2.paramsCtx cl.params (clauseNode cl) ++
    ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs
  match cl.cont, W2.findOp p h.effect cl.op with
  | some k, some od =>
    if W2.kindS cl.kind then (k, W2.Entry.loc (.cont od.ret cl.kind) true) :: base else base
  | _, _ => base

/-- A clause's context borrows only the perform site's frame (or, for a `raise` clause, what is
dead; decision 1512). -/
theorem clauseCtxR_side (p : Program) (h : HandlerDecl) (sigs : List W2.Sig) (cl : Clause) :
    ImmCtxP (SideNode .frame) (clauseCtxR p h sigs cl) := by
  have hb : ImmCtxP (SideNode .frame)
      (W2.paramsCtx cl.params (clauseNode cl) ++ ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · refine paramsCtx_imm ?_ e he
      unfold clauseNode; split
      · exact .inr rfl
      · exact .inl rfl
    · rcases List.mem_cons.mp he with rfl | he
      · rcases selfE_false_cases p h with e | e <;> simp only [e]
        · exact .inl rfl
        · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
      · exact capsCtxE_imm p h.caps sigs e he
  unfold clauseCtxR
  split
  · split
    · exact .cons (.inl rfl) hb
    · exact hb
  · exact hb

/-- A clause's context has no `self` owning fields (`NoSelfFin`). -/
theorem clauseCtxR_noSelfFin (p : Program) (h : HandlerDecl) (sigs : List W2.Sig) (cl : Clause) :
    NoSelfFin (clauseCtxR p h sigs cl) := by
  have hb : NoSelfFin
      (W2.paramsCtx cl.params (clauseNode cl) ++ ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs) := by
    intro y hn fs he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem he <;> simp at he
    · rcases List.mem_cons.mp he with he | he
      · rcases selfE_false_cases p h with e | e <;> simp [e] at he
      · obtain ⟨c, s, -, he⟩ := capsCtxE_mem he
        rcases capE_cases p s with h' | ⟨-, h'⟩ <;> rw [h'] at he <;> simp at he
  unfold clauseCtxR
  split
  · split
    · exact hb.cons fun _ _ e => by cases e
    · exact hb
  · exact hb

/-- `check₂`'s context of a clause, its pair without loan pairs and modes (decision 2483). -/
theorem clauseCtxW_eq {p : Program} {C : W2.Cert} {h : HandlerDecl} {sigs : List W2.Sig}
    {cl : Clause} (hL : ((W2.findCert C h.name sigs).map (·.loans)).getD [] = [])
    (hM : ((W2.findCert C h.name sigs).map (·.modes)).getD [] = []) :
    W2.clauseCtxW p C h sigs cl = clauseCtxR p h sigs cl := by
  simp only [W2.clauseCtxW, clauseCtxR, clauseNode, hL, hM, capsCtxW_nil]
  cases cl.cont <;> cases W2.findOp p h.effect cl.op <;> rfl

/-- A clause that does not suspend binds no continuation. -/
theorem clauseCtxR_of_kindS {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    (hk : W2.kindS cl.kind = false) : clauseCtxR p h sigs cl =
      W2.paramsCtx cl.params (clauseNode cl) ++ ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs := by
  unfold clauseCtxR; split <;> simp [hk]

/-- An entry of a clause's context: the `cont k` binder's, a parameter's, `self`'s or a
capability's. -/
theorem clauseCtxR_mem {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {e : String × W2.Entry} (he : e ∈ clauseCtxR p h sigs cl) :
    (∃ T kd, e.2 = .loc (.cont T kd) true) ∨ e ∈ W2.paramsCtx cl.params (clauseNode cl) ∨
      e = ("self", W2.selfE p h false) ∨ ∃ sg, e.2 = capE p sg := by
  have hb : ∀ e ∈ W2.paramsCtx cl.params (clauseNode cl) ++
      ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs,
      (∃ T kd, e.2 = .loc (.cont T kd) true) ∨ e ∈ W2.paramsCtx cl.params (clauseNode cl) ∨
        e = ("self", W2.selfE p h false) ∨ ∃ sg, e.2 = capE p sg := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact .inr (.inl he)
    rcases List.mem_cons.mp he with he | he
    · exact .inr (.inr (.inl he))
    · obtain ⟨c, sg, -, rfl⟩ := capsCtxE_mem he
      exact .inr (.inr (.inr ⟨sg, rfl⟩))
  unfold clauseCtxR at he
  dsimp only at he
  split at he
  · split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inl ⟨_, _, rfl⟩
      · exact hb e he
    · exact hb e he
  · exact hb e he

/-- A clause's context binds instances only where there is handler state (decision 2483). -/
theorem clauseCtxR_instIn {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause} :
    InstIn p (clauseCtxR p h sigs cl) := by
  intro e he i hi
  rcases clauseCtxR_mem he with ⟨T, kd, he'⟩ | hm | rfl | ⟨sg, he'⟩
  · rw [he'] at hi; cases hi
  · obtain ⟨q, -, -, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hm <;> rw [he'] at hi <;> cases hi
  · rcases selfE_false_cases p h with e | e <;> simp only [e] at hi <;> cases hi
  · rw [he'] at hi; exact capE_instIn i hi

/-- A clause's context: its locals, then `self` and the handler's capabilities. -/
theorem clauseCtxR_eq (p : Program) (h : HandlerDecl) (sigs : List W2.Sig) (cl : Clause) :
    ∃ pre : W2.Ctx, (∀ e ∈ pre, capSig (some e.2) = none) ∧
      clauseCtxR p h sigs cl = pre ++ ("self", W2.selfE p h false) :: capsCtxE p h.caps sigs := by
  have hb : ∀ e ∈ W2.paramsCtx cl.params (clauseNode cl), capSig (some e.2) = none := by
    intro e he
    obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem he <;> rw [he] <;> rfl
  unfold clauseCtxR
  split
  · split
    · refine ⟨_ :: _, ?_, rfl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hb e he
    · exact ⟨_, hb, rfl⟩
  · exact ⟨_, hb, rfl⟩

/-- A clause's context holds nothing. -/
theorem clauseCtxR_held {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {x : String} {t : Ty} : W2.Ctx.find (clauseCtxR p h sigs cl) x ≠ some (.held t) := by
  intro hf
  rcases clauseCtxR_mem (unit_find_mem_name hf) with ⟨T, kd, he⟩ | hm | hm | ⟨sg, he⟩
  · cases he
  · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hm <;> cases he
  · have := congrArg Prod.snd hm
    rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
  · exact (capE_ne p sg).2.1 t he.symm

/-- A clause's context holds no `match &mut` binder. -/
theorem clauseCtxR_mu {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {x : String} {r : W2.RefE} (hf : W2.Ctx.find (clauseCtxR p h sigs cl) x = some (.ref r)) :
    r.mu = false := by
  rcases clauseCtxR_mem (unit_find_mem_name hf) with ⟨T, kd, he⟩ | hm | hm | ⟨sg, he⟩
  · cases he
  · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hm
    · cases he
    · cases he; rfl
  · have := congrArg Prod.snd hm
    rcases selfE_false_cases p h with e | e <;> simp only [e] at this <;> cases this
  · exact absurd he.symm ((capE_ne p sg).2.2.1 r)

/-- A clause's start mask (`staleBit`) masks no name its context finds no borrow at, nor any name
of a clause that is no `raise` clause: only a `raise` clause's borrow parameters are dead, which
its quiet run names not (decision 1722). -/
theorem clauseCtxR_stale {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    {x : String} (hx : cl.kind = .raise → ∀ r, (clauseCtxR p h sigs cl).find x ≠ some (.ref r)) :
    (((clauseCtxR p h sigs cl).find x).map staleBit).getD false = false := by
  cases hf : (clauseCtxR p h sigs cl).find x with
  | none => rfl
  | some e =>
    have hm := unit_find_mem_name hf
    simp only [Option.map_some, Option.getD_some]
    rcases clauseCtxR_mem hm with ⟨T, kd, he⟩ | hm | hm | ⟨sg, he⟩
    · simp only at he; rw [he]; rfl
    · obtain ⟨q, -, h1, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hm
      · simp only at he; rw [he]; rfl
      · simp only at he h1; rw [he]
        by_cases hk : cl.kind = .raise
        · rw [he] at hf; exact absurd hf (hx hk _)
        · simp [staleBit, clauseNode, hk]
    · simp only [Prod.mk.injEq] at hm; rw [hm.2]
      rcases selfE_false_cases p h with e | e <;> rw [e] <;> rfl
    · simp only at he; rw [he]; rcases capE_cases p sg with he' | ⟨-, he'⟩ <;> rw [he'] <;> rfl

/-- A clause's start mask masks something only in a `raise` clause (decision 3520). -/
theorem clauseCtxR_mask_raise {p : Program} {h : HandlerDecl} {sigs : List W2.Sig} {cl : Clause}
    (ht : true ∈ (clauseCtxR p h sigs cl).map fun e => staleBit e.2) : cl.kind = .raise := by
  refine Classical.byContradiction fun hk => ?_
  obtain ⟨e, he, hb⟩ := List.mem_map.mp ht
  rcases clauseCtxR_mem he with ⟨T, kd, he'⟩ | hm | hm | ⟨sg, he'⟩
  · rw [he'] at hb; cases hb
  · obtain ⟨q, -, h1, ⟨-, he'⟩ | ⟨-, he'⟩⟩ := paramsCtx_mem hm
    · rw [he'] at hb; cases hb
    · rw [he'] at hb; simp [staleBit, clauseNode, hk] at hb
  · rw [hm] at hb; rcases selfE_false_cases p h with e | e <;> simp only [e] at hb <;> cases hb
  · rw [he'] at hb; rcases capE_cases p sg with he'' | ⟨-, he''⟩ <;> rw [he''] at hb <;> cases hb

/-- A clause that does not suspend has a context of W₂ locals and borrows. -/
theorem ctxTyOk_clauseCtxR {p : Program} {h : HandlerDecl} {cl : Clause}
    (hps : ∀ q ∈ cl.params, W4.tyW4 q.ty = true) (hk : W2.kindS cl.kind = false) (sigs : List W2.Sig) :
    ctxTyOk (clauseCtxR p h sigs cl) = true := by
  rw [clauseCtxR_of_kindS hk]
  simp only [ctxTyOk, List.all_append, List.all_cons, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun e he => ?_, by rcases selfE_false_cases p h with e | e <;> rw [e] <;> rfl,
    fun e he => ?_⟩
  · obtain ⟨q, hq, -, ⟨hr, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem he <;> rw [he]
    · exact tyW2_of_tyW4 (hps q hq) hr
    · rfl
  · obtain ⟨c, s, -, rfl⟩ := capsCtxE_mem he
    rcases capE_cases p s with he' | ⟨-, he'⟩ <;> simp only [he'] <;> rfl

/-- The relation at a function's entry: weir's preamble state against the function's context
with its capabilities at weir's signatures. -/
theorem unit_fn_inv {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)} {fd : FnDecl}
    {sigs : List CapSig} {s : St} {ps scope0 : List (String × Binding)} (hfd : fd ∈ p.fns)
    (hw : FragW4R p) (hd : DeclW3 p) (hnames : FnNames p) (hdec : DeclsOK p) (hcert : CertOK p C K)
    (hcont : W3.ContSyn p)
    (hknown : KnownOK p C K) (hans : AnswersOK K) (hhn : HandlerNames p)
    (hsyn : SynOK p) (hops : ClauseOps p)
    (hU : ∀ sg ∈ sigs.map toSig, sg ∈ SigU p C) (hok : ∀ sg ∈ sigs, CapOK p sg)
    (hF : Fresh p K s) (hsc : s.ctx.scopes = [ps, scope0])
    (hcaps : UnitF2 CapRel (fd.caps.zip sigs).reverse scope0.reverse)
    (hpars : UnitF2 (ParRel s) fd.params.reverse ps.reverse) (hnd : (locIds ps).Nodup)
    (hesc0 : ∀ x ∈ scope0, ∀ ci, x.2 = .cap ci → ci.escapes = [])
    (hsf : s.ctx.selfFields = none) :
    Inv p C s (fnCtxW p fd (sigs.map toSig)) Check.OUTER
      ((fnCtxW p fd (sigs.map toSig)).map fun _ => false) := by
  have hbinds : binds s.ctx = ps.reverse ++ scope0.reverse := by simp [binds, hsc]
  have hids : locIds (binds s.ctx) = (locIds ps).reverse := by
    rw [hbinds, unit_locIds_append, unit_locIds_caps hcaps, unit_locIds_reverse, List.append_nil]
  have hpar : ∀ id ∈ locIds (binds s.ctx), id < s.ctx.locals.size ∧ lvlOf s id = 0 := by
    intro id hid
    rw [hbinds, unit_locIds_append, unit_locIds_caps hcaps, List.append_nil] at hid
    obtain ⟨x, hx⟩ := unit_mem_locIds hid
    obtain ⟨q, -, -, id', h2, h3, h4⟩ := hpars.mem_right _ hx
    cases h2
    exact ⟨h3.size, h4⟩
  have hname : ∀ c t, NameLv s c t → t = Check.OUTER := by
    rintro c t (⟨ci, hci, rfl⟩ | ⟨-, cl, hcl, -⟩)
    · obtain ⟨e, he, -, he2⟩ := unit_find_mem hci
      rw [hbinds] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
        rw [he2] at h2; cases h2
      · obtain ⟨q, -, -, ci', h2, -, h4⟩ := hcaps.mem_right _ he
        rw [he2] at h2; cases h2; exact h4
    · rw [hF.clause] at hcl; cases hcl
  -- the capabilities a unit starts with are given no escapes
  have hnoesc : ∀ c O t fs, ¬ EscLv s c O t fs := by
    rintro c O t fs ⟨ci, hci, o, -, ls, hls, -⟩
    obtain ⟨e, he, -, he2⟩ := unit_find_mem hci
    rw [hbinds] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
      rw [he2] at h2; cases h2
    · rw [hesc0 e (List.mem_reverse.mp he) ci he2] at hls; cases hls
  have hcorr := fun ν => unit_corr_pars (s := s) (G := Guarded s) (ν := ν)
    (fun id ⟨g, hg, _⟩ => by rw [hF.guards] at hg; cases hg) hF.clause
    (unit_corr_caps (s := s) (f := s.flow) (G := Guarded s) hcaps fun x hx =>
      hok x.2 (List.of_mem_zip (List.mem_reverse.mp hx)).2) hpars
  have hfn := (unit_fnCtx (p := p) (fd := fd) (sigs := sigs))
  have hpend : ∀ id, id ∉ s.ctx.pending := by rw [hF.pending]; exact fun _ h => nomatch h
  have hguard : ∀ g, g ∉ s.ctx.guards := by rw [hF.guards]; exact fun _ h => nomatch h
  have hwith : ∀ t, t ∉ s.ctx.withs := by rw [hF.withs]; exact fun _ h => nomatch h
  have hab : ∀ u F, s.aborted.lookup u ≠ some F := by rw [hF.aborted]; exact fun _ _ h => nomatch h
  have hwinv : WInv p s :=
    { prog := hF.prog, mute := hF.mute
      abKeys := fun u F h => absurd h (hab u F)
      withsLt := fun t h => absurd h (hwith t)
      pendLe := fun id h => absurd h (hpend id)
      pendSz := fun id h => absurd h (hpend id)
      pendFresh := fun id h => absurd h (hpend id)
      pendNG := fun id h => absurd h (hpend id)
      abPend := fun u F h => absurd h (hab u F)
      guardIds := fun g h => absurd h (hguard g)
      flowSz := hF.flowSz
      bindSz := fun id h => (hpar id h).1
      bindLe := fun id h => by simp [(hpar id h).2, hF.level]
      guardLe := fun g h => absurd h (hguard g)
      abSz := fun u F h => absurd h (hab u F)
      outer := by rw [hF.level]; decide
      capsLe := fun x ci h => by rw [hname x ci.level (.inl ⟨ci, h, rfl⟩), hF.level]; decide
      frame := fun f h => by rw [hF.frame] at h; cases h
      selfIds := fun ws hw => by rw [hsf] at hw; cases hw
      ownW := hF.ownW
      mutFree := hF.mutFree
      kb := hF.kb
      loanK := fun q h => by rw [hF.loans] at h; cases h
      varK := fun q h => by rw [hF.variants] at h; cases h
      genU := fun j hj hk => absurd hk (hF.noGen j hj)
      stack := .inl hF.guards }
  have hnoself : ∀ b ∈ binds s.ctx, b.1 ≠ "self" := by
    intro b hb
    rw [hbinds] at hb
    have hfn' := hnames fd hfd
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨q, hq, h1, -⟩ := hpars.mem_right _ hb
      rw [h1]
      exact hfn' _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_reverse.mp hq)))
    · obtain ⟨x, hx, h1, -⟩ := hcaps.mem_right _ hb
      rw [h1]
      exact hfn' _ (List.mem_append_left _
        (List.mem_map_of_mem (List.of_mem_zip (List.mem_reverse.mp hx)).1))
  have hkinds : ∀ t, W2.copyTy p t = true → W2.md p t = false := by
    intro t ht
    cases t with
    | struct n =>
      simp only [W2.copyTy, bitcopy, Option.any_eq_true] at ht
      obtain ⟨sd, hsd, hc⟩ := ht
      obtain ⟨h1, h2⟩ := hdec.kinds sd (List.mem_of_find?_eq_some hsd) hc
      have hh : Check.heldAny p (Check.ownsOne p) (.struct n) = false :=
        W2.heldAny_struct_nil fun sd hsd => frag_fields hw hsd
      simp [W2.md, isLinear, needsDrop, hsd, h1, h2, hh]
    | enum n => simp only [W2.md]; exact frag_enum_md hw n
    | _ => simp_all [W2.copyTy, W2.md]
  exact
    { prog := hF.prog, mute := hF.mute
      corr := by
        rw [hbinds, hfn, List.map_append, List.map_map, List.map_map]
        exact (hcorr _).X_mono fun _ h => h.elim
      live := hF.dead
      lvl := by rw [hF.level]; decide
      noself := hnoself
      nodup := by rw [hids]; exact (List.reverse_perm _).nodup_iff.mpr hnd
      pendK := fun id h => absurd h (hpend id)
      self := fun cl h => by rw [hF.clause] at h; cases h
      selfF := fun cl h => by rw [hF.clause] at h; cases h
      clFr := fun cl h => by rw [hF.clause] at h; cases h
      known := by rw [hF.known]; exact hknown
      winv := hwinv, cert := by rw [hF.known]; exact hcert, kinds := hkinds
      capsU := fun x sg hx => hU sg (unit_fnCtx_sig hx)
      selfOut := fun cl h => by rw [hF.clause] at h; cases h
      guardLv := fun g h => absurd h (hguard g)
      effs := fun h hh => hdec.effs h hh
      capLow := fun c t hn _ id hid => by rw [hname c t hn, (hpar id hid).2]; decide
      capLv := fun c t hn _ => by rw [hname c t hn, hF.level]; decide
      escLow := fun c O t fs h => absurd h (hnoesc c O t fs)
      escLv := fun c O t fs h => absurd h (hnoesc c O t fs)
      outLow := ⟨by rw [hF.level]; decide, fun id hid => by rw [(hpar id hid).2]; decide⟩
      hnames := hhn, frag := hw, decl := hd, cont := ContSynS.of_w4 hd (W4.contSyn_of_w3 hcont)
      answers := by rw [hF.known]; exact hans, syn := hsyn, ops := hops, withLow := .nil hF.withs
      noHeld := fun _ x u hm => by
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem hm <;> cases he
        · obtain ⟨c, s, -, he⟩ := capsCtxE_mem hm
          exact (capE_ne p s).2.1 u (Prod.mk.inj he).2.symm
      frLive := fun cl h => by rw [hF.clause] at h; cases h }

/-! ## The epilogue: result type and scope end -/

theorem unit_retW4 {u : Ty} (h : W4.retW4 u = true) : u = .never ∨ W4.tyW4 u = true := by
  by_cases hn : u = .never
  · exact .inl hn
  · exact .inr (tyW4_of_retW4 h hn)

theorem unit_same_of {t u : Ty} (ht : W2.tyW2 t = true) (hu : W2.tyW2 u = true)
    (h : (CTy.of u).same (CTy.of t) = true) : u = t := by
  cases t <;> cases u <;> simp_all [W2.tyW2, CTy.of, CTy.same]

/-- A quiet `expectTy (CTy.of u) (CTy.of t)` of W₄ local types: a clause parameter's against its
op's. -/
theorem unit_expect4 {t u : Ty} (ht : W4.tyW4 t = true) (hu : W4.tyW4 u = true)
    (h : CTy.of t = .never ∨ CTy.of t = .fresh ∨ (CTy.of u).hasErr = true ∨
      (CTy.of t).hasErr = true ∨ (CTy.of u).same (CTy.of t) = true) : u = t := by
  rcases h with h | h | h | h | h
  · cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of]
  · cases t <;> simp [CTy.of] at h
  · rw [CTy.of_hasErr] at h; cases h
  · rw [CTy.of_hasErr] at h; cases h
  · exact unit_same4 ht hu h

/-- A quiet `expectTy (CTy.of u) (CTy.of t)` of a W₄ result type `u` and a W₄ type `t`. -/
theorem unit_expect_of {t u : Ty} (ht : W4.tyW4 t = true) (hu : W4.retW4 u = true)
    (h : CTy.of t = .never ∨ CTy.of t = .fresh ∨ (CTy.of u).hasErr = true ∨
      (CTy.of t).hasErr = true ∨ (CTy.of u).same (CTy.of t) = true) : u = t := by
  rcases unit_retW4 hu with rfl | hu
  · exfalso
    rcases h with h | h | h | h | h
    · cases t <;> simp [W4.tyW4, W2.tyW2, CTy.of] at ht h
    · cases t <;> simp [CTy.of] at h
    · simp [CTy.of, CTy.hasErr] at h
    · rw [CTy.of_hasErr] at h; cases h
    · cases t <;> simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.same]
  exact unit_expect4 ht hu h

theorem unit_qs_popScope {s : St} {ps : List (String × Binding)}
    {rest : List (List (String × Binding))} (hsc : s.ctx.scopes = ps :: rest) :
    QS Check.popScope s fun r s' => r = ps ∧ s' = { s with ctx := { s.ctx with scopes := rest } } := by
  intro _
  obtain ⟨_, _, _, _, _, ⟨_, scopes, _⟩, _⟩ := s
  dsimp only at hsc
  subst hsc
  exact ⟨rfl, rfl⟩

/-- What the scope end leaves after the loop over `done`. -/
def EInv (s : St) (done : List (String × Binding)) (st : St) : Prop :=
  st.ctx.locals = s.ctx.locals ∧ st.flow.dead = s.flow.dead ∧ st.mute = 0 ∧
    (∀ id, id ∉ locIds done → st.flow.get id = s.flow.get id) ∧
    ∀ id ∈ locIds done, s.flow.dead = false → s.flow.get id = true →
      Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false

theorem unit_einv_step {s st : St} {done : List (String × Binding)} {x : String} {id : Nat}
    (h : EInv s done st) (hfresh : id ∉ locIds done)
    (hcase : s.flow.dead = false → s.flow.get id = true →
      Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) :
    EInv s (done ++ [(x, .loc id)]) { st with flow := st.flow.set id false } := by
  obtain ⟨hl, hd, hm, hold, hdone⟩ := h
  refine ⟨hl, hd, hm, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [unit_locIds_append, locIds, List.mem_append, List.mem_singleton, not_or] at hj
    rw [Flow.get_set, ite_eq_right hj.2]; exact hold j hj.1
  · simp only [unit_locIds_append, locIds, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact hdone j hj
    · exact hcase

/-- A quiet scope end: every local of the innermost scope still owned on a live path needs no
destruction (R-Linear, W-ExplicitDrop). -/
theorem unit_qs_endScope {s : St} {ps : List (String × Binding)}
    {rest : List (List (String × Binding))} (hsc : s.ctx.scopes = ps :: rest) (hm : s.mute = 0)
    (hnd : (locIds ps).Nodup) :
    QS Check.endScope s fun _ _ => s.flow.dead = false → ∀ id ∈ locIds ps, s.flow.get id = true →
      Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false := by
  unfold Check.endScope
  refine qs_bind' fr_popScope (fun _ => by fr_tac) (qs_mono (unit_qs_popScope hsc)
    fun r s1 ⟨hr, hs1⟩ _ _ => ?_)
  rw [hr]; subst hs1
  refine qs_bind' fr_prog (fun _ => by fr_tac) (qs_prog fun _ _ => ?_)
  have hnd' : (locIds ps.reverse).Nodup := by
    rw [unit_locIds_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hnd
  refine qs_mono (unit_qs_forIn ps.reverse (fun done _ st => EInv s done st)
    (fun _ _ => by fr_tac) ?_ ps.reverse [] rfl () _ ⟨rfl, rfl, hm, fun _ _ => rfl, fun _ h => nomatch h⟩)
    fun _ _ h => ?_
  · intro done a rest' _ st hL ⟨hl, hd, hm', hold, hdone⟩
    obtain ⟨x, b⟩ := a
    cases b with
    | cap ci =>
      refine qs_pure ⟨_, rfl, hl, hd, hm', fun id hid => hold id (by simpa [unit_locIds_append, locIds] using hid),
        fun id hid => hdone id (by simpa [unit_locIds_append, locIds] using hid)⟩
    | loc id =>
      have hfresh : id ∉ locIds done := by
        rw [← hL, unit_locIds_append] at hnd'
        simp only [locIds] at hnd'
        exact fun h => (List.nodup_append.mp hnd').2.2 id h id List.mem_cons_self rfl
      dsimp only
      qs_tac
      all_goals refine ⟨(), trivial, unit_einv_step ⟨hl, hd, hm', hold, hdone⟩ hfresh fun hd0 ho => ?_⟩
      · rw [← hl]; exact Bool.eq_false_iff.mpr ‹_›
      · exfalso; apply ‹¬(!st.flow.dead && st.flow.get id) = true›
        rw [hd, hold id hfresh, hd0, ho]; rfl
  · exact fun hd id hid ho => h.2.2.2.2 id (by rw [unit_locIds_reverse]; exact List.mem_reverse.mpr hid) hd ho

/-- A context `CorrN` relates to weir bindings none of whose owned locals needs destruction owes
nothing (`mdFree`), under any level map and exemption. -/
theorem unit_corr_mdFree {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hnm : NoMdFields p)
    (hd : ∀ id ∈ locIds bs, f.get id = true →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) : Γ.mdFree p = true := by
  have hmd : ∀ {id t}, LocOK s id t → f.get id = true → id ∈ locIds bs → W2.md p t = false :=
    fun {id t} hl ho hid => by
      obtain ⟨l, hl1, -, hl3, hl4⟩ := hl
      have := hd id hid ho
      rw [Array.getD_eq_getD_getElem?, hl1, Option.getD_some, hl3] at this
      rw [md_of p t hl4]; exact this
  induction h with
  | nil => rfl
  | @loc _ x id t o _ _ _ hl _ ho _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    refine ⟨?_, ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (fun hl' ho' hj => hmd hl' ho' (List.mem_cons_of_mem _ hj))⟩
    cases o
    · rfl
    · cases hm : W2.md p t
      · rfl
      · rw [hmd hl (ho.2 hm rfl) List.mem_cons_self] at hm; cases hm
  | masked _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    exact ⟨rfl, ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (fun hl' ho' hj => hmd hl' ho' (List.mem_cons_of_mem _ hj))⟩
  | @held _ x id t _ _ _ hl _ hf _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    refine ⟨?_, ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (fun hl' ho' hj => hmd hl' ho' (List.mem_cons_of_mem _ hj))⟩
    cases hm : W2.md p t
    · rfl
    · rw [hmd hl (hf hm) List.mem_cons_self] at hm; cases hm
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    exact ⟨trivial, ih (fun j hj => hd j (by simpa [locIds] using hj))
      (fun hl' ho' hj => hmd hl' ho' (by simpa [locIds] using hj))⟩
  | self _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    exact ⟨trivial, ih hd hmd⟩
  | @selfS _ _ hn own _ _ _ _ _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, Bool.and_eq_true] at ih ⊢
    refine ⟨?_, ih hd hmd⟩
    cases own <;> simp [W2.Entry.free, selfOwes_false hnm]
  | ref _ _ _ _ _ ih =>
    simp only [W2.Ctx.mdFree, List.all_cons, W2.Entry.free, Bool.and_eq_true] at ih ⊢
    exact ⟨trivial, ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (fun hl' ho' hj => hmd hl' ho' (List.mem_cons_of_mem _ hj))⟩

/-- What `check₂`'s `fnOk` needs of a function body, besides the abort points' capabilities,
with its capabilities at `sgs`: an abort point through capability parameter `j` is by ops `keep j`
keeps (the body's summary's `keepOf`, so the narrowed bounds `fnCalls` list them, decision 747). -/
def FnPostW (p : Program) (C : W2.Cert) (fd : FnDecl) (sgs : List W2.Sig)
    (keep : Nat → String → Bool) : Prop :=
  ∃ o, W2.chk p C (fnCtxW p fd sgs) fd.body = some o ∧ (o.ty = fd.ret ∨ o.ty = .never) ∧
    (o.ty = .never ∨ o.ctx.mdFree p = true) ∧ (∀ n ∈ W2.tyOs o.ty o.os, n = .ext) ∧
    (∀ r ∈ o.arr, r.cap ≠ "self") ∧
    ∀ r ∈ o.arr, ∀ (j : Nat) cp, fd.caps[j]? = some cp → cp.name = r.cap → ∀ op ∈ r.ops,
      keep j op = true

/-- `FnPostW` at the certificate's signatures, by the ops summary `sm` keeps. -/
def FnPost (p : Program) (C : W2.Cert) (fd : FnDecl) (sm : Summary) : Prop :=
  FnPostW p C fd (W2.fnSigs p C fd) (keepOf sm)

theorem call_zip_idx' {α β} {xs : List α} {ys : List β} {a : α} {b : β} (h : (a, b) ∈ xs.zip ys) :
    ∃ j, ∃ (h1 : j < xs.length) (h2 : j < ys.length), xs[j] = a ∧ ys[j] = b := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  have hj' : j < xs.length ∧ j < ys.length := Nat.lt_min.mp (by simpa using hj)
  refine ⟨j, hj'.1, hj'.2, ?_, ?_⟩
  · have := congrArg Prod.fst he; simpa using this
  · have := congrArg Prod.snd he; simpa using this

/-- A lookup past a prefix binding no capability is one in the rest, by signature (decision
2483). -/
theorem unit_capSig_append {A B : W2.Ctx} {x : String} {s : W2.Sig}
    (hA : ∀ e ∈ A, capSig (some e.2) = none) (h : capSig ((A ++ B).find x) = some s) :
    capSig (B.find x) = some s := by
  induction A with
  | nil => simpa using h
  | cons a A ih =>
    obtain ⟨y, e⟩ := a
    simp only [List.cons_append, W2.Ctx.find] at h
    split at h
    · have he := hA (y, e) List.mem_cons_self
      simp only at he
      rw [he] at h; cases h
    · exact ih (fun e he => hA e (List.mem_cons_of_mem _ he)) h

/-- `W2.capsCtx` binds only capabilities: what is found by signature is a capability (decision
2483). -/
theorem unit_capsCtx_cap {cps : List CapParam} {sigs : List W2.Sig} {x : String} {s : W2.Sig}
    (h : capSig ((W2.capsCtx cps sigs).find x) = some s) : (W2.capsCtx cps sigs).find x = some (.cap s) := by
  obtain ⟨e, he, hse⟩ := capSig_some h
  have hm := unit_find_mem_name he
  simp only [W2.capsCtx, List.mem_map, List.mem_reverse] at hm
  obtain ⟨⟨c, s'⟩, -, hce⟩ := hm
  obtain ⟨-, rfl⟩ := Prod.mk.inj hce
  cases hse
  exact he

/-- A capability in a function's context is a parameter's: `W2.capsCtx` finds it at its signature
(decision 2483: a capability or an instance alike). -/
theorem unit_fnCtx_capsCtx {p : Program} {fd : FnDecl} {sgs : List W2.Sig} {x : String} {s : W2.Sig}
    (h : capSig ((fnCtxW p fd sgs).find x) = some s) : (W2.capsCtx fd.caps sgs).find x = some (.cap s) := by
  have hA : ∀ e ∈ W2.paramsCtx fd.params .ext, capSig (some e.2) = none := by
    intro e he
    obtain ⟨q, -, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := paramsCtx_mem he <;> rw [he] <;> rfl
  have h1 := unit_capSig_append hA h
  rw [capSig_capsCtxE] at h1
  exact unit_capsCtx_cap h1

/-- An abort point's capability, found by signature (decision 2483). -/
theorem ArrCap.capSig {Γ : W2.Ctx} {r : W2.Arr} {s : W2.Sig}
    (h : Γ.find r.cap = some (.cap s) ∨ ∃ i, Γ.find r.cap = some (.inst i) ∧ i.sig = s) :
    KW.Refine.capSig (Γ.find r.cap) = some s := by
  rcases h with h | ⟨i, h, rfl⟩ <;> rw [h] <;> rfl

/-- `fnOk`'s check of a body's abort point against the narrowed bounds (`fnCalls = narrowB sm`):
through a capability parameter of the bounds the body is checked at (`pauseB sm`), by ops the
summary keeps. -/
theorem unit_fnArrOk {p : Program} {fd : FnDecl} {sm : Summary} (hnd : (fd.caps.map (·.name)).Nodup)
    (hlen : sm.bounds.length = fd.caps.length) {r : W2.Arr}
    (hc : ArrCap (fnCtxW p fd (pauseB sm)) r) (hs : r.cap ≠ "self")
    (hk : ∀ (j : Nat) cp, fd.caps[j]? = some cp → cp.name = r.cap → ∀ op ∈ r.ops,
      keepOf sm j op = true) :
    W2.fnArrOk fd (narrowB sm) r = true := by
  rcases hc with ⟨h, -⟩ | ⟨hv, sg, hf, hne, hops⟩
  · exact absurd h hs
  · have hfc := unit_fnCtx_capsCtx (ArrCap.capSig hf)
    have hfc' := hfc
    unfold W2.capsCtx at hfc'
    obtain ⟨cb, hcb, hcb1, hcb2⟩ := unit_find_map_cap (L := (fd.caps.zip (pauseB sm)).reverse) hfc'
    obtain ⟨j0, h1, h2, e1, e2⟩ := call_zip_idx' (List.mem_reverse.mp hcb)
    unfold W2.fnArrOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · refine ⟨(fd.caps[j0], (narrowB sm)[j0]'(by rw [narrowB_length]; rwa [pauseB_length] at h2)),
        List.mem_iff_getElem.mpr ⟨j0, by
          rw [pauseB_length] at h2; simp only [List.length_zip, narrowB_length]; omega, by simp⟩, ?_⟩
      rw [e1]; exact hcb1
    · intro ⟨cp, b⟩ hz
      by_cases hn : cp.name = r.cap
      · refine .inr ⟨?_, fun op hop => ?_⟩
        all_goals
          obtain ⟨j, hj1, hj2, ej1, ej2⟩ := call_zip_idx' hz
          have hj1' : j < fd.caps.length := hj1
          have hcpj : fd.caps[j]? = some cp := by rw [List.getElem?_eq_getElem hj1', ej1]
          obtain ⟨bd, hbd, hb⟩ := narrowB_get (List.getElem?_eq_some_iff.mpr ⟨hj2, ej2⟩)
          have hjl : j < sm.bounds.length := (List.getElem?_eq_some_iff.mp hbd).1
          have hsg : (pauseB sm)[j]? = some (sigPause (toSig bd.sig) (pauseOf sm j)) := by
            simp [pauseB, hbd]
          have hf' := unit_find_capsCtx hnd hcpj hsg
          rw [hn, hfc] at hf'
          cases hf'
        · obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ hne
          have hl := hops op hop
          cases hl' : (sigPause (toSig bd.sig) (pauseOf sm j)).kinds.lookup op with
          | none => rw [hl'] at hl; cases hl
          | some ks =>
            rw [hl', Option.any_some] at hl
            have := sigDrop_lookup (keep := keepOf sm j) hl' (.inr (hk j cp hcpj hn op hop))
            rw [hb]
            exact unit_ab_of_lookup (by rw [this]; exact hl)
        · have hl := hops op hop
          cases hl' : (sigPause (toSig bd.sig) (pauseOf sm j)).kinds.lookup op with
          | none => rw [hl'] at hl; cases hl
          | some ks =>
            rw [hl', Option.any_some] at hl
            rw [hb, sigDrop_lookup (keep := keepOf sm j) hl' (.inr (hk j cp hcpj hn op hop))]
            exact hl
      · exact .inl hn

/-- The pointee referent of a borrow parameter only adds a local and an origin. -/
theorem unit_qs_pointeeReferent {x : String} {t : CTy} {line r : Nat} {s : St} :
    QS (Check.pointeeReferent x t line r) s fun _ s' =>
      UnitGrow s s' ∧ s'.ctx.scopes = s.ctx.scopes := by
  unfold Check.pointeeReferent
  qs_bindc; apply qs_prog; intro _ _
  split
  · split
    · exact qs_pure ⟨UnitGrow.refl _, rfl⟩
    · qs_bindc; apply qs_getCtx; intro _ _
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      refine qs_modifyFlow ?_
      exact ⟨(unitGrow_push _ _ _ _).trans (unitGrow_setOrig _ _ _), rfl⟩
  · exact qs_pure ⟨UnitGrow.refl _, rfl⟩

theorem unitGrow_referents (s : St) (r : List Nat) :
    UnitGrow s { s with ctx := { s.ctx with referents := r } } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, rfl,
    rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, id, fun _ _ => rfl, rfl, rfl,
    fun _ h => MutFree.of_ctx h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- A W₄ function has no `&mut` parameter (decision 2460). -/
theorem unit_paramMuts_nil {p : Program} (hw : FragW4R p) {fl : Flow} :
    ∀ (ids : List Nat) (ps : List Param), (∀ q ∈ ps, W4.tyW4 q.ty = true) →
      Check.paramMuts p fl (ids.zip ps) = []
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: ids, q :: ps, h => by
    have h1 := frag_hasMut hw (h q (by simp))
    have ih := unit_paramMuts_nil hw (fl := fl) ids ps fun q hq => h q (by simp [hq])
    simp only [Check.paramMuts, List.zip_cons_cons, List.filterMap_cons, h1, Bool.and_false,
      Bool.false_eq_true, ite_false] at ih ⊢
    exact ih

theorem unit_paramFoots_nil {p : Program} {c : Check.Ctx} {fl : Flow} (ids : List Nat) (ps : List Param)
    (h : ∀ q ∈ ps, W4.tyW4 q.ty = true) : Check.paramFoots p c fl (ids.zip ps) = [] := by
  have hl : ∀ x ∈ ids.zip ps, W4.tyW4 x.2.ty = true := fun x hx => h _ (List.of_mem_zip hx).2
  unfold Check.paramFoots
  generalize ids.zip ps = l at hl
  generalize 0 = k
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨id, prm⟩ := x
    have hne : ∀ u, CTy.of prm.ty ≠ .refMut u := fun u => of_ne_refMut (hl (id, prm) (by simp))
    simp only [List.zipIdx_cons, List.filterMap_cons]
    exact ih (fun y hy => hl y (by simp [hy])) _

/-- What a quiet run of a function's body establishes of its result and the uids of its capability
parameters (`Q`), from the state its preamble leaves: each parameter's name bound to a capability at
its signature and uid. -/
def BodyClaim (p : Program) (K : List (Check.Inst × Summary)) (fd : FnDecl) (sigs : List CapSig)
    (Q : Check.Info → List Nat → Prop) : Prop :=
  ∀ (s : St) (uids : List Nat), WInv p s → s.known = K → s.ctx.guards = [] →
    (∀ x ci, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) → ci.level < s.ctx.level) →
    uids.Nodup →
    (∀ (j : Nat) cp sg, fd.caps[j]? = some cp → sigs[j]? = some sg →
      ∃ ci, ((binds s.ctx).find? (·.1 == cp.name)).map (·.2) = some (.cap ci) ∧ ci.sig = sg ∧
        uids[j]? = some ci.uid) →
    QS (Check.chkBlock Check.fuel fd.body) s fun i _ => Q i uids

set_option maxHeartbeats 2000000 in
theorem unit_fn_qs {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)} {fd : FnDecl}
    {sigs : List CapSig} {s : St} (hsim : SimB p C Check.fuel) (hfd : fd ∈ p.fns)
    (hw : FragW4R p) (hd : DeclW3 p) (hcont : W3.ContSyn p) (hfuel : FuelOK p) (hsyn : SynOK p)
    (hnames : FnNames p)
    (hdec : DeclsOK p) (hcert : CertOK p C K) (hknown : KnownOK p C K) (hans : AnswersOK K)
    (hhn : HandlerNames p) (hops : ClauseOps p)
    (hU : ∀ sg ∈ sigs.map toSig, sg ∈ SigU p C) (hok : ∀ sg ∈ sigs, CapOK p sg)
    (hs : StartOK p K s) {Q : Check.Info → List Nat → Prop} (hQ : BodyClaim p K fd sigs Q) :
    QS (Check.chkFnInst Check.fuel fd sigs) s fun sm _ =>
      FnPostW p C fd (sigs.map toSig) (keepOf sm) ∧
        ∃ i uids, Q i uids ∧ sm.pauses = Check.pauseOps i.eff uids := by
  unfold Check.chkFnInst
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ _ => ?_)
  qs_bindc; apply qs_prog; intro _ _
  -- no owner parameter (S6 R6c): a refined program uses no region (`usesMut`)
  have hp : Check.usesMut s.prog = false := hs.prog ▸ usesMut_false hw hd
  simp only [Check.paramTy_free hp, Check.sigTy_free hp, Check.ownerRegionEscape_free hp,
    Check.paramRelease_free hp, Check.resultLoans_free hp, Check.capsThrough_free hp,
    Check.receiveParam_free hp, Check.markLent_free hp, pure_bind]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_bindCaps' _ _ _)
    fun r s2 ⟨hcaps, hg2, hsc2, hesc0, hnodes, huids, hcnames, _⟩ _ _ => ?_)
  have hF1 : Fresh p K { s with ctx := {}, flow := {}, aborted := [], handed := [] } :=
    ⟨hs.prog, hs.mute, hs.known, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, rfl,
      ⟨usesMut_false hw hd, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hF2 : Fresh p K s2 := hF1.grow hg2
  have hsf2 : s2.ctx.selfFields = none := hg2.selfFields
  clear hg2
  obtain ⟨scope0, capNodes⟩ := r
  dsimp only at hcaps hesc0 hnodes huids hcnames ⊢
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_pushScope fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_pushScope fun _ _ => ?_)
  refine unit_qs_gen fun s3 e3 => ?_
  have hF3 : Fresh p K s3 := by
    subst e3
    exact (hF2.grow (unitGrow_scopes _ _)).grow (unitGrow_scopes _ _)
  have sc3 : s3.ctx.scopes = [] :: [scope0] := by subst e3; simp [hsc2]
  have hsf3 : s3.ctx.selfFields = none := by subst e3; exact hsf2
  clear e3
  have hex := hd.fnBody fd hfd
  obtain ⟨hpq, hret⟩ := hd.fnSig fd hfd
  -- the value parameters
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn fd.params
    (PInv s3 [scope0]) (fun _ _ => by fr_tac) ?_ fd.params [] rfl [] s3
    ⟨[], sc3, UnitGrow.refl _, .nil, rfl, ⟨by simp, List.nodup_nil, hF3.level⟩⟩)
    fun ids s4₀ h4₀ _ _ => ?_)
  · intro done q rest b st hL hP
    have hq : q ∈ fd.params := by rw [← hL]; simp
    obtain ⟨ps, hps, -⟩ := id hP
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare hps fun _ _ => ?_)
    have hP1 := unit_pinv_step fd.line (hpq q hq) hP hps
    cases hr : W2.isRefTy q.ty
    · simp only [hs.prog, frag_carries hw (tyW2_of_tyW4 (hpq q hq) hr), Bool.false_eq_true, ite_false]
      exact qs_pure ⟨_, rfl, hP1⟩
    · -- a borrow parameter: its referent node, its origins (which `Corr.ref` does not read)
      simp only [hs.prog, carries_of_ref hr, ite_true]
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      qs_bindc; apply qs_modifyFlow; intro _ _
      refine qs_bind' (fr_pointeeReferent _ _ _ _) (fun _ => fr_pure _)
        (qs_mono unit_qs_pointeeReferent fun _ _ ⟨g, hsc⟩ _ _ => ?_)
      exact qs_pure ⟨_, rfl, hP1.grow (((unitGrow_push _ _ _ _).trans (unitGrow_setOrig _ _ _)).trans g)
        hsc⟩
  -- the parameters' referents, and no `&mut` parameter (decision 2460)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  simp only [hs.prog, unit_paramMuts_nil hw _ _ hpq, unit_paramFoots_nil _ _ hpq,
    List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  qs_bindc; apply qs_getCtx; intro _ _
  refine unit_qs_gen fun s4 e4 => ?_
  have h4 : PInv s3 [scope0] fd.params ids s4 := by
    subst e4; exact h4₀.grow (unitGrow_referents _ _) rfl
  clear e4 h4₀
  obtain ⟨ps, hps4, hg4, hpars, hids, -, hnd, -⟩ := h4
  have hF4 := hF3.grow hg4
  have hnd' : (locIds ps).Nodup := hids ▸ hnd
  have hinv := unit_fn_inv hfd hw hd hnames hdec hcert hcont hknown hans hhn hsyn hops hU hok hF4
    hps4 hcaps hpars hnd' hesc0 (hg4.selfFields.trans hsf3)
  -- the body
  have hdepth : 3 * wd fd.body + 1 < Check.fuel := by
    have := hfuel fd.body (by simp [unitBodies]; exact Or.inl ⟨fd, hfd, rfl⟩); omega
  have hvis : Vis (fnCtxW p fd (sigs.map toSig)) ((fnCtxW p fd (sigs.map toSig)).map fun _ => false)
      fd.body :=
    fun x hx => ⟨unit_maskOf_false _ x, fun t => unit_fnCtx_held x t, unit_fnCtx_cont hpq x,
      fun _ => unit_fnCtx_mu x⟩
  have hgi : GImm s4 (fnCtxW p fd (sigs.map toSig)) ((fnCtxW p fd (sigs.map toSig)).map fun _ => false)
      (hasGuard fd.body) (bfree fd.body) (Check.takesPayload fd.body) :=
    ⟨MaskCl.of_false fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl,
      fun hq => absurd hF4.clause hq.2, fun hq => absurd hF4.guards hq,
      fun _ => hinv.corr.noSelfFin hF4.clause⟩
  -- the name of each capability parameter finds it: no value parameter has it
  have hbindC : ∀ (j : Nat) cp sg, fd.caps[j]? = some cp → sigs[j]? = some sg →
      ∃ ci, ((binds s4.ctx).find? (·.1 == cp.name)).map (·.2) = some (.cap ci) ∧ ci.sig = sg ∧
        (capNodes.map (·.1))[j]? = some ci.uid := by
    intro j cp sg hcp hsg
    have hb4 : binds s4.ctx = ps.reverse ++ scope0.reverse := by simp [binds, hps4]
    have hnd0 := List.nodup_append.mp (hdec.fnCaps fd hfd)
    have hidx : ∀ {i k : Nat} {a b : CapParam}, fd.caps[i]? = some a → fd.caps[k]? = some b →
        a.name = b.name → i = k := fun {i k a b} ha hb hab => by
      have hl1 : (fd.caps.map (·.name))[i]? = some b.name := by simp [ha, hab]
      have hl2 : (fd.caps.map (·.name))[k]? = some b.name := by simp [hb]
      exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hl1).1 hnd0.1).mp (hl1.trans hl2.symm)
    have hzq : (fd.caps.zip sigs)[j]? = some (cp, sg) := List.getElem?_zip_eq_some.mpr ⟨hcp, hsg⟩
    have hlen : scope0.length = (fd.caps.zip sigs).length := by
      simpa using congrArg List.length huids
    have hjl : j < scope0.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hzq).1
    have hsome : ((binds s4.ctx).find? (·.1 == cp.name)).isSome := by
      rw [List.find?_isSome]
      obtain ⟨q, hq, hn⟩ := hcnames j scope0[j] (List.getElem?_eq_getElem hjl)
      rw [hzq] at hq; cases hq
      have hm : scope0[j] ∈ ps.reverse ++ scope0.reverse :=
        List.mem_append_right _ (List.mem_reverse.mpr (List.getElem_mem _))
      exact ⟨scope0[j], by rw [hb4]; exact hm, by simp [hn]⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hem := List.mem_of_find?_eq_some he
    have hen : e.1 = cp.name := by simpa using List.find?_some he
    rw [hb4] at hem
    rcases List.mem_append.mp hem with hem | hem
    · obtain ⟨q, hq, h1, -⟩ := hpars.mem_right _ hem
      exact absurd (hen.symm.trans h1) (hnd0.2.2 _ (List.mem_map_of_mem (List.mem_of_getElem? hcp)) _
        (List.mem_map_of_mem (List.mem_reverse.mp hq)))
    · obtain ⟨⟨cq, sq⟩, hq, h1, ci, h2, h3, -⟩ := hcaps.mem_right _ hem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hq)
      obtain ⟨hi1, hi2⟩ := List.getElem?_zip_eq_some.mp hi
      have hij : i = j := hidx hi1 hcp (h1.symm.trans hen)
      subst hij
      rw [hsg] at hi2; cases hi2
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hem)
      obtain ⟨⟨cq', sq'⟩, hq', hn'⟩ := hcnames j' e hj'
      have hjj : j' = i := hidx (List.getElem?_zip_eq_some.mp hq').1 hcp (hn'.symm.trans hen)
      subst hjj
      exact ⟨ci, by rw [he]; simp [h2], h3, by
        rw [hnodes, List.getElem?_map, hj']; simp [unitCapUid, h2]⟩
  have hbody := hQ s4 (capNodes.map (·.1)) hinv.winv hF4.known hF4.guards
    (fun x ci hx => by
      obtain ⟨e, he, -, he2⟩ := unit_find_mem hx
      have hb4 : binds s4.ctx = ps.reverse ++ scope0.reverse := by simp [binds, hps4]
      rw [hb4] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
        rw [he2] at h2; cases h2
      · obtain ⟨q, -, -, ci', h2, -, h4⟩ := hcaps.mem_right _ he
        rw [he2] at h2; cases h2
        rw [h4, hF4.level]; decide)
    (by rw [hnodes, huids]; exact List.nodup_range') hbindC
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac) (qs_mono (qs_and
    (hsim fd.body hdepth s4 _ _ _ hex
      (hsyn fd.body (by simp [unitBodies]; exact Or.inl ⟨fd, hfd, rfl⟩))
      (Soundness.frag_fn_argsIn hw.frag hfd) hvis
      (asgOK_owned (unit_fnCtx_owned p fd _) (unit_fnCtx_noLoc p fd _))
      hgi hinv (GH.nil hF4.guards)) hbody) fun i s5 ⟨⟨o, hchk, hpost, _⟩, hQi⟩ _ _ => ?_)
  have hm5 : s5.mute = 0 := hpost.winv.mute
  have hsc5 : s5.ctx.scopes = ps :: [scope0] := hpost.ctl.scopes.trans hps4
  -- the epilogue
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_reach fun _ _ => ?_)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  rw [List.forIn_nil, pure_bind]
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (qs_expectTy hm5)
    fun _ s6 ⟨e6, hexp⟩ _ _ => ?_)
  have e6' := e6.symm
  subst e6'
  have hbinds4 : binds s4.ctx = ps.reverse ++ scope0.reverse := by simp [binds, hps4]
  have post : (i.origins.any ids.contains = false) →
      (s5.flow.dead = false → ∀ id ∈ locIds ps, s5.flow.get id = true →
      Check.mustDestroy s5.prog (s5.ctx.locals.getD id default).ty = false) → ∀ sm : Summary,
      sm.aborts = Check.abortFacts i.eff (capNodes.map (·.1)) →
        FnPostW p C fd (sigs.map toSig) (keepOf sm) := by
    intro hesc hend sm ha
    have hself : ∀ r ∈ o.arr, r.cap ≠ "self" := by
      intro r hr e
      obtain ⟨t, ⟨ci, hci, -⟩ | ⟨-, cl, hcl, -⟩, -⟩ := hpost.eff r hr
      · obtain ⟨b, hb, hb1, -⟩ := unit_find_mem hci
        exact hinv.noself b hb (hb1.trans e)
      · rw [hF4.clause] at hcl; cases hcl
    -- a value borrows only the parameters' referents (`.ext`): no frame in a function, and a
    -- local's (`.loc`, a parameter at the unit's level) is among the value's weir origins (φ),
    -- which the quiet `R-Escape` check rules out
    have hos : ∀ n ∈ W2.tyOs o.ty o.os, n = .ext := by
      intro n hn
      by_cases hnv : o.ty = .never
      · rw [hnv] at hn; simp [W2.tyOs, W2.isRefTy] at hn
      obtain ⟨-, -, -, ⟨-, hval⟩, hphi⟩ := hpost.ok hnv
      have hv := hval n (tyOs_sub hn)
      have key : ∀ k, LvIn k (W2.tyOs o.ty o.os) → False := fun k hk => by
        obtain ⟨j, hj, hjo⟩ := hphi.2.2.1 k hk
        have hj' : j ∈ locIds ps := by
          have := nuOf_locIds hj
          rw [hbinds4, unit_locIds_append, unit_locIds_caps hcaps, unit_locIds_reverse,
            List.append_nil] at this
          exact List.mem_reverse.mp this
        rw [← hids] at hj'
        simp only [List.any_eq_false] at hesc
        exact absurd (List.elem_eq_true_of_mem hj') (hesc j hjo)
      cases n with
      | ext => rfl
      | frame =>
        obtain ⟨fr, hfr, -⟩ := hphi.1 hn
        rw [hpost.ctl.frame, hF4.frame] at hfr; cases hfr
      | loc k => exact (key k (.inl hn)).elim
      | variant k v =>
        cases v with
        | none => exact (key k (.inr hn)).elim
        | some _ => simp [ValNode] at hv
      | variantOut =>
        obtain ⟨cl, hcl, -⟩ := hphi.2.2.2 hn
        rw [hpost.ctl.clause, hF4.clause] at hcl; cases hcl
      | _ => simp [ValNode] at hv
    refine ⟨o, hchk, ?_, ?_, hos, hself, ?_⟩
    · by_cases hn : o.ty = .never
      · exact .inr hn
      · obtain ⟨-, -, hi, ht, -⟩ := hpost.ok hn
        rw [hi] at hexp
        exact .inl (unit_expect_of (t := o.ty) (u := fd.ret) ht.1 hret hexp).symm
    · by_cases hn : o.ty = .never
      · exact .inl hn
      · obtain ⟨hc, hdd, -, -⟩ := hpost.ok hn
        refine .inr (unit_corr_mdFree hc hd.fieldsMd fun id hid ho => ?_)
        have hid' : id ∈ locIds ps := by
          have : locIds (binds s4.ctx) = (locIds ps).reverse := by
            simp [binds, hps4, unit_locIds_append, unit_locIds_caps hcaps, unit_locIds_reverse]
          rw [this] at hid; exact List.mem_reverse.mp hid
        rw [← hpost.winv.prog]
        exact hend hdd id hid' ho
    · intro r hr j cp hcp hcn op hop
      obtain ⟨ci, hci⟩ : ∃ ci, ((binds s4.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) := by
        obtain ⟨t, ⟨ci, hci, -⟩ | ⟨-, cl, hcl, -⟩, -⟩ := hpost.eff r hr
        · exact ⟨ci, hci⟩
        · rw [hF4.clause] at hcl; cases hcl
      -- the binding `r.cap` finds is capability parameter `j`'s, at uid `uids[j]`
      obtain ⟨e, he, he1, he2⟩ := unit_find_mem hci
      rw [hbinds4] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q, -, -, id, h2, -⟩ := hpars.mem_right _ he
        rw [he2] at h2; cases h2
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp he)
      obtain ⟨⟨cq, sq⟩, hq, hqn⟩ := hcnames j' e hj'
      obtain ⟨hcq, -⟩ := List.getElem?_zip_eq_some.mp hq
      have hnd0 : (fd.caps.map (·.name)).Nodup := (List.nodup_append.mp (hdec.fnCaps fd hfd)).1
      have hjj : j' = j := by
        have hl1 : (fd.caps.map (·.name))[j']? = some r.cap := by simp [hcq, ← he1, hqn]
        have hl2 : (fd.caps.map (·.name))[j]? = some r.cap := by simp [hcp, hcn]
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hl1).1 hnd0).mp
          (hl1.trans hl2.symm)
      subst hjj
      have huid : (capNodes.map (·.1))[j']? = some ci.uid := by
        rw [hnodes, List.getElem?_map, hj']; simp [unitCapUid, he2]
      have hund : (capNodes.map (·.1)).Nodup := by rw [hnodes, huids]; exact List.nodup_range'
      -- the abort point's signature, and its cause by `op`
      have hesc := unit_escAb hcert
      rcases unit_arr_chk hesc fd.body hchk r hr with ⟨h, -⟩ | ⟨-, sg, hf, -, -⟩
      · exact absurd h (hself r hr)
      · obtain ⟨c, hc, hh⟩ := (hpost.cause r hr ci hci sg (ArrCap.capSig hf)).2 op hop
        exact unit_keep_of_holdsOp ha huid hund hc hh
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; qs_noopc; intro _ _
  split
  · exact qs_err_bind hm5 (fun _ => by fr_tac)
  · next hq =>
    refine qs_bind' fr_endScope (fun _ => by fr_tac) (qs_mono (unit_qs_endScope hsc5 hm5 hnd')
      fun _ _ hend _ _ => ?_)
    qs_bindc; apply qs_getCtx; intro _ _
    simp only [Check.unitDestroys_free (usesMut_false hw hd), pure_bind]
    exact qs_pure ⟨post (by simpa using hq) hend _ rfl, i, _, hQi, rfl⟩

end KW.Refine
