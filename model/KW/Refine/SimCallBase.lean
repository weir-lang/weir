module

public import KW.Refine.SimCallLater
public import KW.Refine.Stale
public import KW.Refine.AsgSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

def call_body (n : Nat) (extra : List String) (a : Expr)
    (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr) :
    Check.M (ForInStep (Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)) := do
  let i ← Check.withLater (Check.exprNamesList (List.drop 1 acc.2.2.2.2) ++ extra) (Check.chkExpr n a)
  Check.argShape i a.line
  Check.hold i.ty i.origins a.line
  pure (ForInStep.yield (acc.1.join i.eff, acc.2.1 ++ [i.ty], acc.2.2.1 ++ [i.origins],
    acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2))

def call_tail (n : Nat) (args : List Expr) (extra : List String) (line : Nat) :
    Check.M (Check.Eff × List CTy × List (List Nat) × List Check.Owner) := do
  let c ← Check.getCtx
  let r ← forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)), ([] : List Check.Owner),
    args) (call_body n extra)
  let c' ← Check.getCtx
  let p ← Check.prog
  let f ← Check.getFlow
  let held := Check.heldOrigins p f r.2.1 r.2.2.1
    (c'.pending.take (c'.pending.length - c.pending.length)).reverse
  Check.release c.pending.length
  forIn held PUnit.unit fun o _ => do
    Check.valueDeps o none line
    pure (ForInStep.yield PUnit.unit)
  pure (r.1, r.2.1, held, r.2.2.2.1)

/-- `call_body` behind the footed mark of a call's arguments (decision 2460). -/
def call_bodyF (n : Nat) (footing : Bool) (extra : List String) (a : Expr)
    (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr) :
    Check.M (ForInStep (Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)) := do
  Check.markFooted footing a
  let i ← Check.withLater (Check.exprNamesList (List.drop 1 acc.2.2.2.2) ++ extra) (Check.chkExpr n a)
  Check.argShape i a.line
  Check.hold i.ty i.origins a.line
  pure (ForInStep.yield (acc.1.join i.eff, acc.2.1 ++ [i.ty], acc.2.2.1 ++ [i.origins],
    acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2))

def call_tailF (n : Nat) (footing : Bool) (args : List Expr) (extra : List String) (line : Nat) :
    Check.M (Check.Eff × List CTy × List (List Nat) × List Check.Owner) := do
  let c ← Check.getCtx
  let r ← forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)), ([] : List Check.Owner),
    args) (call_bodyF n footing extra)
  let c' ← Check.getCtx
  let p ← Check.prog
  let f ← Check.getFlow
  let held := Check.heldOrigins p f r.2.1 r.2.2.1
    (c'.pending.take (c'.pending.length - c.pending.length)).reverse
  Check.release c.pending.length
  forIn held PUnit.unit fun o _ => do
    Check.valueDeps o none line
    pure (ForInStep.yield PUnit.unit)
  pure (r.1, r.2.1, held, r.2.2.2.1)

theorem call_chkArgs_eqF (n : Nat) (pts : List CTy) (args : List Expr) (extra : List String) (line : Nat) :
    Check.chkArgs (n + 1) pts args extra line =
      if (pts.length != args.length) = true then Check.err "W-Arity" line >>= fun _ =>
        Check.takeFooting >>= fun ft => call_tailF n ft args extra line
      else Check.takeFooting >>= fun ft => call_tailF n ft args extra line := rfl

theorem call_tailF_false (n : Nat) (args : List Expr) (extra : List String) (line : Nat) :
    call_tailF n false args extra line = call_tail n args extra line := rfl

theorem run_takeFooting {s : St} (hf : s.ctx.footing = false) :
    Check.takeFooting.run s = (false, s) := by
  simp [Check.takeFooting, Check.getCtx, hf, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure]

/-- With no call marking its arguments (`MutFree`), `chkArgs` is `call_tail` (decision 2460). -/
theorem qs_chkArgs {n : Nat} {pts : List CTy} {args : List Expr} {extra : List String} {line : Nat}
    {s : St} {P : Check.Eff × List CTy × List (List Nat) × List Check.Owner → St → Prop}
    (hf : s.ctx.footing = false)
    (h : QS (if (pts.length != args.length) = true then Check.err "W-Arity" line >>= fun _ =>
        call_tail n args extra line else call_tail n args extra line) s P) :
    QS (Check.chkArgs (n + 1) pts args extra line) s P := by
  have key : ∀ s' : St, s'.ctx.footing = false →
      (Check.takeFooting >>= fun ft => call_tailF n ft args extra line).run s' =
        (call_tail n args extra line).run s' := by
    intro s' h'
    have e := run_takeFooting h'
    simp only [StateT.run] at e ⊢
    simp only [bind, StateT.bind, e]
    rfl
  rw [call_chkArgs_eqF]
  split
  · rename_i hc
    rw [ite_eq_left hc] at h
    intro hq
    have e2 : (Check.err "W-Arity" line >>= fun _ => Check.takeFooting >>= fun ft =>
        call_tailF n ft args extra line).run s =
        (Check.err "W-Arity" line >>= fun _ => call_tail n args extra line).run s := by
      simp only [StateT.run, bind, StateT.bind]
      exact key _ (by
        simp only []
        split <;> exact hf)
    rw [e2] at hq ⊢; exact h hq
  · rename_i hc
    rw [ite_eq_right hc] at h
    intro hq
    rw [key s hf] at hq ⊢; exact h hq

/-- The operands `hold` pushed since `s0`, oldest first (`call_tail`'s pending list, decision
2482). -/
def newPend (s0 s : St) : List Nat :=
  (s.ctx.pending.take (s.ctx.pending.length - s0.ctx.pending.length)).reverse

/-- The operands pushed onto `s0`'s pending ones (decision 2482). -/
theorem newPend_eq {s0 s : St} {ns : List Nat} (h : s.ctx.pending = ns ++ s0.ctx.pending) :
    newPend s0 s = ns.reverse := by
  unfold newPend; rw [h]; simp

/-- `heldOrigins` of operands split where the pending operands they held split (decision 2482). -/
theorem heldOrigins_append (p : Program) (f : Flow) : ∀ (tys1 : List CTy) (oss1 : List (List Nat))
    (pend1 : List Nat) (tys2 : List CTy) (oss2 : List (List Nat)) (pend2 : List Nat),
    tys1.length = oss1.length → pend1.length = (tys1.filter fun t => !t.plain).length →
    Check.heldOrigins p f (tys1 ++ tys2) (oss1 ++ oss2) (pend1 ++ pend2) =
      Check.heldOrigins p f tys1 oss1 pend1 ++ Check.heldOrigins p f tys2 oss2 pend2
  | [], [], [], _, _, _, _, _ => by simp [Check.heldOrigins]
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | [], [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | t :: tys1, o :: oss1, pend1, tys2, oss2, pend2, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
    cases hp : t.plain
    · obtain ⟨id, pend1, rfl⟩ : ∃ id pend1', pend1 = id :: pend1' := by
        cases pend1 with
        | nil => simp [hp] at h2
        | cons id pend1' => exact ⟨id, pend1', rfl⟩
      simp only [List.filter_cons, hp, Bool.not_false, ite_true, List.length_cons,
        Nat.add_right_cancel_iff] at h2
      simp only [List.cons_append, Check.heldOrigins, hp, Bool.false_eq_true, ite_false]
      rw [heldOrigins_append p f tys1 oss1 pend1 tys2 oss2 pend2 h1 h2]
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ite_false] at h2
      simp only [List.cons_append, Check.heldOrigins, hp, ite_true]
      rw [heldOrigins_append p f tys1 oss1 pend1 tys2 oss2 pend2 h1 h2]

/-- Weir's held origin of a borrow operand holds `fr` (decision 2482): operand `t` (origins `o`),
after `tys1`, held by pending local `id`, the one pushed after `pend1`, whose origins on `s`'s flow
hold `fr`. -/
def HeldWit (p : Program) (s0 s : St) (tys : List CTy) (oss : List (List Nat)) (fr : Nat) : Prop :=
  ∃ tys1 t tys2 oss1 o oss2 pend1 id pend2, tys = tys1 ++ t :: tys2 ∧ oss = oss1 ++ o :: oss2 ∧
    tys1.length = oss1.length ∧ newPend s0 s = pend1 ++ id :: pend2 ∧
    pend1.length = (tys1.filter fun t => !t.plain).length ∧ t.plain = false ∧
    Check.carriesBorrow p t = true ∧ fr ∈ s.flow.orig id

/-- A held borrow operand's pending local's origins are among weir's held origins (S1b). -/
theorem heldOrigins_orig_mem (p : Program) (f : Flow) {tys1 tys2 : List CTy} {t : CTy}
    {oss1 oss2 : List (List Nat)} {o : List Nat} {pend1 pend2 : List Nat} {id : Nat}
    (h1 : tys1.length = oss1.length) (h2 : pend1.length = (tys1.filter fun t => !t.plain).length)
    (hp : t.plain = false) (hc : Check.carriesBorrow p t = true) :
    f.orig id ∈ Check.heldOrigins p f (tys1 ++ t :: tys2) (oss1 ++ o :: oss2) (pend1 ++ id :: pend2) := by
  rw [heldOrigins_append p f tys1 oss1 pend1 _ _ _ h1 h2]
  apply List.mem_append_right
  simp [Check.heldOrigins, hp, hc]

/-- A witnessed borrow operand's frame node is among weir's held origins (decision 2482). -/
theorem HeldWit.mem {p : Program} {s0 s : St} {tys : List CTy} {oss : List (List Nat)} {fr : Nat}
    (h : HeldWit p s0 s tys oss fr) :
    ∃ os ∈ Check.heldOrigins p s.flow tys oss (newPend s0 s), fr ∈ os := by
  obtain ⟨tys1, t, tys2, oss1, o, oss2, pend1, id, pend2, rfl, rfl, h1, hn, h2, hp, hc, hfr⟩ := h
  exact ⟨s.flow.orig id, by rw [hn]; exact heldOrigins_orig_mem p s.flow h1 h2 hp hc, hfr⟩

/-- Clearing the taken operands' origins only shrinks what origins reach. -/
theorem call_unown_reach {xs : List Nat} {f : Flow} {os : List Nat} {x : Nat}
    (h : x ∈ (call_unown xs f).reach os) : x ∈ f.reach os :=
  Flow.reach_mono (fun k j hj => by
    rw [call_unown_orig] at hj; split at hj
    · simp at hj
    · exact hj) (fun _ h => h) h

/-! ## Origins kept (S1b)

The operands after a borrow one are atomic (`W4.atomic`): a literal, a read or an `&` of a named
local. Their runs push locals and change ownership, and change an existing local's origins only by
renewing loans: a shared loan ends the exclusive loans of an overlapping place (`takeLoan`'s
`sharedEndsExclusive`, decision 7220), a read of a value holding an `&mut` the reborrows through it
(`useEndsReborrows`, decision 7221), each renamed to its dead generation in every origin list. So
the borrow operand's pending local still holds every origin of its value but a loan when `chkArgs`
reads it back (`heldOrigins`): the frame node and bound locals its value borrows (`ORen`). -/

/-- `s'` keeps `s`'s locals and their origins. -/
def OFix (s s' : St) : Prop :=
  s.ctx.locals.size ≤ s'.ctx.locals.size ∧ ∀ id < s.ctx.locals.size, s'.flow.orig id = s.flow.orig id

/-- `s'` keeps `s`'s locals and loans, the loans it adds are fresh locals, and of each existing
local's origins it keeps every existing one but a loan, which a renewal may rename to its dead
generation (`renewLoan`, decisions 7220, 7221). -/
structure ORen (s s' : St) : Prop where
  ext : LocExt s s'
  loans : ∃ new, s'.ctx.loans = s.ctx.loans ++ new ∧ ∀ q ∈ new, s.ctx.locals.size ≤ q.1
  orig : ∀ id y, id < s.ctx.locals.size → y < s.ctx.locals.size → y ∈ s.flow.orig id →
    y ∉ s.ctx.loans.map (·.1) → y ∈ s'.flow.orig id

theorem ORen.refl (s : St) : ORen s s :=
  ⟨LocExt.refl s, ⟨[], by simp, by simp⟩, fun _ _ _ _ h _ => h⟩

theorem ORen.trans {a b c : St} (h1 : ORen a b) (h2 : ORen b c) : ORen a c := by
  obtain ⟨n1, e1, k1⟩ := h1.loans
  obtain ⟨n2, e2, k2⟩ := h2.loans
  have hs := h1.ext.size
  refine ⟨h1.ext.trans h2.ext, ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], fun q hq => ?_⟩,
    fun id y hid hy ho hn => h2.orig id y (Nat.lt_of_lt_of_le hid hs) (Nat.lt_of_lt_of_le hy hs)
      (h1.orig id y hid hy ho hn) ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact k1 q hq
    · exact Nat.le_trans hs (k2 q hq)
  · rw [e1, List.map_append, List.mem_append]
    rintro (h | h)
    · exact hn h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      have := k1 q hq
      omega

/-- A step keeping the locals and loans and every existing local's origins. -/
theorem ORen.of_eq {s s' : St} (hl : s'.ctx.locals = s.ctx.locals) (hn : s'.ctx.loans = s.ctx.loans)
    (ho : ∀ id < s.ctx.locals.size, s'.flow.orig id = s.flow.orig id) : ORen s s' :=
  ⟨⟨Nat.le_of_eq (by rw [hl]), fun _ _ h => by rw [hl]; exact h⟩, ⟨[], by rw [hn, List.append_nil],
    by simp⟩, fun id _ hid _ h _ => by rw [ho id hid]; exact h⟩

/-- An action keeping, from every state, what `ORen` keeps. -/
def OF {α} (m : Check.M α) : Prop := ∀ s, ORen s (m.run s).2

section
variable {α β : Type}

theorem ofx_pure (a : α) : OF (pure a : Check.M α) := fun s => ORen.refl s
theorem ofx_bind {x : Check.M α} {f : α → Check.M β} (hx : OF x) (hf : ∀ a, OF (f a)) :
    OF (x >>= f) := fun s => (hx s).trans (hf (x.run s).1 (x.run s).2)
theorem ofx_get : OF (get : Check.M St) := fun s => ORen.refl s
theorem ofx_modifyGet {g : St → α × St} (h : ∀ s, ORen s (g s).2) : OF (modifyGet g : Check.M α) := h
theorem ofx_inert {m : Check.M α} (h : Inert m) : OF m := fun s => by
  have k := h s
  exact ORen.of_eq (by rw [k.ctx]) (by rw [k.ctx]) fun id _ => by rw [k.flow]
theorem ofx_forIn {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a b, OF (f a b)) : OF (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact ofx_pure _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine ofx_bind (h a init) fun r => ?_
    cases r with
    | done b => exact ofx_pure _
    | yield b => exact ih

/-- An action keeping what `ORen` keeps from every state `ORen` reaches from `s0`: a loop over
`s0`'s loans renewing some (`sharedEndsExclusive`, `movedEndsReborrows`). -/
def OFC (s0 : St) (m : Check.M α) : Prop := ∀ s, ORen s0 s → ORen s (m.run s).2

theorem ofc_of {s0 : St} {m : Check.M α} (h : OF m) : OFC s0 m := fun s _ => h s
theorem ofc_bind {s0 : St} {x : Check.M α} {f : α → Check.M β} (hx : OFC s0 x)
    (hf : ∀ a, OFC s0 (f a)) : OFC s0 (x >>= f) := fun s h =>
  (hx s h).trans (hf (x.run s).1 (x.run s).2 (h.trans (hx s h)))
theorem ofc_forIn {s0 : St} {γ : Type} {xs : List γ} {init : β} {f : γ → β → Check.M (ForInStep β)}
    (h : ∀ a ∈ xs, ∀ b, OFC s0 (f a b)) : OFC s0 (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact ofc_of (ofx_pure _)
  | cons a xs ih =>
    simp only [List.forIn_cons]
    refine ofc_bind (h a List.mem_cons_self init) fun r => ?_
    cases r with
    | done b => exact ofc_of (ofx_pure _)
    | yield b => exact ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

/-- An action from `s` on: `OF` where it starts at `s`. -/
theorem ofx_getCtx_bind {f : Check.Ctx → Check.M α} (h : ∀ s, OFC s (f s.ctx)) :
    OF (Check.getCtx >>= f) := fun s => h s s (ORen.refl s)
end

/-- Renaming loan `l` of `s0` (`renewLoan`) keeps every origin but a loan. -/
theorem ofc_rename {s0 : St} {l g : Nat} (hl : l ∈ s0.ctx.loans.map (·.1)) :
    OFC s0 (Check.modifyFlow (Check.renameOrigin l g)) := fun s hs => by
  obtain ⟨n, e, _⟩ := hs.loans
  show ORen s ({ s with flow := Check.renameOrigin l g s.flow } : St)
  refine ⟨⟨Nat.le_refl _, fun _ _ h => h⟩, ⟨[], by simp, by simp⟩, fun id y _ _ h hn => Flow.orig_renameOrigin_mem h ?_⟩
  rintro rfl
  exact hn (by rw [e, List.map_append]; exact List.mem_append_left _ hl)

/-- `OF` of a `do` block, through binds, branches, loops, `Inert` actions and the `ofx` atom
table. -/
syntax "ofx_tac" : tactic
macro_rules
  | `(tactic| ofx_tac) => `(tactic| repeat (first | (with_reducible intro) | with_reducible apply ofx_bind | with_reducible exact ofx_pure _ | with_reducible exact ofx_get | with_reducible apply ofx_forIn | assumption | with_reducible atom ofx | focus (apply ofx_inert; in_tac; done) | split | rfl | (dsimp only)))

theorem call_inert_lookupLocal (x : String) : Inert (Check.lookupLocal x) := by
  unfold Check.lookupLocal; in_tac
in_register call_inert_lookupLocal

theorem call_inert_placeStorage (q : Place) : Inert (Check.placeStorage q) := by
  unfold Check.placeStorage; in_tac
in_register call_inert_placeStorage

theorem call_inert_paramPath : ∀ q : Place, Inert (Check.paramPath q)
  | .deref (.var x) => by simp only [Check.paramPath]; in_tac
  | .field (.var x) fld => by simp only [Check.paramPath]; in_tac
  | .field (.deref q) fld => by
    simp only [Check.paramPath]
    first | exact inert_bind (call_inert_paramPath _) fun _ => inert_pure _ | exact inert_pure _
  | .field (.field q f) fld => by
    simp only [Check.paramPath]
    first | exact inert_bind (call_inert_paramPath _) fun _ => inert_pure _ | exact inert_pure _
  | .field (.selfField f) fld => by
    simp only [Check.paramPath]
    first | exact inert_bind (call_inert_paramPath _) fun _ => inert_pure _ | exact inert_pure _
  | .field (.gen pa g) fld => by
    simp only [Check.paramPath]
    first | exact inert_bind (call_inert_paramPath _) fun _ => inert_pure _ | exact inert_pure _
  | .var _ | .selfField _ | .deref (.deref _) | .deref (.field ..) | .deref (.selfField _)
  | .gen .. | .deref (.gen ..) => by
    simp only [Check.paramPath]; exact inert_pure _
in_register call_inert_paramPath

theorem call_inert_checkDeps (id l : Nat) : Inert (Check.checkDeps id l) := by
  unfold Check.checkDeps; in_tac
in_register call_inert_checkDeps

theorem call_inert_movedUse (x : String) (t : CTy) (l : Nat) : Inert (Check.movedUse x t l) := by
  unfold Check.movedUse; in_tac
in_register call_inert_movedUse

theorem ofx_modifyCtx (f : Check.Ctx → Check.Ctx) (h : ∀ c, (f c).locals = c.locals)
    (hn : ∀ c, (f c).loans = c.loans) : OF (Check.modifyCtx f) := by
  unfold Check.modifyCtx
  exact ofx_modifyGet fun s => ORen.of_eq (h s.ctx) (hn s.ctx) fun _ _ => rfl

theorem ofx_modifyFlow (g : Flow → Flow) (h : ∀ f id, (g f).orig id = f.orig id) :
    OF (Check.modifyFlow g) := by
  unfold Check.modifyFlow
  exact ofx_modifyGet fun s => ORen.of_eq rfl rfl fun id _ => h _ id

atom_register ofx ofx_modifyCtx
atom_register ofx ofx_modifyFlow

theorem ofx_setOwned (i : Nat) (b : Bool) : OF (Check.setOwned i b) :=
  ofx_modifyFlow _ fun _ _ => rfl
atom_register ofx ofx_setOwned

theorem ofx_newLocal (l : Local) (o : Bool) (os : List Nat) : OF (Check.newLocal l o os) := fun s =>
  show ORen s ({ s with
      ctx := { s.ctx with locals := s.ctx.locals.push l }
      flow := (s.flow.set s.ctx.locals.size o).setOrig s.ctx.locals.size os } : St) from
  ⟨LocExt.push rfl, ⟨[], by simp, by simp⟩, fun id y hid _ h _ => by
    show y ∈ ((s.flow.set _ o).setOrig _ os).orig id
    rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact h⟩
atom_register ofx ofx_newLocal

/-- A loan local pushed and recorded (`takeLoan`): a fresh local and a fresh loan. -/
theorem ofx_newLoan {β} {lc : Local} {L : Nat → Check.Loan} {f : Nat → Unit → Check.M β}
    (hf : ∀ l u, OF (f l u)) :
    OF (Check.newLocal lc false [] >>= fun l =>
      Check.modifyCtx (fun c => { c with loans := c.loans ++ [(l, L l)] }) >>= f l) := fun s =>
  ORen.trans (b := { s with
      ctx := { s.ctx with
        locals := s.ctx.locals.push lc
        loans := s.ctx.loans ++ [(s.ctx.locals.size, L s.ctx.locals.size)] }
      flow := (s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size [] })
    ⟨LocExt.push rfl, ⟨_, rfl, by simp⟩, fun id y hid _ h _ => by
      show y ∈ ((s.flow.set _ false).setOrig _ []).orig id
      rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact h⟩
    (hf s.ctx.locals.size () _)

/-- `renewLoan` of a loan of `s0`: its generation found or made, its end recorded, then the
loan renamed to it. -/
theorem ofc_renewLoan {s0 : St} {l n : Nat} (hl : l ∈ s0.ctx.loans.map (·.1)) :
    OFC s0 (Check.renewLoan l n) := by
  unfold Check.renewLoan
  refine ofc_bind (ofc_of (ofx_inert inert_getCtx)) fun _ => ?_
  dsimp only
  repeat' (first | (with_reducible intro) | (apply ofc_rename; assumption) | (apply ofc_of; ofx_tac; done) | with_reducible apply ofc_bind | split | (dsimp only))

/-- `OFC` of a loop body over `s0`'s loans renewing them. -/
syntax "ofc_tac" : tactic
macro_rules
  | `(tactic| ofc_tac) => `(tactic| repeat' (first | (with_reducible intro) | (apply ofc_renewLoan; assumption) | (apply ofc_rename; assumption) | (apply ofc_of; ofx_tac; done) | with_reducible apply ofc_bind | (dsimp only; done) | (dsimp only) | split))

/-- T1 (decision 7220): renews only loans the state has. -/
theorem ofx_sharedEndsExclusive (lp : Check.LoanPlace) (l n : Nat) :
    OF (Check.sharedEndsExclusive lp l n) := by
  unfold Check.sharedEndsExclusive
  refine ofx_getCtx_bind fun s => ?_
  split
  · exact ofc_of (ofx_pure _)
  · refine ofc_bind (ofc_of (ofx_inert inert_getFlow)) fun _ => ?_
    dsimp only
    refine ofc_forIn fun ⟨x, ln⟩ hm _ => ?_
    have hx : x ∈ s.ctx.loans.map (·.1) := List.mem_map_of_mem (f := (·.1)) hm
    ofc_tac
atom_register ofx ofx_sharedEndsExclusive

/-- A use ending reborrows (decision 7221): renews only loans the state has. -/
theorem ofx_movedEndsReborrows (os : List Nat) (r : Option Check.Route) (n : Nat) :
    OF (Check.movedEndsReborrows os r n) := by
  unfold Check.movedEndsReborrows
  refine ofx_getCtx_bind fun s => ?_
  ofc_tac
  all_goals
    refine ofc_forIn fun ⟨x, ln⟩ hm _ => ?_
    have hx : x ∈ s.ctx.loans.map (·.1) := List.mem_map_of_mem (f := (·.1)) hm
    ofc_tac
atom_register ofx ofx_movedEndsReborrows

/-- What a write or a borrow says of routes changes no origin. -/
theorem ofx_loseRoutes (w : List Nat) : OF (Check.loseRoutes w) := ofx_modifyFlow _ fun _ _ => rfl
atom_register ofx ofx_loseRoutes
theorem ofx_noteRoute (p : Program) (l : Nat) (lp : Check.LoanPlace) : OF (Check.noteRoute p l lp) := by
  unfold Check.noteRoute; ofx_tac
atom_register ofx ofx_noteRoute

/-- An exclusive loan's or a write's ends (`endLoans`): renews only loans the state has. -/
theorem ofx_endLoans (lp : Check.LoanPlace) (k : List Nat) (n : Nat) : OF (Check.endLoans lp k n) := by
  unfold Check.endLoans
  refine ofx_getCtx_bind fun s => ?_
  refine ofc_bind (ofc_of (ofx_inert inert_getFlow)) fun _ => ?_
  refine ofc_bind (ofc_of (ofx_loseRoutes _)) fun _ => ?_
  dsimp only
  refine ofc_forIn fun ⟨x, ln⟩ hm _ => ?_
  have hx : x ∈ s.ctx.loans.map (·.1) := List.mem_map_of_mem (f := (·.1)) hm
  ofc_tac
atom_register ofx ofx_endLoans

theorem ofx_receivedEndsReborrows (p : Program) (t : CTy) (os : List Nat) (n : Nat) :
    OF (Check.receivedEndsReborrows p t os n) := by
  unfold Check.receivedEndsReborrows; ofx_tac
atom_register ofx ofx_receivedEndsReborrows

theorem ofx_useEndsReborrows (p : Program) (t : CTy) (q : Option Place) (os : List Nat) (n : Nat) :
    OF (Check.useEndsReborrows p t q os n) := by
  unfold Check.useEndsReborrows; ofx_tac
atom_register ofx ofx_useEndsReborrows

theorem ofx_withLater {α} {m : Check.M α} (names : List String) (h : OF m) :
    OF (Check.withLater names m) := by
  unfold Check.withLater
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ofx_bind (ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl)
    fun _ => ofx_bind h fun _ => ofx_bind (ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl) fun _ => ofx_pure _

theorem ofx_takeFooted : OF Check.takeFooted := by
  unfold Check.takeFooted
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  split
  · exact ofx_pure _
  · exact ofx_bind (ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl) fun _ => ofx_pure _
atom_register ofx ofx_takeFooted

theorem ofx_noteWrite (q : Place) (ft : Check.Footprint) : OF (Check.noteWrite q ft) := by
  unfold Check.noteWrite
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  split
  · exact ofx_pure _
  · exact ofx_bind (ofx_inert (call_inert_placeStorage q)) fun _ =>
      ofx_bind (ofx_inert (call_inert_paramPath q)) fun _ => ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl
atom_register ofx ofx_noteWrite

theorem ofx_noteLent (q : Place) (ft : Check.Footprint) : OF (Check.noteLent q ft) := by
  unfold Check.noteLent
  ofx_tac
  all_goals first
    | exact ofx_inert (call_inert_placeStorage q)
    | exact ofx_inert (call_inert_paramPath q)
    | exact ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl
atom_register ofx ofx_noteLent

theorem ofx_noteHanded (a : Expr) (t : CTy) (os : List Nat) (ft : Check.Footprint) :
    OF (Check.noteHanded a t os ft) := by
  unfold Check.noteHanded Check.noteReachesAll
  ofx_tac
atom_register ofx ofx_noteHanded

theorem ofx_checkVar (x : String) (l : Nat) : OF (Check.checkVar x l) := by
  unfold Check.checkVar; ofx_tac

theorem call_inert_selfFieldsHere (l : Nat) : ∀ L : List (String × Nat),
    Inert (Check.selfFieldsHere l L)
  | [] => by unfold Check.selfFieldsHere; in_tac
  | _ :: L => by
    have := call_inert_selfFieldsHere l L
    unfold Check.selfFieldsHere; in_tac
in_register call_inert_selfFieldsHere

theorem ofx_placeTy_var (x : String) (l : Nat) : OF (Check.placeTy (.var x) l) := by
  unfold Check.placeTy
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ofx_bind (ofx_inert inert_prog) fun _ => ?_
  dsimp only
  split <;> (try (rename_i heq; cases heq; done)) <;> ofx_tac

theorem ofx_placeOrigins (q : Place) : OF (Check.placeOrigins q) :=
  ofx_inert (by unfold Check.placeOrigins; in_tac)
atom_register ofx ofx_placeOrigins

theorem ofx_nonUnique (q : Place) (b : Bool) : OF (Check.nonUnique q b) :=
  ofx_inert (by unfold Check.nonUnique; in_tac)
atom_register ofx ofx_nonUnique

theorem ofx_sharedNode : OF Check.sharedNode := by
  unfold Check.sharedNode; ofx_tac
atom_register ofx ofx_sharedNode

/-- Code writing through exclusive loans (`writerEndsLoansAs`): the ends of loans the state has. -/
theorem ofx_writerEndsLoansAs (e w k : List Nat) (n : Nat) :
    OF (Check.writerEndsLoansAs e w k n) := by
  unfold Check.writerEndsLoansAs; ofx_tac
atom_register ofx ofx_writerEndsLoansAs

/-- R-Loan clause 14's step through the `&mut`s held at a borrowed place (`heldMutEndsLoans`,
`heldMutStep`): the ends of loans the state has. -/
theorem ofx_heldMutEndsLoans (lp : Check.LoanPlace) (k : List Nat) (s : Bool) (n : Nat) :
    OF (Check.heldMutEndsLoans lp k s n) := by
  unfold Check.heldMutEndsLoans; ofx_tac
atom_register ofx ofx_heldMutEndsLoans
theorem ofx_heldMutStep (lp : Check.LoanPlace) (k : List Nat) (l : Nat) (e : Bool) (n : Nat) :
    OF (Check.heldMutStep lp k l e n) := by
  unfold Check.heldMutStep; ofx_tac
atom_register ofx ofx_heldMutStep

/-- `ofx_newLoan` where the route is noted between the local and the loan (`noteRoute`). -/
theorem ofx_newLoanRoute {β} {lc : Local} {L : Nat → Check.Loan} {p : Program} {lp : Check.LoanPlace}
    {f : Nat → Unit → Check.M β} (hf : ∀ l u, OF (f l u)) :
    OF (Check.newLocal lc false [] >>= fun l => Check.noteRoute p l lp >>= fun _ =>
      Check.modifyCtx (fun c => { c with loans := c.loans ++ [(l, L l)] }) >>= f l) := fun s => by
  have h := (ofx_newLocal lc false [] s).trans
    (ofx_noteRoute p s.ctx.locals.size lp ((Check.newLocal lc false []).run s).2)
  let s2 := ((Check.noteRoute p s.ctx.locals.size lp).run ((Check.newLocal lc false []).run s).2).2
  let s3 : St :=
    { s2 with ctx := { s2.ctx with loans := s2.ctx.loans ++ [(s.ctx.locals.size, L s.ctx.locals.size)] } }
  change ORen s s2 at h
  obtain ⟨new, e, hn⟩ := h.loans
  refine ORen.trans (b := s3) ⟨⟨h.ext.size, h.ext.same⟩,
    ⟨new ++ [(s.ctx.locals.size, L s.ctx.locals.size)], ?_, ?_⟩, h.orig⟩ (hf s.ctx.locals.size () s3)
  · show s2.ctx.loans ++ _ = _
    rw [e, List.append_assoc]
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hn q hq
    · rw [List.mem_singleton] at hq; subst hq; exact Nat.le_refl _

/-- `takeLoan` (S1b): a fresh loan local, then the renewal of loans the state has, by an exclusive
loan's ends or T1 (decision 7220), and clause 14's step through held `&mut`s, which `ORen` admits:
only loans are renamed. -/
theorem ofx_takeLoan (q : Place) (e : Bool) (l : Nat) (r b : Bool) (ps : List Check.Spot) :
    OF (Check.takeLoan q e l r b ps) := by
  unfold Check.takeLoan
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  refine ofx_bind (ofx_inert inert_prog) fun _ => ?_
  refine ofx_bind (ofx_inert inert_getFlow) fun _ => ?_
  split
  · dsimp only
    refine ofx_newLoanRoute fun _ _ => ?_
    ofx_tac
  · exact ofx_pure _
atom_register ofx ofx_takeLoan


/-- The loan a copy of a value holding `&mut`s takes (`holderCopy`, decision 7962): a fresh loan
local, then the ends of loans the state has. -/
theorem ofx_holderCopy (q : Place) (r : Bool) (l : Nat) : OF (Check.holderCopy q r l) := by
  unfold Check.holderCopy
  refine ofx_bind (ofx_inert inert_prog) fun _ => ?_
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  refine ofx_bind (ofx_inert inert_getFlow) fun _ => ?_
  split
  · dsimp only
    split
    · exact ofx_pure _
    · refine ofx_newLoan fun _ _ => ?_
      ofx_tac
  · exact ofx_pure _
atom_register ofx ofx_holderCopy

theorem ofx_takeReservedArg : OF Check.takeReservedArg := by
  unfold Check.takeReservedArg
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  split
  · exact ofx_pure _
  · exact ofx_bind (ofx_modifyCtx _ (fun _ => rfl) fun _ => rfl) fun _ => ofx_pure _
atom_register ofx ofx_takeReservedArg

/-- A copy of an `&mut` is a reborrow (decision 86): a loan taken (`takeLoan`, `holderCopy`) and
recorded two-phase. -/
theorem ofx_copyReborrow (p : Program) (q : Place) (f : Bool) (i : Check.Info) (l : Nat) :
    OF (Check.copyReborrow p q f i l) := by
  unfold Check.copyReborrow; ofx_tac
atom_register ofx ofx_copyReborrow

/-- A behind loan (decision 7210): a fresh loan local, then T1's renewal of loans the state has. -/
theorem ofx_behindLoan (q : Place) (o : Option Nat) (l : Nat) : OF (Check.behindLoan q o l) := by
  unfold Check.behindLoan
  refine ofx_bind (ofx_inert inert_getCtx) fun _ => ?_
  refine ofx_bind (ofx_inert inert_prog) fun _ => ?_
  refine ofx_bind (ofx_inert inert_getFlow) fun _ => ?_
  split
  · dsimp only
    refine ofx_newLoan fun _ _ => ?_
    exact ofx_bind (ofx_sharedEndsExclusive _ _ _) fun _ => ofx_pure _
  · exact ofx_pure _
atom_register ofx ofx_behindLoan
atom_register ofx ofx_placeTy_var
atom_register ofx ofx_checkVar

/-- S6 R5's `&x` (`borrowR`, under `usesMut`): reads, reports and a shared loan. -/
theorem ofx_borrowR_var (l : Nat) (x : String) : OF (Check.borrowR l (.var x) false) := by
  unfold Check.borrowR
  refine ofx_bind (ofx_inert inert_prog) fun p => ?_
  simp only [Check.placeTyR, Check.borrowsNode, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  ofx_tac
atom_register ofx ofx_borrowR_var

/-- S6 R5's `path_dies` check (`usesMut`): reads and reports only. -/
theorem ofx_pathDiesOwed (p : Program) (l : Nat) : OF (Check.pathDiesOwed p l) :=
  ofx_inert (by unfold Check.pathDiesOwed; in_tac)
atom_register ofx ofx_pathDiesOwed

/-- An atomic operand's check keeps every existing local, and of its origins every one but a loan
(`ORen`: `&x`'s loan and a read end loans, decisions 7220, 7221). -/
theorem ofx_chkKind_atom : ∀ (n : Nat) (a : Expr), W4.atomic a = true → OF (Check.chkKind n a)
  | 0, _, _ => by simp only [Check.chkKind]; exact ofx_pure _
  | _ + 1, .unit _, _ | _ + 1, .int .., _ | _ + 1, .bool .., _ | _ + 1, .str .., _
  | _ + 1, .coin _, _ | _ + 1, .structLit .., _ | _ + 1, .read _ (.var _), _
  | _ + 1, .borrow _ (.var _), _ => by simp only [Check.chkKind]; ofx_tac
  | _ + 1, .read _ (.deref _), h | _ + 1, .read _ (.field ..), h | _ + 1, .read _ (.selfField _), h
  | _ + 1, .borrow _ (.deref _), h | _ + 1, .borrow _ (.field ..), h
  | _ + 1, .borrow _ (.selfField _), h => by simp [W4.atomic] at h
  | _ + 1, .let_ .., h | _ + 1, .seq .., h | _ + 1, .bin .., h | _ + 1, .if_ .., h
  | _ + 1, .call .., h | _ + 1, .perform .., h | _ + 1, .with_ .., h | _ + 1, .match_ .., h
  | _ + 1, .onAbort .., h | _ + 1, .abort .., h | _ + 1, .resume .., h | _ + 1, .event .., h
  | _ + 1, .assign .., h | _ + 1, .variant .., h | _ + 1, .fieldLit .., h | _ + 1, .project .., h
  | _ + 1, .new .., h | _ + 1, .borrowMut .., h | _ + 1, .destroy .., h | _ + 1, .destroyCaps .., h
  | _ + 1, .discard .., h | _ + 1, .forget .., h | _ + 1, .cancel .., h | _ + 1, .queue _, h
  | _ + 1, .push .., h | _ + 1, .pop .., h | _ + 1, .dropEmpty .., h => by simp [W4.atomic] at h

theorem ofx_chkExpr_atom (n : Nat) (a : Expr) (h : W4.atomic a = true) : OF (Check.chkExpr n a) := by
  cases n with
  | zero => simp only [Check.chkExpr]; ofx_tac
  | succ n =>
    simp only [Check.chkExpr]
    have := ofx_chkKind_atom n a h
    ofx_tac

theorem call_inert_shapeNode (x : Nat) : Inert (Check.shapeNode x) := by
  unfold Check.shapeNode; in_tac
in_register call_inert_shapeNode

theorem call_inert_argShape (i : Check.Info) (l : Nat) : Inert (Check.argShape i l) := by
  unfold Check.argShape Check.shapeExit; in_tac

theorem ofx_hold (t : CTy) (os : List Nat) (l : Nat) : OF (Check.hold t os l) := by
  unfold Check.hold; ofx_tac

/-- One atomic operand's step of the loop keeps every existing local's origins. -/
theorem ofx_call_body_atom (n : Nat) (extra : List String) (a : Expr)
    (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
    (h : W4.atomic a = true) : OF (call_body n extra a acc) := by
  unfold call_body
  exact ofx_bind (ofx_withLater _ (ofx_chkExpr_atom n a h)) fun _ =>
    ofx_bind (ofx_inert (call_inert_argShape _ _)) fun _ =>
      ofx_bind (ofx_hold _ _ _) fun _ => ofx_pure _

theorem qs_ofx {α} {m : Check.M α} {s : St} (h : OF m) : QS m s fun _ s' => ORen s s' :=
  fun _ => h s

/-! ## The operand loop's relation -/

/-- What `Ctl` keeps, except that pending operands are pushed (fresh locals). -/
structure call_LR (p : Program) (s s' : St) : Prop where
  keeps : Keeps s s'
  scopes : s'.ctx.scopes = s.ctx.scopes
  level : s'.ctx.level = s.ctx.level
  withs : s'.ctx.withs = s.ctx.withs
  guards : s'.ctx.guards = s.ctx.guards
  clause : s'.ctx.clause = s.ctx.clause
  pending : ∃ news, s'.ctx.pending = news ++ s.ctx.pending ∧ ∀ id ∈ news, s.ctx.locals.size ≤ id
  locals : LocExt s s'
  pend : ∀ id ∈ s.ctx.pending, s'.flow.get id = s.flow.get id
  ab : AbExt p s s'
  frame : s'.ctx.frame = s.ctx.frame
  resumeTy : s'.ctx.resumeTy = s.ctx.resumeTy
  /-- As `Ctl.forig` (decision 2482; S1a). -/
  forig : ∀ fr id, s.ctx.frame = some fr → id < s.ctx.locals.size → Unbound s id →
    fr ∈ s.flow.orig id → OrigOn s s' fr id
  hdr : HdrEq s.ctx s'.ctx

theorem call_LR.of_ctl {p : Program} {s s' : St} (h : Ctl p s s') : call_LR p s s' :=
  ⟨h.keeps, h.scopes, h.level, h.withs, h.guards, h.clause, ⟨[], by simp [h.pending], by simp⟩,
    h.locals, h.pend, h.ab, h.frame, h.resumeTy, h.forig, h.hdr⟩

theorem call_LR.refl (p : Program) (s : St) : call_LR p s s := call_LR.of_ctl (Ctl.refl p s)

theorem call_LR.trans {p : Program} {a b c : St} (h1 : call_LR p a b) (h2 : call_LR p b c) :
    call_LR p a c := by
  obtain ⟨n1, e1, g1⟩ := h1.pending
  obtain ⟨n2, e2, g2⟩ := h2.pending
  refine ⟨h1.keeps.trans h2.keeps, h2.scopes.trans h1.scopes, h2.level.trans h1.level,
    h2.withs.trans h1.withs, h2.guards.trans h1.guards, h2.clause.trans h1.clause,
    ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc], fun id hid => ?_⟩, h1.locals.trans h2.locals,
    fun id hid => ?_, h1.ab.trans h2.ab h1.locals, h2.frame.trans h1.frame,
    h2.resumeTy.trans h1.resumeTy,
    fun fr id hf hid hu h => let o1 := h1.forig fr id hf hid hu h
      o1.trans (h2.forig fr id (by rw [h1.frame]; exact hf) (Nat.lt_of_lt_of_le hid h1.locals.size)
        (hu.of_scopes h1.scopes) o1.1) h2.ab, h1.hdr.trans h2.hdr⟩
  · rcases List.mem_append.mp hid with h | h
    · exact Nat.le_trans h1.locals.size (g2 id h)
    · exact g1 id h
  · rw [h2.pend id (by rw [e1]; exact List.mem_append_right _ hid), h1.pend id hid]

theorem call_getD_push (a : Array Local) (l : Local) (id : Nat) :
    (a.push l).getD id default = if id = a.size then l else a.getD id default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp_all

theorem call_hold_lvl (s : St) (t : CTy) (os : List Nat) (line : Nat) (id : Nat) :
    lvlOf (call_holdSt s t os line) id = if id = s.ctx.locals.size then s.ctx.level else lvlOf s id := by
  unfold lvlOf call_holdSt
  rw [call_getD_push]
  split <;> rfl

theorem call_hold_get (s : St) (t : CTy) (os : List Nat) (line : Nat) (id : Nat) :
    (call_holdSt s t os line).flow.get id = if id = s.ctx.locals.size then true else s.flow.get id := by
  simp only [call_holdSt, Flow.get_setOrig, Flow.get_set]

theorem call_hold_locExt (s : St) (t : CTy) (os : List Nat) (line : Nat) :
    LocExt s (call_holdSt s t os line) :=
  ⟨by simp [call_holdSt], fun id l h => by
    simp only [call_holdSt, Array.getElem?_push]
    have : id < s.ctx.locals.size := by
      rcases Nat.lt_or_ge id s.ctx.locals.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at h; cases h
    rw [ite_eq_right (by omega)]; exact h⟩

theorem call_hold_LR {p : Program} {s : St} (t : CTy) (os : List Nat) (line : Nat) (hw : WInv p s) :
    call_LR p s (call_holdSt s t os line) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨[s.ctx.locals.size], rfl, by simp⟩, call_hold_locExt s t os line,
    fun id hid => by rw [call_hold_get, ite_eq_right (by have := hw.pendSz id hid; omega)],
    AbExt.of_eq rfl, rfl, rfl,
    fun fr id _ hid _ h => OrigOn.of_eq (by
      show fr ∈ ((s.flow.set _ true).setOrig _ os).orig id
      rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact h) rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Holding an operand keeps every local, the loans and every origin (S1b). -/
theorem call_hold_oren (s : St) (t : CTy) (os : List Nat) (line : Nat) :
    ORen s (call_holdSt s t os line) :=
  ⟨call_hold_locExt s t os line, ⟨[], by simp [call_holdSt], by simp⟩, fun id _ hid _ h _ => by
    show _ ∈ ((s.flow.set _ true).setOrig _ os).orig id
    rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact h⟩

/-- Holding an operand keeps every older local's origins (decision 2482, S1b). -/
theorem call_hold_oKeep (s : St) (t : CTy) (os : List Nat) (line : Nat) :
    OKeep s s.flow (call_holdSt s t os line).flow := fun id j hid h => by
  show j ∈ ((s.flow.set _ true).setOrig _ os).orig id
  rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact h

/-- Holding an operand keeps the dead frame node in older locals' origins (decision 1722). -/
theorem call_hold_stk {p : Program} {s : St} (t : CTy) (os : List Nat) (line : Nat) (hw : WInv p s) :
    StaleK s (call_holdSt s t os line) := fun f id hf hid hs => by
  have hfs : f < s.ctx.locals.size := (hw.frame f hf).1
  exact ⟨((hs.1.set (j := s.ctx.locals.size) (b := true) (by omega)).setOrig (by omega)), hs.2⟩

theorem call_hold_winv {p : Program} {s : St} (t : CTy) (os : List Nat) (line : Nat) (hw : WInv p s) :
    WInv p (call_holdSt s t os line) := by
  have hsz : (call_holdSt s t os line).ctx.locals.size = s.ctx.locals.size + 1 := by simp [call_holdSt]
  have hpend : (call_holdSt s t os line).ctx.pending = s.ctx.locals.size :: s.ctx.pending := rfl
  have hlv : ∀ id, id < s.ctx.locals.size → lvlOf (call_holdSt s t os line) id = lvlOf s id := fun id h => by
    rw [call_hold_lvl, ite_eq_right (by omega)]
  have hng : ¬ Guarded s s.ctx.locals.size := fun ⟨g, hg, hc⟩ => by
    have := hw.guardIds g hg _ hc; omega
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hw.guardLe, fun u F hF => by have := hw.abSz u F hF; rw [hsz]; omega, hw.outer,
    hw.capsLe.of_ctx rfl rfl, ?_, fun ws h x id hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x id hm
      refine ⟨by rw [hsz]; omega, h2, ?_, h4⟩
      rw [hpend]; intro hm'
      rcases List.mem_cons.mp hm' with rfl | hm'
      · omega
      · exact h3 hm', hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb,
    loanK_ext hw.loanK (call_hold_locExt s t os line) rfl,
    varK_ext hw.varK (call_hold_locExt s t os line) rfl,
    genU_ext hw.genU (call_hold_locExt s t os line) (fun _ _ hm => hm)
      (fun j hj h => by
        show ((s.flow.set s.ctx.locals.size true).setOrig s.ctx.locals.size os).get j = false
        rw [Flow.get_setOrig, Flow.get_set, ite_eq_right (by omega)]; exact h)
      (fun _ _ h => h) (kind_push_ne rfl nofun)⟩,
    hw.stack.extend (xs := []) (ws := []) (ps := [s.ctx.locals.size]) rfl rfl rfl
      (fun _ _ _ h => nomatch h) rfl
      (fun id h => ⟨⟨"pending", .pending, t, s.ctx.level, line⟩, by
        rw [List.mem_singleton] at h; subst h; simp [call_holdSt], Int.le_refl _⟩)
      (Int.le_refl _) (call_hold_locExt s t os line) rfl rfl⟩
  · intro id hid
    rw [hpend] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · rw [call_hold_lvl, ite_eq_left rfl]; exact Int.le_refl _
    · rw [hlv id (hw.pendSz id hid)]; exact hw.pendLe id hid
  · intro id hid
    rw [hsz]; rw [hpend] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · omega
    · have := hw.pendSz id hid; omega
  · intro id hid
    rw [hpend] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact fun h => by have := hw.bindSz _ h; omega
    · exact hw.pendFresh id hid
  · intro id hid
    rw [hpend] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · exact hng
    · exact hw.pendNG id hid
  · intro u F hF id hid hl
    rw [hpend] at hid
    rcases List.mem_cons.mp hid with rfl | hid
    · rw [call_hold_lvl, ite_eq_left rfl] at hl
      have := hw.withsLt u (hw.abKeys u F hF); exact absurd hl (by change ¬ s.ctx.level ≤ u; omega)
    · rw [hlv id (hw.pendSz id hid)] at hl
      rw [call_hold_get, ite_eq_right (by have := hw.pendSz id hid; omega)]
      exact hw.abPend u F hF id hid hl
  · intro g hg id hid; rw [hsz]; have := hw.guardIds g hg id hid; omega
  · rw [hsz]
    exact setAt_size_le _ _ _ _ _ (by have := hw.flowSz; simp at this ⊢; omega) (by omega)
  · intro id hid; rw [hsz]; have := hw.bindSz id hid; omega
  · intro id hid; rw [hlv id (hw.bindSz id hid)]; exact hw.bindLe id hid
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by rw [hsz]; omega, h2, ?_, h4.of_ctx (by rw [hsz]; omega) (fun _ hn => by
      show (s.ctx.locals.push _).getD _ default = _; rw [call_getD_push, ite_eq_right (by omega)])
      rfl rfl rfl (fun t ht => .inl ht) rfl⟩
    rw [hpend]; intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact h3 hm

/-- Unowning operands made after `s0` keeps the dead frame node in older locals' origins
(decision 1722). -/
theorem call_unown_stk {s0 s s' : St} (n : List Nat) (hn : ∀ id ∈ n, s0.ctx.locals.size ≤ id)
    (h : StaleK s0 s) (hf : s'.flow = call_unown n s.flow) (ha : s'.aborted = s.aborted) : StaleK s0 s' :=
  fun f id hfr hid hs => by
    have h1 := h f id hfr hid hs
    refine ⟨⟨?_, ?_⟩, by rw [ha]; exact h1.2⟩
    · rw [hf, call_unown_get]; split
      · rfl
      · exact h1.1.1
    · rw [hf, call_unown_orig_of fun hm => absurd (hn id hm) (by omega)]; exact h1.1.2

/-- The operands `release` takes back to `s0`'s pending ones were made after `s0`. -/
theorem call_LR.released {p : Program} {s0 s : St} (h : call_LR p s0 s) :
    ∀ id ∈ s.ctx.pending.take (s.ctx.pending.length - s0.ctx.pending.length), s0.ctx.locals.size ≤ id := by
  obtain ⟨news, hpn, hnew⟩ := h.pending
  rw [hpn, show (news ++ s0.ctx.pending).length - s0.ctx.pending.length = news.length by simp]
  simpa using hnew

/-- A dead holder stays dead on a flow that keeps its own origins and unowns nothing it owned
(`DeadH.keep` reads no other local's origins). -/
theorem DeadH.keepAt {p : Program} {s : St} {f f' : Flow} {id : Nat} (h : DeadH p s f id)
    (ho : ∀ j ∈ f.orig id, j ∈ f'.orig id)
    (hown : ∀ j < s.ctx.locals.size, f.get j = false → f'.get j = false) : DeadH p s f' id := by
  obtain ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  refine ⟨j, ho j hj, hne, hlt, hub, hv, ?_⟩
  unfold DeadF at hd ⊢
  have := hown j hlt
  cases hg : f.get j <;> simp_all

/-- `corr_flow_other` keeping only the bound locals' origins: `release` clears its operands'. -/
theorem corr_flow_bound {p : Program} {s : St} {f f' : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hf : ∀ id ∈ locIds bs, f'.get id = f.get id)
    (hk : ∀ id ∈ locIds bs, ∀ j ∈ f.orig id, j ∈ f'.orig id)
    (hsr : ∀ hn own, SelfRel p s f hn own → SelfRel p s f' hn own) :
    CorrN p s f' G X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc hl hlv ho hg hc _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf hk
    exact .loc hl hlv (by rw [hf.1]; exact ho) hg hc (ih hf.2 hk.2)
  | masked hl hlv _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf hk
    exact .masked hl hlv (ih hf.2 hk.2)
  | held hl hlv hfo _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf hk
    exact .held hl hlv (by rw [hf.1]; exact hfo) (ih hf.2 hk.2)
  | cap h1 h2 h3 _ ih =>
    exact .cap h1 h2 h3 (ih (by simpa [locIds] using hf) (by simpa [locIds] using hk))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih (by simpa [locIds] using hf) (by simpa [locIds] using hk))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hf hk)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 (hsr _ _ h3) (ih hf hk)
  | ref hl hlv hr hφ _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf hk
    exact .ref hl hlv hr ⟨fun hm => let ⟨fr, hfr, ho⟩ := hφ.1 hm; ⟨fr, hfr, hk.1 fr ho⟩, hφ.2.1,
      fun n hn => let ⟨j, hj, ho⟩ := hφ.2.2.1 n hn; ⟨j, hj, hk.1 j ho⟩, hφ.2.2.2⟩ (ih hf.2 hk.2)

/-- `release` of the operands pushed since `s0`: the context shape of `s0` comes back. -/
theorem call_release {p : Program} {s0 s : St} (h : call_LR p s0 s) (hw0 : WInv p s0) (hw : WInv p s) :
    let s' := { s with
      flow := call_unown (s.ctx.pending.take (s.ctx.pending.length - s0.ctx.pending.length)) s.flow,
      ctx := { s.ctx with pending := s.ctx.pending.drop (s.ctx.pending.length - s0.ctx.pending.length) } }
    Ctl p s0 s' ∧ WInv p s' ∧ (∀ id, id < s0.ctx.locals.size → s'.flow.get id = s.flow.get id) ∧
      ∀ id, id < s0.ctx.locals.size → s'.flow.orig id = s.flow.orig id := by
  intro s'
  obtain ⟨news, hpn, hnew⟩ := h.pending
  have hn : s.ctx.pending.length - s0.ctx.pending.length = news.length := by rw [hpn]; simp
  have htake : s.ctx.pending.take (s.ctx.pending.length - s0.ctx.pending.length) = news := by
    rw [hn, hpn]; simp
  have hdrop : s'.ctx.pending = s0.ctx.pending := by
    show s.ctx.pending.drop _ = _
    rw [hn, hpn]; simp
  have hnot : ∀ id ∈ s0.ctx.pending, id ∉ news := fun id hid hn' => by
    have := hnew id hn'; have := hw0.pendSz id hid; omega
  have hget : ∀ id ∈ s0.ctx.pending, s'.flow.get id = s.flow.get id := fun id hid => by
    show (call_unown _ s.flow).get id = _
    rw [htake, call_unown_get, ite_eq_right (hnot id hid)]
  have hsub : ∀ id ∈ s0.ctx.pending, id ∈ s.ctx.pending := fun id hid => by
    rw [hpn]; exact List.mem_append_right _ hid
  have hor : ∀ fr id, s0.ctx.frame = some fr → id < s0.ctx.locals.size → Unbound s0 id →
      fr ∈ s0.flow.orig id → OrigOn s0 s' fr id := fun fr id hf hid hu h0 =>
    let o := h.forig fr id hf hid hu h0
    ⟨by
      show fr ∈ (call_unown _ s.flow).orig id
      rw [htake, call_unown_orig_of fun hn' => by have := hnew id hn'; omega]; exact o.1, o.2⟩
  refine ⟨⟨h.keeps.trans (keeps_triv rfl rfl rfl rfl rfl rfl rfl), h.scopes, h.level, h.withs, h.guards,
    hdrop, h.clause, ⟨h.locals.1, h.locals.2⟩, fun id hid => (hget id hid).trans (h.pend id hid), h.ab,
    h.frame, h.resumeTy, hor, h.hdr⟩,
    ?_, fun id hid => ?_, fun id hid => ?_⟩
  rotate_left
  · show (call_unown _ s.flow).get id = _
    rw [htake, call_unown_get, ite_eq_right (fun hn' => by have := hnew id hn'; omega)]
  · show (call_unown _ s.flow).orig id = _
    rw [htake, call_unown_orig_of fun hn' => by have := hnew id hn'; omega]
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, ?_, ?_, ?_, ?_, ?_, hw.guardIds, ?_,
    hw.bindSz, hw.bindLe, hw.guardLe, hw.abSz, hw.outer, hw.capsLe, ?_, fun ws h x id hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x id hm
      exact ⟨h1, h2, fun hm' => h3 (by rw [hdrop] at hm'; exact hsub id hm'), h4⟩,
    hw.ownW, MutFree.of_ctx hw.mutFree,
    hw.kb, hw.loanK, hw.varK,
    genU_ext hw.genU ⟨Nat.le_refl _, fun _ _ h => h⟩ (fun _ _ hm => hm)
      (fun j _ h => by
        show (call_unown _ s.flow).get j = false
        rw [call_unown_get, h, ite_self])
      (fun _ _ h => h) (kind_same_size rfl)⟩,
    hw0.stack.lex h.guards h.scopes h.withs hdrop
      (Int.le_of_eq (by rw [show s'.ctx.level = s.ctx.level from rfl, h.level]))
      ⟨h.locals.1, h.locals.2⟩ h.frame h.clause⟩
  · intro id hid; rw [hdrop] at hid; exact hw.pendLe id (hsub id hid)
  · intro id hid; rw [hdrop] at hid; exact hw.pendSz id (hsub id hid)
  · intro id hid; rw [hdrop] at hid; exact hw.pendFresh id (hsub id hid)
  · intro id hid; rw [hdrop] at hid; exact hw.pendNG id (hsub id hid)
  · intro u F hF id hid hl; rw [hdrop] at hid
    rw [hget id hid]; exact hw.abPend u F hF id (hsub id hid) hl
  · show (call_unown _ s.flow).owned.size ≤ s.ctx.locals.size
    refine call_unown_size _ _ (fun id hid => ?_) hw.flowSz
    rw [htake] at hid
    exact hw.pendSz id (by rw [hpn]; exact List.mem_append_left _ hid)
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    exact ⟨h1, h2, fun hm => h3 (by rw [hdrop] at hm; exact hsub f hm), h4⟩

/-! ## Effects -/

/-- A quiet `hold`. -/
theorem call_qs_hold {p : Program} {t : CTy} {os : List Nat} {line : Nat} {s : St} (hw : WInv p s) :
    QS (Check.hold t os line) s fun _ s' => call_LR p s s' ∧ WInv p s' ∧
      (∀ id, id < s.ctx.locals.size → s'.flow.get id = s.flow.get id) ∧ s'.flow.dead = s.flow.dead ∧
      s'.aborted = s.aborted ∧ (t.plain = false → s' = call_holdSt s t os line) ∧
      (t.plain = true → s' = s) := by
  intro _
  rw [call_run_hold]
  dsimp only
  split
  · exact ⟨call_LR.refl p s, hw, fun _ _ => rfl, rfl, rfl, fun h => by simp_all, fun _ => rfl⟩
  · refine ⟨call_hold_LR t os line hw, call_hold_winv t os line hw, fun id hid => ?_, rfl, rfl,
      fun _ => rfl, fun h => by simp_all⟩
    rw [call_hold_get, ite_eq_right (by omega)]

/-! ## The operand loop, frame side -/

theorem call_binds_eq {s s' : St} (h : s'.ctx.scopes = s.ctx.scopes) : binds s'.ctx = binds s.ctx := by
  unfold binds; rw [h]

theorem call_crossed_eq {c c' : Check.Ctx} (h : c'.guards = c.guards) (hs : c'.scopes = c.scopes)
    (u : Int) (id : Nat) : Crossed c' u id ↔ Crossed c u id := Crossed.of_ctx h hs

theorem call_keep_trans {p : Program} {N M : List String} {s0 s1 s2 : St} (h1 : Keep N s0 s1)
    (h2 : Keep M s1 s2) (hl : call_LR p s0 s1) (hw0 : WInv p s0) (hMN : ∀ x ∈ M, x ∈ N) :
    Keep N s0 s2 := by
  have hb : binds s1.ctx = binds s0.ctx := by unfold binds; rw [hl.scopes]
  have hun : ∀ id, Unnamed s0 N id → Unnamed s1 M id := fun id hn x hx => by
    unfold Unnamed at *; rw [hb]; exact hn x (hMN x hx)
  have hid' : ∀ id, id ∈ locIds (binds s0.ctx) → id ∈ locIds (binds s1.ctx) := fun id h => by rw [hb]; exact h
  have hcr : ∀ u id, ¬ Crossed s0.ctx u id → ¬ Crossed s1.ctx u id := fun u id h =>
    by rw [call_crossed_eq hl.guards hl.scopes]; exact h
  have hlv : ∀ id ∈ locIds (binds s0.ctx), lvlOf s1 id = lvlOf s0 id := fun id hid =>
    LocExt.lvl hl.locals (hw0.bindSz id hid)
  refine ⟨fun id hid hn ho => h2.flow id (hid' id hid) (hun id hn) (h1.flow id hid hn ho), ?_, ?_⟩
  · intro u F hF h0 id hid hlu hn hc ho
    cases e : s1.aborted.lookup u with
    | none =>
      exact h2.paths u F hF e id (hid' id hid) (by rw [hlv id hid]; exact hlu) (hun id hn) (hcr u id hc)
        (h1.flow id hid hn ho)
    | some F1 =>
      exact h2.old u F1 F e hF id (hid' id hid) (by rw [hlv id hid]; exact hlu) (hun id hn)
        (hcr u id hc) (h1.flow id hid hn ho) (h1.paths u F1 e h0 id hid hlu hn hc ho)
  · intro u F F' hF hF' id hid hlu hn hc ho hFo
    obtain ⟨F1, hF1, -⟩ := hl.ab u F hF
    exact h2.old u F1 F' hF1 hF' id (hid' id hid) (by rw [hlv id hid]; exact hlu) (hun id hn)
      (hcr u id hc) (h1.flow id hid hn ho) (h1.old u F F1 hF hF1 id hid hlu hn hc ho hFo)

theorem call_keep_flow {N : List String} {s0 s1 s2 : St} (h : Keep N s0 s1)
    (hf : ∀ id ∈ locIds (binds s0.ctx), s2.flow.get id = s1.flow.get id)
    (ha : s2.aborted = s1.aborted) : Keep N s0 s2 :=
  ⟨fun id hid hn ho => by rw [hf id hid]; exact h.flow id hid hn ho,
    fun u F hF => by rw [ha] at hF; exact h.paths u F hF,
    fun u F F' hF hF' => by rw [ha] at hF'; exact h.old u F F' hF hF'⟩

theorem fr_call_body (n : Nat) (extra : List String) (a : Expr) (acc) : Fr (call_body n extra a acc) := by
  unfold call_body; fr_tac

fr_register fr_call_body
set_option maxHeartbeats 2000000 in
/-- The operand loop keeps the context shape (operands pushed), the frame invariant, and the
ownership of bound locals no operand names; each operand's result satisfies `E`. -/
theorem call_loop_ctl {p : Program} {n : Nat} {extra : List String} {E : Expr → Check.Info → Prop}
    {s0 : St} {N : List String} (hw0 : WInv p s0) :
    ∀ (xs : List Expr) (acc : Check.Eff × List CTy × List (List Nat) × List Check.Owner × List Expr)
      (s : St), acc.2.2.2.2 = xs →
      (∀ a ∈ xs, ∀ nm s1, call_LR p s0 s1 → WInv p s1 →
        QS (Check.withLater nm (Check.chkExpr n a)) s1 fun i s2 =>
          Ctl p s1 s2 ∧ WInv p s2 ∧ Keep (W2.fv a) s1 s2 ∧ E a i) →
      (∀ a ∈ xs, ∀ x ∈ W2.fv a, x ∈ N) →
      call_LR p s0 s → WInv p s → Keep N s0 s →
      QS (forIn xs acc (call_body n extra)) s fun r s' => call_LR p s0 s' ∧ WInv p s' ∧ Keep N s0 s' ∧
        ∃ is : List Check.Info, is.length = xs.length ∧ (∀ q ∈ xs.zip is, E q.1 q.2) ∧
          r.2.1 = acc.2.1 ++ is.map (·.ty) ∧ EffLe acc.1 r.1 := by
  intro xs
  induction xs with
  | nil =>
    intro acc s _ _ _ hl hw hk
    exact qs_pure ⟨hl, hw, hk, [], rfl, by simp, by simp, EffLe.refl _⟩
  | cons a xs ih =>
    intro acc s hacc hstep hN hl hw hk
    rw [List.forIn_cons]
    refine qs_bind' (fr_call_body n extra a acc) (fun r => ?_) ?_
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => fr_call_body n extra a b
    unfold call_body
    refine qs_bind' (fr_withLater _ (fr_chkExpr' n a)) (fun _ => by fr_tac)
      (qs_mono (hstep a List.mem_cons_self _ s hl hw) fun i s2 ⟨hc2, hw2, hk2, hE⟩ _ _ => ?_)
    qs_bindc; qs_noopc; intro _ _
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (call_qs_hold hw2)
      fun _ s3 ⟨hl3, hw3, hf3, _, ha3, _⟩ _ _ => ?_)
    refine qs_pure ?_
    intro _ _
    dsimp only
    have hl23 : call_LR p s0 s3 := (hl.trans (call_LR.of_ctl hc2)).trans hl3
    have hk3 : Keep N s0 s3 := by
      refine call_keep_flow (s1 := s2) (call_keep_trans hk hk2 hl hw0
        fun x hx => hN a List.mem_cons_self x hx) (fun id hid => hf3 id ?_) ha3
      have := hw0.bindSz id hid
      exact Nat.lt_of_lt_of_le this (Nat.le_trans hl.locals.size hc2.locals.size)
    refine qs_mono (ih (acc.1.join i.eff, acc.2.1 ++ [i.ty], acc.2.2.1 ++ [i.origins],
        acc.2.2.2.1 ++ [i.owner], List.drop 1 acc.2.2.2.2)
      s3 (by simp [hacc]) (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
      (fun b hb => hN b (List.mem_cons_of_mem _ hb)) hl23 hw3 hk3)
      fun r s' ⟨h1, h2, h3, is, hlen, hE', hty, hab⟩ => ⟨h1, h2, h3, i :: is, by simp [hlen], ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.zip_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hE
      · exact hE' q hq
    · rw [hty]; simp
    · exact (effLe_join_left _ _).trans hab

/-- A loop of steps that keep the state, each giving `Q` of its item at that state. -/
theorem call_qs_forIn_st {γ : Type} {f : γ → PUnit → Check.M (ForInStep PUnit)} (Q : γ → St → Prop)
    (hfr : ∀ a b, Fr (f a b)) :
    ∀ (xs : List γ) (s : St), s.mute = 0 →
      (∀ a ∈ xs, ∀ s1 : St, s1.mute = 0 → QS (f a ⟨⟩) s1 fun r s2 => s2 = s1 ∧ r = .yield ⟨⟩ ∧ Q a s1) →
      QS (forIn xs ⟨⟩ f) s fun _ s' => s' = s ∧ ∀ a ∈ xs, Q a s
  | [], s, _, _ => qs_pure ⟨rfl, by simp⟩
  | a :: xs, s, hm, h => by
    rw [List.forIn_cons]
    refine qs_bind' (hfr a ⟨⟩) (fun r => ?_) (qs_mono (h a List.mem_cons_self s hm)
      fun r s1 ⟨hs, hr, hQ⟩ _ _ => ?_)
    · cases r
      · exact fr_pure _
      · exact fr_forIn fun a b => hfr a b
    subst hr hs
    exact qs_mono (call_qs_forIn_st Q hfr xs s1 hm fun b hb => h b (List.mem_cons_of_mem _ hb))
      fun _ _ ⟨h1, h2⟩ => ⟨h1, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hQ
        · exact h2 b hb⟩

set_option maxHeartbeats 2000000 in
/-- After the loop: `release` restores the pending operands (the older locals keep their origins;
the operands' own, made during the loop, hold nothing more), `valueDeps` reports a dead node the
held origins reach once released (quiet: none is, S1b); the held origins are `heldOrigins` of the
operands pushed (`newPend`, decision 2482). -/
theorem call_qs_tail_deps {p : Program} {n : Nat} {args : List Expr} {extra : List String} {line : Nat}
    {s : St} {P : Check.Eff × List CTy × List (List Nat) × List Check.Owner → St → Prop} (hw : WInv p s)
    (hloop : QS (forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)),
        ([] : List Check.Owner), args)
        (call_body n extra)) s fun r s1 => call_LR p s s1 ∧ WInv p s1 ∧
      ∀ s', Ctl p s s' → WInv p s' → (∀ id, id < s.ctx.locals.size → s'.flow.get id = s1.flow.get id) →
        s'.aborted = s1.aborted → s'.ctx = { s1.ctx with pending := s.ctx.pending } →
        s'.flow.dead = s1.flow.dead → (∀ id, id < s.ctx.locals.size → s'.flow.orig id = s1.flow.orig id) →
        ∀ os, os = Check.heldOrigins s1.prog s1.flow r.2.1 r.2.2.1 (newPend s s1) →
          (∀ o ∈ os, ∀ x ∈ s'.flow.reach o, DeadF s1.prog s' s'.flow x = false) →
          P (r.1, r.2.1, os, r.2.2.2.1) s') :
    QS (call_tail n args extra line) s P := by
  unfold call_tail
  qs_bindc
  apply qs_getCtx
  intro _ _
  refine qs_bind' (fr_forIn fun a b => fr_call_body n extra a b) (fun _ => by fr_tac)
    (qs_mono hloop fun r s1 ⟨hl, hw1, hk⟩ _ _ => ?_)
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  intro hq
  rw [call_run_release]
  intro _ _
  obtain ⟨hc, hw2, hf, hor⟩ := call_release hl hw hw1
  qs_bind0
  · fr_tac
  · intro _; fr_tac
  refine qs_mono (call_qs_forIn_st
    (fun o s2 => ∀ x ∈ s2.flow.reach o, DeadF s2.prog s2 s2.flow x = false)
    (fun _ _ => by fr_tac) _ _ hw2.mute fun o _ s2 hm => qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_valueDeps_ok hm) fun _ s3 ⟨hs3, hd3⟩ _ _ => by
        subst hs3; exact qs_pure ⟨rfl, rfl, fun x hx => hd3 x hx (by simp)⟩)) fun _ _ ⟨hs', hdeps⟩ => ?_
  subst hs'
  intro _ _
  refine qs_pure (hk _ hc hw2 hf rfl ?_ (call_unown_dead _ _) hor _ rfl fun o ho x hx => hdeps o ho x hx)
  obtain ⟨news, hpn, _⟩ := hl.pending
  have hd : s1.ctx.pending.drop (s1.ctx.pending.length - s.ctx.pending.length) = s.ctx.pending := by
    rw [hpn]; simp
  dsimp only
  rw [hd]


/-- `call_qs_tail_deps` without the held dependencies. -/
theorem call_qs_tail {p : Program} {n : Nat} {args : List Expr} {extra : List String} {line : Nat}
    {s : St} {P : Check.Eff × List CTy × List (List Nat) × List Check.Owner → St → Prop} (hw : WInv p s)
    (hloop : QS (forIn args (({} : Check.Eff), ([] : List CTy), ([] : List (List Nat)),
        ([] : List Check.Owner), args)
        (call_body n extra)) s fun r s1 => call_LR p s s1 ∧ WInv p s1 ∧
      ∀ s', Ctl p s s' → WInv p s' → (∀ id, id < s.ctx.locals.size → s'.flow.get id = s1.flow.get id) →
        s'.aborted = s1.aborted → s'.ctx = { s1.ctx with pending := s.ctx.pending } →
        s'.flow.dead = s1.flow.dead → (∀ id, id < s.ctx.locals.size → s'.flow.orig id = s1.flow.orig id) →
        ∀ os, os = Check.heldOrigins s1.prog s1.flow r.2.1 r.2.2.1 (newPend s s1) →
          P (r.1, r.2.1, os, r.2.2.2.1) s') :
    QS (call_tail n args extra line) s P :=
  call_qs_tail_deps hw (qs_mono hloop fun _ _ ⟨h1, h2, hk⟩ =>
    ⟨h1, h2, fun s' a b c d e f g os hos _ => hk s' a b c d e f g os hos⟩)

end KW.Refine
