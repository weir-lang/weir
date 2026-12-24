/-
The soundness statement of the kernel model (core.md §9 "Proofs") and the configuration typing
it is proved over.

`NeverStuck p`: no state reachable from `main`'s initial state, on any choice path, is stuck, i.e.
no monitor fires, nor has noted a frozen-referent hit (decision 6510: that monitor is noted where
a walk sees it and raised where the run ends, `frozenReport`). `KernelSound` claims it of every
program `KW.check` accepts; it is stated, not proved. What is proved (`KW.Soundness.w2_sound`) is
`NeverStuck p` for every program the W₂ checker `KW.W2.check₂` accepts under some certificate `C`,
by progress and preservation of `WfState` (`KW/Soundness/Step.lean`). An ill-formed or
inconclusive end is not a stuck state: the theorem says nothing about them.

`WfState` relates the machine to `check₂`'s judgment as core.md §8.0 outlines:
- the mode is typed by the expression check, and every frame by the check of what it continues
  with (`KTy`): each frame exit (`cells`, `call`, `clause`, `finally`, `dropBody`) is a checker
  scope end, each operand frame (`args`) holds values of the types the check holds pending, each
  `guard` frame gives its locals back to the context, each `cleanup` frame resumes an unwind,
  `withBody` ends the `with`'s capability, `withOuter` runs the `finally` its certificate pair
  checked, and an `abort` frame sends its operand, typed at the `with`'s type, to its `with`;
- a static context `Γ` is realized by the cells its environment names (`Real`, `CellReal`): a
  local is a dependency node for its cell, which dies (ends) with its scope, and a local a guard
  holds is owned; a capability at signature `s` is an instance that serves every op of `s` at
  its kind or a stricter one (`Serves`): a root handler, or a handler instance installed from a
  certificate pair `check₂` checked (the ghost map `Store.pairs`, which `eval_with` extends,
  records which), whose own capabilities serve that pair's signatures;
- code that may abort carries its abort path (`AbOK`), checked where the code was pushed: from
  any abort point whose context sits below the code's in the guard order (`Ctx.GLe`: `chk` keeps
  names, types and held locals), owns no more than its record says and owes nothing unguarded
  down to the `with` its record names (R-Edge), if the capability can abort at the signature the
  code sees it at (`CanAb`: a callee's bound may abort where the supplied capability cannot), the
  unwind to every instance that name may end at (`TgtOf`: the instance, or through the
  capabilities the clauses of its pair abort through, theirs) crosses the stack (`UTy`); a
  crossed guard runs on the abort's own context, with its locals owned again (W-GuardMoved) and
  realized, cannot abort, and goes on from what it leaves (decision 333); a crossed `with` runs its `finally` as
  cleanup, which cannot abort; the target's `withBody` takes the unwind with what it arrives
  with (decision 42): an `abort(v)` value at its pair's type, or a `raise` clause, which runs
  there and may itself abort through the handler's capabilities;
- every capability any code may name is an instance in scope (`AmbientInv`): a root, or one
  whose `withOuter` or `finally` frame is below the code; and no code above a clause frame names
  the clause's instance (`LoanInv`), so the loan flag is set only while that frame is there.

Where each §8 invariant of the fragment's monitors is a conjunct:
- §8.3 linear, §8.4 explicit-drop: `CellReal`'s last field (a must-destroy value is only in an
  owned or held local), `KTy`'s scope-end and statement-value conditions (`cells`, `call`,
  `clause`, `seq`, `finally`, `withOuter`, `dropBody`, `cleanup`), and `UTy`'s (`cells`, `call`,
  `clause`, the pending operands of `args`, a guard's context after it ran, the value a
  `finally` frame holds, the context an abort arrives at its `with` with);
- §8.2 object-liveness: `CellReal`'s owned-has-value field (a), which `UTy`'s `guard` arm needs
  of the context the guard runs on, and `ObjInv` (b: every held object is held once and not
  destroyed);
- §8.10 borrow-liveness (and §8.11 cont-capture, the same event under a resumed continuation):
  `CellReal.live` and `EnvOK`'s watermark, which keeps callers' cells out of the callee's reach;
  weaker than §8.10: W₂ has no borrow, so only scope ends are checked;
- §8.6 cleanup-escape: `KTy`'s `dropBody` and `cleanup` conditions `ab = false` (no code above
  drop glue, a running guard or a `finally` run as cleanup aborts), and `UTy`, which has no
  `dropBody` or `cleanup` arm, and whose `withOuter` arm needs a `finally` that cannot abort;
- §8.7 terminal-return: `KTy`'s `terminal` arm (the clause above has type `!` and cannot abort)
  and `UTy`, which has no `terminal` arm;
- §8.9 receiver-loan, the loan flag only (W₂ has no handler state, so no receiver borrow and no
  clause-entry counter): `LoanInv`, and `UTy`'s `clause` arm, where an unwind gives the loan back;
- §8.14 ambient: `AmbientInv`, and the unwind target: `UTy` ends only at a root or at the
  target's own `withBody`, so an unwind's target is a root or a `with` still on the stack, in
  unwind mode and in every `cleanup` frame (`PayOK` types what it carries);
- §8.5 resume: `KTy` admits no `resumeRet` frame, and W₂ makes no continuation.
-/
module

public import KW.W2
public import KW.Soundness.Frag
public import KW.Soundness.WithTail
public import KW.Check

@[expose] public section

namespace KW.Soundness

open KW.W2

/-! ## The statement -/

/-- `s` is reachable from `main`'s initial state on the path that answers `coin()` with `forced`. -/
inductive Reach (p : Program) : State → Prop
  | init (forced : List Bool) (s : State) : initial p forced = .ok s → Reach p s
  | next (s s' : State) : Reach p s → step s = .next s' → Reach p s'

def IsStuck : Step → Prop
  | .stuck .. => True
  | _ => False

/-- No monitor fires, and no frozen-referent hit (decision 6510) nor `noalias` hit (core.md §8.24)
is noted, on any choice path, for any fuel. -/
def NeverStuck (p : Program) : Prop :=
  ∀ s, Reach p s → ¬ IsStuck (step s) ∧ s.frozen = none ∧ s.noalias = none

/-- The model's soundness claim for its checker (design decision 22): a program `KW.check`
accepts never reaches a stuck state. Stated, not proved; core.md §9 "Next" names the lemmas
left. `w2_sound` proves the same for `check₂`. -/
def KernelSound : Prop := ∀ p, check p = [] → NeverStuck p

/-! ## Configuration typing -/

/-- The ghost part of a store: the certificate pair each handler instance was installed from
(`eval_with` records it; the machine's instance does not), and, per watermark `w`, the hops the
activation at `w` reaches through its borrow parameters (5c-res: a cell below `w` and the type it
holds, or (decision 797) a payload of one and the payload's type; `wp_thenDo` records them at a
call, `ExtOK` asks every hop of a parameter's chain in them). -/
structure Ghost where
  pairs : Nat → Option HCert
  hops : Nat → Loc → Ty → Prop

/-- The ghost with no pair and no hop. -/
def Ghost.none : Ghost := ⟨fun _ => Option.none, fun _ _ _ => False⟩

/-- The ghost with instance `i`'s pair `ce`. -/
def Ghost.setPair (g : Ghost) (i : Nat) (ce : HCert) : Ghost :=
  { g with pairs := fun j => if j = i then some ce else g.pairs j }

/-- The ghost with the hops `R` at watermark `L`. -/
def Ghost.setHops (g : Ghost) (L : Nat) (R : Loc → Ty → Prop) : Ghost :=
  { g with hops := fun x => if x = L then R else g.hops x }

/-- The part of the machine state the typing reads, and a ghost (`Ghost`). The continuations are
read by the typing of a suspended clause (W₃): the frames its binder's continuation holds are typed
against the stack below the clause. The write log is frozen-referent's (`FrozenOK`). The tag part
(H2, docs/research/store-wiring.md): the live `noalias` activations (`acts`), the per-borrow tag
tree (`parent`) and the tag each logged write went through (`writeVia`, aligned with `writes`),
which the handing invariant (`NaSafe`) and `ExclInvExcl` read. -/
structure Store where
  cells : List Cell
  objs : List Obj
  insts : List Inst
  gh : Ghost
  conts : List Cont
  writes : List Loc
  acts : List Act
  parent : List Nat
  writeVia : List Nat

abbrev Store.pairs (σ : Store) : Nat → Option HCert := σ.gh.pairs

/-- The hops of the activation at watermark `w`, once the store has a cell at `w`: before that,
`w` is no live activation's watermark, and whatever the ghost holds there is not read (5c-res). -/
def Store.hops (σ : Store) (w : Nat) (c : Loc) (u : Ty) : Prop :=
  w < σ.cells.length ∧ σ.gh.hops w c u

def _root_.KW.State.store (s : State) (g : Ghost) : Store :=
  ⟨s.cells, s.objs, s.insts, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩

/-- A tag-only change of the state (H2, docs/research/store-wiring.md §2): the tag tree only grows,
the write tags are the same, and every live activation after is one before, with its tag,
referent, cell and mark (`naNote` records into `seen`, `naEndCell` removes, `naFresh` grows
`parent`). What the typing may read of the tag part (`NaSafe`, `ExclW`) survives it. -/
def TagsLe (s s' : State) : Prop :=
  s.parent <+: s'.parent ∧ s'.writeVia = s.writeVia ∧
    ∀ a' ∈ s'.acts, ∃ a ∈ s.acts, a'.tag = a.tag ∧ a'.loc = a.loc ∧ a'.cell = a.cell ∧
      a'.readonly = a.readonly

/-- The store a continuation created as the `c`-th is typed in: the continuations created after it
are not visible (they belong to code that ran after the capture). Also what makes the typing of
nested continuations well-founded. -/
def Store.trunc (σ : Store) (c : Nat) : Store := { σ with conts := σ.conts.take c }

/-- A payload field of an enum value: a scalar of its declared type. -/
def ScalarVTy : Value → Ty → Prop
  | .unit, .unit => True
  | .int _, .int => True
  | .bool _, .bool => True
  | .str _, .str => True
  | _, _ => False

/-- The payload fields of an enum value hold scalars of the variant's declared payload types. -/
def PayVTy : List (Option Value) → List Ty → Prop
  | [], [] => True
  | some v :: pl, t :: ts => ScalarVTy v t ∧ PayVTy pl ts
  | _, _ => False

/-- The storage at the root of `l` exists: cells, instances and objects are never removed, so a
borrow keeps this wherever it is (`VTy`'s borrow arm, weak); whether a use may go through it is
`LocOK`, which the context's origins establish (`OrgReal`). -/
def RootIn (σ : Store) : Loc → Prop
  | .cell c => c < σ.cells.length
  | .field i _ => i < σ.insts.length
  | .obj o => o < σ.objs.length
  | .payload b _ _ => RootIn σ b
  | .member b _ => RootIn σ b
  | .box o => o < σ.objs.length

mutual
/-- A struct field's value (F1, cert-reach.md §3): fields are of W₂ types, so a scalar, a struct
with or without fields, or an enum (as `VTy`); no borrow. -/
def DataVTy (p : Program) (σ : Store) : Value → Ty → Prop
  | .unit, .unit => True
  | .int _, .int => True
  | .bool _, .bool => True
  | .str _, .str => True
  | .obj o, .struct n => ∃ ob, σ.objs[o]? = some ob ∧ ob.ty = n
  | .fobj o fs, .struct n => ∃ ob sd, σ.objs[o]? = some ob ∧ ob.ty = n ∧
      findStruct p n = some sd ∧ sd.drop = none ∧ FieldsVTy p σ fs (sd.fields.map (·.ty))
  | .enum ty vn pl, .enum n => ty = n ∧ enumLinear p n = false ∧ enumNeedsDrop p n = false ∧
      ∃ en vd, Check.enumDecl p n = some en ∧ vd ∈ en.variants ∧ vd.name = vn ∧
        PayVTy pl vd.payload
  | _, _ => False
/-- A struct's field slots, each present (F1 moves no field out), at its declared field types. -/
def FieldsVTy (p : Program) (σ : Store) : List (Option Value) → List Ty → Prop
  | [], [] => True
  | some v :: fs, t :: ts => DataVTy p σ v t ∧ FieldsVTy p σ fs ts
  | _, _ => False
end

/-- A value of type `t`. `!` has none. An enum value is of its enum, which is neither linear nor
needs drop, of a variant declared in `p`, with payload fields of that variant's types. A borrow
(W₄) is a resolved location whose root exists (weak: its validity is `RefReal`'s). A struct with
fields (F1) is its object, of its declaration, with every field present at its field's type
(`FieldsVTy`). -/
def VTy (p : Program) (σ : Store) : Value → Ty → Prop
  | .unit, .unit => True
  | .int _, .int => True
  | .bool _, .bool => True
  | .str _, .str => True
  | .obj o, .struct n => ∃ ob, σ.objs[o]? = some ob ∧ ob.ty = n
  | .fobj o fs, .struct n => ∃ ob sd, σ.objs[o]? = some ob ∧ ob.ty = n ∧
      findStruct p n = some sd ∧ sd.drop = none ∧ FieldsVTy p σ fs (sd.fields.map (·.ty))
  | .enum ty vn pl, .enum n => ty = n ∧ enumLinear p n = false ∧ enumNeedsDrop p n = false ∧
      ∃ en vd, Check.enumDecl p n = some en ∧ vd ∈ en.variants ∧ vd.name = vn ∧
        PayVTy pl vd.payload
  | .ref l _ _, .ref _ => RootIn σ l
  | .ref l _ _, .refMut _ => RootIn σ l
  | _, _ => False

/-- Dropping `v` fires no monitor (`dropped`): it needs no destruction or was consumed. -/
def DropOwnOK (p : Program) (σ : Store) : Value → Prop
  | .obj o | .fobj o _ => ∃ ob, σ.objs[o]? = some ob ∧
      (ob.destroyed = true ∨ ob.leaked = true ∨ md p (.struct ob.ty) = false)
  | .cont _ | .queue _ | .box _ | .gen .. => False
  | .enum ty _ _ => enumLinear p ty = false ∧ enumNeedsDrop p ty = false
  | _ => True

/-- `DropOwnOK`, of a value holding no owner a drop would release (`releaseHeld`). -/
def DropOK (p : Program) (σ : Store) (v : Value) : Prop := DropOwnOK p σ v ∧ holdsBox v = false

theorem holdsBoxPs_of_pay : ∀ {ps : List (Option Value)} {ts : List Ty}, PayVTy ps ts →
    holdsBoxPs ps = false
  | [], _, _ => by simp [holdsBoxPs]
  | none :: _, ts, h => by cases ts <;> simp [PayVTy] at h
  | some v :: ps, [], h => by simp [PayVTy] at h
  | some v :: ps, t :: ts, h => by
    obtain ⟨hv, hps⟩ := h
    have := holdsBoxPs_of_pay hps
    cases v <;> cases t <;> simp_all [ScalarVTy, holdsBoxPs, holdsBox]

mutual
theorem holdsBox_of_data {p : Program} {σ : Store} : ∀ {v : Value} {t : Ty}, DataVTy p σ v t →
    holdsBox v = false ∧ ∀ o, v ≠ .box o
  | .fobj o fs, t, h => by
    cases t <;> simp only [DataVTy] at h
    obtain ⟨_, _, _, _, _, _, hf⟩ := h
    exact ⟨by simpa [holdsBox] using holdsBoxPs_of_fields hf, by simp⟩
  | .enum ty vn pl, t, h => by
    cases t <;> simp only [DataVTy] at h
    obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := h
    exact ⟨by simpa [holdsBox] using holdsBoxPs_of_pay hf, by simp⟩
  | .box o, t, h => by cases t <;> simp [DataVTy] at h
  | .unit, _, _ | .int _, _, _ | .bool _, _, _ | .str _, _, _ | .obj _, _, _ | .ref .., _, _
  | .cont _, _, _ | .queue _, _, _ | .gen .., _, _ => ⟨by simp [holdsBox], by simp⟩
theorem holdsBoxPs_of_fields {p : Program} {σ : Store} : ∀ {fs : List (Option Value)}
    {ts : List Ty}, FieldsVTy p σ fs ts → holdsBoxPs fs = false
  | [], _, _ => by simp [holdsBoxPs]
  | none :: _, ts, h => by cases ts <;> simp [FieldsVTy] at h
  | some v :: _, [], h => by simp [FieldsVTy] at h
  | some v :: fs, t :: ts, h => by
    simp only [FieldsVTy] at h
    obtain ⟨hv, hn⟩ := holdsBox_of_data h.1
    have := holdsBoxPs_of_fields h.2
    cases v <;> simp_all [holdsBoxPs]
end

/-- A typed value holds no box: no fragment proved has one. -/
theorem holdsBox_of_vty {p : Program} {σ : Store} {v : Value} {t : Ty} (h : VTy p σ v t) :
    holdsBox v = false := by
  cases v <;> cases t <;> simp only [VTy] at h <;> try simp [holdsBox]
  · obtain ⟨_, _, _, _, _, _, hf⟩ := h; exact holdsBoxPs_of_fields hf
  · obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := h; exact holdsBoxPs_of_pay hf

/-- What a local's cell may hold: a value of the local's type, or, in a `Cont` local's cell (a
clause's `cont k` binder), a continuation; that continuation is typed by its clause's frame. -/
def VTyC (p : Program) (σ : Store) : Value → Ty → Prop
  | .cont _, .cont _ _ => True
  | v, t => VTy p σ v t

/-- What a local of type `t`, owned (`o`) on this path, promises of its cell `c`. -/
def CellReal (p : Program) (σ : Store) (c : Nat) (t : Ty) (o : Bool) : Prop :=
  ∃ cell, σ.cells[c]? = some cell ∧
    -- §8.10 borrow-liveness: the local's storage has not ended.
    cell.live = true ∧
    -- §8.2 object-liveness (a): an owned local still holds its value.
    (o = true → cell.val.isSome = true) ∧
    (∀ v, cell.val = some v → VTyC p σ v t) ∧
    -- §8.3 linear, §8.4 explicit-drop: a value that must be destroyed is in an owned local.
    (∀ v, cell.val = some v → md p t = true → o = true)

/-- The binding at level `n` of an environment, counted from the bottom as `Ctx.ent` counts. -/
def envAt (env : Env) (n : Nat) : Option Bind := (env.reverse[n]?).map (·.2)

/-- The instance the binding at level `n` names: a capability's, or `self`'s in a clause or
`finally`. -/
def envInst (env : Env) (n : Nat) : Option Nat :=
  match envAt env n with
  | some (.cap i) | some (.selfInst i) => some i
  | _ => none

/-- A use of instance `i` may enter instance `j` (W₄): `j` is `i`, or one that a capability `i`'s
handler was installed with may enter. Those capabilities are older than `i` (`AmbientInv.below`),
so the relation reads only instances that exist once `i` does. -/
inductive Enters (σ : Store) : Nat → Nat → Prop
  | refl (i : Nat) : Enters σ i i
  | cap {i j c : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat} :
      σ.insts[i]? = some inst → inst.kind = .user h caps → c ∈ caps → c < i → Enters σ c j →
      Enters σ i j

/-- Instance `i` is exclusive (W₄): a handler instance that is not `shared`, whose state a clause
entry may change under a borrow of it (R-Loan, receiver-loan). -/
def Excl (σ : Store) (i : Nat) : Prop :=
  ∃ inst h caps, σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ h.shared = false

/-- Field `f` of instance `j` is a field of its handler (the program's declaration of that name),
of type `u` (5c-op-c). -/
def FieldOf (p : Program) (σ : Store) (j : Nat) (f : String) (u : Ty) : Prop :=
  ∃ inst h caps q, σ.insts[j]? = some inst ∧ inst.kind = .user h caps ∧
    findHandler p h.name = some h ∧ q ∈ h.fields ∧ q.name = f ∧ q.ty = u

/-- What a pair's receiver modes promise of the capabilities `caps` an instance was installed
with (5c-op-c-excl, recorded at the `with` from `withEntry`'s `modesOk`): they exist, and where an
op result may borrow handler state, a capability whose mode is `shared` enters no exclusive
instance with fields. -/
def InstModes (p : Program) (σ : Store) (caps : List Nat) (ce : HCert) : Prop :=
  (∀ c ∈ caps, c < σ.insts.length) ∧
  (W4.opRetRef p = true → ∀ (a c j : Nat) f u, ce.modes[a]? = some true → caps[a]? = some c →
    Enters σ c j → FieldOf p σ j f u → ¬ Excl σ j)

/-- What a pair's loans promise of the capabilities `caps` an instance was installed with
(5c-op-c-excl, recorded at the `with` from `withEntry`'s `loanBad`): for a loan pair `(a, b)` (a
borrow of `a`'s state is kept across an entry of `b`), `caps[a]` and `caps[b]` enter no common
exclusive instance with fields. -/
def InstLoans (p : Program) (σ : Store) (caps : List Nat) (ce : HCert) : Prop :=
  W4.opRetRef p = true → ∀ (a b ca cb j : Nat) f u, (a, b) ∈ ce.loans → caps[a]? = some ca →
    caps[b]? = some cb → Enters σ ca j → Enters σ cb j → FieldOf p σ j f u → ¬ Excl σ j

/-- Instance `i` serves every op of `s` at `s`'s kind or a stricter one (R-Conform, R-Bound): a
root handler of `s`'s effect, or a handler instance installed from its certificate pair, whose own
capabilities serve the pair's signatures. The pair is the one the certificate finds for its
signatures (`findCert`, as the `with` found it), so its clauses are checked under it (5c-op-c), and
its modes and loans hold of the capabilities it was installed with (`InstModes`, `InstLoans`,
5c-op-c-excl). -/
inductive Serves (p : Program) (C : Cert) (σ : Store) : Sig → Nat → Prop
  | root {s : Sig} {i : Nat} {inst : Inst} {e : String} {k0 : Kind} :
      σ.insts[i]? = some inst → inst.kind = .root e → s.effect = e → rootKind e = some k0 →
      (∀ op k, s.kinds.lookup op = some k → kindLe k k0 = true) →
      (rootOp e = .returns → ∀ od ∈ effOps p e, od.ret = .unit) → Serves p C σ s i
  | user {s : Sig} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat} {ce : HCert} :
      σ.insts[i]? = some inst → inst.kind = .user h caps → findHandler p h.name = some h →
      ce ∈ C.handlers → ce.handler = h.name → caps.length = h.caps.length →
      (∀ (j : Nat) (s' : Sig) (c : Nat), ce.sigs[j]? = some s' → caps[j]? = some c →
        Serves p C σ s' c) →
      s.effect = h.effect →
      (∀ op k, s.kinds.lookup op = some k →
        ∃ cl, h.clauses.find? (·.op == op) = some cl ∧ kindLe k cl.kind = true) →
      σ.pairs i = some ce → findCert C h.name ce.sigs = some ce →
      InstModes p σ caps ce → InstLoans p σ caps ce → Serves p C σ s i

/-- The value field `f` of instance `inst` holds, if it is present (`slotVal` of `.field`). -/
def FieldAt (inst : Inst) (f : String) : Option Value := (inst.fields.find? (·.1 == f)).bind (·.2)

/-- `self` of handler `h` (W₄: a handler with fields) is bound to an active instance of `h`, whose
declaration has every field `own` tracks (the field shape `finally`'s ownership is over); every
field `finally` still owns is present (object-liveness: only `finally` moves a field out), and
every present field it does not own is of a type that needs no destruction (a copy field, or one
a clause refilled), so `finishWith` may drop what `finally` leaves; a field `own` does not track is
a copy one (`selfE` tracks the others). A `self` that tracks ownership is `finally`'s, so its
handler has one (step 6d). -/
def SelfReal (p : Program) (σ : Store) (h : String) (own : Option (List (String × Bool)))
    (i : Nat) : Prop :=
  ∃ inst hd caps, σ.insts[i]? = some inst ∧ inst.kind = .user hd caps ∧ findHandler p h = some hd ∧
    inst.active = true ∧
    (∀ fs, own = some fs → (∀ f ∈ fs, ∃ q ∈ hd.fields, q.name = f.1) ∧
      (∀ f, fs.lookup f = some true → ∃ v, FieldAt inst f = some v) ∧
      (∀ f v, FieldAt inst f = some v → fs.lookup f = some true ∨
        ∃ q ∈ hd.fields, q.name = f ∧ md p q.ty = false) ∧
      ∀ q ∈ hd.fields, fs.lookup q.name = none → copyTy p q.ty = true) ∧
    (own.isSome = true → hd.finBody.isSome = true)

/-- A local a guard holds is owned: its value is still in its cell when the guard runs
(W-GuardMoved). W₄: a borrow local's cell holds a borrow of its type (weak: whether a use may go
through it is `OrgReal`'s); a capability instance serves its signature (whether a `shared` entry's
instance is exclusive, and what it reaches, are step 5's, with the borrows that read them);
`self` of a handler with fields is bound to an instance of that handler; every `self` instance is
active (a field a `self` level's state stands for is read through it, 5c-op-c). -/
def EntryReal (p : Program) (C : Cert) (σ : Store) : Entry → Bind → Prop
  | .loc t o, .cell c => CellReal p σ c t o
  | .held t, .cell c => CellReal p σ c t true
  | .cap s, .cap i => Serves p C σ s i
  | .other, .selfObj _ => True
  | .other, .selfInst i => ∃ inst, σ.insts[i]? = some inst ∧ inst.active = true
  -- a borrow entry's type is `&u` (a writing entry records the shared type, `bindE`, decision 8120)
  | .ref r, .cell c => (∃ u, r.ty = .ref u) ∧ CellReal p σ c r.ty true
  | .inst ie, .cap i => Serves p C σ ie.sig i
  | .selfS h own, .selfInst i => SelfReal p σ h own i
  | _, _ => False

/-- The static context `Γ` is realized by the environment, binding by binding. -/
def Real (p : Program) (C : Cert) (σ : Store) : Ctx → Env → Prop
  | [], [] => True
  | (x, e) :: Γ, (y, b) :: env => x = y ∧ EntryReal p C σ e b ∧ Real p C σ Γ env
  | _, _ => False

def cellsOf : Env → List Nat
  | [] => []
  | (_, .cell c) :: env => c :: cellsOf env
  | _ :: env => cellsOf env

/-- An environment's cells are distinct (newest first) and all at least the watermark `w`, the
first cell of its activation: everything below `w` belongs to the callers. -/
def EnvOK (w : Nat) (env : Env) : Prop :=
  (cellsOf env).Pairwise (· > ·) ∧ ∀ c ∈ cellsOf env, w ≤ c

/-! ## Origins (W₄) -/

/-- Location `l` holds `v` as `walk` reaches it: a live cell (borrow-liveness), a field of an
active instance (object-liveness), or a payload of an enum its base still holds in that variant
(shape); a value is present (object-liveness on a moved-out slot). -/
def LocHolds (σ : Store) : Loc → Value → Prop
  | .cell c, v => ∃ cell, σ.cells[c]? = some cell ∧ cell.live = true ∧ cell.val = some v
  | .field i f, v => ∃ inst, σ.insts[i]? = some inst ∧ inst.active = true ∧
      (inst.fields.find? (·.1 == f)).map (·.2) = some (some v)
  | .obj _, _ => False
  | .payload b x j, v => ∃ ty ps, LocHolds σ b (.enum ty x ps) ∧ ps[j]? = some (some v)
  -- A struct field (F1): a present slot of the `fobj` its base holds (which slot `fieldIdx`
  -- picks is the program's; no proved fragment borrows a field).
  | .member b _, v => ∃ (o : Nat) (fs : List (Option Value)) (j : Nat),
      LocHolds σ b (.fobj o fs) ∧ fs[j]? = some (some v)
  -- A box's contents (S6 R4): outside W₄, which has no box.
  | .box _, _ => False

/-- A borrow of `l` with access `ep`, of a place of type `t`, passes `checkAccess`, and its value
is there: a cell (or an object) root holds a value of type `t`; a handler-state root's instance is
a handler's, `shared` or its clause-entry count still the borrow's (`Access.seen`), so `checkAccess`
does not fire on it (that the instance is active is scope's, `AmbientInv`, read where the borrow
is; the field's value and its type are the store invariant's, `FieldInv`: an active instance has
its copy fields, and only a copy value is read through a borrow; decisions W4i-2, W4k-1,
W4w-1). -/
def LocOK (p : Program) (σ : Store) (l : Loc) (ep : Access) (t : Ty) : Prop :=
  (∀ i f, l.root = .field i f → ∃ inst h caps, σ.insts[i]? = some inst ∧
    inst.kind = .user h caps ∧ (h.shared = true ∨ inst.entries = ep.seen)) ∧
  ((∀ i f, l.root ≠ .field i f) → ∃ v, LocHolds σ l v ∧ VTy p σ v t)

/-- The storage dependency node `o` of `Γ` (realized by `env`, watermark `w`) stands for holds
the root of `l`: `loc n`, the cell bound at level `n`; `state n`, a field of the instance bound at
`n`, or, for a capability parameter (whose reach is unknown), of one it enters; `field n f`,
field `f` of `self` at `n`; `frame` and `ext`, storage that outlives the activation (a cell below
its watermark, or handler state). A `variant` node denotes no root: what it promises, that a
payload's base still holds its variant, is `LocOK`'s, and a write or an entry that may break it
kills it; `shared` and `stale` denote nothing. -/
def NodeRoot (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) : Node → Loc → Prop
  | .loc n, l => ∃ c, envAt env n = some (.cell c) ∧ l.root = .cell c
  | .state n, l => ∃ i j f, envInst env n = some i ∧ l.root = .field j f ∧
      (j = i ∨ Γ.param n = true ∧ Enters σ i j)
  | .field n f, l => ∃ i, envInst env n = some i ∧ l.root = .field i f
  | .frame, l => (∃ c, l.root = .cell c ∧ c < w) ∨ ∃ i f, l.root = .field i f
  | .ext, l => (∃ c, l.root = .cell c ∧ c < w) ∨ ∃ i f, l.root = .field i f
  | _, _ => False

/-- A value of type `t` with origins `os`, in `Γ`, realized strongly (§8.10, decision 375's
missing arm): a borrow whose origins are alive in `Γ` has its root stood for by some node they
reach, and `walk` passes it (`LocOK`). Weakly (not alive) it promises nothing more than `VTy`. -/
def RefReal (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) (v : Value) (t : Ty)
    (os : List Node) : Prop :=
  ∀ l ep u, ∀ {wr}, v = .ref l ep wr → t = .ref u → Γ.alive p os = true →
    (∃ o ∈ Γ.reach os, NodeRoot σ Γ env w o l) ∧ LocOK p σ l ep u

/-- Origins in `Real` (w4-kernel.md §4 item 1): every borrow local of `Γ` holds a borrow realized
strongly against its origins. -/
def OrgReal (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) : Prop :=
  ∀ n r c cell v, Γ.ent n = some (.ref r) → envAt env n = some (.cell c) →
    σ.cells[c]? = some cell → cell.val = some v → RefReal p σ Γ env w v r.ty r.os

/-- Level `l` of `Γ`, realized by `env`, stands for the state of instance `j` (a `state l` origin,
`NodeRoot`'s `state` case): `j` is the instance bound at `l`, or, for a capability parameter (whose
reach is unknown), one it enters (5c-op-c). -/
def StRoot (σ : Store) (Γ : Ctx) (env : Env) (l j : Nat) : Prop :=
  ∃ i, envInst env l = some i ∧ (j = i ∨ Γ.param l = true ∧ Enters σ i j)

/-- What a capability instance reaches is below it (5c-op-b: a perform's result origins name
what its instance reaches, `opOrigins`). -/
def Ctx.InstBnd (Γ : Ctx) : Prop := ∀ n i, Γ.ent n = some (.inst i) → ∀ m ∈ i.reach.getD [], m < n

/-- The entry cover (5c-op-c-excl): what a capability instance reaches is below it
(`Ctx.InstBnd`), and where an op result may borrow handler state, a level `m` whose state stands
for an exclusive instance `j` with fields is one a use of any capability `l` that may enter `j`
invalidates (`Ctx.hit`): `m` is exclusive in `Γ` and that use may enter it. So a kill at the use
(`KillAt`) leaves no live borrow of `j`'s state that `m` roots. -/
def Cover (p : Program) (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  Ctx.InstBnd Γ ∧ (W4.opRetRef p = true → ∀ m j l c f u, StRoot σ Γ env m j →
    FieldOf p σ j f u → Excl σ j → envAt env l = some (.cap c) → Enters σ c j →
    Γ.excl p m = true ∧ Γ.mayEnter (Γ.entered [l]) m = true)

/-- What a capability a `with` binds promises of the levels it reaches (`InstE.reach = some ls`):
every instance a use of it may enter, other than its own, is one whose state a level of `ls`, below
its own, stands for (`StRoot`): so `opOrigins`'s `state`s of the reach root a result that borrows
Δ_inst's state (5c-op-c). -/
def InstReach (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ n ie ls i, Γ.ent n = some (.inst ie) → ie.reach = some ls → envInst env n = some i →
    ∀ j, Enters σ i j → j = i ∨ ∃ l ∈ ls, l < n ∧ StRoot σ Γ env l j

/-- A capability instance entry knows its op results (`InstE.res`, a `with`'s or `finally[c]`'s
own) exactly when it knows its reach, and what it knows of them is its instance's pair's (5c-op-c:
`opOrigins` then names the states the clause may hand back, `OpMay`). -/
def InstRes (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ n ie i, Γ.ent n = some (.inst ie) → envInst env n = some i →
    ie.reach.isSome = ie.res.isSome ∧ ∀ rs, ie.res = some rs → ∃ ce, σ.pairs i = some ce ∧ ce.results = rs

/-- In a program with handler state every capability the environment binds is a capability
instance entry (`capsCtxW`, `withEntry`, `finCtxW`), so a perform's result names what it borrows
of its instance (`opOrigins`, 5c-op-c). -/
def CapsInst (p : Program) (Γ : Ctx) (env : Env) : Prop :=
  stateful p = true → ∀ n c, envAt env n = some (.cap c) → ∃ ie, Γ.ent n = some (.inst ie)

/-- The unit's loan pairs (§4 item 4, function and clause contexts): for each `(m, a)` a parameter's
entry keeps (a borrow of `m`'s state survives an entry of `a`), the instances `m` lends and those
`a` enters share no exclusive one. -/
def ParamLoans (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ a ie m ia im, Γ.ent a = some (.inst ie) → m ∈ ie.keep → envInst env a = some ia →
    envInst env m = some im → ∀ j, Enters σ im j → Enters σ ia j → ¬ Excl σ j

/-- An entry without borrows: a local not of borrow type, or a capability, capability instance
or `self`. -/
def Entry.noRef : Entry → Bool
  | .loc t _ | .held t => !isRefTy t
  | .ref _ => false
  | _ => true

/-- A context without borrow locals: what a unit's entry builds (no borrow parameter in
`W4.inW4l`), and what makes origins trivially realized (`RealW.of_noRef`). -/
def Ctx.NoRef (Γ : Ctx) : Prop := ∀ e ∈ Γ, Entry.noRef e.2 = true

/-! ### Step 5a's scaffold: borrows of locals (w4-kernel.md §7; decisions W4f-3, W4g-2)

In `W4.inW4l` every borrow is taken of a local of its own activation (`&x`, `&r` of a borrow
local) and lives in a local or in flight. A borrow's root is then named by its own origins
(`&x` has `.loc x`; a copy keeps the origins; `*r` reads with `reach`, which names the next
root), so whether it is rooted depends only on its origins being live, not on what other
borrows reach. `OrgReal` and `RefReal` follow from it and `Real` (`orgReal_of_rooted`). -/

/-- The type an entry gives its local. -/
def Entry.ty? : Entry → Option Ty
  | .loc t _ | .held t => some t
  | .ref r => some r.ty
  | _ => none

/-- The type of the local at level `n`. -/
def Ctx.entTy (Γ : Ctx) (n : Nat) : Option Ty := (Γ.ent n).bind Entry.ty?

/-- Origins name only levels below `L`. -/
def OsBnd (L : Nat) (os : List Node) : Prop := ∀ o ∈ os, ∀ m, o.lvl = some m → m < L

/-- Origins neither killed nor naming a level at `L` or above: a borrow whose value is still the
one its origins describe (a kill or prune makes them stale; an abort past a scope end leaves
them naming the level that ended). -/
def OsLive (L : Nat) (os : List Node) : Prop := Node.stale ∉ os ∧ OsBnd L os

/-- Origins a value leaving a clause may have, a clause's value or a `resume` operand (5c-op-b,
`clauseOsOk`, `handedOk`): live, no local's, and no outer storage's variant (6c: no payload borrow
of a parameter's referent leaves) nor any other (6d: nor of a field's). Which handler state they
borrow is `HandRoot`'s (5c-op-c). -/
def HandOs (L : Nat) (os : List Node) : Prop :=
  OsLive L os ∧ (∀ m, Node.loc m ∉ os) ∧ Node.variantOut ∉ os ∧ ∀ m g, Node.variant m g ∉ os

/-- Instance `i` runs `op` by a `raise` clause, whose value goes to its `with`, not to the perform
site. -/
def RaiseAt (insts : List Inst) (i : Nat) (op : String) : Prop :=
  ∃ inst h caps cl, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    h.clauses.find? (·.op == op) = some cl ∧ cl.kind = .raise

/-- The pair of instance `i` says a clause for `op` that hands its value back to the perform site
may hand back its own state (`state`). -/
def OpS (σ : Store) (i : Nat) (op : String) : Prop :=
  ∃ ce, σ.pairs i = some ce ∧ ((ce.results.lookup op).getD {}).state = true ∧
    ¬ RaiseAt σ.insts i op

/-- The pair of instance `i` says a clause for `op` that hands its value back to the perform site
may hand back Δ_inst's state (`inst`). -/
def OpI (σ : Store) (i : Nat) (op : String) : Prop :=
  ∃ ce, σ.pairs i = some ce ∧ ((ce.results.lookup op).getD {}).inst = true ∧
    ¬ RaiseAt σ.insts i op

/-- What a clause of instance `i` serving `op` may hand back of handler state, as its pair's results
say (`clauseOsOk`): its own state if `state`, a state of Δ_inst's if `inst` (5c-op-c). -/
def OpMay (σ : Store) (i : Nat) (op : String) (j : Nat) : Prop :=
  (j = i ∧ OpS σ i op) ∨ (j ≠ i ∧ OpI σ i op)

/-- The `state` origins of a value leaving a clause of instance `i` name levels its context binds
to `i` itself (its `self`, no parameter), allowed if `S`, or to another instance `i` enters
(Δ_inst), allowed if `I` (`clauseOsOk`'s flags) (5c-op-c). -/
def HandRoot (σ : Store) (i : Nat) (S I : Prop) (Γ : Ctx) (env : Env) (os : List Node) : Prop :=
  ∀ m c, Node.state m ∈ os → envInst env m = some c →
    Enters σ i c ∧ (c = i → Γ.param m = false ∧ S) ∧ (c ≠ i → I)

/-- Every field of handler state a clause of `i` may hand back (`M`) is rooted at the perform site
(`Γc`, `envc`) under the origins `osc` the result goes on with: some level whose state they hold
stands for it (5c-op-c). Such a root comes only from an op result (`W4.opRetRef`). -/
def ResRoot (p : Program) (σ : Store) (i : Nat) (M : Nat → Prop) (Γc : Ctx) (envc : Env)
    (osc : List Node) : Prop :=
  ∀ j f u, Enters σ i j → M j → FieldOf p σ j f u →
    W4.opRetRef p = true ∧ ∃ m, Node.state m ∈ osc ∧ StRoot σ Γc envc m j

/-- A function's borrow result of the state of a capability at level `m` of its environment `env`
(origins `os`) is rooted at the call site (`Γc`, `envc`) under the origins `osc` the result goes on
with: some level whose state they hold stands for every field of an instance that capability's
instance enters (5c-res-c, `callBorrows`). -/
def CallRes (p : Program) (σ : Store) (env : Env) (os : List Node) (Γc : Ctx) (envc : Env)
    (osc : List Node) : Prop :=
  ∀ m c, Node.state m ∈ os → envInst env m = some c →
    ResRoot p σ c (fun _ => W4.opRetRef p = true) Γc envc osc

/-- Every instance `env` binds is one `i` enters: a clause's own environment (`self`, Δ_inst) and
what a tail of its body pushes (cells only) (5c-op-c). -/
def EnvIn (σ : Store) (i : Nat) (env : Env) : Prop :=
  ∀ y c, ((y, Bind.cap c) ∈ env ∨ (y, Bind.selfInst c) ∈ env) → Enters σ i c

/-- Handler `hn`'s `finally` may borrow its `self`'s state (5b-fin): it is `W4.finInM mk true`
code, which installs no `with` (`W4.finBm`, `mk = matchOk p`). -/
def finBorrows (p : Program) (hn : String) : Bool := (findHandler p hn).any (W4.finBm (matchOk p))

/-- A `finally` `finBm` over `W4.mtE` borrows under `matchOk` (step 6d, `W4.finG`). -/
theorem finBorrows_of_finBm {p : Program} {hn : String} {hd : HandlerDecl}
    (hf : findHandler p hn = some hd) (hb : W4.finBm (W4.mtE p) hd = true) :
    finBorrows p hn = true := by
  unfold finBorrows
  rw [hf]
  unfold W4.finBm at hb ⊢
  cases hfb : hd.finBody with
  | none => rw [hfb] at hb; cases hb
  | some fb =>
    rw [hfb] at hb
    simp only [Option.any_some, hfb] at hb ⊢
    exact W4.finInM_mono (fun mt q h =>
      W4.mtK_of_mtI mt q (W4.mtI_of_mtG mt q (W4.mtG_of_mtE mt q h))) fb hb

/-- Step 6a (decision 686): a borrow of payload `j` of variant `x` of the enum in the cell of the
local at level `m`, whose origins name that local and its variant (`check₂`'s `matchPlace`: a write
that may change the variant kills it, `Ctx.retire`), of the payload's declared type, in a program
whose parameters hold a payload borrow only last (decision 797, `W4.payLast`; step 6c asked that
none may, `W4.payParam`): as an operand it is the last, never pending. That the cell still holds
variant `x` is `VarOK`'s, carried with the epoch. -/
def PayRoot (p : Program) (Γ : Ctx) (env : Env) (l : Loc) (u : Ty) (os : List Node) : Prop :=
  ∃ m c x j en, (Node.loc m ∈ os ∧ Node.variant m none ∈ os) ∧ envAt env m = some (.cell c) ∧
    l = .payload (.cell c) x j ∧ Ctx.entTy Γ m = some (.enum en) ∧
    (∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = x →
      vd.payload[j]? = some u) ∧
    (∃ ed vd, Check.enumDecl p en = some ed ∧ vd ∈ ed.variants ∧ vd.name = x ∧
      vd.payload[j]? = some u) ∧ W4.payLast p = true

/-- Step 6d: a borrow of payload `j` of variant `x` of the enum in field `f` of the instance bound
to `self` at level `m` of an exclusive handler (`match &self.f`), whose origins name that `self`'s
state, the field and its variant (`check₂`'s `matchPlace`: a write of the field kills it,
`Ctx.retire`; a use that may enter the instance kills it, `Ctx.hit`), of the payload's declared
type; the `self` is a clause's or a borrowing `finally`'s, as for a borrow of the field itself. That
the field still holds no other variant is `EpochOK`'s (`FVarOK`); that it is present, a
`finally`'s ownership (the field node is alive, `SelfReal`) or, in a clause, the handler has no
`finally` (`FieldInv`) or a clause names `f` (`matchOk`'s `W4.finG`, `CellRooted.pres`). -/
def FPayRoot (p : Program) (Γ : Ctx) (env : Env) (l : Loc) (u : Ty) (os : List Node) : Prop :=
  ∃ m i hn own f x j en, (Node.field m f ∈ os ∧ Node.state m ∈ os ∧ Node.variant m (some f) ∈ os) ∧
    envAt env m = some (.selfInst i) ∧ l = .payload (.field i f) x j ∧
    Γ.ent m = some (.selfS hn own) ∧ handlerShared p hn = false ∧
    (own = none ∨ finBorrows p hn = true) ∧ fieldTy p hn f = some (.enum en) ∧
    (∀ ed vd, Check.enumDecl p en = some ed → vd ∈ ed.variants → vd.name = x →
      vd.payload[j]? = some u) ∧
    (∃ ed vd, Check.enumDecl p en = some ed ∧ vd ∈ ed.variants ∧ vd.name = x ∧
      vd.payload[j]? = some u) ∧ W4.payParam p = false ∧ matchOk p false (.selfField f) = true

/-- Scaffold (steps 5a–5c): a borrow of `l`, of type `u`, with origins `os`, is of the cell of a
local `os` names, whose type is the borrowed one, or of field `f` of the instance bound to `self` at
a level `m` with `.state m` and `.field m f` among `os`, of the field's declared type, where that
`self` is a `shared` handler's (5b-shared: `checkAccess` skips its state), a clause's (5b-excl: no
capability of the clause's context enters its instance, `CellRooted.free`) or a borrowing
`finally`'s (5b-fin: a use that may enter it kills the borrow, `CellRooted.fin`), or (5c-op-c)
of field `f` of an instance whose state a level `m` with `.state m` among `os` stands for (`StRoot`:
an op result that borrows handler state, so some op returns a borrow; a use that may enter an
exclusive one kills the borrow, `CellRooted.cover`), or (6a) a payload of a local's enum
(`PayRoot`), or (6d) a payload of an exclusive `self`'s enum field (`FPayRoot`). A borrow of a
field is of one `&self.f` may be taken of (`W4.fieldB`: the code that took it is `argsIn` code,
decision 795). -/
def LocRooted (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (l : Loc) (u : Ty) (os : List Node) :
    Prop :=
  (∃ m c, Node.loc m ∈ os ∧ envAt env m = some (.cell c) ∧ l = .cell c ∧
      Ctx.entTy Γ m = some u ∧ isCont u = false ∧ ∀ r, Γ.ent m = some (.ref r) → r.mu = false) ∨
    (∃ m i hn own f, (Node.field m f ∈ os ∧ Node.state m ∈ os) ∧
      envAt env m = some (.selfInst i) ∧ l = .field i f ∧
      Γ.ent m = some (.selfS hn own) ∧
      (handlerShared p hn = true ∨ own = none ∨ finBorrows p hn = true) ∧
      fieldTy p hn f = some u ∧ W4.fieldB p f = true) ∨
    (∃ m j f, Node.state m ∈ os ∧ StRoot σ Γ env m j ∧ l = .field j f ∧ FieldOf p σ j f u ∧
      W4.opRetRef p = true ∧ W4.fieldB p f = true) ∨
    PayRoot p Γ env l u os ∨ FPayRoot p Γ env l u os

/-- Origins that name storage outliving the activation, below its watermark: a function
parameter's referent (`ext`, 5c-param) or a clause parameter's, in the perform site's frame
(`frame`, 5c-op-a). -/
def OuterIn (os : List Node) : Prop := Node.ext ∈ os ∨ Node.frame ∈ os

/-- Step 6c: a borrow of payload `j` of variant `x` of the enum in a cell outside the activation
(`match &*o` through a parameter's referent, `OuterIn os`), whose origins name that storage's
variant (`variantOut`, `check₂`'s `variantsOf`; no exit admits it), of a payload type, in a program
whose parameters hold a payload borrow only last (decision 797, `W4.payLast`: as an operand it is
the last, never pending). -/
def OutPayS (p : Program) (l : Loc) (u : Ty) (os : List Node) : Prop :=
  OuterIn os ∧ Node.variantOut ∈ os ∧ (∃ c x j, l = .payload (.cell c) x j) ∧
    payloadW2 u = true ∧ W4.payLast p = true

/-- Scaffold (steps 5a–5c): a borrow of type `t` whose origins `os` are live in `Γ` is rooted by a
local, a `self` or a capability (`LocRooted`), or (5c-param, 5c-op-a) is a function's or a clause's
parameter's referent, a cell below the activation or (decision 797) a payload of one (`OuterIn os`;
what it holds is `ExtOK`'s, `ValExt`), or (6c) a payload of one the activation's `match` borrowed
(`OutPayS`; `OutPay` in `ValExt`). -/
def ValRooted (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (v : Value) (t : Ty)
    (os : List Node) : Prop :=
  ∀ l ep u, ∀ {wr}, v = .ref l ep wr → t = .ref u → OsLive Γ.length os →
    LocRooted p σ Γ env l u os ∨
      (OuterIn os ∧ ∃ c, l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j) ∨ OutPayS p l u os

/-- A borrow into payload `j` of variant `x` of a cell finds the cell holding no enum of another
variant (step 6a: a write that changes it kills the borrow, `Ctx.retire`; a move empties it). -/
def VarOK (σ : Store) (v : Value) : Prop :=
  ∀ c x j ep, ∀ {wr}, v = .ref (.payload (.cell c) x j) ep wr → ∀ cell ty y ps,
    σ.cells[c]? = some cell →
    cell.val = some (.enum ty y ps) → y = x

/-- A borrow into payload `j` of variant `x` of field `f` of an exclusive instance `i` (step 6d)
was taken at the instance's current clause-entry count, and finds the field holding no enum of
another variant (a write of the field kills it, `Ctx.retire`; a use that may enter the instance
kills it, `Ctx.hit`; `finally`'s move empties the field). -/
def FVarOK (σ : Store) (v : Value) : Prop :=
  ∀ i f x j ep, ∀ {wr}, v = .ref (.payload (.field i f) x j) ep wr → Excl σ i →
    ∃ inst, σ.insts[i]? = some inst ∧ inst.entries = ep.seen ∧
      ∀ ty y ps, FieldAt inst f = some (.enum ty y ps) → y = x

/-- A writing borrow (`&mut p`, a `match &mut` binder) rooted at handler state is of an exclusive
instance's: `checkAccess` treats a `shared` instance's like an exclusive one's. -/
def WriteOK (σ : Store) (v : Value) : Prop :=
  ∀ l ep, v = .ref l ep true → ∀ i f, l.root = .field i f → Excl σ i

/-- Frozen-referent (decision 6510): no write logged after stamp `ep` meets `l` (none lies in `l`
or is a place `l` lies in), so a walk in the zone of a shared borrow taken at `ep` that passes or
ends at `l` notes no hit (`frozenAt`). -/
def Calm (ws : List Loc) (ep : Nat) (l : Loc) : Prop :=
  ∀ w ∈ writesAfter ws ep, l.within w = false ∧ w.within l = false

/-- `v` is no writing borrow. In W₄ only a `match &mut` binder's cell holds one (`CellRooted.mu`):
`check₂` neither copies, borrows nor passes a binder (`r.mu`), so no value in flight, no pending
operand, no parameter's chain and no other local's cell holds one. -/
def NoWr (v : Value) : Prop := ∀ l ep, v ≠ .ref l ep true

/-- A shared borrow taken at `ep` of `l` sees no write since at `l`, and `l` holds no writing
borrow, so a walk through it leaves its zone at `l` or at a shared borrow `l` holds, never going
on through `&mut` (W-Type clause 15; in W₄ no such walk exists, `NoWr`). -/
def CalmAt (σ : Store) (ep : Nat) (l : Loc) : Prop :=
  Calm σ.writes ep l ∧ ∀ v, LocHolds σ l v → NoWr v

/-- Whether the zone past a shared borrow with access `a` may be its own frozen zone
(`Zone.through`): made in no handle's storage, or through handler state into storage no handle owns
(frozen while fresh, `Lies.open`). One made past a handle or of handler state starts a handle zone. -/
def _root_.KW.Access.freezes (a : Access) : Prop := a.past = .no ∨ a.past = .state .open

/-- Frozen-referent (decision 6510): `v` is no writing borrow (`NoWr`), and a shared borrow of
storage that is not handler state, whose zone may be its own (`Access.freezes`), is calm since its
epoch (`CalmAt`): a walk through it is in its zone, which handler state and a handle end. A write
that meets its referent kills it (`Ctx.written`, `Ctx.writtenThrough`, the kill of a reassigned
borrow local's borrows), as for `VarOK`; a new one is taken at the log's length, after every
write. A shared borrow of an exclusive instance's state taken at its current clause-entry count is
calm since its epoch too (decision 7842: its walk stays in its zone into the instance's own
storage, `Fresh.own`); a write of the field kills it (`Ctx.writtenField`), and an entry of the
instance makes it stale (`inst.entries ≠ ep.seen`). -/
def FrozenOK (σ : Store) (v : Value) : Prop :=
  NoWr v ∧
    (∀ l ep, v = .ref l ep false → ep.freezes → (∀ i f, l.root ≠ .field i f) →
      CalmAt σ ep.epoch l) ∧
    ∀ l ep i f, v = .ref l ep false → l.root = .field i f → (∃ lies, ep.past = .state lies) →
      Excl σ i → (∃ inst, σ.insts[i]? = some inst ∧ inst.entries = ep.seen) →
        Calm σ.writes ep.epoch l

/-- A borrow records no instance but its root's, at the root's clause-entry count (decisions 7840,
7841: in Kernel W's proved fragments no field holds a borrow, so a walk passes no state but its
root's): receiver-loan's check of the recorded instances (`checkEntries`) is its root's. -/
def InstsRoot (v : Value) : Prop :=
  ∀ l ep wr, v = .ref l ep wr → ∀ j c, (j, c) ∈ ep.inst → c = ep.seen ∧ ∃ f, l.root = .field j f

/-- Field `f` of instance `i` is one its handler declares `mut` (for an instance of no handler,
vacuously): the only fields a write of handler state is of (`check₂`'s `fieldMut` at `self.f = e`,
R-SharedState). -/
def MutAt (σ : Store) (i : Nat) (f : String) : Prop :=
  ∀ inst h caps, σ.insts[i]? = some inst → inst.kind = .user h caps → f ∈ h.mutFields

/-- `l` is rooted at a field of instance `i`'s handler that it does not declare `mut`: a field no
write is of (`MutAt`). -/
def CellFree (σ : Store) (l : Loc) (i : Nat) : Prop :=
  ∀ f, l.root = .field i f →
    ∃ inst h caps, σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ f ∉ h.mutFields

/-- A shared borrow `ep` of `l`, in instance `i`'s state (decision 8200, MonReach's mirror), where
`Zone.through` may freeze the state's own storage past it (lying open in it, or made by no
`finally` of a `shared` instance's: `Access.fin`, `Fresh.own`) is calm there: it is of an
exclusive instance (`FrozenOK`'s field clause carries it), or of a field the instance's handler
does not declare `mut` (`CellFree`), calm since its epoch. `check₂` enforces the second
(decision 8234): it borrows no `mut` field of a `shared` handler (`borrowPlace`; R-SharedState
clause 8, the cell rule, which weir applies in clauses, `check₂` in `finally` too), and writes
only `mut` fields (`fieldMut`), so the write a `shared` instance's clause logs (`ret_assignField`,
`StoreAgreeWE`'s footprint `MutAt`) meets no borrow of its state, below the writer or in it. -/
def ShCalm (σ : Store) (l : Loc) (ep : Access) (i : Nat) : Prop :=
  Excl σ i ∨ (CellFree σ l i ∧ Calm σ.writes ep.epoch l)

/-- A shared borrow of handler state remembers that it was made of or through handler state
(`ep.past = .state _`: `zonePast` at a field root), and where its zone may freeze the state's own
storage it is `ShCalm` (`Zone.through` freezes past `ep.epoch` exactly then, `eval_readDeref`'s
`hend`). -/
def StatePast (σ : Store) (v : Value) : Prop :=
  ∀ l ep i f, v = .ref l ep false → l.root = .field i f →
    (∃ lies, ep.past = .state lies) ∧ ShCalm σ l ep i

/-- A borrow of a field of an exclusive instance was taken at the instance's current clause-entry
count (5b-excl): no clause of the instance was entered since (`checkAccess`); a borrow into a
payload finds its variant (`VarOK`, step 6a; `FVarOK` of a field's, step 6d); a writing borrow of
handler state is of an exclusive instance's (`WriteOK`: `checkAccess` skips only a `shared`
instance's non-writing borrows); it is no writing borrow, and a shared one is calm since its epoch
(`FrozenOK`); it records no instance but its root's (`InstsRoot`); a shared one of handler state
was made in it, and `ShCalm` (`StatePast`). A `match &mut` binder's
own value is a writing borrow: it has only `EpochBase` (`CellRooted.mu`). -/
def EpochOK (σ : Store) (v : Value) : Prop :=
  (∀ i f ep, ∀ {wr}, v = .ref (.field i f) ep wr → Excl σ i →
      ∃ inst, σ.insts[i]? = some inst ∧ inst.entries = ep.seen) ∧
    VarOK σ v ∧ FVarOK σ v ∧ WriteOK σ v ∧ FrozenOK σ v ∧ InstsRoot v ∧ StatePast σ v

/-- What a borrow's strong realization reads of `EpochOK` (`refReal_of_rooted`), which a `match &mut`
binder's writing borrow has too (`CellRooted.base`). -/
def EpochBase (σ : Store) (v : Value) : Prop :=
  (∀ i f ep, ∀ {wr}, v = .ref (.field i f) ep wr → Excl σ i →
      ∃ inst, σ.insts[i]? = some inst ∧ inst.entries = ep.seen) ∧
    VarOK σ v ∧ FVarOK σ v ∧ InstsRoot v

theorem EpochOK.base {σ : Store} {v : Value} (h : EpochOK σ v) : EpochBase σ v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩

/-- 5c-param: a function parameter's referent and what it reaches through borrows: a borrow of
type `.ref u` is of a live cell below the activation's watermark `w`, holding a value of type `u`
that is so in turn, or (decision 797) of a payload of the enum in such a cell, present, of the
payload type `u`, in a program whose parameters hold a payload borrow only last (`W4.payLast`). It
reads only cells below `w`, which nothing the activation or those above it do changes. 5c-res:
every hop (location and type) is in `R` (`ExtOK`: the activation's hops). Each hop is `FrozenOK`
(decision 6510), as the caller's borrow it copies was. No hop is of type `&mut _` (decision 8120:
`tyW4` admits no `&mut` under `&`, and a payload type is a scalar). -/
def ExtR (p : Program) (σ : Store) (w : Nat) (R : Loc → Ty → Prop) : Ty → Value → Prop
  | .ref u, .ref (.cell c) ep wr => c < w ∧ R (.cell c) u ∧ isCont u = false ∧
      isMutRef u = false ∧ FrozenOK σ (.ref (.cell c) ep wr) ∧ ep.inst = [] ∧
      ∃ v, LocHolds σ (.cell c) v ∧ VTy p σ v u ∧ ExtR p σ w R u v
  | .ref u, .ref (.payload (.cell c) x j) ep wr => c < w ∧ R (.payload (.cell c) x j) u ∧
      payloadW2 u = true ∧ W4.payLast p = true ∧
      FrozenOK σ (.ref (.payload (.cell c) x j) ep wr) ∧ ep.inst = [] ∧
      ∃ v, LocHolds σ (.payload (.cell c) x j) v ∧ VTy p σ v u
  | .ref _, .ref _ _ _ => False
  | _, _ => True

/-- A chain below `w`, whatever its hops (5c-param's `ExtOK`). -/
abbrev ExtS (p : Program) (σ : Store) (w : Nat) : Ty → Value → Prop := ExtR p σ w fun _ _ => True

/-- A parameter's referent of the activation at watermark `w`: a chain below `w` through the hops
recorded for `w` at its entry (5c-res). -/
abbrev ExtOK (p : Program) (σ : Store) (w : Nat) : Ty → Value → Prop := ExtR p σ w (σ.hops w)

/-- The hops of a borrow chain from `v : t` below `L`: each cell it passes through, with the type
of what the cell holds (5c-res), and (decision 797) a payload it ends in, with the payload type. -/
inductive Hop (σ : Store) (L : Nat) : Ty → Value → Loc → Ty → Prop
  | here {u : Ty} {c : Nat} {ep : Access} {w : Bool} : c < L →
      Hop σ L (.ref u) (.ref (.cell c) ep w) (.cell c) u
  | pay {u : Ty} {c : Nat} {ep : Access} {j : Nat} {x : String} {w : Bool} : c < L →
      Hop σ L (.ref u) (.ref (.payload (.cell c) x j) ep w) (.payload (.cell c) x j) u
  | next {u : Ty} {c : Nat} {ep : Access} {w : Bool} {v : Value} {l' : Loc} {u' : Ty} : c < L →
      LocHolds σ (.cell c) v → Hop σ L u v l' u' → Hop σ L (.ref u) (.ref (.cell c) ep w) l' u'

/-- The hops of operands `vs` at types `ts` below `L`: what a callee at watermark `L` reaches
through its parameters (5c-res). -/
def ArgHops (σ : Store) (L : Nat) (vs : List Value) (ts : List Ty) (l : Loc) (u : Ty) : Prop :=
  ∃ (j : Nat) (v : Value) (t : Ty), vs[j]? = some v ∧ ts[j]? = some t ∧ Hop σ L t v l u

/-- Step 6c: an `OutPayS` borrow is into a cell below the watermark `w`, which holds the enum in the
borrowed variant with the payload present, of its type. The variant changes only by a write to
that cell, and no step of the activation or of those above it writes a cell below `w`
(`StoreAgree (· < w)`), so this survives as `ExtOK` does. The activation has a cell (the `match`
scrutinee's borrow local), so `w` is below the cell count. -/
def OutPay (p : Program) (σ : Store) (w : Nat) (l : Loc) (u : Ty) (os : List Node) : Prop :=
  OutPayS p l u os ∧ (∀ c x j, l = .payload (.cell c) x j → c < w) ∧ w < σ.cells.length ∧
    ∃ v, LocHolds σ l v ∧ VTy p σ v u

/-- A borrow whose origins are live is rooted by a local, a `self` or a capability (`LocRooted`),
or holds a parameter's referent (`OuterIn os`, `ExtOK`) (5c-param, 5c-op-a), or a payload of one
(`OutPay`, 6c). -/
def ValExt (p : Program) (σ : Store) (w : Nat) (Γ : Ctx) (env : Env) (v : Value) (t : Ty)
    (os : List Node) : Prop :=
  ∀ l ep u, ∀ {wr}, v = .ref l ep wr → t = .ref u → OsLive Γ.length os →
    LocRooted p σ Γ env l u os ∨ (OuterIn os ∧ ExtOK p σ w t v) ∨ OutPay p σ w l u os

/-- Every borrow local's value is `ValExt` (5c-param). -/
def CellsExt (p : Program) (σ : Store) (w : Nat) (Γ : Ctx) (env : Env) : Prop :=
  ∀ n r c cell v, Γ.ent n = some (.ref r) → envAt env n = some (.cell c) →
    σ.cells[c]? = some cell → cell.val = some v → ValExt p σ w Γ env v r.ty r.os

/-- Every hop of the activation at watermark `w` is rooted in its caller (`Γc`, `envc`, `wc`)
under the origins `osc` the call's result goes on with (5c-res): so is a result that is one, a
cell or (decision 797) a payload, calm since its epoch (`FrozenOK`, decision 6510: a hop is rooted
as a chain's first hop, `ExtR`, only at an epoch it is calm since). -/
def CallHops (p : Program) (σ : Store) (w : Nat) (Γc : Ctx) (envc : Env) (wc : Nat)
    (osc : List Node) : Prop :=
  ∀ l u ep, ∀ {wr}, σ.gh.hops w l u → FrozenOK σ (.ref l ep wr) → ep.inst = [] →
    ValExt p σ wc Γc envc (.ref l ep wr) (.ref u) osc

/-- No capability of a context that binds a clause's `self` enters that clause's instance, and
all of them exist (5b-excl): a clause has no capability of its own instance, its handler's are
older, and a `with` in it is installed from its capabilities. -/
def SelfFree (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ m hn i, Γ.ent m = some (.selfS hn none) → envAt env m = some (.selfInst i) →
    ∀ n c, envAt env n = some (.cap c) → c < σ.insts.length ∧ ¬ Enters σ c i

/-- The entry cover (5b-fin): where `Γ` binds the `self` of a borrowing exclusive handler's
`finally` at level `k`, instance `x`, every capability whose instance may enter `x` is a capability
instance entry whose `reach` holds `k`, so a use of it kills the borrows of `x`'s state (`KillAt`):
the own capability (`finCtxW`'s, reaching `self` and Δ_inst); Δ_inst is older than `x`, and no
`with` runs there (`SelfOK`). -/
def FinReach (p : Program) (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  ∀ k hn fs x l c, Γ.ent k = some (.selfS hn (some fs)) → handlerShared p hn = false →
    finBorrows p hn = true → envAt env k = some (.selfInst x) → envAt env l = some (.cap c) →
    Enters σ c x → ∃ ie, Γ.ent l = some (.inst ie) ∧ k ∈ ie.reach.getD []

/-- The context binds at most one `self` (a unit's entry binds it once, and nothing pushed on a
context is one): a write of `self.f` retires the variant of the one level a borrow into the
field's payload names (step 6d). -/
def Ctx.SelfU (Γ : Ctx) : Prop :=
  ∀ m m' hn hn' own own', Γ.ent m = some (.selfS hn own) → Γ.ent m' = some (.selfS hn' own') →
    m = m'

/-- Every handler with fields and a `finally` is exclusive and its `finally` may borrow its `self`
(`W4.finBm`: it installs no `with`), what `matchOk`'s `W4.finG` asks where `match &self.f` names a
field of a handler with `finally` (step 6d). -/
def FinGuard (p : Program) : Prop :=
  ∀ hd ∈ p.handlers, hd.fields = [] ∨ hd.finBody = none ∨
    (hd.shared = false ∧ W4.finBm (W4.mtE p) hd = true)

/-- The fields of instance `x` a clause of its handler names are present (step 6d). -/
def ClausePres (_p : Program) (σ : Store) (x : Nat) : Prop :=
  ∀ inst hd caps, σ.insts[x]? = some inst → inst.kind = .user hd caps → ∀ q ∈ hd.fields,
    q.name ∈ hd.clauses.flatMap (fun cl => Check.selfFieldsOf cl.body) →
    ∃ v, FieldAt inst q.name = some v

/-- The context binds `self` of instance `x` as a `finally`'s, which may have moved fields out. -/
def FinSelfOf (Γ : Ctx) (env : Env) (x : Nat) : Prop :=
  ∃ k hn fs, Γ.ent k = some (.selfS hn (some fs)) ∧ envAt env k = some (.selfInst x)

/-- Step 6d (decision 792): every instance the activation may enter has the fields its clauses
name, unless the context binds that instance's `finally` `self` (which checks them owned at a use
entering its own instance, `Ctx.reentryOk`, `ThenKill`). -/
def PresEnv (p : Program) (σ : Store) (Γ : Ctx) (env : Env) : Prop :=
  FinGuard p → ∀ x n i, envInst env n = some i → Enters σ i x → ¬ FinSelfOf Γ env x →
    ClausePres p σ x

/-- Scaffold (steps 5a–5c): every borrow local whose origins are live holds a borrow its origins
root (`ValRooted`) taken at its exclusive instance's current entry count (`EpochOK`; a `match &mut`
binder, whose borrow writes, only `VarOK`); only borrow
locals have borrow types, and a `match &mut` binder holds a borrow into a payload of the cell of a
local below it (step 6b: `*b = e` writes the payload, keeping its variant; 6c: so not of a cell below
the watermark, `OutPay`); the cell of a local of a copy type holds a value (only a move empties a cell, and a copy is never moved); no capability enters a
clause's own instance (`SelfFree`); a capability that may enter a borrowing `finally`'s own
instance reaches its `self` (`FinReach`); a capability instance's reach and op results are its
instance's (`InstReach`, `InstRes`), and in a program with handler state every capability is one
(`CapsInst`, 5c-op-c); and a level whose state stands for exclusive state is invalidated by every
use that may enter it (`Cover`, 5c-op-c-excl); every instance it may enter has the fields its
clauses name, but a `finally`'s own (`PresEnv`, step 6d). -/
structure CellRooted (p : Program) (σ : Store) (Γ : Ctx) (env : Env) : Prop where
  val : ∀ n r c cell v, Γ.ent n = some (.ref r) → envAt env n = some (.cell c) →
    σ.cells[c]? = some cell → cell.val = some v → ValRooted p σ Γ env v r.ty r.os
  refTy : ∀ n e t, Γ.ent n = some e → Entry.ty? e = some t → isRefTy t = true → ∃ r, e = .ref r
  mu : ∀ n r c cell v, Γ.ent n = some (.ref r) → r.mu = true → OsLive Γ.length r.os →
    envAt env n = some (.cell c) →
    σ.cells[c]? = some cell → cell.val = some v → ∃ m c' ep, m < n ∧
      envAt env m = some (.cell c') ∧
      ((v = .ref (.cell c') ep true ∧ ∃ u, r.ty = .ref u ∧ payloadW2 u = true) ∨
        ∃ x j, v = .ref (.payload (.cell c') x j) ep true)
  copy : ∀ n e t c, Γ.ent n = some e → Entry.ty? e = some t → copyTy p t = true →
    envAt env n = some (.cell c) → ∃ cell, σ.cells[c]? = some cell ∧ cell.val.isSome = true
  epoch : ∀ n r c cell v, Γ.ent n = some (.ref r) → r.mu = false → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell → cell.val = some v → EpochOK σ v
  /-- A `match &mut` binder's writing borrow (no `FrozenOK`: it writes) finds its variant. -/
  muVar : ∀ n r c cell v, Γ.ent n = some (.ref r) → r.mu = true → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell → cell.val = some v → VarOK σ v
  /-- A `match &mut` binder's writing borrow records no instance (`InstsRoot`; decisions 7840,
  7841: a payload of a local's cell is reached through no handler state). -/
  muInst : ∀ n r c cell v, Γ.ent n = some (.ref r) → r.mu = true → envAt env n = some (.cell c) →
    σ.cells[c]? = some cell → cell.val = some v → InstsRoot v
  free : SelfFree σ Γ env
  fin : FinReach p σ Γ env
  reach : InstReach σ Γ env
  res : InstRes σ Γ env
  capI : CapsInst p Γ env
  cover : Cover p σ Γ env
  selfU : Ctx.SelfU Γ
  pres : PresEnv p σ Γ env

/-- A static context the configuration realizes, at watermark `w`: binding by binding (`Real`) and
its borrows' origins (`OrgReal`, which reads the watermark). What its capabilities reach and lend
(`InstReach`, `ParamLoans`) is step 5b's, with the borrows of handler state that read them. -/
structure RealW (p : Program) (C : Cert) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) : Prop where
  real : Real p C σ Γ env
  org : OrgReal p σ Γ env w
  /-- Scaffold (steps 5a, 5b): borrows are of locals or of a clause's or `shared` handler's state. -/
  rooted : CellRooted p σ Γ env
  /-- Scaffold (5c-param): a borrow local holding a parameter's referent holds an `ExtOK` one. -/
  ext : CellsExt p σ w Γ env

/-- An `&mut x` value in flight (decision 8120), of type `&mut u`: realized as a borrow of type
`&u` is (what the `let` that binds it to a writing entry, `bindE`, needs of `CellRooted`,
`OrgReal` and `CellsExt`), recording no instance (`CellRooted.muInst`), and, while its origins are
live, a writing borrow of the whole cell of a local below `Γ`'s top (`CellRooted.mu`; once a scope
end pops the local its origins name, they are not live below it), of a scalar (`chk`'s `.borrowMut`
arm: a whole-cell write through it changes no variant a `match &mut` binder reads, and drops no
object). -/
def MutW (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) (v : Value) (u : Ty)
    (os : List Node) : Prop :=
  VTy p σ v (.ref u) ∧ RefReal p σ Γ env w v (.ref u) os ∧ ValExt p σ w Γ env v (.ref u) os ∧
    ValRooted p σ Γ env v (.ref u) os ∧ InstsRoot v ∧
    (OsLive Γ.length os → ∃ m c ep, m < Γ.length ∧ envAt env m = some (.cell c) ∧
      v = .ref (.cell c) ep true) ∧ payloadW2 u = true

/-- A value of type `t` with origins `os` arriving in `Γ`: of its type, and realized strongly
(`RefReal`). -/
structure ValW (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) (v : Value) (t : Ty)
    (os : List Node) : Prop where
  vty : VTy p σ v t
  strong : RefReal p σ Γ env w v t os
  /-- Scaffold (steps 5a–5c): a borrow is of a local or of a clause's or `shared` handler's
  state, or a parameter's referent (`ValExt`; its static part is `ValW.rooted`), taken at its
  exclusive instance's current entry count. -/
  ext : ValExt p σ w Γ env v t os
  /-- An `&mut x` value writes (decision 8120): `EpochOK` is asked of every other value. -/
  epoch : OsLive Γ.length os → isMutRef t = false → EpochOK σ v
  /-- An `&mut x` value (decision 8120) is `MutW`. -/
  wr : ∀ u, t = .refMut u → MutW p σ Γ env w v u os

/-- An evaluated operand pending in an `args` frame (5c-res-b): a value that is no borrow is
`ValW`; a borrow is of its type and rooted (`ValExt`), and, where its origins are live, of a cell
(no handler has fields where a function takes a borrow), calm since its epoch (`FrozenOK`,
decision 6510: the operands after it are atomic and write nothing). Unlike `ValW` it reads no cell
of the activation, so it survives the steps of the atomic operands after it and the stack
transports. -/
def DoneW (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (w : Nat) (v : Value) (t : Ty)
    (os : List Node) : Prop :=
  (isRefTy t = false ∧ ValW p σ Γ env w v t os) ∨
  (isRefTy t = true ∧ VTy p σ v t ∧ ValExt p σ w Γ env v t os ∧
    (OsLive Γ.length os → ∃ c ep wr, v = .ref (.cell c) ep wr ∧ ep.inst = []) ∧
    (OsLive Γ.length os → FrozenOK σ v))

/-! ### Static facts the 5a configuration carries where code runs (decisions W4g-2, 682)

A context code continues in has no borrow local naming a level it does not have (`Ctx.Bnd`), so a
local pushed on it revives no dangling borrow; a guard an abort crosses runs on that abort's own
context, pruned, which is bounded too. -/

/-- No borrow local's origins name a level the context does not have: a scope end prunes the
borrows that do (an abort's context may keep them, but nothing is pushed on it). An instance
reaches only levels below it (`Ctx.InstBnd`). -/
def Ctx.Bnd (Γ : Ctx) : Prop :=
  (∀ n r, Γ.ent n = some (.ref r) → OsBnd Γ.length r.os) ∧ Ctx.InstBnd Γ
/-! ## Footprints at activation boundaries (W₄) -/

/-- The instances code running in `env` may enter (w4-kernel.md §4 item 3): those its
capabilities name, and a clause's or `finally`'s own instance (`self`), closed under their
handlers' capabilities (`Enters`). -/
def EntersEnv (σ : Store) (env : Env) (j : Nat) : Prop :=
  ∃ n i, envInst env n = some i ∧ Enters σ i j

/-- Instances the capabilities `env` binds may enter (`EntersEnv` without `self`). -/
def CapEnters (σ : Store) (env : Env) (j : Nat) : Prop :=
  ∃ n c, envAt env n = some (.cap c) ∧ Enters σ c j

/-- The instances evaluated operands are for are capabilities of the operands' environment: a
callee's and a `with`'s capability arguments, a perform's instance (5b-excl: what the activation
they start enters is within the caller's footprint). -/
def ThenEnv (env : Env) : Then → Prop
  | .fn _ ids | .with_ _ _ ids _ => ∀ j ∈ ids, ∃ n, envAt env n = some (.cap j)
  | .perform i _ => ∃ n, envAt env n = some (.cap i)
  | _ => True

/-- No live borrow local of `Γ` holds a field of an exclusive instance in `E` (w4-kernel.md §4
item 3, on values; 5b-fin): what the activation below a boundary keeps out of the footprint of the
one above, so the entry count its borrows were taken at stays. -/
def Avoid (σ : Store) (Γ : Ctx) (env : Env) (E : Nat → Prop) : Prop :=
  ∀ n r c cell i f ep, ∀ {wr}, Γ.ent n = some (.ref r) → OsLive Γ.length r.os →
    envAt env n = some (.cell c) → σ.cells[c]? = some cell →
    (cell.val = some (.ref (.field i f) ep wr) ∨
      ∃ x j, cell.val = some (.ref (.payload (.field i f) x j) ep wr)) → Excl σ i → ¬ E i

/-- The same of a value in flight of origins `os` (the `with`'s value under its `finally`). -/
def ValAvoid (σ : Store) (Γ : Ctx) (v : Value) (os : List Node) (E : Nat → Prop) : Prop :=
  ∀ i f ep, ∀ {wr}, (v = .ref (.field i f) ep wr ∨ ∃ x j, v = .ref (.payload (.field i f) x j) ep wr) →
    OsLive Γ.length os → Excl σ i → ¬ E i

/-- A use entering the capabilities at levels `ls` left `Γ` (5b-fin, `Ctx.use`): no borrow local
that is not dead holds the state of an exclusive level the use may enter (`Ctx.hit`, 5c-op-c-excl:
`mayEnter`, which a capability parameter's state needs). -/
def KillAt (p : Program) (Γ : Ctx) (ls : List Nat) : Prop :=
  ∀ n r m, Γ.ent n = some (.ref r) → Node.stale ∉ r.os → Node.state m ∈ r.os →
    Γ.excl p m = true → Γ.mayEnter (Γ.entered ls) m = false

/-- Each `finally` `self` the context binds at a level `E` names owns the fields its handler's
clauses name (`Ctx.reentryOk`, which a use entering `E` passed; step 6d). -/
def FinOwned (p : Program) (Γ : Ctx) (E : List Nat) : Prop :=
  ∀ k hn fs, Γ.ent k = some (.selfS hn (some fs)) → k ∈ E → ∀ hd, findHandler p hn = some hd →
    ∀ cl ∈ hd.clauses, ∀ f ∈ Check.selfFieldsOf cl.body, fs.lookup f ≠ some false

/-- The use evaluated operands are for killed, in the context `Γ` it left, the borrows of what
each instance it enters reaches: a callee's capability arguments, a perform's instance, each a
capability at a level `l` with `KillAt p Γ [l]` (5b-fin). A call also passed `callUse`'s checks
of the callee's modes and loan pairs over the levels `ls` its capability arguments are bound at
(5c-op-d: what covers the callee's entry). Each passed `Ctx.reentryOk` (`FinOwned`, step 6d). -/
def ThenKill (p : Program) (C : Cert) (Γ : Ctx) (env : Env) : Then → Prop
  | .fn fd ids => (∀ j ∈ ids, ∃ l, envAt env l = some (.cap j) ∧ KillAt p Γ [l]) ∧
      ∃ ls : List Nat, (∀ (a c : Nat), ids[a]? = some c →
        ∃ l, ls[a]? = some l ∧ envAt env l = some (.cap c)) ∧
        Γ.modesOk p ((C.modes.lookup fd.name).getD []) ls = true ∧
        (∀ ab ∈ (C.loans.lookup fd.name).getD [], Γ.loanBad p none ls ab = false) ∧
        FinOwned p Γ (Γ.entered ls)
  | .perform i _ => ∃ l, envAt env l = some (.cap i) ∧ KillAt p Γ [l] ∧ FinOwned p Γ (Γ.entered [l])
  | _ => True

/-- What a perform's result borrows of the instance it runs on (5c-op-c): at a level `l` that
instance is bound at, a capability instance entry's `opOrigins` (its state, its reach's, all it
enters), held by the origins `os2` the result `R` goes on with. A call's borrow result (5c-res-c,
`callBorrows`): for each capability argument `a` the certificate says the callee's result may
borrow the state of, the states of what the level `l` it is bound at enters. -/
def ThenRes (C : Cert) (Γ : Ctx) (env : Env) (R : Ty) (os2 : List Node) : Then → Prop
  | .perform i op => ∃ l, envAt env l = some (.cap i) ∧ ∀ ie, Γ.ent l = some (.inst ie) →
      ∃ k, ie.sig.kinds.lookup op = some k ∧ tyOs R (opOrigins Γ ie l op k) ⊆ os2
  | .fn fd ids => isRefTy R = true → ∀ a c, a ∈ (C.borrows.lookup fd.name).getD [] →
      ids[a]? = some c → ∃ l, envAt env l = some (.cap c) ∧ ∀ x ∈ Γ.entered [l], Node.state x ∈ os2
  | _ => True

/-! ## Instance bounds at activation boundaries (W₄ handler state)

Only `finally` moves a field out of its own instance, and only `finishWith` deactivates one; both
happen to an instance no activation below the step names as `self`. The typing states it by
index: instances are numbered in creation order, every boundary frame records a bound `n` above
the instances the activation below it binds (`SelfLt`), and a step changes such state only of
instances at least the bound of the stack below it (`finally`'s own instance, which is its bound,
`FinBound`, and those the activation created, `KTy`'s `withOuter` arm). -/

/-- The instances `env` binds as `self`. -/
def envSelfs : Env → List Nat
  | [] => []
  | (_, .selfInst i) :: env => i :: envSelfs env
  | _ :: env => envSelfs env

/-- Every instance `env` binds (as `self` or a capability) is older than `n` (5c-op-c-excl: an
exclusive state a level's state stands for is entered by an instance below the bound). -/
def SelfLt (env : Env) (n : Nat) : Prop := ∀ m j, envInst env m = some j → j < n

/-- What a boundary frame states of the activation below it (`Γc`, `envc`, bound `nl`) and the
one above (`env`), w4-kernel.md §4 item 3 and decisions W4k-1, W4m-1. What the one above may enter,
a capability of the one below may enter, or it is at least `nl` and newer than every `self` below
(`nest`). So a footprint within the activation above's is within every boundary's below. The
instances above exist (`old`, so later instances do not widen what it may enter). No live borrow
below holds exclusive state the one above may enter (`avoid`): a clause's `self`'s by `nest`, since
no capability of its own context enters it (`CellRooted.free`); a borrowing `finally`'s by the
kill at the use that pushed the boundary (`ThenKill`, `CellRooted.fin`). -/
structure Under (σ : Store) (Γc : Ctx) (envc : Env) (nl : Nat) (env : Env) : Prop where
  nest : ∀ j, EntersEnv σ env j → CapEnters σ envc j ∨ (nl ≤ j ∧ SelfLt envc j)
  old : ∀ m i, envInst env m = some i → i < σ.insts.length
  avoid : Avoid σ Γc envc (EntersEnv σ env)

/-- A `with`'s instance `i` is newer than its activation's bound `n` and its `self`s, and what it
enters other than itself, its capabilities enter, which the `with` took from `env` (5b-excl: a
`finally`'s footprint is within the `with` site's, or new). -/
def WithNest (σ : Store) (n i : Nat) (env : Env) : Prop :=
  n ≤ i ∧ SelfLt env i ∧ ∀ j, Enters σ i j → j = i ∨ CapEnters σ env j

/-- What `finally` of the `with`'s instance `i` may enter is covered in the context `Γ` it runs
above (decision 614's item, decision 684): the instance's pair's modes and loans hold of the capabilities
it was installed with (`InstModes`, `InstLoans`: `finally`'s own entry cover), and if the handler
has a `finally`, each of those capabilities is bound at a level `l` of the `with` site's
environment whose use `check₂` made in `Γ` (`finUse`, `finArrs`): no live borrow local holds an
exclusive state it may enter (`KillAt`), and the `with`'s value, of origins `os`, holds none
either (the use's handed check). -/
def FinCover (p : Program) (σ : Store) (i : Nat) (Γ : Ctx) (env : Env) (os : List Node) : Prop :=
  ∃ inst h caps ce, σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ σ.pairs i = some ce ∧
    InstModes p σ caps ce ∧ InstLoans p σ caps ce ∧
    (h.finBody.isSome = true → ∀ c ∈ caps, ∃ l, envAt env l = some (.cap c) ∧ KillAt p Γ [l] ∧
      ∀ m, Node.state m ∈ os → Γ.excl p m = true → Γ.mayEnter (Γ.entered [l]) m = false)

/-- Every `self` whose fields its context owns (`finally`'s, `.selfS h (some fs)`), bound to
instance `j`, has `P j`. -/
def FinAll (P : Nat → Prop) : Ctx → Env → Prop
  | (_, .selfS _ (some _)) :: Γ, (_, .selfInst j) :: env => P j ∧ FinAll P Γ env
  | _ :: Γ, _ :: env => FinAll P Γ env
  | _, _ => True

/-- A `self` whose fields its context owns is the instance `n`: `finally`'s own, which only it may
move fields out of, and whose index is its activation's bound. So a context has at most one such
`self` instance. -/
abbrev FinBound (Γ : Ctx) (env : Env) (n : Nat) : Prop := FinAll (· = n) Γ env

/-- The context binds `self` of instance `i` as `.selfS hn (some fs)`: `finally`'s `self`, owning
the fields `fs` says. -/
def FinSelfAt : Ctx → Env → Nat → String → List (String × Bool) → Prop
  | (_, .selfS hn' (some fs')) :: Γ, (_, .selfInst j) :: env, i, hn, fs =>
    (j = i ∧ hn' = hn ∧ fs' = fs) ∨ FinSelfAt Γ env i hn fs
  | _ :: Γ, _ :: env, i, hn, fs => FinSelfAt Γ env i hn fs
  | _, _, _, _, _ => False

/-- Every `self` whose fields the context owns is an instance whose `finally` frame is in `k`, the
stack below the activation: its `withOuter` is gone (`Scoped`), so moving one of its fields out
keeps `FieldInv`. -/
abbrev FinFrame (Γ : Ctx) (env : Env) (k : List Frame) : Prop :=
  FinAll (fun j => ∃ v, Frame.finally j v ∈ k) Γ env

/-- What an activation's context promises of the `self` instances whose fields it owns: the bound
`n` (`FinBound`), with its `finally` frame in the stack `k` below (`FinFrame`). -/
structure FinOK (Γ : Ctx) (env : Env) (n : Nat) (k : List Frame) : Prop where
  bound : FinBound Γ env n
  frame : FinFrame Γ env k

/-- `finally` of instance `i` is done with its fields (`certOk`'s end condition): if `i`'s handler
has fields, the context's `self` of `i` owns none that must be destroyed. -/
def FinDone (p : Program) (σ : Store) (Γ : Ctx) (env : Env) (i : Nat) : Prop :=
  ∀ inst h caps, σ.insts[i]? = some inst → inst.kind = .user h caps → h.fields ≠ [] →
    ∃ hn fs, FinSelfAt Γ env i hn fs ∧ selfOwes p hn fs = false

/-- Instance `i`, if it exists, stays active if it was and keeps its present fields present; a
field it fills is of a type that needs no destruction (only a write fills a field, and a write's
type needs none). Overwrites of present fields are unconstrained. -/
def InstKeep (p : Program) (σ σ' : Store) (i : Nat) : Prop :=
  ∀ inst, σ.insts[i]? = some inst → ∃ inst', σ'.insts[i]? = some inst' ∧
    (inst.active = true → inst'.active = true) ∧
    (∀ f v, FieldAt inst f = some v → ∃ v', FieldAt inst' f = some v') ∧
    ∀ h caps, inst.kind = .user h caps → ∀ f v', FieldAt inst f = none →
      FieldAt inst' f = some v' → ∃ q ∈ h.fields, q.name = f ∧ md p q.ty = false

/-- A store change that keeps every instance outside `D` (`InstKeep`): only a `finally`'s move (of
its own instance) and `finishWith` are outside it. -/
def PresKeep (p : Program) (D : Nat → Prop) (σ σ' : Store) : Prop := ∀ i, ¬ D i → InstKeep p σ σ' i

/-- The instances `env` binds as `self`, and those it may enter (`PresEnv`), are kept. -/
def SelfKeep (p : Program) (env : Env) (σ σ' : Store) : Prop :=
  ∀ j, (j ∈ envSelfs env ∨ ∃ n i, envInst env n = some i ∧ Enters σ i j) → InstKeep p σ σ' j

/-- Origins `a` ask no more than `b` (W₄): `b` has every node of `a`, or `b` is dead. Where `b` is
alive, `a` is (ownership's direction). -/
def OsLe (a b : List Node) : Prop := (∀ o ∈ a, o ∈ b) ∨ Node.stale ∈ b

/-- A borrow local keeps its type, mode and hold; its origins grow (a join adds the other path's)
or it dies (a kill, a scope end it reaches). -/
def Entry.RefLe (a b : RefE) : Prop := a.ty = b.ty ∧ a.mu = b.mu ∧ a.held = b.held ∧ OsLe a.os b.os

/-- `self` of the same handler tracking the same fields (`finally`'s, in the same order): the
fields `b` owns `a` owns, and one that must be destroyed is owned in both or neither (a join keeps
a field that needs no destruction owned only where both paths own it). -/
def Entry.SelfLe (p : Program) (h : String) (a : Option (List (String × Bool))) (g : String)
    (b : Option (List (String × Bool))) : Prop :=
  h = g ∧ a.map (·.map (·.1)) = b.map (·.map (·.1)) ∧
    ∀ fs gs, a = some fs → b = some gs → ∀ f,
      (gs.lookup f = some true → fs.lookup f = some true) ∧
        (fieldMd p h f = true → fs.lookup f = gs.lookup f)

/-- The abort order on a borrow local: its type, mode and hold (its origins change by
assignment, its aliveness by kills). -/
def Entry.RefGLe (a b : RefE) : Prop := a.ty = b.ty ∧ a.mu = b.mu ∧ a.held = b.held

/-- The abort order on `self`: the same handler and fields; `finally` owns no field below that it
does not own above (`chk` only moves fields out). -/
def Entry.SelfGLe (h : String) (a : Option (List (String × Bool))) (g : String)
    (b : Option (List (String × Bool))) : Prop :=
  h = g ∧ a.map (·.map (·.1)) = b.map (·.map (·.1)) ∧
    ∀ fs gs, a = some fs → b = some gs → ∀ f, fs.lookup f = some true → gs.lookup f = some true

/-- `Γ` asks no more of the storage than `Δ` provides: `Δ`'s owned locals are owned in `Γ`, and a
local that must be destroyed is owned in both or neither. -/
def Entry.Le (p : Program) : Entry → Entry → Prop
  | .loc t o, .loc u o' => t = u ∧ (o' = true → o = true) ∧ (md p t = true → o = o')
  | .held t, .held u => t = u
  | .cap e, .cap f => e = f
  | .other, .other => True
  | .ref a, .ref b => Entry.RefLe a b
  | .inst a, .inst b => a = b
  | .selfS h a, .selfS g b => Entry.SelfLe p h a g b
  | _, _ => False

def Ctx.Le (p : Program) : Ctx → Ctx → Prop
  | [], [] => True
  | (x, a) :: Γ, (y, b) :: Δ => x = y ∧ Entry.Le p a b ∧ Ctx.Le p Γ Δ
  | _, _ => False

/-- `Γ` is `Δ` with some locals disowned: names, types, held locals and capabilities agree. `chk`
only consumes, so every context its judgment passes through is below the one it started in, but a
local that needs no destruction may be owned again (a moved one re-initialised, step 8.6). W₄: a
borrow local keeps its type (§4 item 7: its origins change by assignment, its aliveness by kills),
`finally`'s `self` only gives fields up. -/
def Entry.GLe (p : Program) : Entry → Entry → Prop
  | .loc t o, .loc u o' => t = u ∧ (md p t = true → o = true → o' = true)
  | .held t, .held u => t = u
  | .cap e, .cap f => e = f
  | .other, .other => True
  | .ref a, .ref b => Entry.RefGLe a b
  | .inst a, .inst b => a = b
  | .selfS h a, .selfS g b => Entry.SelfGLe h a g b
  | _, _ => False

def Ctx.GLe (p : Program) : Ctx → Ctx → Prop
  | [], [] => True
  | (x, a) :: Γ, (y, b) :: Δ => x = y ∧ Entry.GLe p a b ∧ Ctx.GLe p Γ Δ
  | _, _ => False

def envCaps : Env → List Nat
  | [] => []
  | (_, .cap i) :: env => i :: envCaps env
  | _ :: env => envCaps env

/-- Instance `i` runs `op` at a kind that aborts: a root that aborts (`Throw`), or a `fallible` or
`raise` clause. -/
def AbAt (σ : Store) (i : Nat) (op : String) : Prop :=
  ∃ inst, σ.insts[i]? = some inst ∧
    ((∃ e, inst.kind = .root e ∧ rootOp e = .aborts) ∨
      ∃ h ids cl, inst.kind = .user h ids ∧ h.clauses.find? (·.op == op) = some cl ∧
        kindAb cl.kind = true)

/-- An abort through a capability seen at signature `s`, by one of the ops `O`, served by `i` can
happen: `s` lists that op at an aborting kind that `i` runs at an aborting kind (R-Call: a
callee's bound may abort where the supplied capability cannot; `finally[c]`'s signature lists no
aborting op). -/
def CanAb (σ : Store) (s : Sig) (O : List String) (i : Nat) : Prop :=
  ∃ op k, s.kinds.lookup op = some k ∧ kindAb k = true ∧ AbAt σ i op ∧ op ∈ O

/-- Unwinds to instance `i` by its ops `O` may end at `t`: at `i` itself (its `with`, or the
root), or, where the clause of an op of `O` that `i` runs at an aborting kind aborts through a
capability of `i`'s handler by ops `O'` its pair lists for it (`escs`) and that can abort,
wherever that capability's unwinds by `O'` end. A handler's capabilities are older than it
(`AmbientInv.below`), so the relation only reads instances that exist once `i` does. -/
inductive Tgt (σ : Store) : Nat → List String → Nat → Prop
  | refl (i : Nat) (O : List String) : Tgt σ i O i
  | esc {i t : Nat} {O : List String} {inst : Inst} {h : HandlerDecl} {ids : List Nat}
      {ce : HCert} {o : String} {j c : Nat} {s : Sig} {O' : List String} :
      σ.insts[i]? = some inst → inst.kind = .user h ids → σ.pairs i = some ce → o ∈ O →
      AbAt σ i o → (∀ o' ∈ O', (o, j, o') ∈ ce.escs) → ids[j]? = some c → ce.sigs[j]? = some s →
      CanAb σ s O' c → c < i → Tgt σ c O' t → Tgt σ i O t

/-- An unwind of `i` through one of its handler's capabilities, by ops `O'` that `Q` admits of the
pair's capability `j`. -/
def EscVia (σ : Store) (Q : HandlerDecl → HCert → Nat → List String → Prop) (i t : Nat) : Prop :=
  ∃ inst h ids ce j c s O', σ.insts[i]? = some inst ∧ inst.kind = .user h ids ∧
    σ.pairs i = some ce ∧ Q h ce j O' ∧ ids[j]? = some c ∧ ce.sigs[j]? = some s ∧
    CanAb σ s O' c ∧ c < i ∧ Tgt σ c O' t

/-- An escape of the clause of `i`'s op `o`. -/
abbrev Esc (σ : Store) (o : String) : Nat → Nat → Prop :=
  EscVia σ fun _ ce j O' => ∀ o' ∈ O', (o, j, o') ∈ ce.escs

/-- An escape of a `raise` clause of `i`, which runs at its `with` after an unwind ends there. -/
abbrev EscW (σ : Store) : Nat → Nat → Prop :=
  EscVia σ fun h ce j O' => ∃ o ∈ raiseOps h, ∀ o' ∈ O', (o, j, o') ∈ ce.escs

/-- An escape of `i`'s `finally`. -/
abbrev FinEsc (σ : Store) : Nat → Nat → Prop :=
  EscVia σ fun _ ce j O' => ∀ o' ∈ O', (j, o') ∈ ce.finEscs

/-- The signature the context gives capability `x`: a `.cap` entry's, or a capability instance's
(W₄, a program with handler state). -/
def Ctx.capSig (Γ : Ctx) (x : String) : Option Sig :=
  match Γ.find x with
  | some (.cap s) => some s
  | some (.inst ie) => some ie.sig
  | _ => none

/-- Where an abort recorded against the name `n` by ops `O` in context `Γ` may end: if it can
abort, the targets of the capability `n` names by those ops, or, for a clause's `self`, its own
`with`. A name bound to a cell has none. -/
def TgtOf (σ : Store) (Γ : Ctx) (env : Env) (n : String) (O : List String) (t : Nat) : Prop :=
  (∃ i s, lookup env n = some (.cap i) ∧ Ctx.capSig Γ n = some s ∧ CanAb σ s O i ∧ Tgt σ i O t) ∨
    (∃ i, lookup env n = some (.selfInst i) ∧ t = i)

/-- What evaluated operands are for: parameter types `ts` and the result type `R`. -/
def ThenTy (p : Program) (C : Cert) (σ : Store) : Then → List Ty → Ty → Prop
  | .fn fd ids, ts, R =>
    fd ∈ p.fns ∧ ts = fd.params.map (·.ty) ∧ R = fd.ret ∧ ids.length = fd.caps.length ∧
      (fnSigs p C fd).length = fd.caps.length ∧
      ∀ (j : Nat) (b : Sig) (i : Nat), (fnSigs p C fd)[j]? = some b → ids[j]? = some i →
        Serves p C σ b i
  | .perform i op, ts, R =>
    ∃ s k od, Serves p C σ s i ∧ s.kinds.lookup op = some k ∧
      findOp p s.effect op = some od ∧ ts = od.params.map (·.ty) ∧ R = opTy k od
  | .variant ty v, ts, R =>
    ∃ en vd, Check.variantDecl p v = some (en, vd) ∧ en.name = ty ∧ ts = vd.payload ∧ R = .enum ty
  | .with_ h _ _ _, ts, _ => findHandler p h.name = some h ∧ ts = h.fields.map (·.ty)
  -- A literal with fields (F1): its operands in written order, each at the type of the field its
  -- slot names, every field named once (`literalSlots`).
  | .struct ty slots, ts, R =>
    ∃ sd, findStruct p ty = some sd ∧ sd.drop = none ∧ R = .struct ty ∧ slots.length = sd.fields.length ∧
      slots.Nodup ∧ (∀ j ∈ slots, j < sd.fields.length) ∧
      ts = slots.filterMap fun j => (sd.fields[j]?).map (·.ty)
  | _, _, _ => False

/-- An assignment's place in `Γ` takes a value of type `t` (W₄, `chk`'s `.assign` arm): a local
the context owns, of type `t`, or a field of `self` of type `t` the context may write; either needs
no destruction, so the value it replaces may be dropped. Step 5a: a borrow local of type `t` no
guard holds and no `match &mut` binds, which takes the value's origins (`Ctx.assignTo`). Step 6b:
`*b` through a `match &mut` binder `b` of type `&t` whose origins are alive (a payload, kept in its
variant). Step 8.6: a moved local of type `t` that needs no destruction, re-initialised
(`Ctx.reinit`). Each write's kill succeeds (decision 6511: `Ctx.written`, the kill of a reassigned
borrow local's borrows, `Ctx.writtenThrough`). -/
def AssignOK (p : Program) (Γ : Ctx) : Place → Ty → Prop
  | .var x, t => (Γ.find x = some (.loc t true) ∧ md p t = false ∧
        ∃ n Γr, Γ.lvl x = some n ∧ Γ.written n = some Γr) ∨
      (∃ r, Γ.find x = some (.ref r) ∧ r.ty = t ∧ isRefTy t = true ∧ r.held = false ∧
        r.mu = false ∧ ∃ n Γr, Γ.lvl x = some n ∧ Γ.kill (fun nd => nd == .loc n) = some Γr) ∨
      (Γ.find x = some (.loc t false) ∧ md p t = false ∧
        ∃ n Γr, Γ.lvl x = some n ∧ Γ.reinit x n = some Γr)
  | .selfField f, t => ∃ hn own, Γ.find "self" = some (.selfS hn own) ∧ fieldTy p hn f = some t ∧
      md p t = false ∧ (fieldOwned own f && fieldMut p hn f) = true ∧
      ∃ n Γr, Γ.lvl "self" = some n ∧ Γ.writtenField n f = some Γr
  | .deref (.var b), t => ∃ r, Γ.find b = some (.ref r) ∧ r.mu = true ∧ r.ty = .ref t ∧
      Γ.alive p r.os = true ∧ md p t = false ∧ ∃ Γr, Γ.writtenThrough r.os = some Γr
  | .deref _, _ | .field .., _ | .gen .., _ => False

/-- The context after `q = v`, `v` of origins `os` (`chk`'s, decision 6511): an owned local's
write kills every borrow reaching its storage or its variant (`Ctx.written`); a borrow local's
kills the borrows of its storage, then it takes `os` (`setOs`); a moved local's kills every borrow
of its old value and owns it again (`reinit`, step 8.6); a write through a `match &mut` binder
kills the shared borrows of the storage it writes (`Ctx.writtenThrough`). -/
def Ctx.assignTo (Γ : Ctx) : Place → List Node → Ctx
  | .var x, os =>
    match Γ.find x, Γ.lvl x with
    | some (.loc _ true), some n => (Γ.written n).getD Γ
    | some (.loc _ false), some n => (Γ.reinit x n).getD Γ
    | some (.ref _), some n => ((Γ.kill fun nd => nd == .loc n).getD Γ).setOs x os
    | _, _ => Γ.setOs x os
  | .selfField f, _ =>
    match Γ.lvl "self" with
    | some n => (Γ.writtenField n f).getD Γ
    | none => Γ
  | .deref (.var b), _ =>
    match Γ.find b with
    | some (.ref r) => (Γ.writtenThrough r.os).getD Γ
    | _ => Γ
  | _, _ => Γ

/-- Where the aborts of what operands are for end: a callee's, through each capability argument
by an op its call bound (`fnCalls`) lets abort and that can (R-Bound, R-Call); a perform's, if the
instance runs it at an aborting kind, at its instance's targets by that op. -/
def ThenTgt (p : Program) (C : Cert) (σ : Store) : Then → Nat → Prop
  | .fn fd ids, t => ∃ (j : Nat) (b : Sig) (c : Nat) (o : String), (fnCalls p C fd)[j]? = some b ∧
      ids[j]? = some c ∧ CanAb σ b [o] c ∧ Tgt σ c [o] t
  | .perform i op, t => AbAt σ i op ∧ Tgt σ i [op] t
  | _, _ => False

def CellSafe (p : Program) (σ : Store) (c : Nat) : Prop :=
  ∃ cell, σ.cells[c]? = some cell ∧ ∀ v, cell.val = some v → DropOK p σ v

/-- The cells `cs` (innermost first) lie at the front of the environment and of the context: each
cell's entry satisfies `P`, and below them `env0` and `Γ0` remain. -/
def CellsPre (P : Entry → Prop) : List Nat → Env → Ctx → Env → Ctx → Prop
  | [], env, Γ, env0, Γ0 => env = env0 ∧ Γ = Γ0
  | c :: cs, env, Γ, env0, Γ0 =>
    ∃ x e env' Γ', env = (x, .cell c) :: env' ∧ Γ = (x, e) :: Γ' ∧ P e ∧
      CellsPre P cs env' Γ' env0 Γ0

/-- The cells `cs` (innermost first) are bound at the front of the environment, and `env0` below
them. -/
def EnvPre : List Nat → Env → Env → Prop
  | [], env, env0 => env = env0
  | c :: cs, env, env0 => ∃ x env', env = (x, .cell c) :: env' ∧ EnvPre cs env' env0

/-- Instance `i` was installed by a `with` from certificate pair `ce` of handler `h`, whose
capabilities serve `ce`'s signatures, which the certificate finds it for (`findCert`, as the `with`
found it); `P` holds of them. -/
def WithInst (p : Program) (C : Cert) (σ : Store) (i : Nat) (P : HandlerDecl → HCert → Prop) :
    Prop :=
  ∃ inst h caps ce, σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ σ.pairs i = some ce ∧
    findHandler p h.name = some h ∧ ce ∈ C.handlers ∧ ce.handler = h.name ∧
    caps.length = h.caps.length ∧
    (∀ (j : Nat) (s : Sig) (c : Nat), ce.sigs[j]? = some s → caps[j]? = some c → Serves p C σ s c) ∧
    findCert C h.name ce.sigs = some ce ∧
    P h ce

/-- `finally` may abort. -/
def FinAb (h : HandlerDecl) (ce : HCert) : Bool := h.finBody.isSome && ce.finAb

/-- An `abort(v)` operand has the type its own `with` takes (its pair's `wty`). -/
def ValOK (p : Program) (C : Cert) (σ : Store) (env : Env) (r : Arr) : Prop :=
  r.val ≠ .never → ∀ i, lookup env r.cap = some (.selfInst i) →
    WithInst p C σ i fun _ ce => r.val = ce.wty

/-- What an unwind carries is what its target takes: a root, anything; a handler's `with`, an
`abort(v)` value at its pair's type, or a raised op, whose `raise` clause runs there with the
op's arguments; a cancelled continuation's unwind ends at a `with` that takes `()`. Step-2
scaffold: an `abort(v)` value is not a borrow (it arrives with no origins). -/
def PayOK (p : Program) (C : Cert) (σ : Store) (u : Unwind) : Prop :=
  match u.payload with
  | .abort v => WithInst p C σ u.target fun _ ce => VTy p σ v ce.wty ∧ isRefTy ce.wty = false
  | .raise op as =>
    (∃ inst e, σ.insts[u.target]? = some inst ∧ inst.kind = .root e) ∨
    WithInst p C σ u.target fun h _ => ∃ cl, h.clauses.find? (·.op == op) = some cl ∧
      cl.kind = .raise ∧ cl.params.length = as.length ∧
      ∀ (j : Nat) (q : Param) (v : Value), cl.params[j]? = some q → as[j]? = some v → VTy p σ v q.ty
  | .cancel => WithInst p C σ u.target fun _ ce => ce.wty = .unit

/-- `AbOK` with the unwind typing given: `U t Γa` is an unwind to `t` leaving context `Γa`. The
instances the environment names exist, so later stores give them no new targets. -/
def AbOKw (p : Program) (C : Cert) (σ : Store) (U : Nat → Ctx → Prop) (A : List Arr) (Γ : Ctx)
    (env : Env) : Prop :=
  (∀ i ∈ envCaps env, ∃ inst, σ.insts[i]? = some inst) ∧
  ∀ r ∈ A, ValOK p C σ env r ∧ ∀ Γa, Ctx.GLe p Γa Γ → Ctx.Le p Γa r.ctx →
    Γa.abortFreeTo p r.cap = true → ∀ t, TgtOf σ Γ env r.cap r.ops t → U t Γa

/-- Where `Γ` binds the `self` of an exclusive handler `hn`'s `finally`, the code is the form `b`
says of `finBorrows p hn` (5b: `W4.finIn`; decisions W4i-1, W4k-1, W4m-1): a borrowing `finally`
runs no `with`, any other no `&self.f` (its own capability may enter the instance, whose clause
entry would invalidate the borrow, `checkAccess`, unless the use kills it). -/
def SelfOK (p : Program) (Γ : Ctx) (b : Bool → Bool) : Prop :=
  ∀ y hn fs, (y, Entry.selfS hn (some fs)) ∈ Γ → handlerShared p hn = false →
    b (finBorrows p hn) = true

/-- What a `with`'s evaluated operands are for (W₄, handler fields): `chk`'s `with` arm after the
operands (`chkWithTail`), from the context `Γf` they leave. The capability arguments `caps` are
bound to the instances `ids` the machine took, the handler's certificate pair is found at their
signatures, the body is W₄ code (and the `with` runs where no borrowing `finally`'s `self` is
bound, 5b-fin), the `with`'s aborts cross the stack (`U`), and its value goes on at `T2` with
origins within `os2` in a context below `Γk`. -/
def WithK (p : Program) (C : Cert) (σ : Store) (U : Nat → Ctx → Prop) (Γf : Ctx) (env : Env)
    (h : HandlerDecl) (c : String) (ids : List Nat) (body : Expr) (ab2 : Bool) (Γk : Ctx)
    (T2 : Ty) (os2 : List Node) : Prop :=
  ∃ (caps : List String) (sigs : List Sig) (ce : HCert) (ow : Out),
    ids.length = caps.length ∧
    (∀ (j : Nat) (x : String) (i : Nat), caps[j]? = some x → ids[j]? = some i →
      lookup env x = some (.cap i)) ∧
    capSigs Γf caps = some sigs ∧ findCert C h.name sigs = some ce ∧ h.caps.length = caps.length ∧
    W4.exprInW4m (matchOk p) body = true ∧ SelfOK p Γf (fun fb => !fb && W4.finInM (matchOk p) fb body) ∧
    W4.argsIn (W4.sigOf p) body = true ∧
    chkWithTail p C c h caps ce [] Γf body = some ow ∧
    (ow.ab = true → ab2 = true) ∧ AbOKw p C σ U ow.arr Γf env ∧
    (ow.ty ≠ .never → T2 = ow.ty ∧ Ctx.Le p ow.ctx Γk ∧ ow.os ⊆ os2)

/-- What evaluated operands that did not end the operands' check (`dead = false`) are for, from
the context `Γf` they leave: a `with`'s rest (`WithK`); a call's or a perform's use, which leaves
`Γu` (it only kills, and `ThenKill` says what), its aborts at every target of its capabilities
that can abort (`U`, from `Γu`), and its result `R` going on at `T2` in a context below `Γk`, with
origins that hold what the operands' origins `aos` reach in `Γu` (decision W4o-1, 5c-res) and, a
perform's, what it borrows of its instance (`ThenRes`, 5c-op-c). -/
def ThenK (p : Program) (C : Cert) (σ : Store) (U : Nat → Ctx → Prop) (th : Then) (Γf : Ctx)
    (env : Env) (R : Ty) (ab2 : Bool) (Γk : Ctx) (T2 : Ty) (os2 : List Node) (aos : List Node) :
    Prop :=
  match th with
  | .with_ h c ids body => WithK p C σ U Γf env h c ids body ab2 Γk T2 os2
  | th => ∃ Γu, Ctx.Le p Γf Γu ∧ ThenKill p C Γu env th ∧ (∀ t, ThenTgt p C σ th t → U t Γu) ∧
      (R ≠ .never → T2 = R ∧ Ctx.Le p Γu Γk ∧ tyOs R (Γu.reach aos) ⊆ os2 ∧
        ThenRes C Γu env R os2 th)

/-! ## Suspension (W₃) -/

/-- Instance `i` runs `op` by a clause that suspends (`linear`/`once`). -/
def SuspAt (insts : List Inst) (i : Nat) (op : String) : Prop :=
  ∃ inst h caps cl, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    h.clauses.find? (·.op == op) = some cl ∧ kindS cl.kind = true

/-- Instance `i` runs `op` by a `once` clause, whose continuation may be cancelled. -/
def OnceAt (insts : List Inst) (i : Nat) (op : String) : Prop :=
  ∃ inst h caps cl, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    h.clauses.find? (·.op == op) = some cl ∧ cl.kind = .once

/-- What `op` returns as instance `i`'s handler declares it: the type a continuation captured by
a perform of `op` on `i` takes when resumed. -/
def ResTy (p : Program) (insts : List Inst) (i : Nat) (op : String) (T : Ty) : Prop :=
  ∃ inst h caps od, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    findOp p h.effect op = some od ∧ od.ret = T

/-- Cell `b` holds continuation `c`. -/
def HoldsCont (cells : List Cell) (b c : Nat) : Prop :=
  ∃ cell, cells[b]? = some cell ∧ cell.val = some (.cont c)

/-- The parameter cells of an activation's exit frame: a function's or a clause's. -/
def _root_.KW.Frame.params? : Frame → Option (List Nat)
  | .call cs | .clause _ _ cs _ => some cs
  | _ => none

/-- Every activation exit frame of `fs` has parameter cells all newer than cell `r`. -/
def CellsAbove (r : Nat) (fs : List Frame) : Prop :=
  ∀ f ∈ fs, ∀ cs, f.params? = some cs → ∀ c ∈ cs, r < c

/-- An activation exit frame with parameters that `KTy` types as a live activation's, whose first
parameter cell is its watermark (`KTy`'s pins): a function's exit, a continuation-less clause's, or
a suspending clause's whose binder (its last cell) holds a continuation (one that resumed holds
none, `InertCells`). -/
def PinQ (σ : Store) : Frame → Prop
  | .call cs => cs ≠ []
  | .clause i op cs _ =>
    cs ≠ [] ∧ (¬ SuspAt σ.insts i op ∨ ∃ b c, cs.getLast? = some b ∧ HoldsCont σ.cells b c)
  | _ => False

/-- `noalias` (`NaBnd`): the first frame of `k` `PinQ` holds of whose cells, and those of every
exit frame above it, are all newer than cell `r` puts `r` below the watermark `w` of the code
running above `k`. What a stack `KTy` types has (`kty_pinWalk`). -/
def PinWalk (σ : Store) (k : List Frame) (w : Nat) : Prop :=
  ∀ pre g post r, k = pre ++ g :: post → PinQ σ g → CellsAbove r (pre ++ [g]) → r < w

/-- `PinWalk` where the code below may go untyped (`.abort`, `.cleanup`, `.terminal`), with every
clause frame of `k` naming only cells that exist (`ClauseAlloc`): a store change that keeps the old
cells' continuations and adds cells keeps it (`PinBelow.mono`). -/
def PinBelow (σ : Store) (k : List Frame) (w : Nat) : Prop :=
  (∀ i op cs ex, Frame.clause i op cs ex ∈ k → ∀ c ∈ cs, c < σ.cells.length) ∧ PinWalk σ k w

/-- The cells a list of `cells` frames ends. -/
def framesCells : List Frame → List Nat
  | [] => []
  | .cells cs :: k => cs ++ framesCells k
  | _ :: k => framesCells k

/-- Scope ends of a clause that resumed or cancelled, left inert below a `resumeRet` (or above
the value that came back through it): their cells hold nothing that must be destroyed, belong to
the clause activation (at or above the watermark of the code the value returns to), and are not
that code's. -/
def InertCells (p : Program) (σ : Store) (w : Nat) (env : Env) (cs : List Nat) : Prop :=
  ∀ c ∈ cs, CellSafe p σ c ∧ w ≤ c ∧ c ∉ cellsOf env

/-- A clause frame of instance `i` holds its receiver loan (`ex`) exactly when `i`'s handler is
exclusive (`callClause`'s `excl := !h.shared`; W₄ admits `shared` handlers). -/
def ExOK (σ : Store) (i : Nat) (ex : Bool) : Prop :=
  ∃ inst h caps, σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ ex = !h.shared

/-- A tail of a suspending clause's body runs with the clause's own scope ends `CP` (`cells`
frames of its `let`s and arms) and then the clause frame below it: the frame of a `linear`/`once`
clause whose `cont kn` binder is the clause's last cell and is `kn` in `env`, a local of the type
the op returns in `Γ` (`chk` checks at the `resume`/`cancel` that it is still owned); the scope
ends' cells are the environment's. If the tail may `cancel`, the `with` takes `()`. Every instance
the environment binds is one the clause's instance enters (`EnvIn`: its `self`, Δ_inst; a tail
pushes cells only), so a `resume` operand borrows only state the perform site's origins name
(5c-op-c). -/
def TailK (p : Program) (C : Cert) (σ : Store) (Γ : Ctx) (env : Env) (kn : String) (canc : Bool)
    (k : List Frame) : Prop :=
  ∃ CP i op cs rest b inst h caps cl od, k = CP ++ .clause i op cs (!h.shared) :: rest ∧
    (∀ f ∈ CP, ∃ cs', f = .cells cs') ∧ σ.insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    h.clauses.find? (·.op == op) = some cl ∧ cl.cont = some kn ∧ kindS cl.kind = true ∧
    findOp p h.effect op = some od ∧ (∃ o, Γ.find kn = some (.loc (.cont od.ret cl.kind) o)) ∧
    lookup env kn = some (.cell b) ∧ cs.getLast? = some b ∧
    (∀ c ∈ framesCells CP ++ cs, c ∈ cellsOf env) ∧
    (canc = true → WithInst p C σ i fun _ ce => ce.wty = .unit) ∧ EnvIn σ i env

/-- The code a frame or the mode continues with is 5b's W₄ code (`W4.exprInW4b`), or a tail of a
suspending clause's body (`W4.tailInW4b`), whose `resume`/`cancel` find the clause below
(`TailK`); where `Γ` binds an exclusive handler's `finally`'s `self`, it is the form `W4.finIn`
says (`SelfOK`). Its calls' operands after the first borrow operand are atomic (`W4.argsIn`,
5c-res-b). -/
def CodeOK (p : Program) (C : Cert) (σ : Store) (Γ : Ctx) (env : Env) (k : List Frame) (e : Expr) :
    Prop :=
  (W4.exprInW4m (matchOk p) e = true ∧ SelfOK p Γ (W4.finInM (matchOk p) · e) ∧ W4.argsIn (W4.sigOf p) e = true) ∨
    ∃ kn, W4.tailInW4m (matchOk p) kn e = true ∧ SelfOK p Γ (W4.finTailM (matchOk p) · kn e) ∧
      W4.argsIn (W4.sigOf p) e = true ∧ TailK p C σ Γ env kn (cancels e) k

/-- A `let`'s body, which runs with its local on top of `Γ`, `env` and `k`. -/
def CodeLet (p : Program) (C : Cert) (σ : Store) (Γ : Ctx) (env : Env) (k : List Frame)
    (x : String) (e : Expr) : Prop :=
  (W4.exprInW4m (matchOk p) e = true ∧ SelfOK p Γ (W4.finInM (matchOk p) · e) ∧ W4.argsIn (W4.sigOf p) e = true) ∨
    ∃ kn, W4.tailInW4m (matchOk p) kn e = true ∧ SelfOK p Γ (W4.finTailM (matchOk p) · kn e) ∧
      W4.argsIn (W4.sigOf p) e = true ∧ x ≠ kn ∧ TailK p C σ Γ env kn (cancels e) k

/-- A `match`'s arms, which run with their binders on top of `Γ`, `env` and `k`. -/
def CodeArms (p : Program) (C : Cert) (σ : Store) (Γ : Ctx) (env : Env) (k : List Frame)
    (pats : List Pat) (bodies : List Expr) : Prop :=
  ∀ (j : Nat) (pat : Pat) (e : Expr), pats[j]? = some pat → bodies[j]? = some e →
    (W4.exprInW4m (matchOk p) e = true ∧ SelfOK p Γ (W4.finInM (matchOk p) · e) ∧ W4.argsIn (W4.sigOf p) e = true) ∨
      ∃ kn, W4.tailInW4m (matchOk p) kn e = true ∧ SelfOK p Γ (W4.finTailM (matchOk p) · kn e) ∧
        W4.argsIn (W4.sigOf p) e = true ∧ (∀ b ∈ pat.binders, b.1 ≠ kn) ∧
        TailK p C σ Γ env kn (cancels e) k

mutual
/-- Code that holds instance `i` at signature `s` may perform on it any op `s` lists; one `i`
runs by a suspending clause needs `i`'s `with` body delimiter below (`DelimAt`). -/
inductive InBodyS (σ : Store) : Nat → Sig → List Frame → Prop
  | mk {i : Nat} {s : Sig} {k : List Frame} : (∃ inst, σ.insts[i]? = some inst) →
      (∀ op kd, s.kinds.lookup op = some kd → SuspAt σ.insts i op → DelimAt σ i k) →
      InBodyS σ i s k

/-- `suspend` on `i` captures to the first `withBody i` of the stack, and `i`'s clause runs below
it, where its capabilities find their delimiters (`InBodyH`). -/
inductive DelimAt (σ : Store) : Nat → List Frame → Prop
  | mk {i : Nat} (pre post : List Frame) : (∀ f ∈ pre, f ≠ .withBody i) → InBodyH σ post i →
      DelimAt σ i (pre ++ .withBody i :: post)

/-- The same for every capability `i`'s clauses and `finally` hold, at its pair's signatures, and
theirs, down to the roots. -/
inductive InBodyH (σ : Store) : List Frame → Nat → Prop
  | mk {k : List Frame} {i : Nat} : (∃ inst, σ.insts[i]? = some inst) →
      (∀ (inst : Inst) (h : HandlerDecl) (caps : List Nat) (ce : HCert) (j c : Nat) (s : Sig),
        σ.insts[i]? = some inst → inst.kind = .user h caps →
        σ.pairs i = some ce → ce.sigs[j]? = some s → caps[j]? = some c → InBodyS σ c s k) →
      (∀ (inst : Inst) (h : HandlerDecl) (caps : List Nat) (c : Nat),
        σ.insts[i]? = some inst → inst.kind = .user h caps → c ∈ caps → InBodyH σ k c) →
      InBodyH σ k i
end

theorem Store.trunc_length_lt {σ : Store} {c : Nat} (h : c < σ.conts.length) :
    (σ.trunc c).conts.length < σ.conts.length := by
  simp [Store.trunc]; omega

macro_rules | `(tactic| decreasing_trivial) => `(tactic| exact Store.trunc_length_lt ‹_›)

/-- Every capability code running in `Γ`, `env` above `k` holds can be performed on: its
suspending ops find their delimiter in `k`, and so do those of the capabilities behind it. -/
def SusOK (σ : Store) (Γ : Ctx) (env : Env) (k : List Frame) : Prop :=
  ∀ x i s, lookup env x = some (.cap i) → Ctx.capSig Γ x = some s →
    InBodyS σ i s k ∧ InBodyH σ k i

/-- The same for what operands are for: a callee's capability arguments at its bounds, and the
instance a perform runs on (a suspending op's delimiter, and its clause's capabilities). -/
def ThenSus (p : Program) (C : Cert) (σ : Store) (k : List Frame) : Then → Prop
  | .fn fd ids => ∀ (j : Nat) (b : Sig) (i : Nat), (fnSigs p C fd)[j]? = some b → ids[j]? = some i →
      InBodyS σ i b k ∧ InBodyH σ k i
  | .perform i op => (SuspAt σ.insts i op → DelimAt σ i k) ∧ InBodyH σ k i
  | _ => True

mutual

/-- An unwind to instance `t` leaving an abort point whose context `Γ` the environment `env`
realizes crosses `k` without a monitor. Each scope it ends owes nothing (R-Edge: what an abort
point owns that must be destroyed is held by a guard, which consumes it first), each operand it
drops needs no destruction (decision 61), and each guard it crosses runs on the abort's own
context with its locals owned again (W-GuardMoved), realized, does not abort and returns `()` or
`!` (R-OnAbort), and leaves a context from which the unwind goes
on. It ends at its target's `with` (the value arrives in what the `with` continues with, or the
`raise` clause runs there and may escape) or at the root (ambient). There is no `dropBody`,
`cleanup` or `terminal` arm: an unwind that reaches one is cleanup-escape (§8.6) or
terminal-return (§8.7). No unwind crosses a suspending clause before it resumes (its binder must
be destroyed); the scope ends of one that did are inert, and a `resumeRet` passes it. `n`: the
instance bound of the activation (`SelfLt`, `FinBound`): each boundary frame bounds the `self`
instances of the activation below by `n`, and gives that activation its own bound `nl ≤ n`. -/
def UTy (p : Program) (C : Cert) : Store → Nat → Ctx → Env → Nat → Nat → List Frame → Prop
  | σ, t, _, _, _, _, [] => ∃ inst e, σ.insts[t]? = some inst ∧ inst.kind = .root e
  | σ, t, Γ, env, w, n, f :: k =>
    match f with
    | .let_ .. | .seq .. | .if_ .. | .binR .. | .binL .. | .event | .abort _ | .match_ ..
    | .resume .. | .resumeRet .. | .assign .. =>
      UTy p C σ t Γ env w n k
    | .cells cs =>
      (∃ env0 Γ0, CellsPre (fun e => e.free p = true) cs.reverse env Γ env0 Γ0 ∧
        UTy p C σ t Γ0 env0 w n k) ∨
      (InertCells p σ w env cs ∧ UTy p C σ t Γ env w n k)
    | .args _ done _ _ =>
      (∀ v ∈ done, ∃ t', VTy p σ v t' ∧ md p t' = false) ∧ UTy p C σ t Γ env w n k
    -- A function's or a clause's exit: its parameters are consumed (R-Edge); a clause gives back
    -- its exclusive handler's receiver loan. A live one's first parameter cell is its watermark
    -- (`PinWalk`, as `KTy`'s).
    | .call cs =>
      Γ.mdFree p = true ∧ (∀ c ∈ cs, c ∈ cellsOf env) ∧ (∀ c, cs.head? = some c → c ≤ w) ∧
      ∃ Γc envc wc nl, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
        EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
        FinOK Γc envc nl k ∧ UTy p C σ t Γc envc wc nl k
    | .clause i op cs ex =>
      (SuspAt σ.insts i op ∧ ExOK σ i ex ∧ InertCells p σ w env cs ∧ UTy p C σ t Γ env w n k) ∨
      (¬ SuspAt σ.insts i op ∧ (∃ inst, σ.insts[i]? = some inst) ∧ ExOK σ i ex ∧
        Γ.mdFree p = true ∧ (∀ c ∈ cs, c ∈ cellsOf env) ∧ (∀ c, cs.head? = some c → c ≤ w) ∧
        ∃ Γc envc wc nl, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
          EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
          FinOK Γc envc nl k ∧ UTy p C σ t Γc envc wc nl k)
    -- The guard runs on the abort's own record (decision 333, KW.check's `runGuard`): `A`, which
    -- the arrival is below, with the locals the guard held when installed in `Γ0` owned again
    -- and the borrows into the guarded code's ended blocks pruned; the unwind goes on from what
    -- it leaves.
    | .guard g env' =>
      env' = env ∧ ∃ (Γ0 A : Ctx) (og : Out), Ctx.Le p Γ A ∧
        chk p C (Ctx.restore A Γ0).prune g = some og ∧ og.ab = false ∧
        Ctx.GLe p (Ctx.restore A Γ0).prune Γ0 ∧ Ctx.Bnd (Ctx.restore A Γ0).prune ∧
        (W4.exprInW4m (matchOk p) g = true ∧ SelfOK p Γ0 (W4.finInM (matchOk p) · g) ∧ W4.argsIn (W4.sigOf p) g = true) ∧
        SusOK σ Γ0 env k ∧
        (og.ty ≠ .never → og.ty = .unit ∧ UTy p C σ t og.ctx env w n k) ∧ PinBelow σ k w
    -- The `with` body's capability ends; an unwind to its instance stops here, and an `abort(v)`
    -- value (or a `raise` clause's) arrives with no origins. No borrowing `finally`'s `self` is
    -- bound below it (5b-fin: such a `finally` runs no `with`).
    | .withBody i =>
      (∃ inst h caps, σ.insts[i]? = some inst ∧ inst.kind = .user h caps) ∧ InBodyH σ k i ∧
      ∃ x e env0 Γ0, env = (x, .cap i) :: env0 ∧ Γ = (x, e) :: Γ0 ∧ WithNest σ n i env0 ∧
        SelfOK p Γ0 (! ·) ∧
        (t ≠ i → UTy p C σ t Γ0 env0 w n k) ∧
        (t = i → WithInst p C σ i fun _ ce => ∃ Γk, Ctx.Le p Γ0 Γk ∧
          KTy p C σ Γk env0 ce.wty [] false w n k ∧
          ∀ t', EscW σ i t' → UTy p C σ t' Γ0 env0 w n k)
    -- A crossed `with` runs its `finally` as cleanup, which must not abort (cleanup-escape). The
    -- instance was created by this activation, after its `self`, where no borrowing `finally`'s
    -- `self` is bound. `finally` runs, and the unwind goes on, above what `check₂` left of the
    -- abort point after `finally`'s use (`finArrs`), which covers what it may enter (`FinCover`).
    | .withOuter i =>
      WithInst p C σ i (fun h ce => h.finBody.isSome = true → ce.finAb = false) ∧
      InBodyH σ k i ∧ n ≤ i ∧ SelfLt env i ∧ WithNest σ n i env ∧ SelfOK p Γ (! ·) ∧
      ∃ Γa, Ctx.Le p Γ Γa ∧ FinCover p σ i Γa env [] ∧ UTy p C σ t Γa env w n k
    -- An abort from `finally` drops the `with`'s value and goes on from what the body left. W₄:
    -- the abort point owed no field (`self` is guarded where it aborts through a capability of
    -- its handler), so `finishWith` drops only what needs no destruction.
    | .finally i v =>
      n ≤ i ∧ (∃ inst, σ.insts[i]? = some inst) ∧ FinDone p σ Γ env i ∧
      ∃ Γc envc wc nl Tw, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
        EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
        FinOK Γc envc nl k ∧ VTy p σ v Tw ∧ md p Tw = false ∧ UTy p C σ t Γc envc wc nl k
    | _ => False
termination_by σ _ _ _ _ _ k => (σ.conts.length, k.length)

/-- The frame stack `k` accepts a value of type `T` with origins `os` (W₄: what it borrows,
meaningful for a borrow type) arriving while the current activation's environment `env` realizes
`Γ`; `ab`: the code above `k` may abort; `w`: the activation's watermark; `n`: its instance bound
(`UTy`). Each frame states what `check₂` checked of the code it continues with, and that code's
abort path (`AbOK`), checked in the context the code starts in; the code is W₂ code or a tail of a
suspending clause (`CodeOK`), and its capabilities' suspending ops find their delimiters below
(`SusOK`). The value a frame's code produces goes on with origins within what the frame below
takes (a frame that accepts some origins accepts fewer, `kty_os_sub`). A suspending clause's frame
types, before it resumes, the continuation its binder holds: those frames above the stack below
the clause, as the perform's stack was typed when it suspended, in the store of that time (the
continuations created later are not seen); once it resumed, its scope ends are inert and a
`resumeRet` passes the value through them. -/
def KTy (p : Program) (C : Cert) :
    Store → Ctx → Env → Ty → List Node → Bool → Nat → Nat → List Frame → Prop
  | _, _, _, _, _, _, _, _, [] => True
  | σ, Γ, env, T, os, ab, w, n, f :: k =>
    match f with
    -- `let x = □; body`: the value is bound with origins at least its own (`bindE`).
    | .let_ x body env' =>
      env' = env ∧ ∃ os', os ⊆ os' ∧
      (T ≠ .never → CodeLet p C σ ((x, bindE T os') :: Γ) env k x body ∧ SusOK σ Γ env k ∧
        (Ctx.Bnd Γ ∧ OsBnd Γ.length (tyOs T os'))) ∧
      ∃ Γk T2 os2 ab2, KTy p C σ Γk env T2 os2 (ab || ab2) w n k ∧
        (T ≠ .never → ∃ ob, chk p C ((x, bindE T os') :: Γ) body = some ob ∧ ob.ty = T2 ∧
          (ob.ab = true → ab2 = true) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) (ob.arr.map Arr.tail) Γ env ∧
          (T2 ≠ .never → Ctx.Le p ob.ctx ((x, (bindE T os').disown) :: Γk) ∧
            tyOs T2 ob.os ⊆ os2))
    -- A `let`'s scope end: its local is consumed unless it need not be (R-Linear, W-ExplicitDrop);
    -- a borrow owes nothing. Its cells are the front of the environment even where no value
    -- arrives (`!`): the frames below run in the environment without them. A value borrows only
    -- if its type is a borrow (`tyOs`).
    | .cells cs =>
      (∃ env0 Γ0, EnvPre cs.reverse env env0 ∧ (T ≠ .never → CellsPre (fun e => (∃ Tx o,
          e = .loc Tx o ∧ (o && md p Tx) = false) ∨ ∃ r, e = .ref r) cs.reverse env Γ env0 Γ0) ∧
          KTy p C σ Γ0 env0 T (tyOs T os) ab w n k) ∨
      (InertCells p σ w env cs ∧ KTy p C σ Γ env T os ab w n k)
    -- A statement value is dropped: it must not need destruction.
    | .seq b env' =>
      env' = env ∧ (T ≠ .never → CodeOK p C σ Γ env k b ∧ SusOK σ Γ env k ∧ Ctx.Bnd Γ) ∧
      ∃ Γk T2 os2 ab2, KTy p C σ Γk env T2 os2 (ab || ab2) w n k ∧
        (T ≠ .never → md p T = false ∧ ∃ ob, chk p C Γ b = some ob ∧ ob.ty = T2 ∧
          (ob.ab = true → ab2 = true) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) ob.arr Γ env ∧
          (T2 ≠ .never → Ctx.Le p ob.ctx Γk ∧ ob.os ⊆ os2))
    | .if_ t e env' =>
      env' = env ∧
      (T ≠ .never → CodeOK p C σ Γ env k t ∧ CodeOK p C σ Γ env k e ∧ SusOK σ Γ env k ∧
        Ctx.Bnd Γ) ∧
      ∃ Γk T2 os2 ab2, KTy p C σ Γk env T2 os2 (ab || ab2) w n k ∧
        (T ≠ .never → T = .bool ∧ ∃ ot oe, chk p C Γ t = some ot ∧ chk p C Γ e = some oe ∧
          (ot.ab = true → ab2 = true) ∧ (oe.ab = true → ab2 = true) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) (ot.arr ++ oe.arr) Γ env ∧
          (ot.ty ≠ .never → ot.ty = T2 ∧ Ctx.Le p ot.ctx Γk ∧ ot.os ⊆ os2) ∧
          (oe.ty ≠ .never → oe.ty = T2 ∧ Ctx.Le p oe.ctx Γk ∧ oe.os ⊆ os2))
    | .binR op rhs env' =>
      env' = env ∧ (T ≠ .never → (W4.exprInW4m (matchOk p) rhs = true ∧ SelfOK p Γ (W4.finInM (matchOk p) · rhs) ∧
        W4.argsIn (W4.sigOf p) rhs = true) ∧
        SusOK σ Γ env k ∧ Ctx.Bnd Γ) ∧
      ∃ Γk T2 ab2, KTy p C σ Γk env T2 [] (ab || ab2) w n k ∧
        (T ≠ .never → T = .int ∧ ∃ ob, chk p C Γ rhs = some ob ∧ (ob.ab = true → ab2 = true) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) ob.arr Γ env ∧
          (ob.ty ≠ .never → ob.ty = .int ∧ T2 = binTy op ∧ Ctx.Le p ob.ctx Γk))
    | .binL op _ => ∃ T2, KTy p C σ Γ env T2 [] ab w n k ∧ (T ≠ .never → T = .int ∧ T2 = binTy op)
    | .event => ∃ T2, KTy p C σ Γ env T2 [] ab w n k ∧ (T ≠ .never → T = .str ∧ T2 = .unit)
    -- Operands: those evaluated are pending (decision 61), so code above that may abort needs
    -- them free of destruction, and they stay realized (`dos`: their origins; a borrow by
    -- `DoneW`); an aborting call or perform unwinds from the context the operands leave, to every
    -- target of its capabilities that can abort (R-Edge). Once a borrow operand is evaluated
    -- (5c-res-b) the operands after it are atomic (`W4.atomsTs`): `chkArgs` holds it as a pending
    -- pseudo-local, which atomic operands check past as if it were not there
    -- (`chkArgs_pend`), so the rest is checked from `Γ`, and the pending origins `pos` must be
    -- alive where the operands end. The use's result holds what the operands' origins reach:
    -- those of the evaluated borrow operands (`pos`, 5c-res) and of the rest (`aos`).
    | .args rest done env' th =>
      env' = env ∧ (T ≠ .never → (W4.exprsInW4m (matchOk p) rest = true ∧ SelfOK p Γ (W4.finsInM (matchOk p) · rest) ∧
          W4.argsIns (W4.sigOf p) rest = true) ∧
        SusOK σ Γ env k ∧ Ctx.Bnd Γ) ∧
        ThenSus p C σ k th ∧ ThenEnv env th ∧
      ∃ (ts : List Ty) (R : Ty) (dos : List (List Node)) (Γk : Ctx) (T2 : Ty) (os2 : List Node)
        (ab2 : Bool),
        ThenTy p C σ th ts R ∧ done.length < ts.length ∧
        (T ≠ .never → ∀ (j : Nat) v, done[j]? = some v → ∃ tj osj, ts[j]? = some tj ∧
          dos[j]? = some osj ∧ DoneW p σ Γ env w v tj osj) ∧
        (ab = true → anyMd p (ts.take done.length) = false) ∧
        KTy p C σ Γk env T2 os2 (ab || ab2) w n k ∧
        (T ≠ .never → ts[done.length]? = some T ∧
          W4.argsOkTs (ts.drop (done.length + 1)) rest = true ∧
          ∃ pos, (isRefTy T = true → os ⊆ pos) ∧
            (∀ (j : Nat) tj osj, ts[j]? = some tj → dos[j]? = some osj → isRefTy tj = true →
              osj ⊆ pos) ∧
            ((isRefTy T = true ∨ ∃ tj ∈ ts.take done.length, isRefTy tj = true) →
              W4.atomsTs (ts.drop (done.length + 1)) rest = true) ∧
          ∃ Γf arr dead aos,
          chkArgs p C Γ (ts.take (done.length + 1)) (ts.drop (done.length + 1)) rest =
            some (Γf, arr, dead, aos) ∧ (arr ≠ [] → ab2 = true) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) arr Γ env ∧
          (dead = false → Γf.alive p pos = true ∧
            ThenK p C σ (fun t Γa => UTy p C σ t Γa env w n k) th Γf env R ab2 Γk T2 os2
              (pos ++ aos)))
    -- `q = □` (W₄): the place, a local the context owns or a field of `self` it may write, takes
    -- a value of its type that needs no destruction, as does the one it replaces; a borrow local
    -- takes the value's origins (`Ctx.assignTo`); the assignment's value `()` goes on (if the
    -- value arrives at all).
    | .assign q env' =>
      env' = env ∧ ∃ Γk T2, KTy p C σ Γk env T2 [] ab w n k ∧
        (T ≠ .never → T2 = .unit ∧ AssignOK p Γ q T ∧ Ctx.Le p (Ctx.assignTo Γ q os) Γk)
    -- A function's exit: its parameters are consumed; the caller's context is realized by
    -- cells below the watermark, holds no live borrow of an exclusive state the callee may enter,
    -- and the callee's footprint is within the caller's (`Under`), and the value goes on with the
    -- origins the call's check gave it there. Whether the callee may abort is the caller's `AbOK`,
    -- through the capabilities that can. The caller's `self` instances are older than the
    -- callee's bound, and the caller has its own. A borrow result (5c-res) has live origins that
    -- are only its parameters' referents or capability states; each hop the callee reaches
    -- through its parameters is rooted in the caller under the origins it goes on with, and so is
    -- each field of handler state its capabilities' instances enter (5c-res-c, `CallRes`).
    | .call cs =>
      (∀ c ∈ cs, c ∈ cellsOf env) ∧ (∀ c, cs.head? = some c → c ≤ w) ∧
        (T ≠ .never → Γ.mdFree p = true ∧ (isRefTy T = true →
          OsLive Γ.length os ∧ ∀ o ∈ os, o = .ext ∨ ∃ m, o = .state m)) ∧
      ∃ Γc envc wc nl abc osc, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
        EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
        FinOK Γc envc nl k ∧ (isRefTy T = true → CallHops p σ w Γc envc wc osc) ∧
        (isRefTy T = true → CallRes p σ env os Γc envc osc) ∧
        KTy p C σ Γc envc T osc abc wc nl k
    -- The guarded expression completed: the locals the guard held are owned again. What goes on
    -- aborts as the whole guarded expression does, which a `!` guard's records no longer reach
    -- (decision 800).
    | .guard _ _ =>
      ∃ Γ0 Γk ab0, KTy p C σ Γk env T os ab0 w n k ∧ (T ≠ .never → Ctx.Le p (Ctx.restore Γ Γ0) Γk)
    -- A guard or `finally` run as cleanup: nothing above it aborts (R-OnAbort,
    -- cleanup-escape), and the unwind it interrupted goes on from what it leaves.
    | .cleanup u =>
      ab = false ∧ PayOK p C σ u ∧ (T ≠ .never → T = .unit ∧ UTy p C σ u.target Γ env w n k) ∧
        PinBelow σ k w
    -- Drop glue: nothing above it aborts (R-DropRow, cleanup-escape); its value is `()`.
    | .dropBody _ =>
      ab = false ∧ (T ≠ .never → T = .unit) ∧
      ∃ Γc envc wc nl, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧ EnvOK wc envc ∧
        (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧ FinOK Γc envc nl k ∧
        KTy p C σ Γc envc .unit [] false wc nl k
    -- Destroying a struct's fields (F1: `destroy` of an `fobj`, which has no glue): what is left
    -- of the fields, in the context of the `destroy`; nothing above it aborts, its value is `()`,
    -- each value left is field data whose type is not linear, and the frames below take `()` in a
    -- context the frame's is below unless no value arrives (as `.guard`'s).
    | .destroyList vs ex _ =>
      ab = false ∧ (T ≠ .never → T = .unit) ∧ ex = none ∧
        (∀ v ∈ vs, ∃ t, DataVTy p σ v t ∧ destrTy p t ≠ .linear) ∧
        ∃ Γk, KTy p C σ Γk env .unit [] false w n k ∧ (T ≠ .never → Ctx.Le p Γ Γk)
    -- A projection of a temporary (S6 R3) and the fields drop glue left: outside W₄, which has
    -- no glue on a struct with fields (`W4.fieldsF`).
    | .project _ | .glueFields .. => False
    -- The `with` body completed: its capability ends. Its instance is newer than the
    -- activation's bound, and what it enters, the activation's capabilities do (`WithNest`).
    | .withBody i =>
      InBodyH σ k i ∧ ∃ x env0 Γ0, env = (x, .cap i) :: env0 ∧ WithNest σ n i env0 ∧
        (T ≠ .never → ∃ e, Γ = (x, e) :: Γ0) ∧ KTy p C σ Γ0 env0 T os ab w n k
    -- The `with` exits: `finally` runs, and its aborts, through the capabilities its pair lists,
    -- cross the `with`'s value and what the body left (R-Edge), above what `check₂` left after
    -- `finally`'s use (`finUse`), which covers what it may enter (`FinCover`). The instance was
    -- created by this activation, after its `self`, where no borrowing `finally`'s `self` is bound
    -- (5b-fin).
    | .withOuter i =>
      (WithInst p C σ i fun h ce => ∃ Γa,
        (T ≠ .never → Ctx.Le p Γ Γa ∧ FinCover p σ i Γa env (tyOs T os)) ∧
        (FinAb h ce = true → T ≠ .never →
          md p T = false ∧ ∀ t, FinEsc σ i t → UTy p C σ t Γa env w n k) ∧
        ∃ Γk abk, (T ≠ .never → Ctx.Le p Γa Γk) ∧ KTy p C σ Γk env T os abk w n k) ∧
      InBodyH σ k i ∧ n ≤ i ∧ SelfLt env i ∧ WithNest σ n i env ∧ (T ≠ .never → SelfOK p Γ (! ·))
    -- `finally` completed: its value is dropped (it needs no destruction), and the `with`'s
    -- value `v` goes on in the context the body left, realized there with its origins, holding no
    -- exclusive state `finally` may enter. W₄: it owes no field (`certOk`), so `finishWith` drops
    -- only what needs no destruction.
    | .finally i v =>
      (T ≠ .never → md p T = false) ∧ (∃ inst, σ.insts[i]? = some inst) ∧ n ≤ i ∧
      (T ≠ .never → FinDone p σ Γ env i) ∧
      ∃ Γc envc wc nl Tw osw abw, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
        EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
        FinOK Γc envc nl k ∧ ValW p σ Γc envc wc v Tw osw ∧
        ValAvoid σ Γc v osw (EntersEnv σ env) ∧ KTy p C σ Γc envc Tw osw abw wc nl k
    -- A clause's exit: its parameters are consumed, its value is the perform's (or, for a
    -- `raise` clause, the `with`'s), and it gives back the receiver loan of its exclusive handler.
    -- A suspending clause (W₃) never returns before it resumes (its body is `!`); until then its
    -- frame types the continuation its binder holds, which takes the resumed value with the
    -- perform's origins. Once it resumed, its scope ends are inert. The perform site's context
    -- (below, or in the continuation) avoids what the clause may enter. A borrow value (5c-op-b)
    -- has live origins that are no local's, and each hop the clause reaches through its
    -- parameters is rooted at the perform site under the origins the result goes on with; the
    -- handler state it may borrow (its own, Δ_inst's, as the pair says) too (5c-op-c). Only a
    -- suspending clause resumes; a live one's first parameter cell is its watermark (`PinWalk`).
    | .clause i op cs ex =>
      (SuspAt σ.insts i op ∧ ExOK σ i ex ∧ InertCells p σ w env cs ∧
        KTy p C σ Γ env T os ab w n k) ∨
      (ExOK σ i ex ∧ (∃ inst, σ.insts[i]? = some inst) ∧ (∀ c ∈ cs, c ∈ cellsOf env) ∧
        (∀ c, cs.head? = some c → c ≤ w) ∧
        (¬ SuspAt σ.insts i op → (T ≠ .never → Γ.mdFree p = true ∧
            (isRefTy T = true → HandOs Γ.length os ∧
              HandRoot σ i (OpS σ i op) (OpI σ i op) Γ env os)) ∧
          ∃ Γc envc wc nl abc osc, RealW p C σ Γc envc wc ∧ Under σ Γc envc nl env ∧
            EnvOK wc envc ∧ (∀ c ∈ cellsOf envc, c < w) ∧ wc ≤ w ∧ SelfLt envc n ∧ nl ≤ n ∧
            FinOK Γc envc nl k ∧ (isRefTy T = true → CallHops p σ w Γc envc wc osc ∧
              ResRoot p σ i (OpMay σ i op) Γc envc osc) ∧
            KTy p C σ Γc envc T osc abc wc nl k) ∧
        (SuspAt σ.insts i op → T = .never ∧ ∃ b, cs.getLast? = some b ∧ w ≤ b ∧
          b < σ.cells.length ∧
          ∀ c, HoldsCont σ.cells b c → ∃ (_ : c < σ.conts.length) (F : List Frame),
            σ.conts[c]? = some ⟨some F, i, .fresh⟩ ∧
            (∃ F0, F = F0 ++ [.withBody i] ∧ ∀ f ∈ F0, f ≠ .withBody i) ∧
            ∃ Tc osc Γt envt abt wt nl, ResTy p σ.insts i op Tc ∧ RealW p C σ Γt envt wt ∧
              Under σ Γt envt nl env ∧
              EnvOK wt envt ∧ (∀ x ∈ cellsOf envt, x < w) ∧ wt ≤ w ∧ SelfLt envt n ∧ nl ≤ n ∧
              FinOK Γt envt nl (F ++ k) ∧ KTy p C (σ.trunc c) Γt envt Tc osc abt wt nl (F ++ k) ∧
              (isRefTy Tc = true → CallHops p σ w Γt envt wt osc ∧
                ResRoot p σ i (fun _ => True) Γt envt osc) ∧
              (OnceAt σ.insts i op → ∃ Γu, RealW p C σ Γu envt wt ∧
                Avoid σ Γu envt (EntersEnv σ env) ∧ FinOK Γu envt nl (F ++ k) ∧
                UTy p C (σ.trunc c) i Γu envt wt nl (F ++ k))))
    -- A `terminal` clause neither returns nor aborts (terminal-return).
    | .terminal _ => T = .never ∧ ab = false ∧ PinBelow σ k w
    -- `abort(v)`: the value is the `with`'s, and the unwind reaches that `with`.
    | .abort i =>
      (T ≠ .never → (WithInst p C σ i fun _ ce => T = ce.wty) ∧ UTy p C σ i Γ env w n k ∧
        (isRefTy T = true → os = [])) ∧ PinBelow σ k w
    -- `match x {…}` on an enum (W-Match): the scrutinee's value arrives in `Γ`, and the arms
    -- are checked from there; each arm's result arrives at the match's continuation, and its
    -- aborts are the `match`'s. A `match` with no arm (or whose arms all `!`) does not complete.
    | .match_ pats bodies env' =>
      env' = env ∧ (T ≠ .never → CodeArms p C σ Γ env k pats bodies ∧ SusOK σ Γ env k ∧
        Ctx.Bnd Γ) ∧
      ∃ Γk T2 os2 ab2, KTy p C σ Γk env T2 os2 (ab || ab2) w n k ∧
        (T ≠ .never → ∃ en n' obs, T = .enum n' ∧ Check.enumDecl p n' = some en ∧
          coverOK en pats = true ∧ armOuts p C Γ en pats bodies = some obs ∧
          (∀ ob ∈ obs, (ob.ab = true → ab2 = true) ∧
            (ob.ty ≠ .never → ob.ty = T2 ∧ Ctx.Le p ob.ctx Γk ∧ ob.os ⊆ os2)) ∧
          AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) (obs.flatMap (·.arr)) Γ env)
    -- `resume k(v)`: the value goes to the continuation in `k`'s cell, which the clause below
    -- the clause's scope ends types (W₃); what the clause leaves owes nothing. A borrow value
    -- (5c-op-b) has live origins that are no local's; the handler state it borrows is the
    -- clause's own or Δ_inst's (`TailK`'s `EnvIn`, 5c-op-c).
    | .resume kn env' =>
      env' = env ∧ (∃ Γk ab2, KTy p C σ Γk env .never [] ab2 w n k) ∧
      (T ≠ .never → (∃ kk, Γ.find kn = some (.loc (.cont T kk) true)) ∧
        (Γ.disown kn).mdFree p = true ∧ TailK p C σ Γ env kn false k ∧
        (isRefTy T = true → HandOs Γ.length os))
    -- Below resumed frames: the value (or, after a cancel, `()`) passes to the inert scope ends of
    -- the clause that resumed, and on to what its `with` continues with.
    | .resumeRet _ _ cn =>
      KTy p C σ Γ env (if T = .never then .never else if cn then .unit else T)
        (if cn then [] else os) ab w n k
    -- A box's allocation, a user allocator's clause holding its value (S6 R7), its storage's
    -- reclaim (S6 R4), a tracked or pool region's release and a trapping built-in's operand
    -- (S6 R6): outside W₂ ∪ W₃ ∪ W₄, which have none of them.
    | .alloc .. | .allocated .. | .reclaim .. | .release .. | .trapped .. => False
termination_by σ _ _ _ _ _ _ _ k => (σ.conts.length, k.length)

end

/-- Code checked in `Γ`, with abort points `A`, may abort above `k`: from an abort point whose
context is below `Γ` (`chk` only consumes) and owns no more than its record says, if it owes
nothing unguarded to the record's target (R-Edge), the unwind to every instance the record's
name may end at crosses `k`; an `abort(v)` operand has its `with`'s type. -/
def AbOK (p : Program) (C : Cert) (σ : Store) (A : List Arr) (Γ : Ctx) (env : Env) (w n : Nat)
    (k : List Frame) : Prop :=
  AbOKw p C σ (fun t Γa => UTy p C σ t Γa env w n k) A Γ env

/-- The configuration: the mode is typed in a context its environment realizes (`RealW`) above a
stack typed for what it produces (an evaluated expression's value with its origins, or the value
returning, realized strongly in the context it arrives in), or for the unwind it carries. The
activation's instance bound `n` is at most the instance count and, in `finally`, at most its own
instance, whose `finally` frame is in the stack (`FinOK`). -/
def Config (p : Program) (C : Cert) (s : State) : Prop :=
  ∃ g, match s.mode with
  | .eval e env =>
    ∃ Γ Γk o w n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧ w ≤ s.cells.length ∧
      n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      chk p C Γ e = some o ∧ (o.ty ≠ .never → Ctx.Le p o.ctx Γk) ∧
      KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k ∧
      AbOK p C (s.store g) o.arr Γ env w n s.k ∧
      CodeOK p C (s.store g) Γ env s.k e ∧ SusOK (s.store g) Γ env s.k ∧ Ctx.Bnd Γ
  | .ret v =>
    ∃ Γ env T os ab w n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧ w ≤ s.cells.length ∧
      n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      ValW p (s.store g) Γ env w v T os ∧ KTy p C (s.store g) Γ env T os ab w n s.k
  | .unwind u =>
    PayOK p C (s.store g) u ∧ ∃ Γ env w n, RealW p C (s.store g) Γ env w ∧ EnvOK w env ∧
      w ≤ s.cells.length ∧ n ≤ s.insts.length ∧ FinOK Γ env n s.k ∧
      UTy p C (s.store g) u.target Γ env w n s.k

mutual
/-- The objects a value holds: a struct's, and those of the fields of one with fields (F1). -/
def valObjs : Value → List Nat
  | .obj o => [o]
  | .fobj o fs => o :: slotObjs fs
  | _ => []
/-- The objects a struct's present field slots hold. -/
def slotObjs : List (Option Value) → List Nat
  | [] => []
  | some v :: fs => valObjs v ++ slotObjs fs
  | none :: fs => slotObjs fs
end

def payObjs : Payload → List Nat
  | .abort v => valObjs v
  | .raise _ as => as.flatMap valObjs
  | .cancel => []

def modeObjs : Mode → List Nat
  | .ret v => valObjs v
  | .unwind u => payObjs u.payload
  | _ => []

def cellValObjs (c : Cell) : List Nat :=
  match c.val with
  | some v => valObjs v
  | none => []

def cellObjs (cs : List Cell) : List Nat := cs.flatMap cellValObjs

def frameObjs : Frame → List Nat
  | .args _ done _ _ => done.flatMap valObjs
  | .dropBody o => [o]
  | .destroyList vs _ _ => vs.flatMap valObjs
  | .finally _ v => valObjs v
  | .cleanup u => payObjs u.payload
  | _ => []

/-- The objects the frames of continuations not yet resumed or cancelled hold. -/
def contsObjs (cs : List Cont) : List Nat :=
  cs.flatMap fun ct => match ct.frames with
    | some F => F.flatMap frameObjs
    | none => []

/-- The objects handler state holds (W₄): every present field value's. -/
def instObjs (insts : List Inst) : List Nat :=
  insts.flatMap fun x => x.fields.flatMap fun f => match f.2 with
    | some v => valObjs v
    | none => []

/-- Every object a value position holds: the returning value, the cells, operands, drop glue
running, a `with`'s value while its `finally` runs, what an unwind carries, the same in the
frames of a suspended continuation, and handler state. -/
def heldObjs (s : State) : List Nat :=
  modeObjs s.mode ++ cellObjs s.cells ++ s.k.flatMap frameObjs ++ contsObjs s.conts ++
    instObjs s.insts

/-- §8.2 object-liveness (b): no position reaches a destroyed object, and none shares one. -/
def ObjInv (s : State) : Prop :=
  (heldObjs s).Nodup ∧ ∀ o ∈ heldObjs s, ∃ ob, s.objs[o]? = some ob ∧ ob.destroyed = false

/-! ## Scope: which instances code may name -/

def thenCaps : Then → List Nat
  | .fn _ ids => ids
  | .perform i _ => [i]
  | .with_ _ _ caps _ => caps
  | .push _ | .variant .. | .struct .. | .allocRef .. | .genNew .. | .genLive _ => []
  | .genGet caps | .genSet caps | .genFree caps .. => caps

/-- The instances a frame's code names. -/
def frameCaps : Frame → List Nat
  | .let_ _ _ env | .seq _ env | .if_ _ _ env | .binR _ _ env | .guard _ env | .assign _ env
  | .resume _ env => envCaps env
  | .match_ _ _ env => envCaps env
  | .args _ _ env t => envCaps env ++ thenCaps t
  | _ => []

/-- The instance a frame belongs to. An `abort(v)` frame names none: it sits above its clause's
frame and enters no clause. -/
def frameInst : Frame → List Nat
  | .withBody i | .withOuter i | .finally i _ | .clause i .. => [i]
  | _ => []

def modeCaps : Mode → List Nat
  | .eval _ env => envCaps env
  | _ => []

/-- Instance `i` is in scope above `k`: a root, or a handler whose `with` is still in `k`. -/
def Live (insts : List Inst) (k : List Frame) (i : Nat) : Prop :=
  (∃ inst e, insts[i]? = some inst ∧ inst.kind = .root e) ∨ .withOuter i ∈ k ∨
    ∃ v, .finally i v ∈ k

/-- A `with`'s instance is installed once, above the instances its capabilities name; its body's
delimiter sits above its `withOuter`. -/
def FrameScoped (insts : List Inst) (f : Frame) (k : List Frame) : Prop :=
  match f with
  | .withOuter i | .finally i _ =>
    ¬ Live insts k i ∧ ∃ inst h caps, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
      ∀ x ∈ caps, Live insts k x
  | .withBody i => .withOuter i ∈ k
  | _ => True

/-- Every frame names only instances in scope below it. -/
def Scoped (insts : List Inst) : List Frame → Prop
  | [] => True
  | f :: k => (∀ x ∈ frameCaps f, Live insts k x) ∧ FrameScoped insts f k ∧ Scoped insts k

/-- §8.14 ambient: code names only instances in scope, and those are active; a handler's
capabilities were created before it. -/
structure AmbientInv (s : State) : Prop where
  stack : Scoped s.insts s.k
  mode : ∀ x ∈ modeCaps s.mode, Live s.insts s.k x
  active : ∀ x, Live s.insts s.k x → ∃ inst, s.insts[x]? = some inst ∧ inst.active = true
  below : ∀ (x : Nat) inst h caps, s.insts[x]? = some inst → inst.kind = .user h caps →
    ∀ y ∈ caps, y < x

/-- §8.9 receiver-loan, the loan flag: an exclusive instance's is set only while a clause frame of
that instance is on the stack (a `shared` one's flag is never read: `checkLoan` ignores it), and no
code above that frame names the instance: everything above names instances older than it or
created after the clause was entered (at or after `N`). -/
structure LoanInv (s : State) : Prop where
  loan : ∀ (i : Nat) inst h caps, s.insts[i]? = some inst → inst.kind = .user h caps →
    h.shared = false → inst.loan = true → ∃ op cs ex, Frame.clause i op cs ex ∈ s.k
  above : ∀ pre i op cs ex post, s.k = pre ++ Frame.clause i op cs ex :: post →
    ∃ N, i < N ∧ N ≤ s.insts.length ∧
      (∀ f ∈ pre, ∀ x ∈ frameCaps f ++ frameInst f, x < i ∨ N ≤ x) ∧
      (∀ x ∈ modeCaps s.mode, x < i ∨ N ≤ x) ∧
      (∀ (x : Nat) inst h caps, N ≤ x → s.insts[x]? = some inst → inst.kind = .user h caps →
        ∀ y ∈ caps, y < i ∨ N ≤ y)

/-- Handler state (W₄): a handler instance's fields are its handler's, in order, with distinct
names, and each present value is of its field's type; an active instance has every copy field
(only `finally` moves a field out, and only a non-copy one), and one whose `with` has not exited
(`withOuter x` in the stack) has every field, as has an active one of a handler without `finally`
(step 6d). A root has none. -/
def FieldInv (s : State) : Prop :=
  ∀ (x : Nat) (inst : Inst), s.insts[x]? = some inst →
    match inst.kind with
    | .root _ => inst.fields = []
    | .user h _ =>
      inst.fields.map (·.1) = h.fields.map (·.name) ∧ (h.fields.map (·.name)).Nodup ∧
      (∀ q ∈ h.fields, ∀ v, FieldAt inst q.name = some v →
        VTy s.prog (s.store Ghost.none) v q.ty) ∧
      (inst.active = true → ∀ q ∈ h.fields, copyTy s.prog q.ty = true →
        ∃ v, FieldAt inst q.name = some v) ∧
      (Frame.withOuter x ∈ s.k → ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v) ∧
      (inst.active = true → h.finBody = none → ∀ q ∈ h.fields, ∃ v, FieldAt inst q.name = some v)

/-- §8.14 ambient and §8.9 receiver-loan (loan flag) of a stack: what its scoping guarantees. -/
structure ScopeV (s : State) : Prop where
  ambient : AmbientInv s
  loans : LoanInv s
  fields : FieldInv s

/-- The clause frame `f`'s binder holds a continuation of `f`'s instance not yet resumed, whose
frames are `F`: a suspending clause before its `resume`/`cancel`. -/
def FreshAt (s : State) (f : Frame) (F : List Frame) : Prop :=
  ∃ i op cs ex b c, f = .clause i op cs ex ∧ SuspAt s.insts i op ∧ cs.getLast? = some b ∧
    HoldsCont s.cells b c ∧ s.conts[c]? = some ⟨some F, i, .fresh⟩

/-- A clause frame names only cells that exist (it was pushed with fresh ones): a cell made later
is no clause's of the stack. -/
def ClauseAlloc (s : State) (f : Frame) : Prop :=
  ∀ i op cs ex, f = .clause i op cs ex → ∀ c ∈ cs, c < s.cells.length

/-- The stack as its scoping sees it (W₃): a suspending clause frame holds the continuation it
will resume right below it, and a clause that resumed is gone from below its `resumeRet` (its
scope ends and frame are inert until the value comes back through them, and its binder holds no
fresh continuation). In its place the `with` body it resumed into still names its instance: the
frames below were entered before the instance was (receiver-loan), as they were when the clause
frame sat above them. -/
inductive Expand (s : State) : List Frame → List Frame → Prop
  | nil : Expand s [] []
  | plain {f : Frame} {k L : List Frame} : (∀ i l cn, f ≠ .resumeRet i l cn) →
      (∀ F, ¬ FreshAt s f F) → ClauseAlloc s f → Expand s k L → Expand s (f :: k) (f :: L)
  | bridge {i : Nat} {l cn : Bool} {CP : List Frame} {op : String} {cs : List Nat} {ex : Bool}
      {k L : List Frame} : (∀ f ∈ CP, ∃ cs', f = .cells cs') →
      (∀ F, ¬ FreshAt s (.clause i op cs ex) F) → ClauseAlloc s (.clause i op cs ex) →
      Expand s k L →
      Expand s (.resumeRet i l cn :: (CP ++ .clause i op cs ex :: k))
        (.resumeRet i l cn :: .withBody i :: L)
  | fresh {f : Frame} {F k LF L : List Frame} : FreshAt s f F → ClauseAlloc s f →
      Expand s F LF → Expand s k L → Expand s (f :: k) (f :: LF ++ L)

/-- §8.14 ambient and §8.9 receiver-loan: what the scoping of the stack, with the frames of the
continuations suspended clauses hold in place, guarantees. A continuation not yet resumed belongs
to an existing instance, and a cell holds only a continuation that exists. -/
def ScopeInv (s : State) : Prop :=
  ∃ L, Expand s s.k L ∧ ScopeV { s with k := L } ∧
    (∀ (c : Nat) (F : List Frame) (i : Nat), s.conts[c]? = some ⟨some F, i, .fresh⟩ →
      i < s.insts.length) ∧
    ∀ (b : Nat) (cell : Cell) (c : Nat), s.cells[b]? = some cell → cell.val = some (.cont c) →
      c < s.conts.length

/-- An `args` frame holding an evaluated borrow operand (decision 6510). -/
def PendRef : Frame → Prop
  | .args _ done _ _ => ∃ v ∈ done, ∃ l ep wr, v = Value.ref l ep wr
  | _ => False

/-- W₄'s operands after a borrow operand are atomic (`W4.argsOkTs`), so a frame holding a pending
borrow is the stack's head and runs an atomic operand, and no continuation holds one: no write
runs while a borrow operand is pending, which keeps it calm (`PendFz.of_noPend`). -/
def PendShape (s : State) : Prop :=
  (∀ f ∈ s.k.tail, ¬ PendRef f) ∧
  (∀ (c : Nat) F i st, s.conts[c]? = some (Cont.mk (some F) i st) → ∀ f ∈ F, ¬ PendRef f) ∧
  (∀ e env f, s.mode = .eval e env → s.k.head? = some f → PendRef f → W4.atomic e = true)

namespace PendShape

variable {s s' : State}

/-- The mode leaves `eval`; the stack and the continuations are kept. -/
theorem notEval (h : PendShape s) (hk : s'.k = s.k) (hc : s'.conts = s.conts)
    (hm : ∀ e env, s'.mode ≠ .eval e env) : PendShape s' := by
  refine ⟨?_, ?_, fun e env _ he => absurd he (hm e env)⟩
  · rw [hk]; exact h.1
  · rw [hc]; exact h.2.1

/-- The stack, the continuations and the mode are kept. -/
theorem same (h : PendShape s) (hk : s'.k = s.k) (hc : s'.conts = s.conts)
    (hm : s'.mode = s.mode) : PendShape s' := by
  refine ⟨?_, ?_, fun e env f he => ?_⟩
  · rw [hk]; exact h.1
  · rw [hc]; exact h.2.1
  · rw [hk]; exact h.2.2 e env f (hm ▸ he)

/-- A step that replaces the frames `pop` above `base` by `push`, none holding a pending borrow,
over a `base` whose head holds none either (`head_of_pop`, `head_of_eval`), keeping the
continuations: no frame of the new stack holds one, whatever the mode. -/
theorem frames (h : PendShape s) {pop push base : List Frame} (hk : s.k = pop ++ base)
    (hk' : s'.k = push ++ base) (hpush : ∀ f ∈ push, ¬ PendRef f)
    (hb : ∀ f, base.head? = some f → ¬ PendRef f) (hc : s'.conts = s.conts) : PendShape s' := by
  have hall : ∀ f ∈ push ++ base, ¬ PendRef f := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hpush f hf
    cases base with
    | nil => cases hf
    | cons b bs =>
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hb f rfl
      · apply h.1 f
        rw [hk]
        cases pop with
        | nil => exact hf
        | cons a as => exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
  refine ⟨fun f hf => hall f (by rw [hk'] at hf; exact List.mem_of_mem_tail hf), ?_,
    fun e env f _ hf hp => absurd hp (hall f (by rw [hk'] at hf; exact List.mem_of_mem_head? hf))⟩
  rw [hc]; exact h.2.1

/-- The frame below a popped one holds no pending borrow. -/
theorem head_of_pop (h : PendShape s) {pop base : List Frame} (hk : s.k = pop ++ base)
    (hp : pop ≠ []) : ∀ f, base.head? = some f → ¬ PendRef f := by
  intro f hf
  apply h.1 f
  rw [hk]
  cases pop with
  | nil => exact absurd rfl hp
  | cons a as => exact List.mem_append_right _ (List.mem_of_mem_head? hf)

/-- A compound expression runs over no frame holding a pending borrow. -/
theorem head_of_eval (h : PendShape s) {e : Expr} {env : Env} (hm : s.mode = .eval e env)
    (he : W4.atomic e = false) : ∀ f, s.k.head? = some f → ¬ PendRef f :=
  fun f hf hp => by rw [h.2.2 e env f hm hf hp] at he; cases he

end PendShape

/-- Instance `i` exists and is no longer active (`finishWith`): no walk reaches its state again,
and no step activates it again (only `capArg` activates, an instance it just made). -/
def InstDead (s : State) (i : Nat) : Prop := ∃ inst, s.insts[i]? = some inst ∧ inst.active = false

/-- Field `f` of instance `i` is no `mut` field of its handler (no write is of it, `fieldMut`) and
is of a copy type (`finally` moves only non-copy fields out). -/
def FrozenField (s : State) (i : Nat) (f : String) : Prop :=
  ∃ inst h caps, s.insts[i]? = some inst ∧ inst.kind = .user h caps ∧ f ∉ h.mutFields ∧
    ∀ q ∈ h.fields, q.name = f → copyTy s.prog q.ty = true

/-- A parameter's referent on the proved fragments: a cell, or a payload of the enum in one
(`ExtR`), or, at a `raise` clause's entry, a field of handler state or a payload of one: of an
instance the unwind ended (an inner handler's `&self.f`, `InstDead`), or a field no write or move
is of (an op result's borrow of a `shared` instance's state, `FrozenField`). -/
def NaRoot (s : State) (l : Loc) : Prop :=
  (∃ c, l = .cell c ∨ ∃ x j, l = .payload (.cell c) x j) ∨
    ∃ i f, (l = .field i f ∨ ∃ x j, l = .payload (.field i f) x j) ∧
      (InstDead s i ∨ FrozenField s i f)

/-- `noalias` (core.md §8.24) on the proved fragments, where a marked parameter is an `&T` one
(`tyW4` has no `&mut` parameter): every live activation is `noalias readonly` and has recorded no
write of a location meeting its referent, so no access completes a hit (`Act.hitWith` needs a
write). The obligation it carries to each write and move (`naAccess _ _ true`) is that the place
written meets no live activation's referent; its referent is a cell, a payload of one, or handler
state no write or move is of (`NaRoot`). -/
def NaOK (s : State) : Prop :=
  ∀ a ∈ s.acts, a.readonly = true ∧ (∀ e ∈ a.seen, e.2.2 = false) ∧ NaRoot s a.loc

/-- Op `op` of instance `i` is run by a clause that does not suspend (no `cont` binder, so
`naEnter` watches its parameters): the `¬ SuspAt` that survives the instances growing. -/
def NoSusp (insts : List Inst) (i : Nat) (op : String) : Prop :=
  ∃ inst h caps cl, insts[i]? = some inst ∧ inst.kind = .user h caps ∧
    h.clauses.find? (·.op == op) = some cl ∧ kindS cl.kind = false

/-- A frame that ends the activation whose parameters are the cells `cs`: a function's exit, or a
continuation-less clause's. -/
def _root_.KW.Frame.Ends (s : State) (cs : List Nat) : Frame → Prop
  | .call cs' => cs' = cs
  | .clause i op cs' _ => cs' = cs ∧ NoSusp s.insts i op
  | _ => False

/-- Every activation exit frame of `fs` has parameter cells all newer than the cell activation
`a`'s referent is rooted at. -/
def CellsAboveA (a : Act) (fs : List Frame) : Prop :=
  ∀ r, a.loc.root = .cell r → CellsAbove r fs

/-- Every fresh continuation a clause frame of `fs` holds (`FreshAt`) has its exit frames' cells
all newer than activation `a`'s referent's root, and so, transitively, have the continuations its
frames hold: those frames were on the stack above `a` when it was captured, and go back above it
when it resumes. -/
inductive FreshAbove (s : State) (a : Act) : List Frame → Prop
  | mk {fs : List Frame} : (∀ g ∈ fs, ∀ F, FreshAt s g F → CellsAboveA a F) →
      (∀ g ∈ fs, ∀ F, FreshAt s g F → FreshAbove s a F) → FreshAbove s a fs

/-- Where activation `a`, whose parameter cells are `cs`, lies in the frames `k`: at the frame that
ends it, or at a suspending clause's frame whose binder holds a fresh continuation it lies in; every
activation exit frame from the top down to there has cells all newer than its referent's root
(those frames were entered after its referent was made), and so has every fresh continuation a
clause frame above it holds (`FreshAbove`). -/
inductive NaPos (s : State) (a : Act) (cs : List Nat) : List Frame → Prop
  | here {pre post : List Frame} {g : Frame} : g.Ends s cs → CellsAboveA a (pre ++ [g]) →
      FreshAbove s a pre → NaPos s a cs (pre ++ g :: post)
  | cont {pre post F : List Frame} {i c b : Nat} {op : String} {cs' : List Nat} {ex : Bool} :
      CellsAboveA a (pre ++ [.clause i op cs' ex]) → FreshAbove s a pre → SuspAt s.insts i op →
      cs'.getLast? = some b → HoldsCont s.cells b c → s.conts[c]? = some ⟨some F, i, .fresh⟩ →
      NaPos s a cs F → NaPos s a cs (pre ++ .clause i op cs' ex :: post)

/-- Every live activation lies on the stack (`NaPos`): with `KTy`'s pins (`PinWalk`), a cell its
referent is rooted at is below the watermark of the code running, so a write of that code's cells
meets none (`naBnd_meets_cell`); a continuation resumed above it has cells newer than its
referent's root (`FreshAbove`). -/
def NaBnd (s : State) : Prop := ∀ a ∈ s.acts, ∃ cs, a.cell ∈ cs ∧ NaPos s a cs s.k

/-- The configuration typing of W₂ and W₃ under certificate `C`; no frozen-referent hit is noted
(decision 6510: `FrozenOK` keeps every walk a live borrow makes calm), no `noalias` hit is noted
and no live activation recorded a write of its referent (`NaOK`), each lies on the stack
(`NaBnd`), and a frame holding a pending borrow operand is the stack's head (`PendShape`). -/
structure WfState (p : Program) (C : Cert) (s : State) : Prop where
  prog : s.prog = p
  checked : check₂ p C = true
  frag : Frag p
  config : Config p C s
  objects : ObjInv s
  scope : ScopeInv s
  frozen : s.frozen = none
  noalias : s.noalias = none
  acts : NaOK s
  nabnd : NaBnd s
  pend : PendShape s

end KW.Soundness
