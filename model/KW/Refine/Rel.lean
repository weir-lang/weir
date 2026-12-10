/-
The simulation relation between `KW.Check`'s state while it checks a code unit and the static
context `KW.W2.chk` checks the same code in (core.md §9, `check_refines_check₂`).

Weir's scopes, flattened innermost first (`binds`), correspond entry by entry to the W₂ context,
which may hold `self` entries weir keeps outside its scopes (`Corr`). A W₂ local is a weir
variable of the same type; ownership agrees exactly for must-destroy types and in the direction
weir → W₂ for the others (after a join weir may own less); a local a guard holds is owned in
weir; a local masked by a guard's view (`Ctx.view`) is unconstrained. Capability entries carry
weir's signature. Levels: every local sits above every capability (and `self`) bound outside
it, so W₂'s `abortFreeTo` covers no local that weir's level-based R-Edge skips. A weir variable of
borrow type may also stand for an immortal borrow (`ImmRef`: origins outside the unit, decision
1161), which owns nothing.
-/
module

public import KW.Refine.Monad
public import KW.W4
public import KW.Soundness.Reach

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- Weir's bindings, innermost first, as `Check.lookup` searches them. -/
def binds (c : Check.Ctx) : List (String × Binding) := c.scopes.flatMap List.reverse

def toSig (c : CapSig) : W2.Sig := ⟨c.effect, c.kinds⟩

/-- The types of the locals weir binds in W₂ or W₃ code: W₂'s, and a suspending clause's
continuation (`chkClause` declares its `cont k` at `CTy.cont (CTy.of op.ret) cl.kind`). -/
def tyL (t : Ty) : Prop :=
  W2.tyW2 t = true ∨ ∃ T kd, t = .cont T kd ∧ W4.retW4 T = true ∧ W2.kindS kd = true

theorem tyL_w2 {t : Ty} (h : tyL t) (hc : ∀ T kd, t ≠ .cont T kd) : W2.tyW2 t = true := by
  rcases h with h | ⟨T, kd, rfl, -⟩
  · exact h
  · exact absurd rfl (hc T kd)

/-- Weir local `id` is a variable of local type `t` (`tyL`: W₂'s, or a continuation's). -/
def LocOK (s : St) (id : Nat) (t : Ty) : Prop :=
  ∃ l, s.ctx.locals[id]? = some l ∧ l.kind = .var ∧ l.ty = CTy.of t ∧ tyL t

def lvlOf (s : St) (id : Nat) : Int := (s.ctx.locals.getD id default).level

/-- A guard consumes `id` if an abort crosses it (weir's `guarded`). -/
def Guarded (s : St) (id : Nat) : Prop := ∃ g ∈ s.ctx.guards, id ∈ g.consumed

/-- W₂ ownership `o` of a local of type `t` that weir owns `w` on this path. -/
def OwnRel (p : Program) (t : Ty) (o w : Bool) : Prop :=
  (w = true → o = true) ∧ (W2.md p t = true → o = true → w = true)

/-- A capability signature weir uses: it lists every op of its effect. -/
def CapOK (p : Program) (c : CapSig) : Prop :=
  ∀ od ∈ W2.effOps p c.effect, (c.kinds.lookup od.name).isSome = true

/-- W₂ sees a capability at `sg`, narrower than weir's `c`: the same effect, and every op `c` lists
at `c`'s kind or a stricter one (a handler pair's signatures under its handler's bounds, decision
334). -/
def SigLe (sg : W2.Sig) (c : CapSig) : Prop :=
  sg.effect = c.effect ∧
    (∀ op k, sg.kinds.lookup op = some k → ∃ kw, c.kinds.lookup op = some kw ∧ W2.kindLe kw k = true) ∧
    ∀ op kw, c.kinds.lookup op = some kw → ∃ k, sg.kinds.lookup op = some k

/-- What `Corr` asks of a capability entry. -/
def SigRel (p : Program) (sg : W2.Sig) (c : CapSig) : Prop := CapOK p c ∧ SigLe sg c

/-- A node outside the code unit: a function parameter's referent, a clause parameter's frame, or
dead (decision 1161). -/
def ImmNode : W2.Node → Prop
  | .ext | .frame | .stale => True
  | _ => False

/-- A borrow entry whose origins all satisfy `P` (a `match &mut` binder too, S2b: whether code may
read it whole is `Vis`'s, decision 3522). -/
def ImmRefP (P : W2.Node → Prop) (r : W2.RefE) : Prop := ∀ n ∈ r.os, P n

/-- A borrow entry whose origins are all outside the unit. -/
abbrev ImmRef (r : W2.RefE) : Prop := ImmRefP ImmNode r

/-- A node an S1 borrow may depend on: outside the code unit (`ImmNode`), or a local of the unit by
its level (`&x`, S1b), or that local's variant (a payload binder of `match &x`, S2), or the variant
of a borrow parameter's referent (a payload binder of `match &*o`, S3). -/
def LocNode : W2.Node → Prop
  | .ext | .frame | .stale | .loc _ | .variant _ none | .variantOut => True
  | _ => False

/-- Origins `os` name the storage at level `n`: the local (`&x`, S1b) or its variant (`match &x`'s
payload binders, S2). -/
def LvIn (n : Nat) (os : List W2.Node) : Prop := W2.Node.loc n ∈ os ∨ W2.Node.variant n none ∈ os

theorem LvIn.sub {n : Nat} {os os' : List W2.Node} (h : LvIn n os') (hs : ∀ o ∈ os', o ∈ os) :
    LvIn n os := h.imp (hs _) (hs _)

theorem LvIn.append {n : Nat} {a b : List W2.Node} : LvIn n (a ++ b) ↔ LvIn n a ∨ LvIn n b := by
  simp only [LvIn, List.mem_append]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

theorem ImmNode.locNode {n : W2.Node} (h : ImmNode n) : LocNode n := by
  cases n <;> simp_all [ImmNode, LocNode]

/-- A borrow entry `Corr` relates: its origins `LocNode`s, and no pending operand's (`held`,
`chkArgs`'s `""` entry), which check₂'s write `x = v` refuses (S1a). Whether an unmasked one may be
dead is `PhiRef`'s (S1b: relative to the block exemption); whether it is a `match &mut` binder is
`RefLocM`'s (S2b). -/
def RefOK (r : W2.RefE) : Prop := ImmRefP LocNode r ∧ r.held = false

/-- A node a borrow W₂ code may read depends on: a function parameter's referent or a clause
parameter's frame (immortal and alive). -/
def LiveNode : W2.Node → Prop
  | .ext | .frame => True
  | _ => False

theorem LiveNode.imm {n : W2.Node} (h : LiveNode n) : ImmNode n := by
  cases n <;> simp_all [LiveNode, ImmNode]

theorem RefOK.of_live {r : W2.RefE} (hh : r.held = false) (h : ∀ n ∈ r.os, LiveNode n) : RefOK r :=
  ⟨fun n hn => (h n hn).imm.locNode, hh⟩

/-- The mask bit a unit's start gives an entry: a dead borrow (a `raise` clause's borrow
parameter, whose frame is gone) is masked, so its code reads it not (decision 1162). -/
def staleBit : W2.Entry → Bool
  | .ref r => r.os.any fun n => decide (n = .stale)
  | _ => false

theorem RefOK.stale {r : W2.RefE} (h : ImmRef r) (hh : r.held = false) : RefOK r :=
  ⟨fun n hn => (h n hn).locNode, hh⟩

/-- An entry the start mask leaves unmasked has no dead origin. -/
theorem staleBit_false {r : W2.RefE} (hb : staleBit (.ref r) = false) : W2.Node.stale ∉ r.os := by
  simp only [staleBit, List.any_eq_false, decide_eq_true_eq] at hb; exact fun hs => hb _ hs rfl

/-- Only W₂ entries, borrows whose origins satisfy `P` (decision 1511: a function's code
borrows no `.frame`, a clause's no `.ext`), capability instances (decision 2483: an instance
no value borrows the state of behaves as a capability) and `self` of a handler with fields
(slice B: no value borrows its state; only `Ctx.reentryOk` reads it at a use). -/
def ImmCtxP (P : W2.Node → Prop) (Γ : W2.Ctx) : Prop :=
  ∀ e ∈ Γ, e.2.old = true ∨ (∃ r, e.2 = .ref r ∧ ImmRefP P r) ∨ (∃ i, e.2 = .inst i) ∨
    ∃ hn own, e.2 = .selfS hn own

/-- Only W₂ entries and immortal borrows. -/
abbrev ImmCtx (Γ : W2.Ctx) : Prop := ImmCtxP ImmNode Γ

/-- A unit's borrows of `o` (`.ext` for a function, `.frame` for a clause), or dead ones. -/
def SideNode (o n : W2.Node) : Prop := n = o ∨ n = .stale

/-- Weir local `id` is a variable of borrow type `t`. -/
def RefLocOK (s : St) (id : Nat) (t : Ty) : Prop :=
  ∃ l, s.ctx.locals[id]? = some l ∧ l.kind = .var ∧ l.ty = CTy.of t ∧
    W2.isRefTy t = true ∧ W4.tyW4 t = true

/-- A borrow local is an existing one (decision 2482). -/
theorem RefLocOK.lt {s : St} {id : Nat} {t : Ty} (h : RefLocOK s id t) : id < s.ctx.locals.size := by
  obtain ⟨l, hl, -⟩ := h; exact (Array.getElem?_eq_some_iff.mp hl).1

/-- Weir local `id` is the variable borrow entry `r` stands for: of `r`'s type, or, for a `match
&mut` binder (`mu`, S2b, decision 3522), weir's `&mut` of its pointee (`matchBinders`), a
fragment payload (`W2.payloadW2`: a scalar, so `*b = v` stores no borrow and drops nothing). -/
def RefLocM (s : St) (id : Nat) (r : W2.RefE) : Prop :=
  (r.mu = false → RefLocOK s id r.ty) ∧
    (r.mu = true → ∃ l u, s.ctx.locals[id]? = some l ∧ l.kind = .var ∧ r.ty = .ref u ∧
      l.ty = .refMut (CTy.of u) ∧ W4.tyW4 r.ty = true ∧ W2.payloadW2 u = true)

theorem RefLocM.ok {s : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) (hm : r.mu = false) :
    RefLocOK s id r.ty := h.1 hm

theorem RefLocM.of_ok {s : St} {id : Nat} {r : W2.RefE} (h : RefLocOK s id r.ty)
    (hm : r.mu = false) : RefLocM s id r :=
  ⟨fun _ => h, fun h' => by rw [hm] at h'; cases h'⟩

theorem RefLocM.lt {s : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) :
    id < s.ctx.locals.size := by
  cases hm : r.mu
  · exact (h.ok hm).lt
  · obtain ⟨l, -, hl, -⟩ := h.2 hm; exact (Array.getElem?_eq_some_iff.mp hl).1

/-- `RefLocM` reads only the locals. -/
theorem RefLocM.of_locals {s s' : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r)
    (hl : ∀ l, s.ctx.locals[id]? = some l → s'.ctx.locals[id]? = some l) : RefLocM s' id r := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨l, h1, h2⟩ := h.1 hm; exact ⟨l, hl l h1, h2⟩
  · obtain ⟨l, u, h1, h2⟩ := h.2 hm; exact ⟨l, u, hl l h1, h2⟩

/-- The local of a `RefLocM` entry: an existing variable, of the entry's type, or (a `mu` binder)
weir's `&mut` of its pointee. -/
theorem RefLocM.local {s : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) :
    ∃ l, s.ctx.locals[id]? = some l ∧ l.kind = .var ∧
      (l.ty = CTy.of r.ty ∨ ∃ u, r.ty = .ref u ∧ l.ty = .refMut (CTy.of u)) := by
  cases hm : r.mu
  · obtain ⟨l, h1, h2, h3, -⟩ := h.ok hm; exact ⟨l, h1, h2, .inl h3⟩
  · obtain ⟨l, u, h1, h2, h3, h4, -⟩ := h.2 hm; exact ⟨l, h1, h2, .inr ⟨u, h3, h4⟩⟩

theorem RefLocM.kind {s : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) :
    (s.ctx.locals.getD id default).kind = .var := by
  obtain ⟨l, hl, hk, -⟩ := h.local
  simp [Array.getD_eq_getD_getElem?, hl, hk]

theorem RefLocM.isRef {s : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) :
    W2.isRefTy r.ty = true ∧ W4.tyW4 r.ty = true := by
  cases hm : r.mu
  · obtain ⟨-, -, -, -, h1, h2⟩ := h.ok hm; exact ⟨h1, h2⟩
  · obtain ⟨-, u, -, -, h1, -, h2, -⟩ := h.2 hm; exact ⟨by rw [h1]; rfl, h2⟩

theorem SigLe.refl (c : CapSig) : SigLe (toSig c) c :=
  ⟨rfl, fun op k h => ⟨k, h, by cases k <;> decide⟩, fun op kw h => ⟨kw, h⟩⟩

/-- The level map ν of `Corr`'s alignment of weir bindings `bs` with the W₂ context `Γ` (S1b): the
weir local the entry at level `n` of `Γ` realises; none for `self` (no weir binding), a capability,
or a level `Γ` does not have. -/
def nuOf : List (String × Binding) → W2.Ctx → Nat → Option Nat
  | _, [], _ => none
  | bs, (y, _) :: Γ, n =>
    if y = "self" then (if n = Γ.length then none else nuOf bs Γ n)
    else match bs with
      | (_, .loc id) :: bs' => if n = Γ.length then some id else nuOf bs' Γ n
      | _ :: bs' => if n = Γ.length then none else nuOf bs' Γ n
      | [] => none

/-- ν names only levels the context has. -/
theorem nuOf_lt : ∀ {bs : List (String × Binding)} {Γ : W2.Ctx} {n j : Nat},
    nuOf bs Γ n = some j → n < Γ.length
  | _, [], _, _, h => by simp [nuOf] at h
  | bs, (y, _) :: Γ, n, j, h => by
    simp only [nuOf] at h
    simp only [List.length_cons]
    split at h
    · split at h
      · cases h
      · exact Nat.lt_succ_of_lt (nuOf_lt h)
    · split at h
      · split at h
        · omega
        · exact Nat.lt_succ_of_lt (nuOf_lt h)
      · split at h
        · cases h
        · exact Nat.lt_succ_of_lt (nuOf_lt h)
      · cases h

/-- Below the top, ν is the tail's. -/
theorem nuOf_cons_lt {bs : List (String × Binding)} {b : String × Binding} {y : String}
    {e : W2.Entry} {Γ : W2.Ctx} {n : Nat} (hy : y ≠ "self") (hn : n < Γ.length) :
    nuOf (b :: bs) ((y, e) :: Γ) n = nuOf bs Γ n := by
  rcases b with ⟨_, _ | _⟩ <;> simp [nuOf, hy, Nat.ne_of_lt hn]

/-- The top binding's level maps to its local. -/
theorem nuOf_top {bs : List (String × Binding)} {x : String} {id : Nat} {e : W2.Entry} {Γ : W2.Ctx}
    (hx : x ≠ "self") : nuOf ((x, .loc id) :: bs) ((x, e) :: Γ) Γ.length = some id := by
  simp [nuOf, hx]

/-- ν reads only the names of the context's entries. -/
theorem nuOf_names : ∀ {Γ Γ' : W2.Ctx} (bs : List (String × Binding)),
    Γ.map (·.1) = Γ'.map (·.1) → nuOf bs Γ = nuOf bs Γ'
  | [], [], _, _ => rfl
  | (y, a) :: Γ, (y', a') :: Γ', bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hl : Γ.length = Γ'.length := by simpa using congrArg List.length h
    funext n
    cases bs with
    | nil => simp only [nuOf, hl, nuOf_names [] h]
    | cons b bs => rcases b with ⟨_, _ | _⟩ <;> simp only [nuOf, hl, nuOf_names bs h, nuOf_names _ h]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- `CorrN.inst`'s reach premise across a context with the same names. -/
theorem instReach_names {bs : List (String × Binding)} {Γ Γ' : W2.Ctx} {r : List Nat}
    (hn : Γ'.map (·.1) = Γ.map (·.1)) (h : ∀ m ∈ r, m < Γ.length ∧ nuOf bs Γ m = none) :
    ∀ m ∈ r, m < Γ'.length ∧ nuOf bs Γ' m = none := fun m hm => by
  have hl : Γ'.length = Γ.length := by simpa using congrArg List.length hn
  rw [hl, nuOf_names bs hn]; exact h m hm

/-- Inside a suspending clause (S3): where a `.variantOut` origin may arise (`match &*o` of a
borrow parameter, in tail position only). -/
def OutK (s : St) : Prop := ∃ cl, s.ctx.clause = some cl ∧ W2.kindS cl.kind = true

/-- φ of a borrow local `id` on flow `f` (decision 2482; S1b): its `.frame` origin is weir's frame
node among `id`'s origins, an `.ext` one lies outside any clause, a `.loc n` one (or `.variant n
none`, S2) is the weir local `ν n` among `id`'s origins, an unmasked (`b = false`) dead one
(`.stale`) is exempt (`X`: a holder in the current `let` chain, or reaching one, that a chain `let`
pruned; `Ex`), and a `.variantOut` one lies in a suspending clause (S3). -/
def PhiRef (s : St) (f : Flow) (X : Nat → Prop) (ν : Nat → Option Nat) (id : Nat) (b : Bool)
    (os : List W2.Node) : Prop :=
  (W2.Node.frame ∈ os → ∃ fr, s.ctx.frame = some fr ∧ fr ∈ f.orig id) ∧
  (W2.Node.ext ∈ os → s.ctx.clause = none) ∧
  (∀ n, LvIn n os → ∃ j, ν n = some j ∧ j ∈ f.orig id) ∧
  (b = false → W2.Node.stale ∈ os → X id) ∧
  (W2.Node.variantOut ∈ os → OutK s)

/-- φ's frame and `.ext` clauses (decision 2482's `PhiRef`): all a borrow of immortal origins
(a parameter's, `[.ext]` or `[.frame]`) needs. -/
def PhiFr (s : St) (f : Flow) (id : Nat) (os : List W2.Node) : Prop :=
  (W2.Node.frame ∈ os → ∃ fr, s.ctx.frame = some fr ∧ fr ∈ f.orig id) ∧
  (W2.Node.ext ∈ os → s.ctx.clause = none)

/-- φ of immortal origins: `PhiFr`, no `.loc`, and dead only where masked. -/
theorem PhiFr.phiRef {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {os : List W2.Node} (h : PhiFr s f id os) (hl : ∀ n ∈ os, ImmNode n)
    (hb : b = false → W2.Node.stale ∉ os) : PhiRef s f X ν id b os :=
  ⟨h.1, h.2, fun n hn => hn.elim (fun hn => absurd (hl _ hn) (by simp [ImmNode]))
    (fun hn => absurd (hl _ hn) (by simp [ImmNode])),
    fun hb' hs => absurd hs (hb hb'), fun hm => absurd (hl _ hm) (by simp [ImmNode])⟩

/-- `f'` keeps the frame node in every existing local's origins on `f`, what `Corr` reads of it
(decision 2482). -/
def FrKeep (s : St) (f f' : Flow) : Prop :=
  ∀ fr id, s.ctx.frame = some fr → id < s.ctx.locals.size → fr ∈ f.orig id → fr ∈ f'.orig id

/-- Every flow keeps its own frame origins (decision 2482). -/
theorem FrKeep.refl (s : St) (f : Flow) : FrKeep s f f := fun _ _ _ _ h => h

/-- Frame-origin keeping composes (decision 2482). -/
theorem FrKeep.trans {s : St} {f f' f'' : Flow} (h1 : FrKeep s f f') (h2 : FrKeep s f' f'') :
    FrKeep s f f'' := fun fr id hf hid h => h2 fr id hf hid (h1 fr id hf hid h)

/-- `f'` keeps every existing local's origins on `f` (S1b: `Corr` reads the frame node's and the
locals' `.loc` origins name). A write `setOrig`s its local; a loan's renewal renames a loan, no
local `Corr` reads; both are transported by hand. -/
def OKeep (s : St) (f f' : Flow) : Prop :=
  ∀ id j, id < s.ctx.locals.size → j ∈ f.orig id → j ∈ f'.orig id

theorem OKeep.refl (s : St) (f : Flow) : OKeep s f f := fun _ _ _ h => h

theorem OKeep.trans {s : St} {f f' f'' : Flow} (h1 : OKeep s f f') (h2 : OKeep s f' f'') :
    OKeep s f f'' := fun id j hid h => h2 id j hid (h1 id j hid h)

theorem OKeep.frKeep {s : St} {f f' : Flow} (h : OKeep s f f') : FrKeep s f f' :=
  fun fr id _ hid ho => h id fr hid ho

/-- φ of a borrow local depends on the state only through its clause and frame node (decision
2482). -/
theorem PhiRef.of_ctx {s s' : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {os : List W2.Node} (h : PhiRef s f X ν id b os)
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame) : PhiRef s' f X ν id b os :=
  ⟨fun hm => by rw [hf]; exact h.1 hm, fun hm => by rw [hc]; exact h.2.1 hm, h.2.2.1, h.2.2.2.1,
    fun hm => by unfold OutK; rw [hc]; exact h.2.2.2.2 hm⟩

/-- φ of an existing borrow local survives a flow keeping its origins (decision 2482, S1b). -/
theorem PhiRef.keep {s : St} {f f' : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {os : List W2.Node} (h : PhiRef s f X ν id b os)
    (hid : id < s.ctx.locals.size) (hk : OKeep s f f') : PhiRef s f' X ν id b os :=
  ⟨fun hm => let ⟨fr, hf, ho⟩ := h.1 hm; ⟨fr, hf, hk id fr hid ho⟩, h.2.1,
    fun n hn => let ⟨j, hj, ho⟩ := h.2.2.1 n hn; ⟨j, hj, hk id j hid ho⟩, h.2.2.2⟩

/-- Fewer origins keep φ (decision 2482). -/
theorem PhiRef.sub {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat} {b : Bool}
    {os os' : List W2.Node} (h : PhiRef s f X ν id b os) (hs : ∀ n ∈ os', n ∈ os) :
    PhiRef s f X ν id b os' :=
  ⟨fun hm => h.1 (hs _ hm), fun hm => h.2.1 (hs _ hm), fun n hn => h.2.2.1 n (hn.sub hs),
    fun hb hm => h.2.2.2.1 hb (hs _ hm), fun hm => h.2.2.2.2 (hs _ hm)⟩

/-- φ under a wider exemption. -/
theorem PhiRef.mono {s : St} {f : Flow} {X X' : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {os : List W2.Node} (h : PhiRef s f X ν id b os) (hx : ∀ i, X i → X' i) :
    PhiRef s f X' ν id b os :=
  ⟨h.1, h.2.1, h.2.2.1, fun hb hm => hx _ (h.2.2.2.1 hb hm), h.2.2.2.2⟩

/-- A killed borrow (`[.stale]`) has φ where it is masked or exempt (decision 2482, S1b). -/
theorem PhiRef.kill {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} (r : W2.RefE) (hx : b = false → X id) : PhiRef s f X ν id b r.kill.os :=
  ⟨fun h => by simp [W2.RefE.kill] at h, fun h => by simp [W2.RefE.kill] at h,
    fun n h => by simp [LvIn, W2.RefE.kill] at h, fun hb _ => hx hb,
    fun h => by simp [W2.RefE.kill] at h⟩

/-- Weir's `finally` field local `id` realises field `x` of handler `hn`, which check₂'s `.selfS`
entry owns as `b` (slice B): a `.selfField` local of the field's non-copy type (`chkFinally` makes
one per non-copy field, as `W2.selfE` lists them) that needs no destruction (slice B-a,
`DeclW3.fieldsMd`), owned as `OwnRel` relates a local's ownership. -/
def FieldLoc (p : Program) (s : St) (f : Flow) (hn x : String) (b : Bool) (id : Nat) : Prop :=
  ∃ t l, W2.fieldTy p hn x = some t ∧ W2.copyTy p t = false ∧ W2.md p t = false ∧
    s.ctx.locals[id]? = some l ∧ l.kind = .selfField ∧ l.ty = CTy.of t ∧ OwnRel p t b (f.get id)

/-- check₂'s field ownership list `fs` against weir's field locals `ws`, entry by entry
(`FieldLoc`). -/
def FieldsRel (p : Program) (s : St) (f : Flow) (hn : String) :
    List (String × Bool) → List (String × Nat) → Prop
  | [], [] => True
  | a :: fs, w :: ws => a.1 = w.1 ∧ FieldLoc p s f hn a.1 a.2 w.2 ∧ FieldsRel p s f hn fs ws
  | _, _ => False

/-- What weir's unit records of `self` beside check₂'s ownership `own` (slice B): in a clause
(`none`) no field local (weir's `takeSelfField` reports a move); in `finally` (`some fs`) a field
local per entry of `fs`, in order (`FieldsRel`), the fields its clauses name (`reentry`), and `fs`
names every non-copy field of the handler once (what `selfE` builds; `setField` keeps the names). -/
def SelfOwn (p : Program) (s : St) (f : Flow) (hn : String) :
    Option (List (String × Bool)) → Prop
  | none => s.ctx.selfFields = none
  | some fs => ∃ ws, s.ctx.selfFields = some ws ∧
      s.ctx.reentry = (((findHandler p hn).map fun h =>
        h.clauses.flatMap fun cl => Check.selfFieldsOf cl.body).getD []) ∧
      FieldsRel p s f hn fs ws ∧ (fs.map (·.1)).Nodup ∧
      ∀ x t, W2.fieldTy p hn x = some t → W2.copyTy p t = false → x ∈ fs.map (·.1)

/-- Weir's handler-local unit realises check₂'s `self` of handler `hn` with fields (`.selfS hn own`,
slice B): weir reads `self.f` through the clause context's fields (`placeTy`: no `selfTy`, the
handler's fields), and owns them as `SelfOwn` says. -/
def SelfRel (p : Program) (s : St) (f : Flow) (hn : String) (own : Option (List (String × Bool))) :
    Prop :=
  s.ctx.selfTy = none ∧
    (∃ h cl, findHandler p hn = some h ∧ s.ctx.clause = some cl ∧ cl.fields = h.fields) ∧
    SelfOwn p s f hn own

/-- Weir's `reentryCheck` passes on flow `f`: `finally` still owns every field its clauses name
(slice B; `pointCheck` runs it where the point enters the own instance). -/
def ReentryQuiet (s : St) (f : Flow) : Prop :=
  ∀ x ∈ s.ctx.reentry, ∀ id, (s.ctx.selfFields.getD []).lookup x = some id → f.get id = true

/-- Level `k` of `Γ` is a `finally`'s `self` (an `.selfS` entry owning its fields). -/
def SelfFinAt (Γ : W2.Ctx) (k : Nat) : Prop := ∃ hn fs, W2.Ctx.ent Γ k = some (.selfS hn (some fs))

/-- The name of `Γ`'s entry at level `n` (`Ctx.ent`'s order). -/
def nameAt (Γ : W2.Ctx) (n : Nat) : Option String := (Γ.reverse[n]?).map (·.1)

/-- An instance that reaches `self`'s level enters weir's own capability (slice B): in `finally`
the own capability reaches `self` and every instance supplied it (`withEntry`'s reach), and weir's
counterpart lists the own uid among what it enters (`CapInfo.entered`, `instReach`); so a use
check₂'s `reentryOk` tests is a point weir's `reentryCheck` runs at (`reentry_sim`). -/
def InstOwn (s : St) (Γ : W2.Ctx) (ci : CapInfo) (i : W2.InstE) : Prop :=
  ∀ m ∈ i.reach.getD [], nameAt Γ m = some "self" → ∃ u, s.ctx.ownCap = some u ∧ u ∈ ci.entered

/-- `nameAt` reads only the names of the context's entries. -/
theorem nameAt_of_names {Γ Δ : W2.Ctx} (h : Γ.map Prod.fst = Δ.map Prod.fst) (n : Nat) :
    nameAt Γ n = nameAt Δ n := by
  have := congrArg (fun l : List String => l.reverse[n]?) h
  simp only [← List.map_reverse, List.getElem?_map] at this
  exact this

/-- `InstOwn` reads only the names of the context's entries. -/
theorem InstOwn.names {s : St} {Γ Γ' : W2.Ctx} {ci : CapInfo} {i : W2.InstE} (h : InstOwn s Γ ci i)
    (hn : Γ'.map (·.1) = Γ.map (·.1)) : InstOwn s Γ' ci i := fun m hm hs =>
  h m hm (by rw [← nameAt_of_names hn m]; exact hs)

/-- What `SelfRel` and `InstOwn` read of a unit's context beside its locals and clause (slice B):
fixed while the unit's code runs (`chkFinally`, `enterHandlerLocal` set them; nested units
restore them). -/
def HdrEq (c c' : Check.Ctx) : Prop :=
  c'.selfTy = c.selfTy ∧ c'.selfFields = c.selfFields ∧ c'.reentry = c.reentry ∧ c'.ownCap = c.ownCap

theorem HdrEq.refl (c : Check.Ctx) : HdrEq c c := ⟨rfl, rfl, rfl, rfl⟩

theorem HdrEq.trans {a b c : Check.Ctx} (h1 : HdrEq a b) (h2 : HdrEq b c) : HdrEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem HdrEq.symm {a b : Check.Ctx} (h : HdrEq a b) : HdrEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem InstOwn.of_ctx {s s' : St} {Γ : W2.Ctx} {ci : CapInfo} {i : W2.InstE} (h : InstOwn s Γ ci i)
    (hh : HdrEq s.ctx s'.ctx) : InstOwn s' Γ ci i := fun m hm hs => by
  rw [hh.2.2.2]; exact h m hm hs

/-- A flow change that keeps the ownership of every `.selfField` local (slice B): every step but a
`finally`'s move of `self.f` and a join. -/
def FieldOwnKeep (s : St) (f f' : Flow) : Prop :=
  ∀ (id : Nat) (l : Check.Local), s.ctx.locals[id]? = some l → l.kind = .selfField →
    f'.get id = f.get id

theorem FieldsRel.keep {p : Program} {s s' : St} {f f' : Flow} {hn : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s f hn fs ws →
    (∀ (id : Nat) (l : Check.Local), s.ctx.locals[id]? = some l → s'.ctx.locals[id]? = some l) →
    FieldOwnKeep s f f' → FieldsRel p s' f' hn fs ws
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, ⟨t, l, h2, h3, hm, h4, h5, h6, h7⟩, h8⟩, hl, hf =>
    ⟨h1, ⟨t, l, h2, h3, hm, hl _ _ h4, h5, h6, by rw [hf _ _ h4 h5]; exact h7⟩, FieldsRel.keep h8 hl hf⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- `SelfRel` reads the unit header (`selfTy`, `clause`, `selfFields`, `reentry`), the field
locals and their ownership only. -/
theorem SelfRel.keep {p : Program} {s s' : St} {f f' : Flow} {hn : String}
    {own : Option (List (String × Bool))} (h : SelfRel p s f hn own)
    (hty : s'.ctx.selfTy = s.ctx.selfTy) (hcl : s'.ctx.clause = s.ctx.clause)
    (hsf : s'.ctx.selfFields = s.ctx.selfFields) (hre : s'.ctx.reentry = s.ctx.reentry)
    (hloc : ∀ (id : Nat) (l : Check.Local), s.ctx.locals[id]? = some l → s'.ctx.locals[id]? = some l)
    (hown : FieldOwnKeep s f f') : SelfRel p s' f' hn own := by
  obtain ⟨h1, ⟨hd, cl, h2, h3, h4⟩, h5⟩ := h
  refine ⟨hty ▸ h1, ⟨hd, cl, h2, hcl ▸ h3, h4⟩, ?_⟩
  cases own with
  | none => exact (show s'.ctx.selfFields = none by rw [hsf]; exact h5)
  | some fs =>
    obtain ⟨ws, hw, hr, hf, hnd, hcm⟩ := h5
    exact ⟨ws, hsf ▸ hw, hre ▸ hr, FieldsRel.keep hf hloc hown, hnd, hcm⟩

/-- `SelfRel` across a flow keeping the field locals' ownership. -/
theorem SelfRel.flow {p : Program} {s : St} {f f' : Flow} {hn : String}
    {own : Option (List (String × Bool))} (h : SelfRel p s f hn own) (hown : FieldOwnKeep s f f') :
    SelfRel p s f' hn own :=
  SelfRel.keep h rfl rfl rfl rfl (fun _ _ h => h) hown

/-- Every handler field is of a type that needs no destruction (`DeclW3.fieldsMd`, slice B-a). -/
def NoMdFields (p : Program) : Prop := ∀ h ∈ p.handlers, ∀ f ∈ h.fields, W2.md p f.ty = false

theorem fieldTy_md {p : Program} (hmd : NoMdFields p) {hn x : String} {t : Ty}
    (h : W2.fieldTy p hn x = some t) : W2.md p t = false := by
  simp only [W2.fieldTy, findHandler, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨hd, hhd, q, hq, rfl⟩ := h
  exact hmd hd (List.mem_of_find?_eq_some hhd) q (List.mem_of_find?_eq_some hq)

/-- `FieldsRel` on a flow owning less: a field local needs no destruction (`FieldLoc`), so
`OwnRel` asks only that a field local owned is owned by check₂. -/
theorem FieldsRel.lose {p : Program} {s : St} {F F' : Flow} {hn : String}
    (h1 : ∀ id, F'.get id = true → F.get id = true) :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s F hn fs ws →
      FieldsRel p s F' hn fs ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨e, ⟨t, l, ht, hc, hm, hl, hk, hty, ho⟩, hr⟩ =>
    ⟨e, ⟨t, l, ht, hc, hm, hl, hk, hty, fun hw => ho.1 (h1 _ hw),
      fun hm' _ => by rw [hm] at hm'; cases hm'⟩, FieldsRel.lose h1 hr⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- `SelfRel` on a flow owning less (an abort's path, `UnwFlow`). -/
theorem SelfRel.lose {p : Program} {s : St} {F F' : Flow} {hn : String}
    {own : Option (List (String × Bool))}
    (h1 : ∀ id, F'.get id = true → F.get id = true) (h : SelfRel p s F hn own) :
    SelfRel p s F' hn own := by
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨ha, hb, ?_⟩
  cases own with
  | none => exact hc
  | some fs =>
    obtain ⟨ws, h1', h2', h3', h4', h5'⟩ := hc
    exact ⟨ws, h1', h2', FieldsRel.lose h1 h3', h4', h5'⟩

/-- `CorrN p s f G X ν cm bs Γ mk`: weir bindings `bs` (with locals' ownership read in `f`, guarded
locals `G`) realise the W₂ context `Γ`; `mk` marks the entries a guard's view masked; `cm` bounds
the levels of the capabilities and `self` in `Γ`, below every local inner to them. A weir variable
of borrow type realises a borrow (`ref`, any mask bit: a guard's view disowns it to a dead one)
whose origins are weir's (`PhiRef`, decision 2482) through the level map `ν` of the whole
alignment, and an unmasked dead one is exempt (`X`). `ν` and `X` are parameters: a borrow of one
`let` chain may hold a later `let` of it, above its own level (S1b). `Corr` fixes them to the
alignment's `nuOf` and no exemption. -/
inductive CorrN (p : Program) (s : St) (f : Flow) (G X : Nat → Prop) (ν : Nat → Option Nat) :
    Int → List (String × Binding) → W2.Ctx → List Bool → Prop
  | nil (cm : Int) : CorrN p s f G X ν cm [] [] []
  | loc {cm : Int} {x : String} {id : Nat} {t : Ty} {o : Bool} {bs Γ mk} :
      LocOK s id t → cm < lvlOf s id → OwnRel p t o (f.get id) → ¬ G id →
      (W2.copyTy p t = true → o = true) → CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm ((x, .loc id) :: bs) ((x, .loc t o) :: Γ) (false :: mk)
  | masked {cm : Int} {x : String} {id : Nat} {t : Ty} {bs Γ mk} :
      LocOK s id t → cm < lvlOf s id → CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm ((x, .loc id) :: bs) ((x, .loc t false) :: Γ) (true :: mk)
  | held {cm : Int} {x : String} {id : Nat} {t : Ty} {bs Γ mk} :
      LocOK s id t → cm < lvlOf s id → (W2.md p t = true → f.get id = true) →
      CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm ((x, .loc id) :: bs) ((x, .held t) :: Γ) (false :: mk)
  | cap {cm cm' : Int} {x : String} {ci : CapInfo} {sg : W2.Sig} {bs Γ mk} :
      cm ≤ cm' → ci.level ≤ cm' → SigRel p sg ci.sig → CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm' ((x, .cap ci) :: bs) ((x, .cap sg) :: Γ) (false :: mk)
  /-- A capability weir binds, which check₂ binds as an instance in a program with handler state
  (decision 2483): nothing reads the instance's state while no value borrows it, so only its
  signature is related; what it reaches is below it (`Ctx.InstBnd`) and no weir local's level
  (S2: a use entering it meets no local's variant). -/
  | inst {cm cm' : Int} {x : String} {ci : CapInfo} {i : W2.InstE} {bs Γ mk} :
      cm ≤ cm' → ci.level ≤ cm' → SigRel p i.sig ci.sig → W2.stateful p = true →
      (∀ m ∈ i.reach.getD [], m < Γ.length ∧ nuOf bs Γ m = none) →
      InstOwn s Γ ci i → CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm' ((x, .cap ci) :: bs) ((x, .inst i) :: Γ) (false :: mk)
  | self {cm cm' : Int} {bs Γ mk} :
      cm ≤ cm' → (∀ cl, s.ctx.clause = some cl → cl.base - 1 ≤ cm') →
      CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm' bs (("self", .other) :: Γ) (false :: mk)
  /-- `self` of a handler with fields (slice B): weir binds no name for it; its unit's field
  locals and clause context realise check₂'s `.selfS` entry (`SelfRel`). -/
  | selfS {cm cm' : Int} {hn : String} {own : Option (List (String × Bool))} {bs Γ mk} :
      cm ≤ cm' → (∀ cl, s.ctx.clause = some cl → cl.base - 1 ≤ cm') → SelfRel p s f hn own →
      CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm' bs (("self", .selfS hn own) :: Γ) (false :: mk)
  | ref {cm : Int} {x : String} {id : Nat} {r : W2.RefE} {b : Bool} {bs Γ mk} :
      RefLocM s id r → cm < lvlOf s id → RefOK r → PhiRef s f X ν id b r.os →
      CorrN p s f G X ν cm bs Γ mk →
      CorrN p s f G X ν cm ((x, .loc id) :: bs) ((x, .ref r) :: Γ) (b :: mk)

/-- Weir's `isDead` on flow `f` (`Check.lean`, `isDead`): an unowned node, or an unowned value of a
type that is not copy. -/
def DeadF (p : Program) (s : St) (f : Flow) (o : Nat) : Bool :=
  !f.get o && ((s.ctx.locals.getD o default).kind.isNode ||
    !Check.isCopy p (s.ctx.locals.getD o default).ty)

/-- The local ids weir's bindings name. -/
def locIds : List (String × Binding) → List Nat
  | [] => []
  | (_, .loc id) :: bs => id :: locIds bs
  | (_, .cap _) :: bs => locIds bs

/-- The dead-holder exemption (G2 (c)): an origin of local `id` on flow `f` is a dead (`DeadF`)
unbound variable local other than `id`, so every read of `id` reports (`checkDeps`'s `valueDeps`,
which reads the reach of the origins). Such a holder may stand for a borrow `check₂` killed: a
`with`'s join prunes the abort records' holders of the body's locals, which weir's `unwind` left
unowned (S1b restriction 3's rest). An unbound variable is never renamed (only loans, variant nodes
and the written local are) nor re-owned (only bound or fresh locals are), so the holder keeps it. -/
def DeadH (p : Program) (s : St) (f : Flow) (id : Nat) : Prop :=
  ∃ j ∈ f.orig id, j ≠ id ∧ j < s.ctx.locals.size ∧ j ∉ locIds (binds s.ctx) ∧
    (s.ctx.locals.getD j default).kind = .var ∧ DeadF p s f j = true

/-- The relation every statement reads: ν the alignment's own, dead holders exempt (`DeadH`). -/
abbrev Corr (p : Program) (s : St) (f : Flow) (G : Nat → Prop) (cm : Int)
    (bs : List (String × Binding)) (Γ : W2.Ctx) (mk : List Bool) : Prop :=
  CorrN p s f G (DeadH p s f) (nuOf bs Γ) cm bs Γ mk

/-- `Corr` whose unmasked dead borrows may also be exempt by `X` (the block exemption of a chain
`let`'s end, S1b). -/
abbrev CorrX (p : Program) (s : St) (f : Flow) (G X : Nat → Prop) (cm : Int)
    (bs : List (String × Binding)) (Γ : W2.Ctx) (mk : List Bool) : Prop :=
  CorrN p s f G (fun i => X i ∨ DeadH p s f i) (nuOf bs Γ) cm bs Γ mk

/-! ### Weir's reach is closed under origins -/

/-- The origin lengths of the locals `seen` has not expanded (from index `k` of `L`): the work
`Flow.reach.go` may still queue. -/
def reachRem (seen : List Nat) : List (List Nat) → Nat → Nat
  | [], _ => 0
  | o :: L, k => (if k ∈ seen then 0 else o.length) + reachRem seen L (k + 1)

theorem reachRem_nil_foldl : ∀ (L : List (List Nat)) (k a : Nat),
    L.foldl (fun n o => n + o.length) a = a + reachRem [] L k
  | [], _, a => by simp [reachRem]
  | o :: L, k, a => by
    simp only [List.foldl_cons, reachRem, List.not_mem_nil, ite_false]
    rw [reachRem_nil_foldl L (k + 1)]; omega

theorem reachRem_add {seen : List Nat} {x : Nat} (hx : x ∉ seen) : ∀ (L : List (List Nat)) (k : Nat),
    reachRem seen L k = reachRem (seen ++ [x]) L k + (if k ≤ x then ((L[x - k]?).getD []).length else 0)
  | [], k => by simp [reachRem]
  | o :: L, k => by
    have ih := reachRem_add hx L (k + 1)
    simp only [reachRem]
    by_cases hk : x = k
    · subst hk
      have : ¬ (x + 1 ≤ x) := by omega
      simp only [hx, ite_false, List.mem_append, List.mem_singleton, or_true, ite_true, Nat.le_refl,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, this] at ih ⊢
      omega
    · have hk' : (k ∈ seen ++ [x]) ↔ k ∈ seen := by
        simp only [List.mem_append, List.mem_singleton]; exact ⟨fun h => h.elim id fun h => absurd h.symm hk, .inl⟩
      by_cases hks : k ∈ seen
      · simp only [hks, hk'.2 hks, ite_true]
        rw [ih]
        by_cases hle : k ≤ x
        · have h1 : k + 1 ≤ x := by omega
          have h2 : x - k = (x - (k + 1)) + 1 := by omega
          simp only [h1, hle, ite_true, h2, List.getElem?_cons_succ]; omega
        · have h1 : ¬ k + 1 ≤ x := by omega
          simp only [h1, hle, ite_false]; omega
      · have : k ∉ seen ++ [x] := fun h => hks (hk'.1 h)
        simp only [hks, this, ite_false]
        rw [ih]
        by_cases hle : k ≤ x
        · have h1 : k + 1 ≤ x := by omega
          have h2 : x - k = (x - (k + 1)) + 1 := by omega
          simp only [h1, hle, ite_true, h2, List.getElem?_cons_succ]; omega
        · have h1 : ¬ k + 1 ≤ x := by omega
          simp only [h1, hle, ite_false]; omega

theorem flow_orig_toList (f : Flow) (x : Nat) : f.orig x = (f.origins.toList[x]?).getD [] := by
  simp [Check.Flow.orig, Array.getD_eq_getD_getElem?]

theorem reach_go_spec (f : Flow) : ∀ (n : Nat) (work seen : List Nat),
    work.length + reachRem seen f.origins.toList 0 ≤ n →
    (∀ x ∈ seen, x ∈ Check.Flow.reach.go f n work seen) ∧
    (∀ x ∈ work, x ∈ Check.Flow.reach.go f n work seen) ∧
    ((∀ x ∈ seen, ∀ y ∈ f.orig x, y ∈ seen ∨ y ∈ work) →
      ∀ x ∈ Check.Flow.reach.go f n work seen, ∀ y ∈ f.orig x, y ∈ Check.Flow.reach.go f n work seen)
  | 0, work, seen, hn => by
    have : work = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [Check.Flow.reach.go]
    exact ⟨fun _ h => h, fun _ h => (nomatch h),
      fun hc x hx y hy => (hc x hx y hy).elim id fun h => (nomatch h)⟩
  | _ + 1, [], seen, _ => by
    simp only [Check.Flow.reach.go]
    exact ⟨fun _ h => h, fun _ h => (nomatch h),
      fun hc x hx y hy => (hc x hx y hy).elim id fun h => (nomatch h)⟩
  | n + 1, o :: work, seen, hn => by
    unfold Check.Flow.reach.go
    split
    · rename_i hc
      have ho : o ∈ seen := List.contains_iff_mem.mp hc
      obtain ⟨h1, h2, h3⟩ := reach_go_spec f n work seen (by simp at hn; omega)
      refine ⟨h1, fun x hx => ?_, fun hcl => h3 fun x hx y hy => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h1 _ ho
        · exact h2 _ hx
      · rcases hcl x hx y hy with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl ho
          · exact .inr h
    · rename_i hc
      have ho : o ∉ seen := fun h => hc (List.contains_iff_mem.mpr h)
      have hr := reachRem_add ho f.origins.toList 0
      simp only [Nat.zero_le, ite_true, Nat.sub_zero, ← flow_orig_toList] at hr
      obtain ⟨h1, h2, h3⟩ := reach_go_spec f n (work ++ f.orig o) (seen ++ [o])
        (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)
      refine ⟨fun x hx => h1 x (List.mem_append_left _ hx), fun x hx => ?_, fun hcl => h3 fun x hx y hy => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h1 _ (List.mem_append_right _ (List.mem_singleton_self _))
        · exact h2 _ (List.mem_append_left _ hx)
      · rcases List.mem_append.mp hx with hx | hx
        · rcases hcl x hx y hy with h | h
          · exact .inl (List.mem_append_left _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
            · exact .inr (List.mem_append_left _ h)
        · rw [List.mem_singleton] at hx; subst hx
          exact .inr (List.mem_append_right _ hy)

theorem reach_spec (f : Flow) (os : List Nat) :
    (∀ x ∈ os, x ∈ f.reach os) ∧ ∀ x ∈ f.reach os, ∀ y ∈ f.orig x, y ∈ f.reach os := by
  have hf : os.length + reachRem [] f.origins.toList 0 ≤
      os.length + f.origins.foldl (fun n o => n + o.length) 0 := by
    rw [← Array.foldl_toList, reachRem_nil_foldl _ 0]; omega
  obtain ⟨-, h2, h3⟩ := reach_go_spec f _ os [] hf
  exact ⟨h2, h3 fun _ h => by cases h⟩

/-- What `Flow.reach` starts from it reaches. -/
theorem Flow.reach_start {f : Flow} {os : List Nat} {x : Nat} (h : x ∈ os) : x ∈ f.reach os :=
  (reach_spec f os).1 x h

/-- Weir's reach is closed under origins (S1b). -/
theorem Flow.reach_closed {f : Flow} {os : List Nat} {x y : Nat} (hx : x ∈ f.reach os)
    (hy : y ∈ f.orig x) : y ∈ f.reach os :=
  (reach_spec f os).2 x hx y hy

theorem getD_setAt {α} (a : Array α) (i : Nat) (v d : α) (j : Nat) :
    (Check.setAt a i v d).getD j d = if j = i then v else a.getD j d := by
  unfold Check.setAt
  split
  · rename_i hi
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [Ne.symm hj, hj]
  · rename_i hi
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_append,
      Array.size_append, Array.size_replicate]
    by_cases hj : j = i
    · subst hj; simp; rw [ite_eq_left (by omega)]; rfl
    · simp only [hj, ite_false]
      split
      · rename_i h1; omega
      · split
        · rfl
        · rename_i h2 h3
          rw [Array.getElem?_replicate]
          split
          · simp [Array.getElem?_eq_none (by omega : a.size ≤ j)]
          · simp [Array.getElem?_eq_none (by omega : a.size ≤ j)]

theorem Flow.get_set (f : Flow) (i : Nat) (b : Bool) (j : Nat) :
    (f.set i b).get j = if j = i then b else f.get j := getD_setAt _ _ _ _ _

/-- `SelfRel.lose` across unowning one local. -/
theorem SelfRel.unset {p : Program} {s : St} {f : Flow} {hn : String}
    {own : Option (List (String × Bool))} (id : Nat) (h : SelfRel p s f hn own) :
    SelfRel p s (f.set id false) hn own :=
  h.lose fun j hj => by
    rw [Flow.get_set] at hj
    split at hj
    · cases hj
    · exact hj

/-- Setting the ownership of a variable keeps every field local's. -/
theorem FieldOwnKeep.set_var {s : St} {f : Flow} {id : Nat} {b : Bool} {l : Check.Local}
    (hl : s.ctx.locals[id]? = some l) (hk : l.kind = .var) : FieldOwnKeep s f (f.set id b) :=
  fun j l' hj hk' => by
    rw [Flow.get_set, ite_eq_right]
    intro e; subst e; rw [hl] at hj; cases hj; rw [hk] at hk'; cases hk'

/-- A flow agreeing on every existing local keeps every field local's. -/
theorem FieldOwnKeep.of_lt {s : St} {f f' : Flow} (h : ∀ id < s.ctx.locals.size, f'.get id = f.get id) :
    FieldOwnKeep s f f' := fun id _ hl _ => h id (Array.getElem?_eq_some_iff.mp hl).1

/-- What `Flow.reach` returns is reached from `os` through origins (G2 (c): `DeadH.keep`). -/
inductive ReachP (f : Flow) (os : List Nat) : Nat → Prop
  | start {x : Nat} : x ∈ os → ReachP f os x
  | step {x y : Nat} : ReachP f os y → x ∈ f.orig y → ReachP f os x

theorem ReachP.mono {f : Flow} {os os' : List Nat} (hs : ∀ x ∈ os, x ∈ os') {x : Nat}
    (h : ReachP f os x) : ReachP f os' x := by
  induction h with
  | start h => exact .start (hs _ h)
  | step _ hy ih => exact .step ih hy

theorem reach_go_sound (f : Flow) : ∀ (n : Nat) (work seen : List Nat) (x : Nat),
    x ∈ Check.Flow.reach.go f n work seen → x ∈ seen ∨ ReachP f work x
  | 0, _, _, _, h => by simp only [Check.Flow.reach.go] at h; exact .inl h
  | _ + 1, [], _, _, h => by simp only [Check.Flow.reach.go] at h; exact .inl h
  | n + 1, o :: work, seen, x, h => by
    unfold Check.Flow.reach.go at h
    split at h
    · rcases reach_go_sound f n work seen x h with h | h
      · exact .inl h
      · exact .inr (h.mono fun _ hy => List.mem_cons_of_mem _ hy)
    · rcases reach_go_sound f n _ _ x h with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact .inl h'
        · rw [List.mem_singleton] at h'; subst h'; exact .inr (.start List.mem_cons_self)
      · refine .inr ?_
        clear h
        induction h' with
        | start hm =>
          rcases List.mem_append.mp hm with hm | hm
          · exact .start (List.mem_cons_of_mem _ hm)
          · exact .step (.start List.mem_cons_self) hm
        | step _ hy ih => exact .step ih hy

theorem Flow.reach_sound {f : Flow} {os : List Nat} {x : Nat} (h : x ∈ f.reach os) :
    ReachP f os x :=
  (reach_go_sound f _ os [] x h).resolve_left (by simp)

/-- Reach is monotone in the origins and the start (G2 (c)). -/
theorem Flow.reach_mono {f f' : Flow} {os os' : List Nat} (ho : ∀ k, ∀ j ∈ f.orig k, j ∈ f'.orig k)
    (hs : ∀ x ∈ os, x ∈ os') {x : Nat} (h : x ∈ f.reach os) : x ∈ f'.reach os' := by
  have hr := Flow.reach_sound h
  clear h
  induction hr with
  | start hm => exact Flow.reach_start (hs _ hm)
  | step _ hy ih => exact Flow.reach_closed ih (ho _ _ hy)

/-- What a reached local's origins reach is reached (G2 (c)). -/
theorem Flow.reach_sub {f : Flow} {os : List Nat} {k x : Nat} (hk : k ∈ f.reach os)
    (hx : x ∈ f.reach (f.orig k)) : x ∈ f.reach os := by
  have hr := Flow.reach_sound hx
  clear hx
  induction hr with
  | start hm => exact Flow.reach_closed hk hm
  | step _ hy ih => exact Flow.reach_closed ih hy

/-- A dead unbound variable origin makes a dead holder (G2 (c)). -/
theorem DeadH.of_orig {p : Program} {s : St} {f : Flow} {id j : Nat} (hj : j ∈ f.orig id)
    (hne : j ≠ id) (hlt : j < s.ctx.locals.size) (hub : j ∉ locIds (binds s.ctx))
    (hv : (s.ctx.locals.getD j default).kind = .var) (hd : DeadF p s f j = true) :
    DeadH p s f id :=
  ⟨j, hj, hne, hlt, hub, hv, hd⟩

/-- A flow keeping the origins of `id` and of every local and owning no local `f` does not keeps
it dead (G2 (c)). -/
theorem DeadH.keep {p : Program} {s : St} {f f' : Flow} {id : Nat} (h : DeadH p s f id)
    (ho : ∀ k, (k = id ∨ k < s.ctx.locals.size) → ∀ j ∈ f.orig k, j ∈ f'.orig k)
    (hown : ∀ j < s.ctx.locals.size, f.get j = false → f'.get j = false) :
    DeadH p s f' id := by
  obtain ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  refine ⟨j, ho id (.inl rfl) j hj, hne, hlt, hub, hv, ?_⟩
  unfold DeadF at hd ⊢
  have := hown j hlt
  cases hg : f.get j <;> simp_all

/-- Unowning keeps a dead holder dead (G2 (c)). -/
theorem DeadH.set_false {p : Program} {s : St} {f : Flow} {id : Nat} (h : DeadH p s f id)
    (k : Nat) : DeadH p s (f.set k false) id :=
  h.keep (fun _ _ _ hj => hj) fun j _ hj => by rw [Flow.get_set]; split <;> simp_all

/-- A state whose locals extend `s`'s and which binds no further existing local keeps a dead
holder dead (G2 (c)); `hb` is automatic where the bindings are `s`'s. -/
theorem DeadH.of_locals {p : Program} {s s' : St} {f : Flow} {id : Nat} (h : DeadH p s f id)
    (hl : ∀ j < s.ctx.locals.size, j < s'.ctx.locals.size ∧
      s'.ctx.locals.getD j default = s.ctx.locals.getD j default)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadH p s' f id := by
  obtain ⟨j, hj, hne, hlt, hub, hv, hd⟩ := h
  refine ⟨j, hj, hne, (hl j hlt).1, hb j hlt hub, by rw [(hl j hlt).2]; exact hv, ?_⟩
  unfold DeadF at hd ⊢; rw [(hl j hlt).2]; exact hd

/-- `DeadH.of_locals` from locals kept entry-wise (`LocExt.same`). -/
theorem DeadH.of_get {p : Program} {s s' : St} {f : Flow} {id : Nat} (h : DeadH p s f id)
    (hs : ∀ (j : Nat) (l : Local), s.ctx.locals[j]? = some l → s'.ctx.locals[j]? = some l)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadH p s' f id :=
  h.of_locals (fun j hj => by
    have h0 : s.ctx.locals[j]? = some s.ctx.locals[j] := Array.getElem?_eq_getElem hj
    have h1 := hs j _ h0
    exact ⟨(Array.getElem?_eq_some_iff.mp h1).1,
      by simp only [Array.getD_eq_getD_getElem?, h0, h1]⟩) hb

/-- A dead holder's read reports: weir's quiet `valueDeps` of its origins refutes it (G2 (c)). -/
theorem DeadH.not_quiet {p : Program} {s : St} {f : Flow} {id : Nat} (h : DeadH p s f id)
    (hq : ∀ o ∈ f.reach (f.orig id), o ≠ id → DeadF p s f o = false) : False := by
  obtain ⟨j, hj, hne, -, -, -, hd⟩ := h
  rw [hq j (Flow.reach_start hj) hne] at hd; exact Bool.false_ne_true hd

/-- `CorrN` relates only W₂ entries, borrows of `LocNode`s and capability instances. -/
theorem CorrN.locCtx {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : ImmCtxP LocNode Γ := by
  induction h with
  | nil => intro e he; cases he
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih | self _ _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl rfl
    · exact ih e he
  | inst _ _ _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr (.inr (.inl ⟨_, rfl⟩))
    · exact ih e he
  | selfS _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr (.inr (.inr ⟨_, _, rfl⟩))
    · exact ih e he
  | ref _ _ hr _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr (.inl ⟨_, rfl, hr.1⟩)
    · exact ih e he

/-- `CorrN.locCtx` for `Corr`'s dot notation (`hi.corr.locCtx`). -/
theorem Corr.locCtx {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : ImmCtxP LocNode Γ := CorrN.locCtx h

/-- A wider exemption. -/
theorem CorrN.X_mono {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hx : ∀ i, X i → X' i) (h : CorrN p s f G X ν cm bs Γ mk) : CorrN p s f G X' ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 ih
  | ref h1 h2 h3 h4 _ ih => exact .ref h1 h2 h3 (h4.mono hx) ih

/-- A wider exemption on the existing locals (every borrow local is one, `RefLocOK.lt`). -/
theorem CorrN.X_mono_lt {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hx : ∀ i < s.ctx.locals.size, X i → X' i) (h : CorrN p s f G X ν cm bs Γ mk) :
    CorrN p s f G X' ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 ih
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, h4.2.2.1, fun hb hm => hx _ h1.lt (h4.2.2.2.1 hb hm), h4.2.2.2.2⟩ ih

/-- `DeadH.keep` for an existing local across an `OKeep` flow (G2 (c)). -/
theorem DeadH.okeep {p : Program} {s : St} {f f' : Flow} {id : Nat} (h : DeadH p s f id)
    (hid : id < s.ctx.locals.size) (hk : OKeep s f f')
    (hown : ∀ j < s.ctx.locals.size, f.get j = false → f'.get j = false) : DeadH p s f' id :=
  h.keep (fun k hk' j hj => hk k j (hk'.elim (fun e => e ▸ hid) fun h => h) hj) hown

/-- A level map agreeing on every level a `.loc` origin may name: below `L` (`ν` names only levels
the context has, as `nuOf` of the alignment does: `L` the context's length). -/
theorem CorrN.widen {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν ν' : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {L : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hν : ∀ n j, ν n = some j → n < L)
    (hag : ∀ n < L, ν' n = ν n) : CorrN p s f G X ν' cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 ih
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, fun n hn =>
      let ⟨j, hj, ho⟩ := h4.2.2.1 n hn; ⟨j, by rw [hag n (hν n j hj)]; exact hj, ho⟩, h4.2.2.2⟩ ih

/-! ## Weir's lookup over `binds` -/

theorem findSome_reverse_find {x : String} :
    ∀ (sc : List (List (String × Binding))),
      sc.findSome? (fun s => (s.reverse.find? (·.1 == x)).map (·.2)) =
        ((sc.flatMap List.reverse).find? (·.1 == x)).map (·.2)
  | [] => rfl
  | s :: sc => by
    simp only [List.findSome?_cons, List.flatMap_cons, List.find?_append]
    cases h : s.reverse.find? (·.1 == x) with
    | none => simp [findSome_reverse_find sc]
    | some b => simp

theorem run_lookup (x : String) (s : St) :
    (Check.lookup x).run s = (((binds s.ctx).find? (·.1 == x)).map (·.2), s) := by
  simp only [Check.lookup, binds, Check.getCtx]
  rw [← findSome_reverse_find]
  rfl

/-- Whether the first entry named `x` was masked by a guard's view. -/
def maskOf : W2.Ctx → List Bool → String → Bool
  | (y, _) :: Γ, b :: mk, x => if y == x then b else maskOf Γ mk x
  | _, _, _ => false

/-- The start mask finds the found entry's bit. -/
theorem maskOf_stale : ∀ (Γ : W2.Ctx) (x : String),
    maskOf Γ (Γ.map fun e => staleBit e.2) x = ((W2.Ctx.find Γ x).map staleBit).getD false
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    by_cases h : (y == x) = true <;> simp [maskOf, W2.Ctx.find, h, maskOf_stale Γ x]

theorem maskOf_cons_ne {y x : String} (h : (y == x) = false) (e : W2.Entry) (b : Bool)
    (Γ : W2.Ctx) (mk : List Bool) : maskOf ((y, e) :: Γ) (b :: mk) x = maskOf Γ mk x := by
  simp [maskOf, h]

theorem ctx_find_cons_ne {y x : String} (h : (y == x) = false) (e : W2.Entry) (Γ : W2.Ctx) :
    W2.Ctx.find ((y, e) :: Γ) x = W2.Ctx.find Γ x := by
  simp [W2.Ctx.find, h]

/-- The W₂ entry a weir local maps to: a W₂ local (masked, owned as weir says, or held), or a
borrow with its φ under its mask bit. -/
theorem corr_find_loc {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) :
    (∃ t, LocOK s id t ∧
      ((maskOf Γ mk x = true ∧ Γ.find x = some (.loc t false)) ∨
       (maskOf Γ mk x = false ∧
        ((∃ o, Γ.find x = some (.loc t o) ∧ OwnRel p t o (f.get id) ∧ ¬ G id ∧
            (W2.copyTy p t = true → o = true)) ∨
         (Γ.find x = some (.held t) ∧ (W2.md p t = true → f.get id = true)))))) ∨
    ∃ r, Γ.find x = some (.ref r) ∧ RefLocM s id r ∧ RefOK r ∧
      PhiRef s f X ν id (maskOf Γ mk x) r.os := by
  induction h with
  | nil => simp at hb
  | @loc _ y id' t o _ _ _ hl _ ho hg hcp _ ih =>
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      exact .inl ⟨t, hl, .inr ⟨by simp [maskOf], .inl ⟨o, by simp [W2.Ctx.find], ho, hg, hcp⟩⟩⟩
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb
  | @masked _ y id' t _ _ _ hl _ _ ih =>
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      exact .inl ⟨t, hl, .inl ⟨by simp [maskOf], by simp [W2.Ctx.find]⟩⟩
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb
  | @held _ y id' t _ _ _ hl _ hf _ ih =>
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      exact .inl ⟨t, hl, .inr ⟨by simp [maskOf], .inr ⟨by simp [W2.Ctx.find], hf⟩⟩⟩
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb
  | @cap _ _ y ci _ _ _ _ _ _ _ _ ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb
  | @inst _ _ y ci _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    have : ("self" == x) = false := by simp; exact fun h => hx h.symm
    rw [maskOf_cons_ne this, ctx_find_cons_ne this]; exact ih hb
  | @ref _ y id' r _ _ _ _ hl _ hr hφ _ ih =>
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      exact .inr ⟨r, by simp [W2.Ctx.find], hl, hr, by simpa [maskOf] using hφ⟩
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      rw [maskOf_cons_ne hyx, ctx_find_cons_ne hyx]; exact ih hb

/-- A local weir binds by a name other than `self` is a variable (never a `finally` field local,
slice B). -/
theorem corr_find_var {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) :
    ∃ l, s.ctx.locals[id]? = some l ∧ l.kind = .var := by
  rcases corr_find_loc h hx hb with ⟨t, ⟨l, hl, hk, -⟩, -⟩ | ⟨r, -, hr, -⟩
  · exact ⟨l, hl, hk⟩
  · obtain ⟨l, hl, hk, -⟩ := hr.local; exact ⟨l, hl, hk⟩

/-- The borrow a weir local maps to has φ on the flow under its mask bit (`CorrN.ref`'s `PhiRef`,
decision 2482). -/
theorem corr_find_phi {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    {r : W2.RefE} (h : CorrN p s f G X ν cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hf : Γ.find x = some (.ref r)) :
    PhiRef s f X ν id (maskOf Γ mk x) r.os := by
  obtain ⟨t, -, hc⟩ | ⟨r', hf', -, -, hφ⟩ := corr_find_loc h hx hb
  · exfalso
    rcases hc with ⟨-, h'⟩ | ⟨-, ⟨o, h', -⟩ | ⟨h', -⟩⟩ <;> rw [hf] at h' <;> cases h'
  · rw [hf] at hf'; cases hf'; exact hφ

/-- `corr_find_loc` for a name W₂ code may read (no continuation, none a guard holds, unmasked): a
local of a W₂ type, or a borrow whose dead origins only a dead holder has (`DeadH`, G2 (c)). -/
theorem corr_find_vis {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : Corr p s f G cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hm : maskOf Γ mk x = false)
    (hnh : ∀ t, Γ.find x ≠ some (.held t)) (hnc : ∀ T kd o, Γ.find x ≠ some (.loc (.cont T kd) o)) :
    (∃ t, LocOK s id t ∧ W2.tyW2 t = true ∧
      ∃ o, Γ.find x = some (.loc t o) ∧ OwnRel p t o (f.get id) ∧ ¬ G id ∧
        (W2.copyTy p t = true → o = true)) ∨
    ∃ r, Γ.find x = some (.ref r) ∧ RefLocM s id r ∧ RefOK r ∧
      PhiRef s f (DeadH p s f) (nuOf bs Γ) id false r.os := by
  obtain ⟨t, hl, hc⟩ | ⟨r, hf, hl, hr, hφ⟩ := corr_find_loc h hx hb
  · have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hl; exact h
    rcases hc with ⟨hm', -⟩ | ⟨-, ⟨o, hf, ho⟩ | ⟨hf, -⟩⟩
    · rw [hm] at hm'; cases hm'
    · refine .inl ⟨t, hl, tyL_w2 htl fun T kd e => ?_, o, hf, ho⟩
      subst e; exact hnc T kd o hf
    · exact absurd hf (hnh _)
  · rw [hm] at hφ
    exact .inr ⟨r, hf, hl, hr, hφ⟩

/-- `corr_find_loc` for a name W₂ code consumes (no continuation, none a guard holds, no borrow):
its type is a W₂ type. -/
theorem corr_find_w2 {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : Corr p s f G cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id))
    (hnh : ∀ t, Γ.find x ≠ some (.held t)) (hnc : ∀ T kd o, Γ.find x ≠ some (.loc (.cont T kd) o))
    (hnr : ∀ r, Γ.find x ≠ some (.ref r)) :
    ∃ t, LocOK s id t ∧ W2.tyW2 t = true ∧
      ((maskOf Γ mk x = true ∧ Γ.find x = some (.loc t false)) ∨
       (maskOf Γ mk x = false ∧
        ((∃ o, Γ.find x = some (.loc t o) ∧ OwnRel p t o (f.get id) ∧ ¬ G id ∧
            (W2.copyTy p t = true → o = true)) ∨
         (Γ.find x = some (.held t) ∧ (W2.md p t = true → f.get id = true))))) := by
  obtain ⟨t, hl, hc⟩ | ⟨r, hf, -⟩ := corr_find_loc h hx hb
  · have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hl; exact h
    refine ⟨t, hl, tyL_w2 htl fun T kd e => ?_, hc⟩
    subst e
    rcases hc with ⟨-, hf⟩ | ⟨-, ⟨o, hf, -⟩ | ⟨hf, -⟩⟩
    · exact hnc T kd false hf
    · exact hnc T kd o hf
    · exact hnh _ hf
  · exact absurd hf (hnr r)

/-! ## Flow and locals -/

theorem Flow.get_setOrig (f : Flow) (i : Nat) (o : List Nat) (j : Nat) :
    (f.setOrig i o).get j = f.get j := rfl

/-- Setting the ownership of a node other than the frame keeps what `Corr` reads of the frame
node (decision 2482). -/
theorem FrKeep.set {s : St} {f : Flow} {id : Nat} {b : Bool} : FrKeep s f (f.set id b) :=
  fun _ _ _ _ h => h

/-- Setting ownership keeps every origin (S1b). -/
theorem OKeep.set {s : St} {f : Flow} {id : Nat} {b : Bool} : OKeep s f (f.set id b) :=
  fun _ _ _ h => h

/-! Owners (R-Escape) are inert in W₂: setting one keeps every field the relation reads. -/

@[simp] theorem Flow.setOwner_owned (f : Flow) (i : Nat) (o : Check.Owner) :
    (f.setOwner i o).owned = f.owned := rfl
@[simp] theorem Flow.setOwner_origins (f : Flow) (i : Nat) (o : Check.Owner) :
    (f.setOwner i o).origins = f.origins := rfl
@[simp] theorem Flow.setOwner_stores (f : Flow) (i : Nat) (o : Check.Owner) :
    (f.setOwner i o).stores = f.stores := rfl
@[simp] theorem Flow.setOwner_dead (f : Flow) (i : Nat) (o : Check.Owner) :
    (f.setOwner i o).dead = f.dead := rfl
/-- Bindings with no weir local map no level. -/
theorem nuOf_noLoc : ∀ {bs : List (String × Binding)} {Γ : W2.Ctx} (m : Nat), locIds bs = [] →
    nuOf bs Γ m = none
  | _, [], _, _ => rfl
  | bs, (y, _) :: Γ, m, h => by
    simp only [nuOf]
    split
    · split
      · rfl
      · exact nuOf_noLoc m h
    · match bs, h with
      | [], _ => rfl
      | (_, .loc _) :: _, h => simp [locIds] at h
      | (_, .cap _) :: bs', h =>
        simp only []
        split
        · rfl
        · exact nuOf_noLoc m (by simpa [locIds] using h)

theorem find_loc_mem {x : String} {id : Nat} :
    ∀ {bs : List (String × Binding)}, (bs.find? (·.1 == x)).map (·.2) = some (.loc id) →
      id ∈ locIds bs
  | [], h => by simp at h
  | (y, b) :: bs, h => by
    by_cases hy : y = x
    · subst hy; cases b <;> simp_all [locIds]
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at h
      have := find_loc_mem h
      cases b <;> simp [locIds, this]

/-- `Corr` on a flow that agrees on the bound locals, keeps the existing locals' origins, and
transports `SelfRel` (slice B: `SelfRel.flow` when the `finally` field locals agree, the default;
`SelfRel.lose` when they only lose ownership and no field must be destroyed). -/
theorem corr_flow_other {p : Program} {s : St} {f f' : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) (hf : ∀ id ∈ locIds bs, f'.get id = f.get id)
    (hk : OKeep s f f') (hsr : ∀ hn own, SelfRel p s f hn own → SelfRel p s f' hn own := by
      exact fun _ _ h => h.flow fun _ _ _ _ => rfl) :
    CorrN p s f' G X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | @loc _ y id' t o _ _ _ hl hlv ho hg hc _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .loc hl hlv (by rw [hf.1]; exact ho) hg hc (ih hf.2)
  | masked hl hlv _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .masked hl hlv (ih hf.2)
  | held hl hlv hfo _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .held hl hlv (by rw [hf.1]; exact hfo) (ih hf.2)
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih (by simpa [locIds] using hf))
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 (ih (by simpa [locIds] using hf))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hf)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 (hsr _ _ h3) (ih hf)
  | ref hl hlv hr hφ _ ih =>
    simp only [locIds, List.mem_cons, forall_eq_or_imp] at hf
    exact .ref hl hlv hr (hφ.keep hl.lt hk) (ih hf.2)

/-- Disowning keeps a context's length (decision 2483: `Corr.inst`'s reach bound). -/
theorem ctx_disown_length : ∀ (Γ : W2.Ctx) (x : String), (W2.Ctx.disown Γ x).length = Γ.length
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    simp only [W2.Ctx.disown]
    split
    · rfl
    · simp [ctx_disown_length Γ x]

/-- Restoring keeps a context's length (decision 2483: `Corr.inst`'s reach bound). -/
theorem ctx_restore_length : ∀ (Γ Δ : W2.Ctx), (W2.Ctx.restore Γ Δ).length = Γ.length
  | [], Δ => by cases Δ <;> rfl
  | _ :: _, [] => rfl
  | (_, _) :: Γ, (_, _) :: Δ => by simp [W2.Ctx.restore, ctx_restore_length Γ Δ]

/-- Disowning keeps a context's names, so its level map (S1b). -/
theorem ctx_disown_names : ∀ (Γ : W2.Ctx) (x : String),
    (W2.Ctx.disown Γ x).map (·.1) = Γ.map (·.1)
  | [], _ => rfl
  | (y, e) :: Γ, x => by
    simp only [W2.Ctx.disown]
    split
    · rfl
    · simp [ctx_disown_names Γ x]

theorem CorrN.disown {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : CorrN p s f G X ν cm bs Γ mk) (hnd : (locIds bs).Nodup) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hm : maskOf Γ mk x = false)
    {t0 : Ty} {o0 : Bool} (hf0 : W2.Ctx.find Γ x = some (.loc t0 o0)) (hct : W2.copyTy p t0 = false) :
    CorrN p s (f.set id false) G X ν cm bs (W2.Ctx.disown Γ x) mk := by
  have hk : OKeep s f (f.set id false) := OKeep.set
  induction h with
  | nil => simp at hb
  | @loc _ y id' t o bs' Γ' mk' hl hlv ho hg hcp hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      have e0 : t = t0 := by simp [W2.Ctx.find] at hf0; exact hf0.1
      subst e0
      simp only [W2.Ctx.disown, beq_self_eq_true, ite_true, W2.Entry.disown]
      refine .loc hl hlv ⟨by simp [Flow.get_set], by simp⟩ hg (by simp [hct]) ?_
      obtain ⟨l, hl1, hk1, -⟩ := hl
      exact corr_flow_other hrest (fun j hj => by
        rw [Flow.get_set, ite_eq_right (by intro e; subst e; exact hnd.1 hj)]) hk
        fun _ _ h => h.flow (FieldOwnKeep.set_var hl1 hk1)
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have hid : id' ≠ id := by
        intro e; subst e; exact hnd.1 (find_loc_mem hb)
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      refine .loc hl hlv (by rw [Flow.get_set, ite_eq_right hid]; exact ho) hg hcp
        (ih hnd.2 hb hm' (by simpa [W2.Ctx.find, hyx] using hf0))
  | @masked _ y id' t bs' Γ' mk' hl hlv hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy; simp [maskOf] at hm
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      exact .masked hl hlv (ih hnd.2 hb hm' (by simpa [W2.Ctx.find, hyx] using hf0))
  | @held _ y id' t bs' Γ' mk' hl hlv hfo hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy
      simp at hb; subst hb
      simp only [W2.Ctx.disown, beq_self_eq_true, ite_true, W2.Entry.disown]
      simp [W2.Ctx.find] at hf0
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      have hid : id' ≠ id := by
        intro e; subst e; exact hnd.1 (find_loc_mem hb)
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      exact .held hl hlv (by rw [Flow.get_set, ite_eq_right hid]; exact hfo)
        (ih hnd.2 hb hm' (by simpa [W2.Ctx.find, hyx] using hf0))
  | @cap _ _ y ci _ bs' Γ' mk' h1 h2 h3 hrest ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      exact .cap h1 h2 h3 (ih (by simpa [locIds] using hnd) hb hm'
        (by simpa [W2.Ctx.find, hyx] using hf0))
  | @inst _ _ y ci _ bs' Γ' mk' h1 h2 h3 h4 h5 h6 hrest ih =>
    by_cases hy : y = x
    · subst hy; simp at hb
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      exact .inst h1 h2 h3 h4 (instReach_names (ctx_disown_names Γ' x) h5)
        (h6.names (ctx_disown_names Γ' x))
        (ih (by simpa [locIds] using hnd) hb hm' (by simpa [W2.Ctx.find, hyx] using hf0))
  | @self _ _ bs' Γ' mk' h1 h2 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hsx] using hm
    simp only [W2.Ctx.disown, hsx, Bool.false_eq_true, ite_false]
    exact .self h1 h2 (ih hnd hb hm' (by simpa [W2.Ctx.find, hsx] using hf0))
  | @selfS _ _ _ _ bs' Γ' mk' h1 h2 h3 hrest ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hsx] using hm
    simp only [W2.Ctx.disown, hsx, Bool.false_eq_true, ite_false]
    obtain ⟨l, hl1, hk1⟩ := corr_find_var hrest hx hb
    exact .selfS h1 h2 (h3.flow (FieldOwnKeep.set_var hl1 hk1))
      (ih hnd hb hm' (by simpa [W2.Ctx.find, hsx] using hf0))
  | @ref _ y id' r _ bs' Γ' mk' hl hlv hr hφ hrest ih =>
    simp only [locIds, List.nodup_cons] at hnd
    by_cases hy : y = x
    · subst hy; simp [W2.Ctx.find] at hf0
    · have hyx : (y == x) = false := by simpa using hy
      simp only [List.find?_cons, hyx] at hb
      have hm' : maskOf Γ' mk' x = false := by simpa [maskOf, hyx] using hm
      simp only [W2.Ctx.disown, hyx, Bool.false_eq_true, ite_false]
      exact .ref hl hlv hr (hφ.keep hl.lt hk) (ih hnd.2 hb hm' (by simpa [W2.Ctx.find, hyx] using hf0))

theorem corr_disown {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    (h : Corr p s f G cm bs Γ mk) (hnd : (locIds bs).Nodup) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hm : maskOf Γ mk x = false)
    {t0 : Ty} {o0 : Bool} (hf0 : W2.Ctx.find Γ x = some (.loc t0 o0)) (hct : W2.copyTy p t0 = false) :
    Corr p s (f.set id false) G cm bs (W2.Ctx.disown Γ x) mk := by
  show CorrN _ _ _ _ _ (nuOf bs (W2.Ctx.disown Γ x)) _ _ _ _
  rw [nuOf_names bs (ctx_disown_names Γ x)]
  exact (h.disown hnd hx hb hm hf0 hct).X_mono fun _ hd => hd.set_false id

/-- `Corr` across a step that keeps the locals, the clause, the frame node and the unit header. -/
theorem corr_ctx {p : Program} {s s' : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hl : s'.ctx.locals = s.ctx.locals) (hc : s'.ctx.clause = s.ctx.clause)
    (hf : s'.ctx.frame = s.ctx.frame)
    (h : CorrN p s f G X ν cm bs Γ mk) (hh : HdrEq s.ctx s'.ctx := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    CorrN p s' f G X ν cm bs Γ mk := by
  have hl' : ∀ id t, LocOK s id t → LocOK s' id t := fun id t h => by unfold LocOK at *; rw [hl]; exact h
  have hr' : ∀ id r, RefLocM s id r → RefLocM s' id r := fun id r h =>
    h.of_locals fun l h1 => by rw [hl]; exact h1
  have hv : ∀ id, lvlOf s' id = lvlOf s id := fun id => by unfold lvlOf; rw [hl]
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc (hl' _ _ h1) (by rw [hv]; exact h2) h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked (hl' _ _ h1) (by rw [hv]; exact h2) ih
  | held h1 h2 h3 _ ih => exact .held (hl' _ _ h1) (by rw [hv]; exact h2) h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 (h6.of_ctx hh) ih
  | self h1 h2 _ ih => exact .self h1 (by rw [hc]; exact h2) ih
  | selfS h1 h2 h3 _ ih =>
    exact .selfS h1 (by rw [hc]; exact h2)
      (h3.keep hh.1 hc hh.2.1 hh.2.2.1 (fun _ _ h => by rw [hl]; exact h) fun _ _ _ _ => rfl) ih
  | ref h1 h2 h3 h4 _ ih => exact .ref (hr' _ _ h1) (by rw [hv]; exact h2) h3 (h4.of_ctx hc hf) ih

theorem corr_G {p : Program} {s : St} {f : Flow} {G G' X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (hg : ∀ id, G' id → G id)
    (h : CorrN p s f G X ν cm bs Γ mk) : CorrN p s f G' X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 (fun h => h4 (hg _ h)) h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 ih
  | ref h1 h2 h3 h4 _ ih => exact .ref h1 h2 h3 h4 ih

theorem RefLocOK.getD {s : St} {id : Nat} {t : Ty} (h : RefLocOK s id t) :
    (s.ctx.locals.getD id default).ty = CTy.of t ∧ (s.ctx.locals.getD id default).kind = .var := by
  obtain ⟨l, hl, hk, ht, _⟩ := h
  simp [Array.getD_eq_getD_getElem?, hl, hk, ht]

/-- A borrow local is never dead itself (a borrow type is copy, G2 (c)). -/
theorem RefLocOK.not_dead {p : Program} {s : St} {f : Flow} {id : Nat} {t : Ty}
    (h : RefLocOK s id t) : DeadF p s f id = false := by
  obtain ⟨hty, hk⟩ := h.getD
  obtain ⟨_, _, _, _, hr, _⟩ := h
  unfold DeadF; rw [hty, hk]
  cases t <;> simp_all [W2.isRefTy, CTy.of, Check.isCopy, Check.LKind.isNode]

/-- A dead holder among what a quiet live local's origins reach contradicts the quiet read
(G2 (c)). -/
theorem DeadH.not_quiet_of {p : Program} {s : St} {f : Flow} {id j : Nat} (h : DeadH p s f j)
    (hj : j ∈ f.reach (f.orig id)) (hq : ∀ o ∈ f.reach (f.orig id), o ≠ id → DeadF p s f o = false)
    (hid : DeadF p s f id = false) : False := by
  obtain ⟨k, hk, -, -, -, -, hd⟩ := h
  have hk' : k ∈ f.reach (f.orig id) := Flow.reach_sub hj (Flow.reach_start hk)
  by_cases hki : k = id
  · subst hki; rw [hid] at hd; cases hd
  · rw [hq k hk' hki] at hd; cases hd

/-- `not_quiet_of` for a bound local `id` (whatever its type, a `match &mut` binder's too): a dead
holder is a local no name binds, so it is not `id`. -/
theorem DeadH.not_quiet_bound {p : Program} {s : St} {f : Flow} {id j : Nat} (h : DeadH p s f j)
    (hj : j ∈ f.reach (f.orig id)) (hq : ∀ o ∈ f.reach (f.orig id), o ≠ id → DeadF p s f o = false)
    (hbi : id ∈ locIds (binds s.ctx)) : False := by
  obtain ⟨k, hk, -, -, hkb, -, hd⟩ := h
  have hk' : k ∈ f.reach (f.orig id) := Flow.reach_sub hj (Flow.reach_start hk)
  by_cases hki : k = id
  · subst hki; exact hkb hbi
  · rw [hq k hk' hki] at hd; cases hd

theorem locIds_of_find {id : Nat} {x : String} : ∀ {bs : List (String × Binding)},
    (bs.find? (·.1 == x)).map (·.2) = some (.loc id) → id ∈ locIds bs
  | [], h => by simp at h
  | (y, b) :: bs, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases b with
      | loc j => simp only [Option.map_some, Option.some.injEq, Binding.loc.injEq] at h; subst h; simp [locIds]
      | cap _ => simp at h
    · cases b with
      | loc j => exact List.mem_cons_of_mem _ (locIds_of_find h)
      | cap _ => simp only [locIds]; exact locIds_of_find h

theorem LocOK.getD {s : St} {id : Nat} {t : Ty} (h : LocOK s id t) :
    (s.ctx.locals.getD id default).ty = CTy.of t ∧ (s.ctx.locals.getD id default).kind = .var := by
  obtain ⟨l, hl, hk, ht, _⟩ := h
  simp [Array.getD_eq_getD_getElem?, hl, hk, ht]

/-! ## W₂ types as weir sees them -/

theorem md_of (p : Program) : ∀ t : Ty, tyL t → W2.md p t = Check.mustDestroy p (CTy.of t)
  | .unit, _ | .int, _ | .bool, _ | .str, _ => rfl
  | .struct n, _ => by
    simp only [W2.md, Check.mustDestroy, CTy.of, Check.isLinear, Check.destr, Check.needsDrop,
      Check.mayBox, Bool.or_false, KW.isLinear, KW.needsDrop, Check.structDecl, findStruct]
    cases p.structs.find? (·.name == n) with
    | none => rfl
    | some sd => simp [Bool.or_assoc]
  | .enum _, _ => rfl
  | .cont .., _ => rfl
  | .never, h | .ref _, h | .queue .., h => by simp [tyL, W2.tyW2] at h

theorem copy_of (p : Program) : ∀ t : Ty, tyL t → W2.copyTy p t = Check.isCopy p (CTy.of t)
  | .unit, _ | .int, _ | .bool, _ | .str, _ => rfl
  | .struct n, _ => by
    simp only [W2.copyTy, Check.isCopy, CTy.of, bitcopy, Check.structDecl, findStruct]
  | .enum _, _ => rfl
  | .cont .., _ => rfl
  | .never, h | .ref _, h | .queue .., h => by simp [tyL, W2.tyW2] at h

/-- `md_of` for a W₄ local type (a borrow is copy and need not be destroyed). -/
theorem md_of4 (p : Program) {t : Ty} (h : W4.tyW4 t = true) :
    W2.md p t = Check.mustDestroy p (CTy.of t) := by
  cases t with
  | ref u => rfl
  | _ => exact md_of p _ (.inl (by simpa [W4.tyW4] using h))

/-! ## S1b: the block exemption, levels and aliveness -/

/-- A path of weir origins from `h` to `g` through locals the bindings name (S1b). -/
inductive BPath (s : St) (f : Flow) : Nat → Nat → Prop
  | refl (g : Nat) : BPath s f g g
  | step {h j g : Nat} : j ∈ f.orig h → j ∈ locIds (binds s.ctx) → BPath s f j g → BPath s f h g

/-- The block exemption (S1b): local `h` reaches, through bound locals, a local of the current
`let` chain `E` (weir's `block`), so the chain's scope ends report it or pop it before any code
reads it. `Ex []` is no exemption, by definition. -/
def Ex : List Nat → St → Flow → Nat → Prop
  | [], _, _, _ => False
  | e :: E, s, f, h => ∃ g ∈ e :: E, BPath s f h g

/-- The mask bit of the entry at level `n` (`mk` is innermost first, as the context). -/
def maskAt (mk : List Bool) (n : Nat) : Bool := (mk.reverse[n]?).getD false

/-! ### Levels -/

theorem ent_cons_top (a : String × W2.Entry) (Γ : W2.Ctx) : W2.Ctx.ent (a :: Γ) Γ.length = some a.2 := by
  simp [W2.Ctx.ent]

theorem ent_cons_lt {a : String × W2.Entry} {Γ : W2.Ctx} {n : Nat} (h : n < Γ.length) :
    W2.Ctx.ent (a :: Γ) n = W2.Ctx.ent Γ n := by
  simp [W2.Ctx.ent, List.getElem?_append_left (by simpa using h : n < Γ.reverse.length)]

theorem ent_lt {Γ : W2.Ctx} {n : Nat} {e : W2.Entry} (h : W2.Ctx.ent Γ n = some e) : n < Γ.length := by
  simp only [W2.Ctx.ent, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, -⟩ := h
  simpa using (List.getElem?_eq_some_iff.mp ha).1

theorem maskAt_cons_lt {b : Bool} {mk : List Bool} {n : Nat} (h : n < mk.length) :
    maskAt (b :: mk) n = maskAt mk n := by
  simp [maskAt, List.getElem?_append_left (by simpa using h : n < mk.reverse.length)]

theorem maskAt_cons_top (b : Bool) (mk : List Bool) : maskAt (b :: mk) mk.length = b := by
  simp [maskAt]

theorem maskAt_false {mk : List Bool} (h : ∀ b ∈ mk, b = false) (n : Nat) : maskAt mk n = false := by
  unfold maskAt
  cases hm : mk.reverse[n]? with
  | none => rfl
  | some b => exact h b (List.mem_reverse.mp (List.mem_of_getElem? hm))

/-! ### Mask closure (G2 (a)) -/

/-- An unmasked borrow entry names (by `.loc`) only unmasked levels (G2 (a)): what an unmasked
borrow reaches is related as unmasked (`corr_ent`), under any mask. -/
def MaskCl (Γ : W2.Ctx) (mk : List Bool) : Prop :=
  ∀ n r, Γ.ent n = some (.ref r) → maskAt mk n = false → ∀ m, W2.Node.loc m ∈ r.os → maskAt mk m = false

/-- A value's origins name only unmasked levels. -/
def ValCl (mk : List Bool) (os : List W2.Node) : Prop := ∀ m, W2.Node.loc m ∈ os → maskAt mk m = false

/-- No borrow of `A` names a level `A` has not (G2 (a)). -/
def ABnd (A : W2.Ctx) : Prop := ∀ y r, (y, W2.Entry.ref r) ∈ A → ∀ k, LvIn k r.os → k < A.length

theorem MaskCl.of_false {Γ : W2.Ctx} {mk : List Bool} (h : ∀ b ∈ mk, b = false) : MaskCl Γ mk :=
  fun _ _ _ _ m _ => maskAt_false h m
theorem maskAt_ge {mk : List Bool} {n : Nat} (h : mk.length ≤ n) : maskAt mk n = false := by
  simp [maskAt, List.getElem?_eq_none (by simpa using h : mk.reverse.length ≤ n)]

/-- A pushed `false` changes no level's bit. -/
theorem maskAt_cons_false (mk : List Bool) (n : Nat) : maskAt (false :: mk) n = maskAt mk n := by
  rcases Nat.lt_or_ge n mk.length with h | h
  · exact maskAt_cons_lt h
  · rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rw [maskAt_cons_top, maskAt_ge (Nat.le_refl _)]
    · rw [maskAt_ge h, maskAt_ge (by simp; omega)]

theorem maskAt_append_lt {mk1 mk0 : List Bool} {n : Nat} (h : n < mk0.length) :
    maskAt (mk1 ++ mk0) n = maskAt mk0 n := by
  simp [maskAt, List.reverse_append,
    List.getElem?_append_left (by simpa using h : n < mk0.reverse.length)]

theorem ent_append_lt {Γ1 A : W2.Ctx} {n : Nat} (h : n < A.length) :
    W2.Ctx.ent (Γ1 ++ A) n = A.ent n := by
  simp [W2.Ctx.ent, List.reverse_append,
    List.getElem?_append_left (by simpa using h : n < A.reverse.length)]

/-- An entry whose borrow names (by `.loc`) only what the other entry's borrow names. -/
def RefSubE (a b : W2.Entry) : Prop :=
  ∀ r', b = .ref r' → ∃ r, a = .ref r ∧ ∀ m, W2.Node.loc m ∈ r'.os → W2.Node.loc m ∈ r.os

theorem RefSubE.of_eq {a b : W2.Entry} (h : ∀ r, b = .ref r → a = .ref r) : RefSubE a b :=
  fun r' hb => ⟨r', h r' hb, fun _ hm => hm⟩

theorem RefSubE.refl (e : W2.Entry) : RefSubE e e := RefSubE.of_eq fun _ h => h

/-- A context whose borrows name, level by level, no more than another's keeps its closure. -/
theorem MaskCl.pw {Γ Δ : W2.Ctx} {mk : List Bool} (hp : KW.Soundness.Ctx.Pw RefSubE Γ Δ)
    (h : MaskCl Γ mk) : MaskCl Δ mk := by
  intro n r' hn hk m hm
  obtain ⟨a, ha, hab⟩ := (hp.ent).2 _ hn
  obtain ⟨r, rfl, hs⟩ := hab r' rfl
  exact h n r ha hk m (hs m hm)

theorem MaskCl.of_locFree {Γ : W2.Ctx} {mk : List Bool}
    (h : ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ m, W2.Node.loc m ∉ r.os) : MaskCl Γ mk := by
  intro n r hn _ m hm
  obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
  exact absurd hm (h y r hy m)
theorem maskCl_reach {Γ : W2.Ctx} {mk : List Bool} {os : List W2.Node} (h : MaskCl Γ mk)
    (ho : ValCl mk os) : ValCl mk (Γ.reach os) := by
  intro m hm
  exact KW.Soundness.Ctx.reachF_ind (fun o => ∀ m, o = .loc m → maskAt mk m = false)
    (fun n r hn he o ho' m' hm' => by subst hm'; exact h n r he (hn n rfl) m' ho') _ _
    (fun o ho' m' hm' => by subst hm'; exact ho m' ho') _ hm m rfl
theorem MaskCl.push {Γ : W2.Ctx} {mk : List Bool} {y : String} {e : W2.Entry} (h : MaskCl Γ mk)
    (_hl : mk.length = Γ.length) (he : ∀ r, e = .ref r → ValCl mk r.os) :
    MaskCl ((y, e) :: Γ) (false :: mk) := by
  intro n r hn hk m hm
  rw [maskAt_cons_false] at hk ⊢
  rw [KW.Soundness.Ctx.ent_cons] at hn
  split at hn
  · exact h n r hn hk m hm
  · split at hn
    · cases hn; exact he r rfl m hm
    · cases hn
theorem MaskCl.hold {Γ : W2.Ctx} {mk : List Bool} (H : List String) (h : MaskCl Γ mk) :
    MaskCl (Γ.hold H) mk := by
  refine MaskCl.pw (KW.Soundness.Ctx.Pw.of_map (fun y e => ⟨rfl, ?_⟩) Γ) h
  dsimp only; split
  · refine RefSubE.of_eq fun r hr => ?_
    unfold W2.Entry.hold at hr
    split at hr
    · cases hr
    · exact hr
  · exact RefSubE.refl e
theorem restore_pw_mc : ∀ (A Γ : W2.Ctx), KW.Soundness.Ctx.Pw RefSubE A (W2.Ctx.restore A Γ)
  | (_, a) :: A, (_, b) :: Γ => ⟨rfl, RefSubE.of_eq (fun r hr => by
      unfold W2.Entry.restore at hr
      split at hr
      · cases hr
      · exact hr), restore_pw_mc A Γ⟩
  | [], _ => KW.Soundness.Ctx.Pw.refl RefSubE.refl []
  | _ :: _, [] => KW.Soundness.Ctx.Pw.refl RefSubE.refl _
theorem MaskCl.restore {A : W2.Ctx} {mk : List Bool} (Γ : W2.Ctx) (h : MaskCl A mk) :
    MaskCl (W2.Ctx.restore A Γ) mk :=
  MaskCl.pw (restore_pw_mc A Γ) h
theorem MaskCl.prune {Γ : W2.Ctx} {mk : List Bool} (h : MaskCl Γ mk) : MaskCl Γ.prune mk := by
  refine MaskCl.pw (KW.Soundness.Ctx.Pw.mono (fun a b hab => ?_) (KW.Soundness.Ctx.Pw.pruneLe Γ)) h
  rcases hab with rfl | ⟨r, rfl, rfl⟩
  · exact RefSubE.refl _
  · intro r' hr'
    cases hr'
    exact ⟨r, rfl, fun m hm => by simp [W2.RefE.kill] at hm⟩
/-- The closure below the top entry (a `with`'s capability popped, G2 (a)). -/
theorem MaskCl.tail {Γ : W2.Ctx} {mk : List Bool} {a : String × W2.Entry} {b : Bool}
    (h : MaskCl (a :: Γ) (b :: mk)) (hl : mk.length = Γ.length) : MaskCl Γ mk := by
  intro n r hn hk m hm
  have hlt : n < Γ.length := ent_lt hn
  have hn' : W2.Ctx.ent (a :: Γ) n = some (.ref r) := by rw [ent_cons_lt hlt]; exact hn
  have hk' : maskAt (b :: mk) n = false := by rw [maskAt_cons_lt (by omega)]; exact hk
  have := h n r hn' hk' m hm
  rcases Nat.lt_or_ge m mk.length with hm' | hm'
  · rwa [maskAt_cons_lt hm'] at this
  · exact maskAt_ge hm'
private theorem join_ref_mc {p : Program} {a b : W2.Entry} {r' : W2.RefE}
    (h : W2.Entry.join p a b = some (.ref r')) :
    ∃ ra rb, a = .ref ra ∧ b = .ref rb ∧ ∀ n ∈ r'.os, n ∈ ra.os ∨ n ∈ rb.os := by
  unfold W2.Entry.join at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp at h; done)
    | (cases h; exact ⟨_, _, rfl, rfl, fun n hn => by simpa [List.mem_eraseDups] using hn⟩)
/-- A join's borrow at a level is one of both sides' borrows there, with what either names. -/
private theorem join_ent_mc {p : Program} : ∀ {A B J : W2.Ctx}, W2.Ctx.join p A B = some J →
    J.length = A.length ∧ J.length = B.length ∧ ∀ n r, J.ent n = some (.ref r) →
      ∃ ra rb, A.ent n = some (.ref ra) ∧ B.ent n = some (.ref rb) ∧
        ∀ o ∈ r.os, o ∈ ra.os ∨ o ∈ rb.os
  | [], [], J, h => by
    simp only [W2.Ctx.join, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, fun n r hn => by simp [W2.Ctx.ent] at hn⟩
  | (y, a) :: A, (z, b) :: B, J, h => by
    simp only [W2.Ctx.join] at h
    split at h
    · split at h
      · rename_i e J' he hJ
        cases h
        obtain ⟨hl1, hl2, hr⟩ := join_ent_mc hJ
        refine ⟨by simp [hl1], by simp [hl2], fun n r hn => ?_⟩
        rw [KW.Soundness.Ctx.ent_cons] at hn
        rw [KW.Soundness.Ctx.ent_cons, KW.Soundness.Ctx.ent_cons, ← hl1, ← hl2]
        by_cases h1 : n < J'.length
        · rw [ite_eq_left h1] at hn; rw [ite_eq_left h1, ite_eq_left h1]; exact hr n r hn
        · by_cases h2 : n = J'.length
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl] at hn
            rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl]
            cases hn
            obtain ⟨ra, rb, rfl, rfl, hab⟩ := join_ref_mc he
            exact ⟨ra, rb, rfl, rfl, hab⟩
          · rw [ite_eq_right h1, ite_eq_right h2] at hn; cases hn
      · cases h
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [W2.Ctx.join] at h
/-- A join keeps the closure (it unions the borrows' origins, G2 (a)). -/
theorem MaskCl.join {p : Program} {A B J : W2.Ctx} {mk : List Bool} (hj : W2.Ctx.join p A B = some J)
    (ha : MaskCl A mk) (hb : MaskCl B mk) : MaskCl J mk := by
  obtain ⟨-, -, hr⟩ := join_ent_mc hj
  intro n r hn hk m hm
  obtain ⟨ra, rb, hna, hnb, hab⟩ := hr n r hn
  rcases hab _ hm with h' | h'
  · exact ha n ra hna hk m h'
  · exact hb n rb hnb hk m h'
theorem MaskCl.joinAll {p : Program} {Γ J : W2.Ctx} {Ls : List W2.Ctx} {mk : List Bool}
    (hj : W2.joinAll p Γ Ls = some J) (hΓ : MaskCl Γ mk) (hL : ∀ L ∈ Ls, MaskCl L mk) :
    MaskCl J mk := by
  induction Ls generalizing Γ with
  | nil => simp only [W2.joinAll, Option.some.injEq] at hj; subst hj; exact hΓ
  | cons L' Ls ih =>
    simp only [W2.joinAll] at hj
    split at hj
    · rename_i J' hJ'
      exact ih hj (MaskCl.join hJ' hΓ (hL L' List.mem_cons_self))
        (fun L'' h' => hL L'' (List.mem_cons_of_mem _ h'))
    · cases hj
/-- A record's install part, under the install's mask (`CutOK`'s bound). -/
theorem MaskCl.cut {Γ1 A : W2.Ctx} {mk1 mk0 : List Bool} (h : MaskCl (Γ1 ++ A) (mk1 ++ mk0))
    (hl : mk0.length = A.length) (hb : ABnd A) : MaskCl A mk0 := by
  intro n r hn hk m hm
  have hlt : n < A.length := ent_lt hn
  obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
  have hmA : m < A.length := hb y r hy m (.inl hm)
  have := h n r (by rw [ent_append_lt hlt]; exact hn) (by rw [maskAt_append_lt (by omega)]; exact hk) m hm
  rwa [maskAt_append_lt (by omega)] at this
theorem lvl_cons_mc (y : String) (e : W2.Entry) (Γ : W2.Ctx) (x : String) :
    W2.Ctx.lvl ((y, e) :: Γ) x = if y = x then some Γ.length else Γ.lvl x := by
  unfold W2.Ctx.lvl
  rw [List.findIdx?_cons]
  by_cases h : y = x
  · simp [h]
  · simp only [h, beq_iff_eq, ite_false, List.length_cons]
    cases Γ.findIdx? (·.1 == x) with
    | none => rfl
    | some i => simp; omega
/-- The binding `find` sees is at the name's level. -/
theorem find_lvl_mc : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ n, Γ.lvl x = some n ∧ Γ.ent n = some e
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    rw [lvl_cons_mc]
    by_cases hyx : y = x
    · subst hyx
      simp only [W2.Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨Γ.length, by simp, ent_cons_top _ _⟩
    · have hf : W2.Ctx.find Γ x = some e := by simpa [W2.Ctx.find, hyx] using h
      obtain ⟨n, hn, he⟩ := find_lvl_mc hf
      exact ⟨n, by simp [hyx, hn], by rw [ent_cons_lt (ent_lt he)]; exact he⟩
theorem maskOf_maskAt {Γ : W2.Ctx} {mk : List Bool} {x : String} {n : Nat} (hl : mk.length = Γ.length)
    (h : Γ.lvl x = some n) : maskOf Γ mk x = maskAt mk n := by
  induction Γ generalizing mk n with
  | nil => simp [W2.Ctx.lvl] at h
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    cases mk with
    | nil => simp at hl
    | cons b mk =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [lvl_cons_mc] at h
      simp only [maskOf]
      by_cases hyx : y = x
      · subst hyx
        simp only [ite_true, Option.some.injEq] at h
        subst h
        simp only [beq_self_eq_true, ite_true]
        rw [← hl, maskAt_cons_top]
      · simp only [hyx, ite_false] at h
        have hlt : n < Γ.length := by
          have h' := h
          simp only [W2.Ctx.lvl, Option.map_eq_some_iff] at h'
          obtain ⟨i, hi, rfl⟩ := h'
          have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
          omega
        simp only [beq_iff_eq, hyx, ite_false]
        rw [maskAt_cons_lt (by omega)]
        exact ih hl h

theorem CorrN.len {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : mk.length = Γ.length := by
  induction h <;> simp_all

theorem nuOf_self_lt {bs : List (String × Binding)} {e : W2.Entry} {Γ : W2.Ctx} {n : Nat}
    (hn : n < Γ.length) : nuOf bs (("self", e) :: Γ) n = nuOf bs Γ n := by
  simp [nuOf, Nat.ne_of_lt hn]

/-- `corr_ent` over `CorrN` (any `ν`): the entry at level `n`, through `nuOf` of the alignment. -/
theorem CorrN.ent {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {n j : Nat}
    {e : W2.Entry} (h : CorrN p s f G X ν cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hn : Γ.ent n = some e) (hj : nuOf bs Γ n = some j) (hk : maskAt mk n = false) :
    (∃ t o, e = .loc t o ∧ LocOK s j t ∧ OwnRel p t o (f.get j) ∧ (W2.copyTy p t = true → o = true)) ∨
    (∃ t, e = .held t ∧ LocOK s j t) ∨
    (∃ r, e = .ref r ∧ RefLocM s j r ∧ RefOK r ∧ PhiRef s f X ν j false r.os) := by
  induction h with
  | nil => simp [W2.Ctx.ent] at hn
  | @loc _ y id t o bs' Γ' mk' hl _ ho _ hcp hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy] at hj
      cases hn; cases hj
      exact .inl ⟨t, o, rfl, hl, ho, hcp⟩
  | @masked _ y id t bs' Γ' mk' hl _ hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [← hrest.len, maskAt_cons_top] at hk; cases hk
  | @held _ y id t bs' Γ' mk' hl _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy] at hj
      cases hn; cases hj
      exact .inr (.inl ⟨t, rfl, hl⟩)
  | @cap _ _ y ci _ bs' Γ' mk' _ _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      simp [nuOf, hy] at hj
  | @inst _ _ y ci _ bs' Γ' mk' _ _ _ _ _ _ hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      simp [nuOf, hy] at hj
  | @self _ _ bs' Γ' mk' _ _ hrest ih | @selfS _ _ _ _ bs' Γ' mk' _ _ _ hrest ih =>
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_self_lt hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      simp [nuOf] at hj
  | @ref _ y id r b bs' Γ' mk' hl _ hr hφ hrest ih =>
    have hy : y ≠ "self" := hns _ (List.mem_cons_self ..)
    have hns' : ∀ b ∈ bs', b.1 ≠ "self" := fun b hb => hns b (List.mem_cons_of_mem _ hb)
    rcases Nat.lt_or_ge n Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at hn; rw [nuOf_cons_lt hy hlt] at hj
      rw [maskAt_cons_lt (by rw [hrest.len]; exact hlt)] at hk
      exact ih hns' hn hj hk
    · have := ent_lt hn
      obtain rfl : n = Γ'.length := by simp at this; omega
      rw [ent_cons_top] at hn; rw [nuOf_top hy] at hj
      rw [← hrest.len, maskAt_cons_top] at hk
      cases hn; cases hj; subst hk
      exact .inr (.inr ⟨r, rfl, hl, hr, hφ⟩)

/-- The entry at level `n` and what `Corr` holds of the weir local `nuOf` maps it to (S1b). -/
theorem corr_ent {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {n j : Nat} {e : W2.Entry}
    (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") (hn : Γ.ent n = some e)
    (hj : nuOf bs Γ n = some j) (hk : maskAt mk n = false) :
    (∃ t o, e = .loc t o ∧ LocOK s j t ∧ OwnRel p t o (f.get j) ∧ (W2.copyTy p t = true → o = true)) ∨
    (∃ t, e = .held t ∧ LocOK s j t) ∨
    (∃ r, e = .ref r ∧ RefLocM s j r ∧ RefOK r ∧
      PhiRef s f (DeadH p s f) (nuOf bs Γ) j false r.os) :=
  CorrN.ent h hns hn hj hk

/-- φ of reach (S1b): what `check₂`'s reach of `os` names by level is, through `nuOf`, in weir's
reach of what `os`'s levels map into. -/
theorem corr_reach {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {os : List W2.Node} {W : List Nat}
    (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hmc : MaskCl Γ mk) (hos0 : ValCl mk os)
    (hos : ∀ n, W2.Node.loc n ∈ os → ∃ j, nuOf bs Γ n = some j ∧ j ∈ W) :
    ∀ n, W2.Node.loc n ∈ Γ.reach os → ∃ j, nuOf bs Γ n = some j ∧ j ∈ f.reach W := by
  intro n hn
  refine (KW.Soundness.Ctx.reachF_ind
    (fun o => ∀ n, o = .loc n → (∃ j, nuOf bs Γ n = some j ∧ j ∈ f.reach W) ∧ maskAt mk n = false)
    ?_ _ _ ?_ _ hn n rfl).1
  · intro m r hm he o ho n' hn'
    subst hn'
    obtain ⟨⟨j, hj, hjw⟩, hmm⟩ := hm m rfl
    rcases corr_ent h hns he hj hmm with ⟨_, _, e, -⟩ | ⟨_, e, -⟩ | ⟨r', e, -, -, hφ⟩
    · cases e
    · cases e
    · cases e
      obtain ⟨j', hj', ho'⟩ := hφ.2.2.1 n' (.inl ho)
      exact ⟨⟨j', hj', Flow.reach_closed hjw ho'⟩, hmc m _ he hmm n' ho⟩
  · intro o ho n' hn'
    subst hn'
    obtain ⟨j, hj, hjw⟩ := hos n' ho
    exact ⟨⟨j, hj, Flow.reach_start hjw⟩, hos0 n' ho⟩

theorem ctx_find_mem : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e → (x, e) ∈ Γ
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    simp only [W2.Ctx.find] at h
    split at h
    · rename_i hy; cases h; simp at hy; subst hy; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ctx_find_mem h)

set_option maxHeartbeats 800000 in
/-- `check₂`'s aliveness from weir's quiet `checkDeps` (S1b): no dead node among what `id`'s origins
reach makes the borrow `x` it maps to alive. Under a mask (a guard's view), what an unmasked borrow
reaches is unmasked (`MaskCl`, G2 (a)). -/
theorem corr_alive {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    {r : W2.RefE} (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.loc id)) (hf : Γ.find x = some (.ref r))
    (hm : maskOf Γ mk x = false) (hmc : MaskCl Γ mk)
    (hq : ∀ o ∈ f.reach (f.orig id), o ≠ id → DeadF p s f o = false)
    (hbi : id ∈ locIds (binds s.ctx)) : Γ.alive p r.os = true := by
  have hφ := corr_find_phi h hx hb hf
  have hkx : ∃ nx, Γ.ent nx = some (.ref r) ∧ maskAt mk nx = false := by
    obtain ⟨nx, hnx, hex⟩ := find_lvl_mc hf
    exact ⟨nx, hex, by rw [← maskOf_maskAt (CorrN.len h) hnx]; exact hm⟩
  obtain ⟨nx, hex, hkx⟩ := hkx
  rw [hm] at hφ
  obtain hrl : RefLocM s id r ∧ RefOK r := by
    rcases corr_find_loc h hx hb with ⟨t, -, hc⟩ | ⟨r', hf', hl, hr, -⟩
    · exfalso
      rcases hc with ⟨-, h'⟩ | ⟨-, ⟨o, h', -⟩ | ⟨h', -⟩⟩ <;> rw [hf] at h' <;> cases h'
    · rw [hf] at hf'; cases hf'; exact ⟨hl, hr⟩
  have hst : W2.Node.stale ∉ r.os := fun hs => (hφ.2.2.2.1 rfl hs).not_quiet hq
  have hdh : ∀ j, DeadH p s f j → j ∈ f.reach (f.orig id) → False := fun j hj hjw =>
    hj.not_quiet_bound hjw hq hbi
  unfold W2.Ctx.alive W2.Ctx.reach
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨hl, hns', hlc, hmo⟩ := KW.Soundness.Ctx.reachF_ind (Γ := Γ)
    (fun o => LocNode o ∧ o ≠ .stale ∧
      (∀ m, (o = .loc m ∨ o = .variant m none) → ∃ j, nuOf bs Γ m = some j ∧ j ∈ f.reach (f.orig id)) ∧
      ∀ m, o = .loc m → maskAt mk m = false)
    (fun m r' hm he o ho => by
      obtain ⟨j, hj, hjw⟩ := hm.2.2.1 m (.inl rfl)
      have hmm := hm.2.2.2 m rfl
      rcases corr_ent h hns he hj hmm with ⟨_, _, e, -⟩ | ⟨_, e, -⟩ |
        ⟨r'', e, -, hr'', hφ'⟩
      · cases e
      · cases e
      · cases e
        refine ⟨hr''.1 o ho, fun hs => hdh _ (hφ'.2.2.2.1 rfl (hs ▸ ho)) hjw,
          fun m' hm' => ?_, fun m' hm' => hmc m r' he hmm m' (hm' ▸ ho)⟩
        obtain ⟨j', hj', ho'⟩ := hφ'.2.2.1 m' (hm'.elim (fun e => .inl (e ▸ ho)) (fun e => .inr (e ▸ ho)))
        exact ⟨j', hj', Flow.reach_closed hjw ho'⟩)
    _ _
    (fun o ho => ⟨hrl.2.1 o ho, fun hs => hst (hs ▸ ho), fun m hm => by
      obtain ⟨j, hj, ho'⟩ := hφ.2.2.1 m (hm.elim (fun e => .inl (e ▸ ho)) (fun e => .inr (e ▸ ho)))
      exact ⟨j, hj, Flow.reach_start ho'⟩, fun m hm => hmc nx r hex hkx m (hm ▸ ho)⟩) o ho
  cases o with
  | ext | frame => rfl
  | stale => exact absurd rfl hns'
  | loc m =>
    obtain ⟨j, hj, hjw⟩ := hlc m (.inl rfl)
    have hlt := nuOf_lt hj
    obtain ⟨e, he⟩ : ∃ e, Γ.ent m = some e := by
      simp only [W2.Ctx.ent, Option.map_eq_some_iff]
      exact ⟨_, _, List.getElem?_eq_getElem (by simpa using hlt), rfl⟩
    simp only [W2.Ctx.nodeOk, he]
    rcases corr_ent h hns he hj (hmo m rfl) with ⟨t, o, rfl, hlo, ho, hcp⟩ | ⟨t, rfl, -⟩ |
      ⟨r', rfl, -⟩
    · by_cases hji : j = id
      · subst hji
        exfalso
        obtain ⟨l, hl1, -, hlt1, htl⟩ := hlo
        cases hmu : r.mu
        · obtain ⟨l', hl2, -, hlt2, hrt, -⟩ := hrl.1.ok hmu
          rw [hl1] at hl2; cases hl2
          rw [hlt1] at hlt2
          cases t <;> cases hrty : r.ty <;> simp_all [CTy.of, W2.isRefTy, tyL, W2.tyW2]
        · obtain ⟨l', u, hl2, -, -, hlt2, -⟩ := hrl.1.2 hmu
          rw [hl1] at hl2; cases hl2
          rw [hlt1] at hlt2
          cases t <;> simp_all [CTy.of, tyL, W2.tyW2]
      · have hd := hq j hjw hji
        obtain ⟨-, hk⟩ := hlo.getD
        simp only [DeadF, hk, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
          Bool.not_eq_eq_eq_not, Bool.not_false] at hd
        have htl : tyL t := by obtain ⟨_, _, _, _, h⟩ := hlo; exact h
        rcases hd with hd | hd
        · simp [ho.1 hd]
        · rw [hlo.getD.1] at hd
          have : W2.copyTy p t = true := by
            rw [copy_of p t htl]; simpa [Check.LKind.isNode] using hd
          simp [this]
    · rfl
    · rfl
  | variant m g =>
    cases g with
    | none =>
      obtain ⟨j, hj, -⟩ := hlc m (.inr rfl)
      simpa [W2.Ctx.nodeOk] using nuOf_lt hj
    | some _ => simp_all [LocNode]
  | _ => simp_all [LocNode, W2.Ctx.nodeOk]

end KW.Refine
