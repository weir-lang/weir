/-
Kernel W₂: the sub-fragment of Kernel W that the soundness proof covers (core.md §9 "Proofs"),
and `check₂`, the kernel checker that proof is about. `check₂` also checks W₃'s suspension
(`KW/W3.lean`: `linear`/`once` ops and clauses, `resume`, `cancel`); `w2_sound` covers the
programs in W₂ (`inW2`), where those rules are unreachable.

W₂ is W₁ (straight-line ownership with `on_abort` guards) plus `with` of handlers without fields
that are not `shared`, whose clauses are `tail`, `fallible`, `raise` or `terminal`, with
`finally`/`finally[c]`, and `abort(v)`. Function bodies, clause bodies, `finally` and drop glue
use literals, `coin()`, reads of locals, `let`, `;`, `if`, arithmetic and comparison, struct
literals, `destroy`, `discard`, `forget`, `event`, calls (with capability arguments), performs,
`e on_abort { g }`, `with` and `abort(v)`. W₁ is the W₂ programs without `with`; W₀ the W₁
programs without guards.

`check₂` covers all of W₂. An abort ends at the root, at the `with` of the handler whose
`fallible`/`raise` op it performs, or, from `abort(v)` in a `fallible` clause, at that clause's
own `with`; a `with` it crosses runs its `finally` as cleanup on the way.

`check₂` is not the transcription `KW.check`: it is a simpler judgment over the same rules,
written so that the proof can follow it (§9 allows this). Where it rejects a program that weir
accepts, `model/diff.sh` lists the case under its named class. It is sound on its own:
`KW.Soundness.w2_sound` does not assume `check p = []`. It reads a certificate `C` that `kw`
computes from `KW.check` and a search (`KW.W2.certify`), and the soundness theorem holds for
every certificate it accepts:
- `C.bounds`: per function, the signature each capability parameter is checked under (R-Bound:
  inferred, or declared on a `pub` one), without the aborting ops the body never aborts through
  (decision 341; a body that performs one fails to check); a call checks each supplied
  capability against it;
- `C.handlers`: the (handler, capability signatures) pairs `with` may install, each with the
  type its `with` takes from a clause, the capabilities its clauses and its `finally` abort
  through (the `with`'s escaping edges) and whether `finally` may abort (`HCert`, decision 130);
  `check₂` checks every pair's clauses and `finally` under its signatures, those a `with`
  supplies. A pair's
  clauses may install other pairs, or itself: the certificate is checked as a whole, not built
  from below, and the proof needs only that every pair in it checks.

The judgment, per expression: `chk p C Γ e = some ⟨T, Γ', A⟩` types `e` at `T` in the context
`Γ` (locals with their ownership, locals a guard holds, and capabilities by signature), leaves
the context `Γ'`, and lists in `A` its abort points (`Arr`): the capability name the abort goes
through (`self` for `abort(v)`), what the abort point owns, and the `abort(v)` operand's type.
`T = .never` means `e` does not complete normally; what follows it is not checked (weir's dead
flow). Its rules, with weir's rule names:
- a read of a local moves it unless its type is copy, and needs it owned (W-Move);
- a `let`'s local, a function's or clause's parameters and every statement value must be
  consumed when their scope ends if their type must be destroyed (R-Linear, W-ExplicitDrop);
- `if` joins its branches' contexts: a must-destroy local owned on one side only is rejected;
- `destroy` takes any non-linear value, `discard` a linear one (R-Linear, R-Forget), `forget` a
  `forget` value (R-Forget) or a capability token, which it leaves usable as weir does; of a copy
  value they consume a copy, and the local keeps its value and stays owned (decisions 124, 130);
- a bitcopy struct is `forget` and has no drop glue (R-Kinds), so that copy runs nothing;
- a capability's signature gives each op's kind: the kind of the handler's clause, the root's,
  or a function's bound (R-Bound). A perform of a `fallible`/`raise` op (W₃: or `once`) is an
  abort point through its capability, and of a `raise`/`terminal` op does not return. A call
  checks each supplied signature against the callee's bound (stricter or equal kinds, R-Bound),
  and is an abort point through each capability argument whose supplied signature aborts on an
  op the bound lists at an aborting kind, as weir takes the edge from the supplied kind
  (decision 130) and only for the ops the callee aborts through (decision 341);
- an abort point needs every local bound inside the `with` it ends at that must be destroyed
  consumed or held by a guard (R-Edge per target, W-ExplicitDrop, R-OnAbort); locals outside
  that `with` survive it;
- an operand that may abort needs every operand evaluated before it to need no destruction
  (pending operands, decision 61);
- `x on_abort { g }`: `g` sees only the locals it names (`fv g`), owned as before the guard, and
  everything else unowned; it cannot abort, its value is `()` or `!`, and if it completes it has
  consumed every local it holds that must be destroyed (R-OnAbort, cleanup-escape). `x` runs with
  those locals held (`Entry.held`): owned, readable if copy, and otherwise untouchable, so a
  crossed guard finds them where it left them (W-GuardMoved). When `x` completes they are owned
  again. An abort out of `x` arrives with what `g` leaves, so it must owe nothing unguarded at
  all, even outside its target's `with`, which weir does not require (corpus.md §5.Q);
- `with c = H[cs] { b }`: `b` runs with `c` bound at `H`'s signature (its clauses' kinds);
  every op has a clause at its declared kind or a stricter one (R-Conform), with the op's
  parameter types; a clause's parameters end with it. Per kind: a `tail` clause returns the op's
  result and does not abort; a `terminal` one does not return or abort (terminal-return); a
  `fallible` one returns the op's result, or `abort(v)`s to its own `with` with a value of the
  `with`'s type (decision 62); a `raise` one runs at the `with` after the unwind, so its value is
  the `with`'s. A clause may also abort through the handler's capabilities (R-With: the `with`'s
  escaping edges, from every abort point that ends at it). `abort(v)` outside a `fallible` clause
  is rejected (W-Abort). The `with`'s value is the body's, an `abort(v)` operand's or a `raise`
  clause's, all of one type; the context after it joins the body's exit with every context an
  abort arrives with (decision 42, weir's `mergeAborted`). `finally` is a `tail` context: its
  value needs no destruction, it aborts only through the handler's capabilities (not its own
  `finally[c]`, whose `with` is gone: R-finally-raise-own), and if it may abort, nothing may
  abort past the `with` (it would run as cleanup, R-OnAbort, cleanup-escape), and, when the
  `with` can complete (its type is not `!`), the `with`'s value and every local owned after it
  are as at an abort point (R-Edge);
- drop glue cannot abort and returns `()` (R-DropRow), for every struct: weir checks every
  struct's glue once since decision 125 (corpus.md §5.Q, R-glue-unreached-ill-typed);
- W₃ (`KW/W3.lean`): every kind is performable; a `linear` perform has no abort point, a `once`
  perform is one through its capability (its continuation may be cancelled, which unwinds the
  captured frames to the `with`: core.md §1.2's S, A edges), so `kindAb` is the aborting kinds
  `fallible`, `raise`, `once`, and calls, bounds and escapes read it. A `linear`/`once` clause
  binds `cont k : Cont[op result, clause kind]` innermost, owned, has type `!` and aborts only
  through the handler's capabilities. `resume k(v)` takes an owned `Cont[T, _]` and a `v : T`;
  `cancel k` an owned `Cont[_, once]`; after either every local that must be destroyed is
  consumed (the clause ends) and the type is `!`. A clause that may cancel requires the `with`'s
  type to be `()` (`cancels`). A `Cont` local is never read as a value. `finally[c]` sees its own
  capability without its suspending ops (`finSig`: the delimiter is gone, R-finally-suspend-own);
- W₄ (`KW/W4.lean`, docs/research/w4-kernel.md §2 and §7): a local of type `&T` is a borrow
  (`Entry.ref`), copied, usable while its origins (`Node`s at context levels, `Out.os`) are
  alive; `&x`, `&self.f`, `*q`, `x = e`, `self.f = e`, `*b = e` through a `match &mut` binder,
  and `match &q`/`&mut q`, whose binders borrow the payloads. A scope end kills the borrows that
  reach it (`Ctx.prune`) and rejects a value that does (R-Escape). In a program with handler
  state every capability is an instance (`Entry.inst`) and a clause's `self` is `Entry.selfS`;
  `with` arguments set the fields (distinct names, W-Name), `finally` owns the non-copy ones and
  consumes those that must be destroyed (a handler without `finally` has no such field), and may
  not enter its own instance once it moved a field a clause names (W-Move, `Ctx.reentryOk`).
  A use that may enter an exclusive instance (`Ctx.use`: a perform, a call given
  capabilities, `finally` at a `with`'s exit) kills every borrow of its state the context holds
  and rejects one it is handed, a pending operand's or one a guard names (R-Loan, decision 144);
  any entry kills the payload borrows into its state (R-ShapeStable). Loan pairs between
  capability parameters, result borrows and receiver modes are certificate entries.
-/
module

public import KW.Semantics
public import KW.Check

@[expose] public section

namespace KW.W2

/-- A capability as code given it sees it: its effect, and per op the kind of the handler
behind it, or a bound on it (weir's `CapSig`, cut to what the fragment's monitors observe). -/
structure Sig where
  effect : String
  kinds : List (String × Kind)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A dependency node (w4-kernel.md §2): what a borrow's validity rests on. `n` is a context
*level*, the position from the bottom of the context, stable while scopes are pushed. `loc n`:
the local at `n`; `state n`: the state of the instance at `n` (a capability, or `self`; of a
parameter, of what it reaches as well); `field n f`: field `f` of `self` at `n` (dead once
`finally` moved it out); `variant n f`: the current variant of the storage at `n` (of field `f` of
`self` for `some f`, of an instance's state or a local for `none`), which a write or an entry
that may change it kills; `frame`: a clause's perform site; `ext`: what a function's borrow
parameters point into; `variantOut`: the current variant of the storage `ext` or `frame` stands
for, which nothing leaving the unit may reach (R-ShapeStable clause 6, weir's `variant_storage` of
a referent or frame node); `shared`: storage reached through a non-unique path (a `shared`
handler's state, R-ShapeStable); `stale`: dead. -/
inductive Node
  | loc (n : Nat)
  | state (n : Nat)
  | field (n : Nat) (f : String)
  | variant (n : Nat) (f : Option String)
  | frame
  | ext
  | variantOut
  | shared
  | stale
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A local of type `&T` (`ty`): copy, so never moved; it is usable while its origins `os` are
alive. `mu`: a `match &mut` binder, read only under `*`; `held`: a guard names it, or it is an
evaluated operand still pending, so no use may kill it. -/
structure RefE where
  ty : Ty
  os : List Node
  mu : Bool
  held : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What an op result of an instance may borrow (`WithFacts.results`): its state, the state of
an instance its clauses reach (Δ_inst), the perform site's frame. -/
structure OpRes where
  state : Bool := false
  inst : Bool := false
  frame : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A capability in a program with handler state: its signature, whether its receiver is
`shared`, the levels its instance reaches (`some`, closed: a `with`'s, from the capabilities it
was supplied; `none`: a parameter, whose reach is unknown), per op what a result borrows
(`none`: unknown), and the parameter levels whose state a borrow may keep across an entry of this
one (the unit's loans, a parameter's). -/
structure InstE where
  sig : Sig
  shared : Bool
  reach : Option (List Nat)
  res : Option (List (String × OpRes))
  keep : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the context says of a name: a local with its type and whether this path owns it, a
local an enclosing guard holds (owned, and consumed by the guard if an abort crosses it), a
capability by its signature, or a binding no W₂ expression may use (`self`). W₄ adds a local of
borrow type (`ref`), a capability of a program with handler state (`inst`), and `self` of a
handler with fields (`selfS`: its name, and in `finally` which non-copy fields it still owns). -/
inductive Entry
  | loc (t : Ty) (owned : Bool)
  | held (t : Ty)
  | cap (s : Sig)
  | other
  | ref (r : RefE)
  | inst (i : InstE)
  | selfS (h : String) (own : Option (List (String × Bool)))
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Innermost first, as the interpreter's `Env`. -/
abbrev Ctx := List (String × Entry)

def Ctx.find : Ctx → String → Option Entry
  | [], _ => none
  | (y, e) :: Γ, x => if y == x then some e else Ctx.find Γ x

def RefE.kill (r : RefE) : RefE := { r with os := [.stale] }

/-- No longer owned; a borrow is dead (a guard's view of a local it does not name), unless it is
held: a borrow operand pending in a call's arguments (`chkArgs`), which the call still reads after
this, so a use here that would invalidate it is R-Loan, as at any other use (decision 682). -/
def Entry.disown : Entry → Entry
  | .loc t _ => .loc t false
  | .ref r => if r.held then .ref r else .ref r.kill
  | .selfS h (some fs) => .selfS h (some (fs.map fun (f, _) => (f, false)))
  | e => e

/-- The innermost binding of `x` no longer owns its value. -/
def Ctx.disown : Ctx → String → Ctx
  | [], _ => []
  | (y, e) :: Γ, x => if y == x then (y, e.disown) :: Γ else (y, e) :: Ctx.disown Γ x

/-- Owned again: a moved local re-initialised (`Ctx.reinit`). -/
def Entry.reown : Entry → Entry
  | .loc t _ => .loc t true
  | e => e

/-- The innermost binding of `x` owns its value again. -/
def Ctx.reown : Ctx → String → Ctx
  | [], _ => []
  | (y, e) :: Γ, x => if y == x then (y, e.reown) :: Γ else (y, e) :: Ctx.reown Γ x

/-- Must be destroyed or consumed before it is dropped (`must_destroy`): a linear struct, one
with drop glue or holding what must be destroyed, or a continuation or queue; an enum as weir's
checker says; a box, in the heap or in a region (WR, decision 101: every box is destroyed or
moved). -/
def md (p : Program) : Ty → Bool
  | .struct n => isLinear p n || needsDrop p n || Check.heldAny p (Check.ownsOne p) (.struct n)
  | .cont .. | .queue .. => true
  | .enum n => Check.mustDestroy p (.enum n)
  | .box _ | .rbox .. => true
  | _ => false

/-- Reading copies instead of moving (WR: a `Ref` is copied, R-RegionRef). -/
def copyTy (p : Program) : Ty → Bool
  | .unit | .int | .bool | .str => true
  | .struct n => bitcopy p n
  | .enum n => Check.isCopy p (.enum n)
  | .rref .. => true
  | _ => false

/-- A box's destruction kind is its contents' (WR); an owner and a `Ref` are `forget`. -/
def destrTy (p : Program) : Ty → Destr
  | .struct n => ((findStruct p n).map (·.destr)).getD .forget
  | .enum n => Check.destr p (.enum n)
  | .cont .. | .queue .. => .linear
  | .box t | .rbox _ t => destrTy p t
  | _ => .forget

def anyMd (p : Program) (ts : List Ty) : Bool := ts.any (md p)

def isCont : Ty → Bool
  | .cont .. => true
  | _ => false

/-- The fields of handler `h` that `finally` still owns (`fs`) and that must be destroyed. -/
def selfOwes (p : Program) (h : String) (fs : List (String × Bool)) : Bool :=
  ((findHandler p h).map fun hd => hd.fields.any fun q => (fs.lookup q.name).getD false && md p q.ty).getD false

/-- No local that must be destroyed is still owned, held or not. -/
def Entry.free (p : Program) : Entry → Bool
  | .loc t o => !(o && md p t)
  | .held t => !md p t
  | .selfS h (some fs) => !selfOwes p h fs
  | _ => true

def Ctx.mdFree (p : Program) (Γ : Ctx) : Bool := Γ.all fun (_, e) => e.free p

/-- R-Edge at an abort point: every owned local that must be destroyed is held by a guard, which
consumes it when the abort crosses it. -/
def Entry.guarded (p : Program) : Entry → Bool
  | .loc t o => !(o && md p t)
  | .selfS h (some fs) => !selfOwes p h fs
  | _ => true

def Ctx.abortFree (p : Program) (Γ : Ctx) : Bool := Γ.all fun (_, e) => e.guarded p

/-- R-Edge at an abort point that ends at the `with` (or clause) behind `c`: the locals bound after
it, those above its entry, are consumed or held by a guard. Locals outside that `with` survive. -/
def Ctx.abortFreeTo (p : Program) : Ctx → String → Bool
  | [], _ => true
  | (y, e) :: Γ, c => if y == c then true else e.guarded p && Ctx.abortFreeTo p Γ c

/-- Some field of handler `h` named `f` must be destroyed (an unknown handler: any field may). -/
def fieldMd (p : Program) (h f : String) : Bool :=
  ((findHandler p h).map fun hd => hd.fields.any fun q => q.name == f && md p q.ty).getD true

/-- `finally`'s fields join as locals do (weir's `merge_paths` over `self_fields`): the same fields
in the same order, ownership ANDed, a field that must be destroyed owned on one path only
rejected. -/
def joinFields (p : Program) (h : String) :
    List (String × Bool) → List (String × Bool) → Option (List (String × Bool))
  | [], [] => some []
  | (f, a) :: fs, (g, b) :: gs =>
    if f = g ∧ (a = b ∨ fieldMd p h f = false) then (joinFields p h fs gs).map ((f, a && b) :: ·)
    else none
  | _, _ => none

/-- A clause's `self` (`none`) joins with itself; `finally`'s by `joinFields`. -/
def joinOwn (p : Program) (h : String) :
    Option (List (String × Bool)) → Option (List (String × Bool)) →
      Option (Option (List (String × Bool)))
  | none, none => some none
  | some fs, some gs => (joinFields p h fs gs).map some
  | _, _ => none

def Entry.join (p : Program) : Entry → Entry → Option Entry
  | .loc t a, .loc u b =>
    if t = u ∧ (a = b ∨ md p t = false) then some (.loc t (a && b)) else none
  | .held t, .held u => if t = u then some (.held t) else none
  | .cap s, .cap s' => if s = s' then some (.cap s) else none
  | .other, .other => some .other
  | .ref a, .ref b =>
    if a.ty = b.ty ∧ a.mu = b.mu ∧ a.held = b.held then some (.ref { a with os := (a.os ++ b.os).eraseDups })
    else none
  | .inst a, .inst b => if a = b then some (.inst a) else none
  | .selfS h a, .selfS g b => if h = g then (joinOwn p h a b).map (.selfS h) else none
  | _, _ => none

/-- Two paths' contexts meet (weir's `merge_paths`): ownership is ANDed, and a must-destroy local
owned on one path only is rejected (R-Linear, W-ExplicitDrop at the join). -/
def Ctx.join (p : Program) : Ctx → Ctx → Option Ctx
  | [], [] => some []
  | (x, a) :: Γ, (y, b) :: Δ =>
    if x == y then
      match a.join p b, Ctx.join p Γ Δ with
      | some e, some r => some ((x, e) :: r)
      | _, _ => none
    else none
  | _, _ => none

/-! ## Guards -/

/-- The local a place is rooted at (`self` for a field of `self`). -/
def placeName : Place → String
  | .var x => x
  | .selfField _ => "self"
  | .deref q | .field q _ | .gen _ q => placeName q

mutual
/-- The locals an expression names free: what an `on_abort` block reads or consumes. Calls and
performs name their capabilities, not locals; a `with` binds its capability name. -/
def fv : Expr → List String
  | .read _ (.var x) | .destroy _ x | .discard _ x | .forget _ x => [x]
  | .read _ q | .borrow _ q => [placeName q]
  | .assign _ q e => placeName q :: fv e
  | .let_ _ x _ a b => fv a ++ (fv b).filter (· != x)
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => fv a ++ fv b
  | .if_ _ c t e => fv c ++ fv t ++ fv e
  | .event _ e | .abort _ e => fv e
  | .resume _ k e => fv e ++ [k]
  | .cancel _ k => [k]
  | .call _ _ _ _ args | .perform _ _ _ args => fvs args
  | .with_ _ c _ _ args body => fvs args ++ (fv body).filter (· != c)
  | .variant _ _ _ args => fvs args
  | .match_ _ none x pats bodies => fv x ++ armsFv pats bodies
  | .match_ _ (some _) x pats bodies => fv x ++ armsFv pats bodies
  | _ => []
def armsFv : List Pat → List Expr → List String
  | pat :: pats, body :: bodies =>
    (fv body).filter (fun y => y == "_" || !pat.binders.any (·.1 == y)) ++ armsFv pats bodies
  | _, _ => []
def fvs : List Expr → List String
  | [] => []
  | e :: es => fv e ++ fvs es
end

/-- A guard holds an owned local it names; a borrow local it names stays as it is (the guard runs
on each abort's own context, so the guarded code may assign or kill it: decision 333). -/
def Entry.hold : Entry → Entry
  | .loc t true => .held t
  | e => e

/-- What the guarded expression runs in: the owned locals named `H` are held. -/
def Ctx.hold (Γ : Ctx) (H : List String) : Ctx :=
  Γ.map fun (y, e) => (y, if H.contains y then e.hold else e)

/-- What the guard's install-time check runs in: the locals named `H` as they are, every other
local unowned. -/
def Ctx.view (Γ : Ctx) (H : List String) : Ctx :=
  Γ.map fun (y, e) => (y, if H.contains y then e else e.disown)

def Entry.restore : Entry → Entry → Entry
  | .held t, .loc .. => .loc t true
  | a, _ => a

/-- `Γ` after the guarded expression, with the locals the guard held owned again: those held in
`Γ` that were not held in the context `Δ` before the guard. -/
def Ctx.restore : Ctx → Ctx → Ctx
  | (y, a) :: Γ, (_, b) :: Δ => (y, a.restore b) :: Ctx.restore Γ Δ
  | Γ, _ => Γ

/-! ## Kinds and signatures -/

/-- How the root runs an op of the effect its instance serves (`perform`'s `.root` arm). -/
inductive RootOp
  | aborts | halts | returns | none
  deriving Repr, BEq, DecidableEq, Inhabited

def rootOp (eff : String) : RootOp :=
  if eff = "Throw" then .aborts
  else if eff = "Panic" ∨ eff = "Fatal" ∨ eff = "Process" then .halts
  else if eff = "Signal" ∨ eff = "Stderr" ∨ eff = "Stdout" ∨ eff = "Alloc" ∨ eff = "Free" then .returns
  else .none

/-- The kind at which the root serves every op of an effect. -/
def rootKind (eff : String) : Option Kind :=
  match rootOp eff with
  | .aborts => some .raise
  | .halts => some .terminal
  | .returns => some .tail
  | .none => none

/-- R-Conform's order: a clause of kind `c` may serve an op of kind `d` (equal, or stricter). -/
def kindLe (d c : Kind) : Bool :=
  d == c || match d, c with
    | .raise, .terminal | .fallible, .tail | .once, .linear | .once, .tail | .linear, .tail => true
    | _, _ => false

/-- The kinds W₂ performs: those that never suspend. -/
def kindW2 : Kind → Bool
  | .tail | .fallible | .raise | .terminal => true
  | _ => false

/-- A kind that suspends: the perform captures its continuation. -/
def kindS : Kind → Bool
  | .linear | .once => true
  | _ => false

/-- An op of this kind is an abort point (an A edge, core.md §1.2): `fallible`/`raise` abort, a
`once` continuation may be cancelled, which unwinds to the `with`. -/
def kindAb : Kind → Bool
  | .fallible | .raise | .once => true
  | _ => false

theorem kindLe_trans {a b c : Kind} (h1 : kindLe a b = true) (h2 : kindLe b c = true) :
    kindLe a c = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

/-- An aborting kind is below only itself. -/
theorem kindLe_ab_eq {a b : Kind} (h : kindLe a b = true) (hb : kindAb b = true) : a = b := by
  cases a <;> cases b <;> revert h hb <;> decide

def findEffect (p : Program) (eff : String) : Option EffectDecl := p.effects.find? (·.name == eff)

def effOps (p : Program) (eff : String) : List OpDecl := ((findEffect p eff).map (·.ops)).getD []

def findOp (p : Program) (eff op : String) : Option OpDecl :=
  (findEffect p eff).bind (·.ops.find? (·.name == op))

/-- A perform's type: an op that does not return is `!`. -/
def opTy (k : Kind) (od : OpDecl) : Ty :=
  match k with
  | .raise | .terminal => .never
  | _ => od.ret

def Sig.ab (s : Sig) : Bool := s.kinds.any fun (_, k) => kindAb k

/-- `s` satisfies the bound `b` (R-Bound): same effect, and every op `b` names is served at its
kind or a stricter one. -/
def Sig.sat (s b : Sig) : Bool :=
  s.effect == b.effect && b.kinds.all fun (op, kb) => (s.kinds.lookup op).any (kindLe kb ·)

/-- The root's signature for an effect (`rootSig`). -/
def rootSig (p : Program) (eff : String) : Sig :=
  ⟨eff, (effOps p eff).map fun od => (od.name, (rootKind eff).getD .tail)⟩

/-- A capability parameter's declared bound: each op at the kind written for it, else its
declared kind. -/
def capSig (p : Program) (cp : CapParam) : Sig :=
  ⟨cp.effect, (effOps p cp.effect).map fun od =>
    (od.name, ((cp.bound.kinds.lookup od.name).filter (kindLe od.kind ·)).getD od.kind)⟩

/-- What a `with` binds: the handler's clause kinds. -/
def handlerSig (p : Program) (h : HandlerDecl) : Sig :=
  ⟨h.effect, (effOps p h.effect).map fun od =>
    (od.name, ((h.clauses.find? (·.op == od.name)).map (·.kind)).getD od.kind)⟩

/-! ## The certificate -/

/-- A handler `with` may install with these capability signatures; under them, per clause the
capabilities it aborts through and by which of their ops (`escs`: `(op, j, op')`, the clause of
`op` aborts through capability `j` by its `op'`; the `with`'s escaping edges), the same of its
`finally` (`finEscs`: `(j, op')`), and whether `finally` may abort (unused without one). Each is an
upper bound on what the pair's check finds. -/
structure HCert where
  handler : String
  sigs : List Sig
  /-- The type the `with` takes from a clause: an `abort(v)` operand or a `raise` clause's value
  (weir's `clauseWithTy`), `!` if none. -/
  wty : Ty
  escs : List (String × Nat × String)
  finEscs : List (Nat × String)
  finAb : Bool
  /-- W₄: per op, what a result borrows (`WithFacts.results`). -/
  results : List (String × OpRes) := []
  /-- W₄: `(a, b)`: a borrow of the state of capability `a` (the own instance is index
  `sigs.length`) may be held across an entry of `b` in the clauses or `finally` (`WithFacts`'
  loans, by index), which each `with` checks against what it supplies (`siteLoans`). -/
  loans : List (Nat × Nat) := []
  /-- W₄: per capability parameter, whether its receiver is `shared` (the bound's `shared`): its
  state may be borrowed across an entry of it, and each `with` must supply a `shared` instance. -/
  modes : List Bool := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What `check₂` reads beside the program: per function, the signatures its capability
parameters are checked under (`bounds`, default: their declared bounds) and those a call to it
takes abort points by (`calls`, default: `bounds`): the same bounds without the aborting ops the
function never aborts through (decision 341; a body is checked at its full bounds, since a clause
of a handler it installs may consult an op its body never runs, decision 747); the handler pairs
`with` may install; W₄: per function, the loans between its capability parameters (`(a, b)`: a
borrow of `a`'s state may be held across an entry of `b`, `Summary.loans`), which each call checks
against what it supplies, and the capability parameters whose state its result may borrow
(`Summary.borrowsCaps`), and per capability parameter whether its bound is `shared`, which each
call checks against what it supplies. -/
structure Cert where
  bounds : List (String × List Sig) := []
  calls : List (String × List Sig) := []
  handlers : List HCert := []
  loans : List (String × List (Nat × Nat)) := []
  borrows : List (String × List Nat) := []
  modes : List (String × List Bool) := []
  deriving Repr, Inhabited

/-- A function is checked under the certificate's signatures for it; without an entry, `main`
under the root's and any other function under its declared bounds. -/
def fnSigs (p : Program) (C : Cert) (fd : FnDecl) : List Sig :=
  match C.bounds.lookup fd.name with
  | some bs => bs
  | none => if fd.name = "main" then fd.caps.map (rootSig p ·.effect) else fd.caps.map (capSig p)

/-- The bounds a call to a function takes its abort points by, and its body aborts only by: the
certificate's, else those it is checked under. -/
def fnCalls (p : Program) (C : Cert) (fd : FnDecl) : List Sig :=
  match C.calls.lookup fd.name with
  | some bs => bs
  | none => fnSigs p C fd

/-! ## The judgment -/

def binTy : BinOp → Ty
  | .add | .sub => .int
  | _ => .bool

/-- An abort point as the code around it sees it: it ends at the `with` behind `cap` (`"self"`: the
`with` of the clause it runs in); `ctx` asks no more than the abort point's context does
(`Ctx.Le`), in the shape of the context the code started in, so it is what the abort arrives with
(decision 42); `val` is the operand type of `abort(v)`, `!` for an op or a call; `ops` the ops of
`cap` whose clauses the abort runs (a perform's op, the aborting ops a callee may abort through,
those a clause escapes by; none for `self`), whose clauses' own escapes the `with` behind `cap`
takes from here. -/
structure Arr where
  cap : String
  ctx : Ctx
  val : Ty
  ops : List String
  deriving Repr, Inhabited

/-- The record once the innermost local of its context has ended. -/
def Arr.tail (r : Arr) : Arr := { r with ctx := r.ctx.tail }

/-- The type, the context after, the abort points that leave the expression, and (W₄) what the
value borrows: its origins, meaningful for a value of borrow type only. -/
structure Out where
  ty : Ty
  ctx : Ctx
  arr : List Arr
  os : List Node
  deriving Repr, Inhabited

/-- The expression may abort. -/
def Out.ab (o : Out) : Bool := !o.arr.isEmpty

/-- A borrow type: the only W₄ types whose values borrow, `&T` and (round r8100, decision 8120)
the type of `&mut x`. -/
def isRefTy : Ty → Bool
  | .ref _ | .refMut _ => true
  | _ => false

/-- The type of `&mut x` (decision 8120): its value writes, so a `let` binds it to a writing
entry (`bindE`), which is read only under `*` (`RefE.mu`). -/
def isMutRef : Ty → Bool
  | .refMut _ => true
  | _ => false

/-- A borrow type read as shared: what a writing entry records as its type. -/
def shareTy : Ty → Ty
  | .refMut u => .ref u
  | t => t

/-- The payload types of a W₂ enum: scalars. -/
def payloadW2 : Ty → Bool
  | .unit | .int | .bool | .str => true
  | _ => false

/-- What a value of type `t` with origins `os` borrows: nothing unless `t` is a borrow type. -/
def tyOs (t : Ty) (os : List Node) : List Node := if isRefTy t then os else []

/-! ## W₄: levels, origins, kills -/

/-- The entry at level `n`, counted from the bottom. -/
def Ctx.ent (Γ : Ctx) (n : Nat) : Option Entry := (Γ.reverse[n]?).map (·.2)

/-- The level of the innermost binding of `x`. -/
def Ctx.lvl (Γ : Ctx) (x : String) : Option Nat := (Γ.findIdx? (·.1 == x)).map (Γ.length - 1 - ·)

def Node.lvl : Node → Option Nat
  | .loc n | .state n | .field n _ | .variant n _ => some n
  | _ => none

/-- Origins and, transitively, what the borrow locals among them hold now (weir's `reach`). -/
def Ctx.reachF (Γ : Ctx) : Nat → List Node → List Node
  | 0, os => os
  | k + 1, os => os ++ os.flatMap fun o => match o with
    | .loc n => match Γ.ent n with
      | some (.ref r) => Γ.reachF k r.os
      | _ => []
    | _ => []

def Ctx.reach (Γ : Ctx) (os : List Node) : List Node := Γ.reachF Γ.length os

def fieldTy (p : Program) (h f : String) : Option Ty :=
  (findHandler p h).bind fun hd => (hd.fields.find? (·.name == f)).map (·.ty)

def handlerShared (p : Program) (h : String) : Bool := (findHandler p h).any (·.shared)

/-- Field `f` is one `h` declares `mut` (`HandlerDecl.mutFields`): the only fields a clause or
`finally` writes (R-SharedState, weir's `undeclared_writes`), and in a `shared` handler cells no
code borrows (R-SharedState clause 8, the cell rule, design decision 87). -/
def fieldMut (p : Program) (h f : String) : Bool := (findHandler p h).any (·.mutFields.contains f)

/-- A node still stands for live storage (weir's `isDead`, negated): a local owned or of a copy
type (a moved non-copy one is gone), held, or a borrow (whose origins `reach` follows); an
instance's state; a field `finally` still owns; a variant node not killed. -/
def Ctx.nodeOk (p : Program) (Γ : Ctx) : Node → Bool
  | .loc n => match Γ.ent n with
    | some (.loc t o) => o || copyTy p t
    | some (.held _) | some (.ref _) => true
    | _ => false
  | .state n => match Γ.ent n with
    | some (.inst _) | some (.selfS ..) => true
    | _ => false
  | .field n f => match Γ.ent n with
    | some (.selfS _ none) => true
    | some (.selfS _ (some fs)) => (fs.lookup f).getD true
    | _ => false
  | .variant n _ => decide (n < Γ.length)
  | .frame | .ext | .variantOut | .shared => true
  | .stale => false

/-- R-Escape at a use: every node the origins reach is alive. -/
def Ctx.alive (p : Program) (Γ : Ctx) (os : List Node) : Bool := (Γ.reach os).all (Γ.nodeOk p)

/-- Every borrow local reaching a `bad` node dies; `none` if one is held (an evaluated operand
still pending, or a local a guard names), which nothing may invalidate. -/
def Ctx.killIn (Δ : Ctx) (bad : Node → Bool) : Ctx → Option Ctx
  | [] => some []
  | (y, .ref r) :: Γ =>
    if (Δ.reach r.os).any bad then
      (if r.held then none else (Ctx.killIn Δ bad Γ).map ((y, .ref r.kill) :: ·))
    else (Ctx.killIn Δ bad Γ).map ((y, .ref r) :: ·)
  | (y, e) :: Γ => (Ctx.killIn Δ bad Γ).map ((y, e) :: ·)

def Ctx.kill (Γ : Ctx) (bad : Node → Bool) : Option Ctx := Ctx.killIn Γ bad Γ

/-- The origins reach storage at level `n` or above. -/
def Ctx.reachesFrom (Γ : Ctx) (n : Nat) (os : List Node) : Bool :=
  (Γ.reach os).any fun o => o.lvl.any (n ≤ ·)

/-- The origins name storage at level `n` or above directly (decision 2484): what a `let`'s value
may not hold when the scope at `n` ends, as weir checks its direct origins (R-Escape). What the
value reaches through a holder `Ctx.prune` kills, so a read of it is rejected. -/
def Ctx.osFrom (n : Nat) (os : List Node) : Bool :=
  os.any fun o => o.lvl.any (n ≤ ·)

/-- After scopes ended (leaving `Γ`): a borrow local that reaches storage that ended dies, unless it
is held (a borrow operand pending in a call's arguments, `chkArgs`). A held borrow's own origins
are older than the scopes that ended, so what it reaches that ended it reaches through a borrow
local that is not held and dies here: it is dead without being killed (decision 682). -/
def Ctx.prune (Γ : Ctx) : Ctx :=
  Γ.map fun (y, e) => match e with
    | .ref r => if Γ.reachesFrom Γ.length r.os && !r.held then (y, .ref r.kill) else (y, e)
    | e => (y, e)

/-- The instance at level `m` is exclusive: entering it conflicts with any borrow of its state
(Mode). A parameter's receiver is taken for exclusive. -/
def Ctx.excl (p : Program) (Γ : Ctx) (m : Nat) : Bool :=
  match Γ.ent m with
  | some (.inst i) => !i.shared
  | some (.selfS h _) => !handlerShared p h
  | _ => false

/-- Level `m` is a capability parameter, whose reach is unknown. -/
def Ctx.param (Γ : Ctx) (m : Nat) : Bool :=
  match Γ.ent m with
  | some (.inst i) => i.reach.isNone
  | _ => false

/-- A loan pair of the unit: entering parameter `a` keeps a borrow of parameter `m`'s state. -/
def Ctx.keeps (Γ : Ctx) (a m : Nat) : Bool :=
  match Γ.ent a with
  | some (.inst i) => i.keep.contains m
  | _ => false

/-- What a use of the capabilities at levels `ls` enters: them and what they reach. -/
def Ctx.entered (Γ : Ctx) (ls : List Nat) : List Nat :=
  ls ++ ls.flatMap fun l => match Γ.ent l with
    | some (.inst i) => i.reach.getD []
    | _ => []

/-- A use entering `E` may enter the instance at `m`: `m` is in `E`, or `m` is a parameter that a
parameter in `E` may reach, unless a loan pair says it does not. -/
def Ctx.mayEnter (Γ : Ctx) (E : List Nat) (m : Nat) : Bool :=
  E.contains m || (Γ.param m && E.any fun a => a != m && Γ.param a && !Γ.keeps a m)

/-- A node a use entering `E` invalidates: a borrow of the state of an exclusive instance it may
enter (R-Loan, decision 144's Conflict), or a payload borrow into the state of any instance it
may enter, whose clauses may write it (R-ShapeStable). -/
def Ctx.hit (p : Program) (Γ : Ctx) (E : List Nat) : Node → Bool
  | .state m => Γ.mayEnter E m && Γ.excl p m
  | .variant m _ => Γ.mayEnter E m
  | _ => false

/-- In `finally`, an entry of its own instance may run a clause that reads a field `finally`
moved out (W-Move, weir's `reentryCheck`): every field a clause names is still owned. The check
reads every `finally` `self` entry of the context by its kind, not by the name `self`, which a
local may shadow (weir's W-Name rejects such a binder, decision 271; decision 793). -/
def Ctx.reentryOk (p : Program) : Ctx → List Nat → Bool
  | [], _ => true
  | (_, .selfS hn (some fs)) :: Γ, E =>
    (!E.contains Γ.length || ((findHandler p hn).map fun h =>
      (h.clauses.flatMap fun cl => Check.selfFieldsOf cl.body).all fun f =>
        fs.lookup f != some false).getD true) && Ctx.reentryOk p Γ E
  | _ :: Γ, E => Ctx.reentryOk p Γ E

/-- R-Loan at a use entering `E` that hands it values of origins `hs`: none if a handed value
reaches a node the use invalidates (decision 147); otherwise every borrow local reaching one dies
(`kill`), which fails if one is pending or held by a guard. In `finally`, an entry of its own
instance needs every field a clause names still owned (`reentryOk`). -/
def Ctx.use (p : Program) (Γ : Ctx) (E : List Nat) (hs : List Node) : Option Ctx :=
  if !Γ.reentryOk p E || (Γ.reach hs).any (Γ.hit p E) then none else Γ.kill (Γ.hit p E)

/-- A write that may change the variant of the storage at level `n` (field `f` of `self` for
`some f`) kills the payload borrows into it. -/
def Ctx.retire (Γ : Ctx) (n : Nat) (f : Option String) : Option Ctx :=
  Γ.kill fun o => o == .variant n f

/-- A write of the local at level `n` (R-Loan *Exclusivity* clause 15, decision 6510): every
borrow reaching its storage or its variant dies. `retire` alone kills only the variant's (R-ShapeStable)
and left a shared borrow of the local live across the write, which the frozen-referent monitor
observes. -/
def Ctx.written (Γ : Ctx) (n : Nat) : Option Ctx :=
  Γ.kill fun o => o == .loc n || o == .variant n none

/-- A capability entry (an instance's or a parameter's). -/
def Entry.isCap : Entry → Bool
  | .inst _ | .cap _ => true
  | _ => false

/-- `finally`'s `self`: the fields it still owns are recorded. -/
def Entry.isFinSelf : Entry → Bool
  | .selfS _ (some _) => true
  | _ => false

/-- What a write of field `f` of the `self` at level `n` invalidates (R-Loan clause 15, decision
7842): the field and its variant, and the state of every level that may stand for `self`'s
instance. A level that is no capability (`self` itself) names it; in `finally` the instance's own
capability does too, and an op result of it borrows the state (`opOrigins`) without naming the
field, so there every state borrow dies. In a clause no capability enters its own instance. -/
def Ctx.writtenFieldBad (Γ : Ctx) (n : Nat) (f : String) : Node → Bool
  | .field m g => m == n && g == f
  | .variant m (some g) => m == n && g == f
  | .state m => (Γ.ent n).any Entry.isFinSelf || !(Γ.ent m).any Entry.isCap
  | _ => false

/-- A write of field `f` of the `self` at level `n` (as `written` for a local): every borrow
reaching what it invalidates dies (`writtenFieldBad`). `retire` alone kills only the variant's and
left a shared borrow of the field live across the write, which the frozen-referent monitor
observes once it freezes an exclusive instance's own state; killing only the field's left an op
result of `finally`'s own capability, borrowing the field, live across it. -/
def Ctx.writtenField (Γ : Ctx) (n : Nat) (f : String) : Option Ctx :=
  Γ.kill (Γ.writtenFieldBad n f)

/-- `killIn` sparing the `match &mut` binders (`RefE.mu`), which write: a write through one ends
the shared borrows of the storage it writes, not the binders' own (decision 6510). -/
def Ctx.killSharedIn (Δ : Ctx) (bad : Node → Bool) : Ctx → Option Ctx
  | [] => some []
  | (y, .ref r) :: Γ =>
    if !r.mu && (Δ.reach r.os).any bad then
      (if r.held then none else (Ctx.killSharedIn Δ bad Γ).map ((y, .ref r.kill) :: ·))
    else (Ctx.killSharedIn Δ bad Γ).map ((y, .ref r) :: ·)
  | (y, e) :: Γ => (Ctx.killSharedIn Δ bad Γ).map ((y, e) :: ·)

/-- A write through the `match &mut` binder whose borrow rests on `os` (R-Loan clause 15, decision
6510): every shared borrow reaching a local's storage `os` names dies, so none of the scrutinee's
storage stays borrowed across it (the frozen-referent monitor's obligation). A binder into
handler state names no local: no walk checks handler state. -/
def Ctx.writtenThrough (Γ : Ctx) (os : List Node) : Option Ctx :=
  Ctx.killSharedIn Γ (fun o => (match o with | .loc _ => true | _ => false) && os.contains o) Γ

/-- A write into the moved local `x` at level `n` (step 8.6): every borrow reaching its old value
or the old value's variant dies (weir's fresh generation of the local), then `x` owns the new
value. -/
def Ctx.reinit (Γ : Ctx) (x : String) (n : Nat) : Option Ctx :=
  (Γ.kill fun o => o == .loc n || o == .variant n none).map (·.reown x)

/-- R-ShapeStable where a value leaves its code unit: it borrows into no enum payload and
through no non-unique path. -/
def Ctx.shapeOk (Γ : Ctx) (os : List Node) : Bool :=
  (Γ.reach os).all fun o => match o with
    | .variant .. | .shared => false
    | _ => true

/-- Capabilities by signature, as their parameters' entries (last innermost, as `thenDo` and
`handlerEnv` bind them). -/
def capsCtx (cps : List CapParam) (sigs : List Sig) : Ctx :=
  (cps.zip sigs).reverse.map fun (c, s) => (c.name, Entry.cap s)

/-- The signatures of capability arguments. -/
def capSigs (Γ : Ctx) : List String → Option (List Sig)
  | [] => some []
  | x :: xs =>
    match Γ.find x, capSigs Γ xs with
    | some (.cap s), some ss => some (s :: ss)
    | some (.inst i), some ss => some (i.sig :: ss)
    | _, _ => none

/-- A capability argument satisfies its parameter's bound. -/
def capArgSat (Γ : Ctx) (c : String) (b : Sig) : Bool :=
  match Γ.find c with
  | some (.cap s) => s.sat b
  | some (.inst i) => i.sig.sat b
  | _ => false

/-- The certificate's pair for handler `hn` under `sigs`. -/
def findCert (C : Cert) (hn : String) (sigs : List Sig) : Option HCert :=
  C.handlers.find? fun ce => ce.handler == hn && decide (ce.sigs = sigs)

/-- `s` aborts on an op that `b` lists at an aborting kind. -/
def Sig.abOn (s b : Sig) : Bool :=
  b.kinds.any fun (op, kb) => kindAb kb && (s.kinds.lookup op).any kindAb

/-- The ops `b` lists at an aborting kind on which `s` aborts (the witnesses of `abOn`). -/
def Sig.abOps (s b : Sig) : List String :=
  (b.kinds.filter fun (op, kb) => kindAb kb && (s.kinds.lookup op).any kindAb).map (·.1)

/-- The abort points of a call: one per capability argument whose signature here aborts on an
op its parameter's bound `bs` lists at an aborting kind (R-Call: the edge comes from the kind
supplied, as in weir, and only for the ops the callee may abort through, decision 341,
which a certificate states by leaving the others out of the bound), by those ops. -/
def callArrs (caps : List String) (bs : List Sig) (Γ : Ctx) : List Arr :=
  (caps.zip bs).filterMap fun (c, b) =>
    match Γ.find c with
    | some (.cap s) => if s.abOn b then some ⟨c, Γ, .never, s.abOps b⟩ else none
    | some (.inst i) => if i.sig.abOn b then some ⟨c, Γ, .never, i.sig.abOps b⟩ else none
    | _ => none

/-- The ops of capability `j` that the clauses of ops `ops` abort through (`escs`). -/
def escOps (escs : List (String × Nat × String)) (ops : List String) (j : Nat) : List String :=
  escs.filterMap fun (o, k, o') => if k == j && ops.contains o then some o' else none

/-- The ops of capability `j` that `finally` aborts through (`finEscs`). -/
def finOps (fs : List (Nat × String)) (j : Nat) : List String :=
  fs.filterMap fun (k, o') => if k == j then some o' else none

/-- The ops whose clause runs at the `with` after the unwind that ends there (`raise`): its
escapes start from every abort that ends at the `with`. -/
def raiseOps (h : HandlerDecl) : List String :=
  (h.clauses.filter (·.kind == .raise)).map (·.op)

/-- A `with`'s abort points from `L` through the capabilities `caps` of its handler: through
capability `j`, by the ops `E j`, if any. -/
def escArrs (E : Nat → List String) (caps : List String) (L : Ctx) : List Arr :=
  (List.range caps.length).filterMap fun j =>
    match caps[j]? with
    | some c => if (E j).isEmpty then none else some ⟨c, L, .never, E j⟩
    | none => none

/-- The abort points a `with`'s clauses take through its handler's capabilities: from each abort
point `r` of the body that ends at it (through `c`), those of the clauses of `r`'s ops, which run
there, and those of the `raise` clauses, which run at the `with` after it. -/
def withEscs (h : HandlerDecl) (ce : HCert) (caps : List String) (c : String) (arr : List Arr) :
    List Arr :=
  (arr.filter (·.cap == c)).flatMap fun r =>
    escArrs (escOps ce.escs (r.ops ++ raiseOps h)) caps r.ctx.tail

/-- The join of a context with the contexts aborts arrive with (weir's `mergeAborted`). -/
def joinAll (p : Program) : Ctx → List Ctx → Option Ctx
  | Γ, [] => some Γ
  | Γ, L :: Ls =>
    match Ctx.join p Γ L with
    | some J => joinAll p J Ls
    | none => none

/-- Two arms' outcomes join as the two branches of an `if` do: a `!` arm takes the other's. -/
def joinOut (p : Program) (ot oe : Out) : Option Out :=
  let arr := ot.arr ++ oe.arr
  if ot.ty = .never then some ⟨oe.ty, oe.ctx, arr, oe.os⟩
  else if oe.ty = .never then some ⟨ot.ty, ot.ctx, arr, ot.os⟩
  else if ot.ty ≠ oe.ty then none
  else (Ctx.join p ot.ctx oe.ctx).map fun j => ⟨ot.ty, j, arr, ot.os ++ oe.os⟩

/-- The join of all arms, in pattern order. -/
def joinArms (p : Program) : Out → List Out → Option Out
  | o, [] => some o
  | o, o' :: os => (joinOut p o o').bind fun j => joinArms p j os

/-- The payload types an arm binds: its variant is `en`'s, its binders match the payload's arity
and are distinct (W-Arity, W-Name); `_` binds nothing. -/
def armBinds (en : EnumDecl) (pat : Pat) : Option (List (String × Ty)) :=
  match en.variants.find? (·.name == pat.variant) with
  | none => none
  | some vd =>
    let named := (pat.binders.map (·.1)).filter (· != "_")
    if pat.binders.length != vd.payload.length || !decide named.Nodup then none
    else some ((pat.binders.zip vd.payload).filterMap fun ((b, _), t) =>
      if b = "_" then none else some (b, t))

/-- The arms name each variant of `en` once, and every variant (W-Match). -/
def coverOK (en : EnumDecl) (pats : List Pat) : Bool :=
  decide (pats.map (·.variant)).Nodup && en.variants.all fun v => pats.any (·.variant == v.name)

/-- Binders are pushed as owned locals on top of the context, the last innermost. -/
def pushBinds (bs : List (String × Ty)) (Γ : Ctx) : Ctx :=
  bs.foldl (fun Γ b => (b.1, Entry.loc b.2 true) :: Γ) Γ

/-- The binders come off a context innermost first (`bs` reversed), each as a `let` leaves its
local: a `!` body, or one that does not keep it owned, where it is droppable. -/
def popBinds (p : Program) (t : Ty) : List (String × Ty) → Ctx → Option Ctx
  | [], Γ => some Γ
  | (y, u) :: bs, (z, .loc v own) :: Γ =>
    if y = z ∧ u = v ∧ (t = .never ∨ (own && md p u) = false) then popBinds p t bs Γ else none
  | _, _ => none

/-- W₄: the binders of `match &q` (`&mut q` if `mt`), each a borrow of its payload whose
validity rests on `os`, the last innermost. -/
def pushRefs (mt : Bool) (os : List Node) (bs : List (String × Ty)) (Γ : Ctx) : Ctx :=
  bs.foldl (fun Γ b => (b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ) Γ

/-- They come off the arm's context innermost first. -/
def popRefs : List (String × Ty) → Ctx → Option Ctx
  | [], Γ => some Γ
  | (y, u) :: bs, (z, .ref r) :: Γ => if y = z ∧ r.ty = .ref u then popRefs bs Γ else none
  | _, _ => none

/-- The entry a `let` binds a value of type `t` and origins `os` to: an `&mut x` value
(`isMutRef`, decision 8120) to a writing entry of the shared type, as a `match &mut` binder. -/
def bindE (t : Ty) (os : List Node) : Entry :=
  if isRefTy t then .ref ⟨shareTy t, os, isMutRef t, false⟩ else .loc t true

/-! ## WR: regions as context levels (research/s6-kernel-regions.md §5 P1)

An arena owner is a local `.loc (.owner (some (lvlName n))) _` at the context level `n` it is
bound at: `arena[c]()` is checked only as a `let`'s initialiser (`WR.inWR`), so its name is the
level of the local it initialises. A type names the region of the owner at level `n` by
`lvlName n` (`Ref[_]` as `.rref`, a box in it as `.rbox`). The owner is owned while its region
is live, held (`.held`) while `with o { … }` activates it, and unowned once `destroy`ed. -/

/-- The name types give the region of the owner at context level `n`: unary, so distinct levels
have distinct names, and no binder's name (the exporter's names have no `#`). -/
def lvlName (n : Nat) : String := String.ofList ('#' :: List.replicate n '|')

/-- Type `t` names region `r`: a `Ref`, a box or an owner of it, anywhere inside. -/
def tyNames (r : String) : Ty → Bool
  | .rref q t | .rbox q t => q == r || tyNames r t
  | .box t | .ref t | .refMut t | .cont t _ | .queue t _ => tyNames r t
  | .owner b => b == some r
  | _ => false

/-- A `let` local of type `v` that is an owner: the body's value names its region, which ends
with it (R-Escape at the owner's scope end). -/
def ownerNamed (v t : Ty) : Bool :=
  match v with
  | .owner (some r) => tyNames r t
  | _ => false

/-- How the local of type `u` a `let` bound may leave the body's context (`e`): a `!` body, or
one that does not keep it owned, where it is droppable; a borrow owes nothing; an owner's value
may not name its region (WR). -/
def letEnds (p : Program) (u t : Ty) : Entry → Bool
  | .loc v own => decide (u = v) && (decide (t = .never) || !(own && md p u)) && !ownerNamed v t
  | .ref r => decide (r.ty = shareTy u) && isRefTy u
  | _ => false

/-- The innermost binding of `x`, a borrow local, now borrows what origins `os` reach. -/
def Ctx.setOs : Ctx → String → List Node → Ctx
  | [], _, _ => []
  | (y, e) :: Γ, x, os =>
    if y == x then
      (y, match e with
        | .ref r => .ref { r with os := os }
        | e => e) :: Γ
    else (y, e) :: Ctx.setOs Γ x os

/-- In `finally`, field `f` of `self` is now owned (`b`) or moved out. -/
def Ctx.setField (Γ : Ctx) (f : String) (b : Bool) : Ctx :=
  Γ.map fun (y, e) => match e with
    | .selfS h (some fs) => (y, .selfS h (some (fs.map fun (g, o) => if g == f then (g, b) else (g, o))))
    | e => (y, e)

/-- `self.f` is readable or borrowable: a clause owns its state, `finally` what it has not moved. -/
def fieldOwned (own : Option (List (String × Bool))) (f : String) : Bool :=
  (own.bind (·.lookup f)).getD true

/-- W₄: `&q` (`placeOrigins`, decision 67): the type borrowed and the borrow's origins. A local
(owned, or copy, or held) is its own origin; a borrow local adds what it borrows; `self.f`
borrows the instance's state and the field, and through a `shared` clause's non-unique path an
enum also the `shared` node (R-ShapeStable). `&*q` is W-Type (decision 337), `&self` too. A
`shared` handler's `mut` field is a cell no code borrows (R-SharedState clause 8 in its clauses;
`check₂` keeps it out of `finally` too, where weir admits it, so a borrow of `shared` state is of
a field no write meets: decision 8234). -/
def borrowPlace (p : Program) (Γ : Ctx) : Place → Option (Ty × List Node)
  | .var x =>
    match Γ.lvl x, Γ.find x with
    | some n, some (.loc t o) => if !isCont t && (o || copyTy p t) then some (t, [.loc n]) else none
    | some n, some (.held t) => if isCont t then none else some (t, [.loc n])
    | some n, some (.ref r) => if !r.mu && Γ.alive p r.os then some (r.ty, .loc n :: r.os) else none
    | _, _ => none
  | .selfField f =>
    match Γ.lvl "self", Γ.find "self" with
    | some n, some (.selfS hn own) =>
      match fieldTy p hn f with
      | some t =>
        if fieldOwned own f && !(handlerShared p hn && fieldMut p hn f) then
          some (t, [.state n, .field n f] ++
            (match t with
             | .enum _ => if handlerShared p hn && own.isNone then [.shared] else []
             | _ => []))
        else none
      | none => none
    | _, _ => none
  | .deref _ | .field .. | .gen .. => none

/-- W₄: the place `*…*x` read through borrows: the type of the value stored there and that
value's origins; each borrow it passes must be alive. -/
def derefPlace (p : Program) (Γ : Ctx) : Place → Option (Ty × List Node)
  | .var x =>
    match Γ.find x with
    | some (.ref r) => if Γ.alive p r.os then some (r.ty, r.os) else none
    | _ => none
  | .deref q =>
    match derefPlace p Γ q with
    | some (.ref u, os) => some (u, Γ.reach os)
    | _ => none
  | .selfField _ | .field .. | .gen .. => none

/-- The variant nodes of the storage `st`: what a payload borrow into it also depends on (of a
parameter's referent or the perform site's frame, `variantOut`). -/
def variantsOf (st : List Node) : List Node :=
  st.filterMap fun o => match o with
    | .loc n | .state n => some (.variant n none)
    | .field n f => some (.variant n (some f))
    | .ext | .frame => some .variantOut
    | _ => none

/-- W₄: `match &q` (`&mut q` if `mt`; `matchScrut`): the enum stored at `q`, what its payload
borrows depend on (the storage and its variant nodes), and whether the path is non-unique (a
`shared` clause's `self`, or one reaching the `shared` node: R-ShapeStable). `&mut` through a
borrow is W-Type. A `shared` clause's `mut` field is a cell it does not borrow (R-SharedState
clause 8). -/
def matchPlace (p : Program) (Γ : Ctx) (mt : Bool) : Place → Option (String × List Node × Bool)
  | .var x =>
    match Γ.lvl x, Γ.find x with
    | some n, some (.loc (.enum en) o) =>
      if o || copyTy p (.enum en) then some (en, [.loc n, .variant n none], false) else none
    | some n, some (.held (.enum en)) => some (en, [.loc n, .variant n none], false)
    | _, _ => none
  | .selfField f =>
    match Γ.lvl "self", Γ.find "self" with
    | some n, some (.selfS hn own) =>
      match fieldTy p hn f with
      | some (.enum en) =>
        if fieldOwned own f && !(handlerShared p hn && own.isNone && fieldMut p hn f) then
          some (en, [.state n, .field n f, .variant n (some f)], handlerShared p hn && own.isNone)
        else none
      | _ => none
    | _, _ => none
  | .deref (.var x) =>
    if mt then none else
    match Γ.find x with
    | some (.ref r) =>
      match r.ty with
      | .ref (.enum en) =>
        if !Γ.alive p r.os then none
        else
          let st := Γ.reach r.os
          some (en, st ++ variantsOf st, st.contains .shared)
      | _ => none
    | _ => none
  | _ => none

/-- Whether the program has handler state: then capabilities are `inst` entries. -/
def stateful (p : Program) : Bool := p.handlers.any fun h => !h.fields.isEmpty || h.shared

/-- What an op result of the instance at level `l` borrows of it (`opDeps`): by the pair's
`results`, its state or that of what it reaches; for a parameter (results unknown) its state
(which stands for what it reaches too); for a suspending op, whose result is a `resume` value,
the state of it and of all it reaches. -/
def opOrigins (Γ : Ctx) (i : InstE) (l : Nat) (op : String) (k : Kind) : List Node :=
  match i.res with
  | some rs =>
    if kindS k then (Γ.entered [l]).map .state
    else
      let r := (rs.lookup op).getD {}
      (if r.state then [.state l] else []) ++ (if r.inst then (i.reach.getD []).map .state else [])
  | none => [.state l]

/-- What a loan of the state of the capability at `l` may borrow: an instance whose clauses are
known its own state, else (a parameter's, or what one lends) it and what it reaches. -/
def Ctx.lent (Γ : Ctx) (own : Option Nat) (l : Nat) : List Nat :=
  if own = some l then [l] else Γ.entered [l]

/-- A loan pair `(a, b)` over the capabilities at levels `ls` is a conflict here (`summaryLoans`,
`siteLoans`): what `a`'s state may be a loan of is invalidated by entering `b`. -/
def Ctx.loanBad (p : Program) (Γ : Ctx) (own : Option Nat) (ls : List Nat) (ab : Nat × Nat) : Bool :=
  match ls[ab.1]?, ls[ab.2]? with
  | some la, some lb => (Γ.lent own la).any fun x => Γ.hit p (Γ.entered [lb]) (.state x)
  | _, _ => false

/-- A capability parameter whose bound is `shared` (`M`) is supplied a capability that enters no
exclusive instance: neither the supplied instance nor anything it reaches (R-Bound; decision 612:
a `shared` handler wrapping an exclusive one does not pass). -/
def Ctx.modesOk (p : Program) (Γ : Ctx) (M : List Bool) (ls : List Nat) : Bool :=
  (M.zip ls).all fun (m, l) => !m || (Γ.entered [l]).all (!Γ.excl p ·)

/-- R-Loan at a call (`entryCheck`, `summaryLoans`): the callee's modes and loan pairs against
what is supplied; then the call enters every capability it is given and what they reach, with the
operands (origins `hs`) handed; none may pass a non-unique borrow (`argShape`). -/
def callUse (p : Program) (C : Cert) (Γ : Ctx) (f : String) (caps : List String)
    (hs : List Node) : Option Ctx :=
  let ls := caps.filterMap Γ.lvl
  if !Γ.modesOk p ((C.modes.lookup f).getD []) ls ||
      ((C.loans.lookup f).getD []).any (Γ.loanBad p none ls) || (Γ.reach hs).contains .shared then none
  else Γ.use p (Γ.entered ls) hs

/-- What a call's result borrows of the capabilities it was given (`Summary.borrowsCaps`): the
state of each such one and of what it reaches. -/
def callBorrows (C : Cert) (f : String) (caps : List String) (Γ : Ctx) : List Node :=
  ((C.borrows.lookup f).getD []).flatMap fun j =>
    match caps[j]?.bind Γ.lvl with
    | some l => (Γ.entered [l]).map .state
    | none => []

/-- The capability a `with` binds: in a program with handler state, an instance reaching what it
is supplied (closed) whose op results its pair states, after the pair's loans are checked against
what is supplied (`siteLoans`; the own instance at index `caps.length` is the new level); without
handler state, its signature. -/
def withEntry (p : Program) (ce : HCert) (h : HandlerDecl) (caps : List String) (Γ : Ctx) :
    Option Entry :=
  if !stateful p then some (.cap (handlerSig p h))
  else
    let ls := caps.filterMap Γ.lvl
    let i : InstE := ⟨handlerSig p h, h.shared, some (Γ.entered ls), some ce.results, []⟩
    let Γi := ("", Entry.inst i) :: Γ
    if !Γ.modesOk p ce.modes ls || ce.loans.any (Ctx.loanBad p Γi (some Γ.length) (ls ++ [Γ.length]))
    then none else some (.inst i)

/-- `finally` runs at the `with`'s exit: it may enter what the handler was supplied (`fin`'s
`entryCheck`), with the `with`'s value (origins `hs`) pending. -/
def finUse (p : Program) (h : HandlerDecl) (caps : List String) (Γ : Ctx) (hs : List Node) :
    Option Ctx :=
  if h.finBody.isNone then some Γ else Γ.use p (Γ.entered (caps.filterMap Γ.lvl)) hs

/-- The abort points that cross a `with` run its `finally` as cleanup (`finUse`). -/
def finArrs (p : Program) (h : HandlerDecl) (caps : List String) : List Arr → Option (List Arr)
  | [] => some []
  | r :: rs =>
    match finUse p h caps r.ctx [], finArrs p h caps rs with
    | some L, some rs' => some ({ r with ctx := L } :: rs')
    | _, _ => none

/-- What a `resume` value may borrow (`handedValue`): the clause's state, Δ_inst's, the perform
site's frame; nothing that ends with the clause, no payload or non-unique path. -/
def Ctx.handedOk (Γ : Ctx) : Node → Bool
  | .state m | .field m _ => (Γ.lvl "self").any (m ≤ ·)
  | .frame => true
  | _ => false

/-- The locals a guard's install-time view keeps (W₄): those it names, and the locals the borrow
locals it names reach (so a guard reading `*o` sees what `o` borrows). Only the view uses them:
the guarded code holds just the guard's own names (`fv g`), as in KW.check and weir; what a
borrow it names reaches is checked per abort point (`guardArrs`). -/
def guardNames (Γ : Ctx) (H : List String) : List String :=
  H ++ H.flatMap fun y => match Γ.find y with
    | some (.ref r) => (Γ.reach r.os).filterMap fun o => match o with
      | .loc n => (Γ.reverse[n]?).map (·.1)
      | _ => none
    | _ => []

/-- A guard in `finally` may not name `self` (W₄: its fields are not held): no `self` whose fields
the context owns (`.selfS _ (some _)`, shadowed or not) is among the names `H` the guard holds. -/
def guardSelfOk (Γ : Ctx) (H : List String) : Bool :=
  Γ.all fun (y, e) => match e with
    | .selfS _ (some _) => !H.contains y
    | _ => true

/-- `x` names a capability or an instance in `Γ`: an abort through it ends at a `with` or leaves
through a parameter, never at a clause's `self`. -/
def Ctx.capName (Γ : Ctx) (x : String) : Bool :=
  match Γ.find x with
  | some (.cap _) | some (.inst _) => true
  | _ => false

/-- One abort record crossing guard `g` (decision 333 in check₂, as KW.check's `runGuard`): `g`
(`run`) runs on the record's context with the guard's locals given back and the borrows into the
guarded code's ended blocks pruned. It must not abort and has type `()` or `!`; the abort goes on
with what `g` leaves, owing nothing unguarded down to its `with` (R-Edge). A `!` guard ends the
abort (weir's `unwind` leaves its flow dead, which no join reads): its record goes on only to a
clause's `self`, whose value type the clause still checks (decision 800). -/
def guardArr (run : Ctx → Option Out) (p : Program) (Γ : Ctx) (r : Arr) : Option (List Arr) :=
  match run (Ctx.restore r.ctx Γ).prune with
  | none => none
  | some og =>
    if og.ab then none
    else if og.ty ≠ .unit ∧ og.ty ≠ .never then none
    else if og.ty ≠ .never ∧ og.ctx.abortFreeTo p r.cap = false then none
    else if og.ty = .never ∧ Γ.capName r.cap = true then some []
    else some [{ r with ctx := og.ctx }]

/-- `guardArr` over every abort record of the guarded expression. -/
def guardArrs (run : Ctx → Option Out) (p : Program) (Γ : Ctx) : List Arr → Option (List Arr)
  | [] => some []
  | r :: rs =>
    match guardArr run p Γ r, guardArrs run p Γ rs with
    | some a, some b => some (a ++ b)
    | _, _ => none

theorem guardArr_eq {run : Ctx → Option Out} {p : Program} {Γ : Ctx} {r : Arr} {a : List Arr}
    (h : guardArr run p Γ r = some a) : ∃ og, run (Ctx.restore r.ctx Γ).prune = some og ∧
      og.ab = false ∧ (og.ty = .unit ∨ og.ty = .never) ∧
      (og.ty ≠ .never → og.ctx.abortFreeTo p r.cap = true) ∧
      (a = [{ r with ctx := og.ctx }] ∧ ¬(og.ty = .never ∧ Γ.capName r.cap = true) ∨
        a = [] ∧ og.ty = .never ∧ Γ.capName r.cap = true) := by
  simp only [guardArr] at h
  split at h
  · cases h
  · rename_i og hog
    refine ⟨og, hog, ?_⟩
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i h3
    refine ⟨by simpa using h1, ?_, fun hn => ?_, ?_⟩
    · by_cases hu : og.ty = .unit
      · exact .inl hu
      · exact .inr (Classical.byContradiction fun hn => h2 ⟨hu, hn⟩)
    · cases hf : og.ctx.abortFreeTo p r.cap
      · exact absurd ⟨hn, hf⟩ h3
      · rfl
    · split at h
      · rename_i h4; cases h; exact .inr ⟨rfl, h4⟩
      · rename_i h4; cases h; exact .inl ⟨rfl, h4⟩

/-- What `guardArrs` checked of each record it was given, and that it passes it on unless a `!`
guard ended it. -/
theorem guardArrs_ok {run : Ctx → Option Out} {p : Program} {Γ : Ctx} :
    ∀ {A B : List Arr}, guardArrs run p Γ A = some B → ∀ r ∈ A, ∃ og,
      run (Ctx.restore r.ctx Γ).prune = some og ∧ og.ab = false ∧ (og.ty = .unit ∨ og.ty = .never) ∧
      (og.ty ≠ .never → og.ctx.abortFreeTo p r.cap = true) ∧
      ({ r with ctx := og.ctx } ∈ B ∨ og.ty = .never ∧ Γ.capName r.cap = true)
  | [], _, _, _, h => nomatch h
  | r :: rs, B, h, r', hr' => by
    simp only [guardArrs] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨og, h1, h2, h3, h4, h5⟩ := guardArr_eq ha
        refine ⟨og, h1, h2, h3, h4, ?_⟩
        rcases h5 with ⟨rfl, -⟩ | ⟨-, h6⟩
        · exact .inl (List.mem_append_left _ (List.mem_singleton_self _))
        · exact .inr h6
      · obtain ⟨og, h1, h2, h3, h4, h5⟩ := guardArrs_ok hb r' hr'
        exact ⟨og, h1, h2, h3, h4, h5.imp_left (List.mem_append_right _)⟩
    · cases h

/-- Every record `guardArrs` passes on is one it was given, with the context its guard left. -/
theorem guardArrs_mem {run : Ctx → Option Out} {p : Program} {Γ : Ctx} :
    ∀ {A B : List Arr}, guardArrs run p Γ A = some B → ∀ r' ∈ B, ∃ r ∈ A, ∃ og,
      run (Ctx.restore r.ctx Γ).prune = some og ∧ og.ab = false ∧ r' = { r with ctx := og.ctx }
  | [], B, h, r', hr' => by simp only [guardArrs, Option.some.injEq] at h; subst h; cases hr'
  | r :: rs, B, h, r', hr' => by
    simp only [guardArrs] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨og, h1, h2, -, -, h5⟩ := guardArr_eq ha
        rcases h5 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [List.mem_singleton.mp hr']
          exact ⟨r, List.mem_cons_self .., og, h1, h2, rfl⟩
        · cases hr'
      · obtain ⟨r0, hr0, og, h⟩ := guardArrs_mem hb r' hr'
        exact ⟨r0, List.mem_cons_of_mem _ hr0, og, h⟩
    · cases h

/-! ## WR: the checks of fields, boxes and region owners (`chk`'s WR arms) -/

/-- The entry at level `n` is the owner whose region is named by `n`, owned or activated. -/
def Ctx.ownerAt (Γ : Ctx) (n : Nat) : Bool :=
  match Γ.ent n with
  | some (.loc (.owner (some r)) true) | some (.held (.owner (some r))) => r == lvlName n
  | _ => false

/-- The entry at level `n` is the owner named by `n`, owned and not activated. -/
def Ctx.ownedOwner (Γ : Ctx) (n : Nat) : Bool :=
  Γ.ent n == some (.loc (.owner (some (lvlName n))) true)

/-- The entry at level `n` is the owner named by `n`, activated by an enclosing `with o { … }`. -/
def Ctx.activeOwner (Γ : Ctx) (n : Nat) : Bool :=
  Γ.ent n == some (.held (.owner (some (lvlName n))))

/-- Region `r` is live: it is the region of an owner the context still has (§8.1 (a); a use of
it otherwise is region-liveness). -/
def Ctx.regionLive (Γ : Ctx) (r : String) : Bool :=
  (List.range Γ.length).any fun n => r == lvlName n && Γ.ownerAt n

/-- The entry at level `n` becomes `f` of it (the innermost entry of `(y, e) :: Γ` is at level
`Γ.length`). -/
def Ctx.modAt : Ctx → Nat → (Entry → Entry) → Ctx
  | [], _, _ => []
  | (y, e) :: Γ, n, f => if Γ.length = n then (y, f e) :: Γ else (y, e) :: Ctx.modAt Γ n f

/-- An activated owner is owned again when its `with o { … }` ends. -/
def Entry.unhold : Entry → Entry
  | .held t => .loc t true
  | e => e

/-- The struct a field is read from at a value of type `t` (owned if `own`): the struct itself,
or what a box (owned), a box in a live region (owned) or a `Ref` to a live region holds (weir's
auto-deref through boxes and `Ref`s). -/
def Ctx.structAt (Γ : Ctx) : Bool → Ty → Option String
  | own, .struct n => if own then some n else none
  | own, .box t => if own then Γ.structAt true t else none
  | own, .rbox r t => if own && Γ.regionLive r then Γ.structAt true t else none
  | _, .rref r t => if Γ.regionLive r then Γ.structAt true t else none
  | _, _ => none

/-- The type of field `f` of struct `n`. -/
def structFieldTy (p : Program) (n f : String) : Option Ty :=
  (findStruct p n).bind fun sd => (sd.fields.find? (·.name == f)).map (·.ty)

/-- The struct stored at the place a field is read from: a local (or `*x` of a local holding a
box or `Ref`), or a field of one that holds a struct. -/
def placeStruct (p : Program) (Γ : Ctx) : Place → Option String
  | .var x => match Γ.find x with
    | some (.loc t o) => Γ.structAt o t
    | _ => none
  | .deref (.var x) => match Γ.find x with
    | some (.loc (.struct _) _) => none
    | some (.loc t o) => Γ.structAt o t
    | _ => none
  | .field q f => (placeStruct p Γ q).bind fun n => match structFieldTy p n f with
    | some (.struct m) => some m
    | _ => none
  | _ => none

/-- A read of field `f` at place `q` (WR): a copy field, read in place, so nothing moves. -/
def fieldRead (p : Program) (Γ : Ctx) (q : Place) (f : String) : Option Ty :=
  (placeStruct p Γ q).bind fun n => (structFieldTy p n f).filter (copyTy p)

/-- The field types of a literal of struct `sd` naming fields `fs` in written order: each field
of `sd` once (W-Arity, W-Name; `literalSlots`). -/
def litTys (sd : StructDecl) (fs : List (String × Nat)) : Option (List Ty) :=
  if (fs.map (·.1)).Nodup ∧ fs.length = sd.fields.length then
    fs.mapM fun f => (sd.fields.find? (·.name == f.1)).map (·.ty)
  else none

/-- Capability `c` is an `Alloc` the context binds by name (the root's or a parameter's). -/
def Ctx.allocCap (Γ : Ctx) (c : String) : Bool :=
  match Γ.find c with
  | some (.cap s) => s.effect == "Alloc"
  | _ => false

/-- Where `new[c]` puts its box: the heap through an `Alloc` capability (`some none`), or the
region of owner `o` through `o.alloc`, which needs `with o { … }` (`some (some r)`, R-Owner). -/
def newRegion (Γ : Ctx) (c : String) : Option (Option String) :=
  match regionCap? c with
  | some (o, true) => match Γ.lvl o with
    | some n => if Γ.activeOwner n then some (some (lvlName n)) else none
    | none => none
  | some (_, false) => none
  | none => if Γ.allocCap c then some none else none

/-- The type of a box of `t` where `newRegion` puts it. -/
def boxTy : Option String → Ty → Ty
  | none, t => .box t
  | some r, t => .rbox r t

/-- `new`'s outcome once its literal is checked. -/
def boxOut (r : Option String) (o : Out) : Out :=
  ⟨if o.ty = .never then .never else boxTy r o.ty, o.ctx, o.arr, []⟩

/-- What `alloc_ref` may place in a region: data that needs no destruction (a region keeps no
release list, R-RegionRef); `leak_ref` also a box of such data, given up as `forget` does. -/
def refable (p : Program) (leak : Bool) (t : Ty) : Bool :=
  match t with
  | .box u | .rbox _ u => leak && tyW2' u && destrTy p u == .forget
  | u => tyW2' u && (if leak then destrTy p u == .forget else !md p u)
where
  tyW2' : Ty → Bool
    | .unit | .int | .bool | .str | .struct _ | .enum _ => true
    | _ => false

/-- `alloc_ref(o, v)`'s outcome once `v` is checked: a `Ref` into the live region of owner `o`. -/
def refOut (p : Program) (leak : Bool) (o : String) (ov : Out) : Option Out :=
  if ov.ty = .never then some ⟨.never, ov.ctx, ov.arr, []⟩
  else match ov.ctx.lvl o with
    | some n =>
      if ov.ctx.ownerAt n && refable p leak ov.ty then
        some ⟨.rref (lvlName n) ov.ty, ov.ctx, ov.arr, []⟩
      else none
    | none => none

/-- An activation may end: neither the body's value nor a borrow local below the activation names
its level or above (as `let`'s scope end checks, decision 2484). -/
def actOk (Γb : Ctx) (ob : Out) : Bool :=
  !Ctx.osFrom Γb.length (tyOs ob.ty ob.os) &&
    Γb.all fun ye => match ye.2 with
      | .ref r => !Ctx.osFrom Γb.length r.os
      | _ => true

/-- `with o { … }`'s outcome once its body is checked with the activation innermost and the
owner at level `n` held: the activation ends, the owner is owned again. -/
def actOut (n : Nat) (ob : Out) : Option Out :=
  match ob.ctx with
  | (_, .other) :: Γb => if actOk Γb ob then some ⟨ob.ty, Ctx.modAt Γb n Entry.unhold,
      ob.arr.map (fun r => { r with ctx := Ctx.modAt r.ctx.tail n Entry.unhold }), tyOs ob.ty ob.os⟩
    else none
  | _ => none

/-- A box of `t` in region `r`, owned or held. -/
def boxIn (r : String) : Ty → Bool
  | .rbox q _ => q == r
  | _ => false

/-- What `destroy` of a value of type `t` needs besides its destruction kind (WR): a heap box's
storage is reclaimed through a `Free` (or `Alloc`) capability in scope (`freeCap`, the ambient
monitor otherwise); a box in a region needs its region live (`checkRegion`); an owner's release
finds no owned box in its region (`releaseRegion`, R-Escape, W-ExplicitDrop). -/
def destroyOk (Γ : Ctx) : Ty → Bool
  | .box _ => Γ.any fun (_, e) => match e with
    | .cap s => s.effect == "Free" || s.effect == "Alloc"
    | _ => false
  | .rbox r _ => Γ.regionLive r
  | .owner (some r) => !Γ.any fun (_, e) => match e with
    | .loc t true | .held t => boxIn r t
    | _ => false
  | _ => true

mutual

def chk (p : Program) (C : Cert) : Ctx → Expr → Option Out
  | Γ, .unit _ => some ⟨.unit, Γ, [], []⟩
  | Γ, .int _ _ => some ⟨.int, Γ, [], []⟩
  | Γ, .bool _ _ => some ⟨.bool, Γ, [], []⟩
  | Γ, .str _ _ => some ⟨.str, Γ, [], []⟩
  | Γ, .coin _ => some ⟨.bool, Γ, [], []⟩
  | Γ, .read _ (.var x) =>
    match Γ.find x with
    | some (.loc t true) =>
      if isCont t then none else some ⟨t, if copyTy p t then Γ else Γ.disown x, [], []⟩
    | some (.held t) => if copyTy p t then some ⟨t, Γ, [], []⟩ else none
    -- W₄: a borrow is copied while its origins are alive; a `match &mut` binder only under `*`
    | some (.ref r) => if !r.mu && Γ.alive p r.os then some ⟨r.ty, Γ, [], r.os⟩ else none
    | _ => none
  | Γ, .read _ (.selfField f) =>
    -- W₄: a copy field is read in place; only `finally` moves a non-copy one out
    match Γ.find "self" with
    | some (.selfS hn own) =>
      match fieldTy p hn f with
      | none => none
      | some t =>
        if copyTy p t then (if fieldOwned own f then some ⟨t, Γ, [], []⟩ else none)
        else match own with
          | some fs => if fs.lookup f = some true then some ⟨t, Γ.setField f false, [], []⟩ else none
          | none => none
    | _ => none
  | Γ, .read _ (.deref q) =>
    -- W₄: a copy value through a borrow (W-Move otherwise)
    match derefPlace p Γ q with
    | some (.ref u, os) =>
      if copyTy p u || isRefTy u then some ⟨u, Γ, [], tyOs u (Γ.reach os)⟩ else none
    | _ => none
  | Γ, .borrow _ q =>
    match borrowPlace p Γ q with
    | some (t, os) => some ⟨.ref t, Γ, [], os⟩
    | none => none
  | Γ, .let_ _ x ann init body =>
    match chk p C Γ init with
    | none => none
    | some o =>
      if o.ty = .never then some ⟨.never, o.ctx, o.arr, []⟩
      else if ann.any (fun a => decide (a ≠ o.ty)) then none
      else
        match chk p C ((x, bindE o.ty o.os) :: o.ctx) body with
        | some ⟨t, (y, e) :: rest, arr, bos⟩ =>
          -- the scope of `x` ends: the value may not hold it (R-Escape), a borrow that reaches it dies
          if y = x ∧ letEnds p o.ty t e = true ∧ Ctx.osFrom rest.length (tyOs t bos) = false then
            some ⟨t, Ctx.prune rest, o.arr ++ arr.map Arr.tail, tyOs t bos⟩
          else none
        | _ => none
  | Γ, .seq _ a b =>
    match chk p C Γ a with
    | none => none
    | some oa =>
      if oa.ty = .never then some ⟨.never, oa.ctx, oa.arr, []⟩
      else if md p oa.ty then none
      else
        match chk p C oa.ctx b with
        | none => none
        | some ob => some ⟨ob.ty, ob.ctx, oa.arr ++ ob.arr, ob.os⟩
  | Γ, .if_ _ c t e =>
    match chk p C Γ c with
    | none => none
    | some oc =>
      if oc.ty = .never then some ⟨.never, oc.ctx, oc.arr, []⟩
      else if oc.ty ≠ .bool then none
      else
        match chk p C oc.ctx t, chk p C oc.ctx e with
        | some ot, some oe =>
          let arr := oc.arr ++ ot.arr ++ oe.arr
          if ot.ty = .never then some ⟨oe.ty, oe.ctx, arr, oe.os⟩
          else if oe.ty = .never then some ⟨ot.ty, ot.ctx, arr, ot.os⟩
          else if ot.ty ≠ oe.ty then none
          else
            match Ctx.join p ot.ctx oe.ctx with
            | some j => some ⟨ot.ty, j, arr, ot.os ++ oe.os⟩
            | none => none
        | _, _ => none
  | Γ, .bin _ op a b =>
    match chk p C Γ a with
    | none => none
    | some oa =>
      if oa.ty = .never then some ⟨.never, oa.ctx, oa.arr, []⟩
      else if oa.ty ≠ .int then none
      else
        match chk p C oa.ctx b with
        | none => none
        | some ob =>
          if ob.ty = .never then some ⟨.never, ob.ctx, oa.arr ++ ob.arr, []⟩
          else if ob.ty ≠ .int then none
          else some ⟨binTy op, ob.ctx, oa.arr ++ ob.arr, []⟩
  | Γ, .structLit _ n =>
    if (findStruct p n).isSome then some ⟨.struct n, Γ, [], []⟩ else none
  | Γ, .destroy _ x =>
    match Γ.find x with
    | some (.loc t true) =>
      if destrTy p t = .linear then none
      -- WR: a box's reclaim, its region, an owner's release (`destroyOk`)
      else if destroyOk Γ t = false then none
      else some ⟨.unit, if copyTy p t then Γ else Γ.disown x, [], []⟩
    -- a borrow is a copy value of `.forget` destruction (weir; decision 1720): nothing happens
    | some (.ref _) => some ⟨.unit, Γ, [], []⟩
    | _ => none
  | Γ, .discard _ x =>
    match Γ.find x with
    | some (.loc (.struct n) true) =>
      if isLinear p n then some ⟨.unit, Γ.disown x, [], []⟩ else none
    | _ => none
  | Γ, .forget _ x =>
    match Γ.find x with
    | some (.loc t true) =>
      if destrTy p t = .forget then some ⟨.unit, if copyTy p t then Γ else Γ.disown x, [], []⟩
      else none
    -- weir accepts `forget` of a capability token; it does nothing and the token stays usable
    | some (.cap _) => some ⟨.unit, Γ, [], []⟩
    | some (.inst _) => some ⟨.unit, Γ, [], []⟩
    | some (.ref _) => some ⟨.unit, Γ, [], []⟩
    | _ => none
  | Γ, .event _ e =>
    match chk p C Γ e with
    | none => none
    | some o =>
      if o.ty = .never then some ⟨.never, o.ctx, o.arr, []⟩
      else if o.ty ≠ .str then none
      else some ⟨.unit, o.ctx, o.arr, []⟩
  | Γ, .assign _ q e =>
    -- W₄: the value first; a borrow local takes its origins (strong update), any other local
    -- must need no destruction (W-ExplicitDrop), a guard may not name it, and a moved one is
    -- re-initialised; an enum write kills the payload borrows into it (R-ShapeStable)
    match chk p C Γ e with
    | none => none
    | some o =>
      if o.ty = .never then some ⟨.never, o.ctx, o.arr, []⟩
      else
        match q with
        | .var x =>
          match o.ctx.lvl x, o.ctx.find x with
          | some n, some (.ref r) =>
            if r.mu || r.held || o.ty ≠ r.ty then none
            else (o.ctx.kill fun nd => nd == .loc n).map fun Γk =>
              ⟨.unit, Γk.setOs x o.os, o.arr, []⟩
          | some n, some (.loc t true) =>
            if o.ty ≠ t || md p t then none
            else (o.ctx.written n).map fun Γk => ⟨.unit, Γk, o.arr, []⟩
          -- step 8.6: a moved local that needs no destruction is re-initialised (`reinit`;
          -- `Entry.GLe`'s ownership clause binds only what must be destroyed)
          | some n, some (.loc t false) =>
            if o.ty ≠ t || md p t then none
            else (o.ctx.reinit x n).map fun Γk => ⟨.unit, Γk, o.arr, []⟩
          | _, _ => none
        | .selfField f =>
          match o.ctx.lvl "self", o.ctx.find "self" with
          | some n, some (.selfS hn own) =>
            match fieldTy p hn f with
            | some t =>
              if o.ty ≠ t || !(tyOs o.ty o.os).isEmpty || md p t || !(fieldOwned own f && fieldMut p hn f)
              then none
              else (o.ctx.writtenField n f).map fun Γk => ⟨.unit, Γk, o.arr, []⟩
            | none => none
          | _, _ => none
        | .deref (.var b) =>
          match o.ctx.find b with
          | some (.ref r) =>
            if r.mu && r.ty = .ref o.ty && o.ctx.alive p r.os && !md p o.ty && (tyOs o.ty o.os).isEmpty
            then (o.ctx.writtenThrough r.os).map fun Γk => ⟨.unit, Γk, o.arr, []⟩ else none
          | _ => none
        | _ => none
  | Γ, .call _ f _ caps args =>
    match Γ.find f, findFn p f with
    | some (.loc _ _), _ => none
    | some (.held _), _ => none
    | some (.ref _), _ => none
    | _, none => none
    | _, some fd =>
      -- each capability argument satisfies the bound the body is checked at and the one its
      -- abort points are taken by
      if fd.caps.length = caps.length ∧ (caps.zip (fnSigs p C fd)).all (fun (c, b) => capArgSat Γ c b) ∧
          (caps.zip (fnCalls p C fd)).all (fun (c, b) => capArgSat Γ c b) then
        match chkArgs p C Γ [] (fd.params.map (·.ty)) args with
        | none => none
        | some (Γ', arr, dead, aos) =>
          if dead then some ⟨.never, Γ', arr, []⟩
          else
            match callUse p C Γ' fd.name caps aos with
            | none => none
            | some Γk =>
              let ca := callArrs caps (fnCalls p C fd) Γk
              -- a result borrows what the operands reach at the call, not only their origins: a
              -- borrow read through an argument keeps the referent it had here (decision W4o-1)
              if ca.all (fun r => Γk.abortFreeTo p r.cap) then
                some ⟨fd.ret, Γk, arr ++ ca, tyOs fd.ret (Γk.reach aos ++ callBorrows C fd.name caps Γk)⟩
              else none
      else none
  | Γ, .perform _ c op args =>
    match Γ.find c with
    | some (.cap s) =>
      match s.kinds.lookup op, findOp p s.effect op with
      | some k, some od =>
        match chkArgs p C Γ [] (od.params.map (·.ty)) args with
        | none => none
        | some (Γ', arr, dead, aos) =>
          if dead then some ⟨.never, Γ', arr, []⟩
          else if kindAb k then
            if Γ'.abortFreeTo p c then
              some ⟨opTy k od, Γ', arr ++ [⟨c, Γ', .never, [op]⟩], tyOs (opTy k od) (Γ'.reach aos)⟩
            else none
          else some ⟨opTy k od, Γ', arr, tyOs (opTy k od) (Γ'.reach aos)⟩
      | _, _ => none
    -- W₄: the perform enters the instance and what it reaches (R-Loan)
    | some (.inst i) =>
      match i.sig.kinds.lookup op, findOp p i.sig.effect op, Γ.lvl c with
      | some k, some od, some l =>
        match chkArgs p C Γ [] (od.params.map (·.ty)) args with
        | none => none
        | some (Γ', arr, dead, aos) =>
          if dead then some ⟨.never, Γ', arr, []⟩
          else
            match Γ'.use p (Γ'.entered [l]) aos with
            | none => none
            | some Γk =>
              let os := tyOs (opTy k od) (Γk.reach aos ++ opOrigins Γk i l op k)
              if kindAb k then
                if Γk.abortFreeTo p c then some ⟨opTy k od, Γk, arr ++ [⟨c, Γk, .never, [op]⟩], os⟩
                else none
              else some ⟨opTy k od, Γk, arr, os⟩
      | _, _, _ => none
    | _ => none
  | Γ, .onAbort _ x g =>
    -- the guard is checked on its install-time view (`guardNames`); the guarded code holds only
    -- what the guard itself names (decision 3537): each abort crossing it re-checks the guard
    -- on that abort point's context (`guardArrs`)
    let H := guardNames Γ (fv g)
    if !guardSelfOk Γ H then none else
    match chk p C (Γ.view H) g with
    | none => none
    | some og =>
      if og.ab then none
      else if og.ty ≠ .unit ∧ og.ty ≠ .never then none
      else
        match chk p C (Γ.hold (fv g)) x with
        | none => none
        | some ox =>
          -- each abort crossing the guard runs it on what it left (decision 333, KW.check's
          -- `runGuard`), and goes on as the guard leaves it
          match guardArrs (fun Δ => chk p C Δ g) p Γ ox.arr with
          | none => none
          | some arr => some ⟨ox.ty, Ctx.restore ox.ctx Γ, arr, ox.os⟩
  | Γ, .with_ _ c hn caps args body =>
    match findHandler p hn, capSigs Γ caps with
    | some h, some sigs =>
      match findCert C hn sigs with
      | none => none
      | some ce =>
        if h.caps.length = caps.length then
          -- W₄: the arguments initialise the handler's fields
          match chkArgs p C Γ [] (h.fields.map (·.ty)) args with
          | none => none
          | some (Γ0, aarr, adead, _) =>
            if adead then some ⟨.never, Γ0, aarr, []⟩
            else
            match withEntry p ce h caps Γ0 with
            | none => none
            | some we =>
            match chk p C ((c, we) :: Γ0) body with
            | some ⟨T, _ :: Γb, arr, bos⟩ =>
              let wty := ce.wty
              -- aborts that end here arrive with what their abort point owned (decision 42)
              let own := (arr.filter (·.cap == c)).map (·.ctx.tail)
              let pass := (arr.filter (·.cap != c)).map Arr.tail
              -- each clause the aborts that end here run may abort through the handler's
              -- capabilities, from where it runs: a `raise` clause from any of them
              let esc := withEscs h ce caps c arr
              let finAb := h.finBody.isSome && ce.finAb
              -- a body that does not complete leaves the `with` only through an abort to it
              let Tw := if T = .never then (if own.isEmpty then .never else wty) else T
              -- a body that does not complete leaves only the contexts its aborts arrive with
              let joined := if T = .never then
                  (match own with
                   | [] => some Γb
                   | L :: Ls => joinAll p L Ls)
                else joinAll p Γb own
              match joined with
              | none => none
              | some Γj =>
                -- W₄: the instance ends (R-Escape); `finally` enters what the handler was supplied,
                -- on the way out and as cleanup of a crossing abort (R-Loan)
                match finUse p h caps (Ctx.prune Γj) (tyOs T bos), finArrs p h caps (pass ++ esc) with
                | some Γa, some pe =>
                  -- `finally` runs after the `with` only if it completes (decision 130)
                  let fin := if finAb && decide (Tw ≠ .never) then
                    escArrs (finOps ce.finEscs) caps Γa else []
                  if T ≠ .never ∧ wty ≠ .never ∧ T ≠ wty then none
                  else if Ctx.reachesFrom Γb Γb.length (tyOs T bos) then none
                  else if !(esc ++ fin).all (fun r => r.ctx.abortFreeTo p r.cap) then none
                  -- `finally` runs as cleanup when an abort passes the `with` (R-OnAbort), and after
                  -- the `with` an abort from it crosses the value (R-Edge).
                  else if finAb && (!(pass ++ esc).isEmpty || (Tw ≠ .never && md p Tw)) then none
                  else some ⟨Tw, Γa, aarr ++ pe ++ fin, tyOs T bos⟩
                | _, _ => none
            | _ => none
        else none
    | _, _ => none
  | Γ, .variant _ v bare args =>
    match Check.variantDecl p v with
    | none => none
    | some (en, vd) =>
      if (bare && !vd.payload.isEmpty) || args.length != vd.payload.length then none
      else
        match chkArgs p C Γ [] vd.payload args with
        | none => none
        | some (Γ', arr, dead, _) => some ⟨if dead then .never else .enum en.name, Γ', arr, []⟩
  | Γ, .match_ _ none x pats bodies =>
    -- `match x {…}` (W-Match, W-Name, W-Arity): a scrutinee of an enum, its arms covering the
    -- variants once each; a scrutinee of type `!` ends the path with its arms unchecked
    match chk p C Γ x with
    | none => none
    | some ox =>
      if ox.ty = .never then some ⟨.never, ox.ctx, ox.arr, []⟩
      else match ox.ty with
        | .enum n =>
          match Check.enumDecl p n with
          | none => none
          | some en =>
            if !coverOK en pats then none
            else
              match armOuts p C ox.ctx en pats bodies with
              | none => none
              | some [] => some ⟨.never, ox.ctx, ox.arr, []⟩
              | some (o :: os) =>
                match joinArms p o os with
                | none => none
                | some j => some ⟨j.ty, j.ctx, ox.arr ++ j.arr, j.os⟩
        | _ => none
  | Γ, .match_ _ (some mt) (.read _ q) pats bodies =>
    -- W₄: `match &q` / `&mut q` binds borrows into the payloads (`matchScrut`, `matchBinders`);
    -- a named binder through a non-unique path is R-ShapeStable
    match matchPlace p Γ mt q with
    | none => none
    | some (n, os, nu) =>
      match Check.enumDecl p n with
      | none => none
      | some en =>
        if !coverOK en pats then none
        else if nu && pats.any (fun pat => pat.binders.any (·.1 != "_")) then none
        else
          match armRefs p C Γ en mt os pats bodies with
          | none => none
          | some [] => some ⟨.never, Γ, [], []⟩
          | some (o :: os) => joinArms p o os
  | Γ, .abort _ x =>
    match Γ.find "self" with
    | some .other | some (.selfS _ none) =>
      match chk p C Γ x with
      | none => none
      | some ox =>
        if ox.ty = .never then some ⟨.never, ox.ctx, ox.arr, []⟩
        -- W₄: the value reaches the `with`, which outlives what it could borrow
        else if !(tyOs ox.ty ox.os).isEmpty then none
        else if ox.ctx.abortFreeTo p "self" then
          some ⟨.never, ox.ctx, ox.arr ++ [⟨"self", ox.ctx, ox.ty, []⟩], []⟩
        else none
    | _ => none
  -- The clause's continuation runs the rest of the `with` body; nothing of the clause is left
  -- but scope ends, which owe nothing.
  | Γ, .resume _ k v =>
    match Γ.find k with
    | some (.loc (.cont T _) true) =>
      match chk p C Γ v with
      | none => none
      | some ov =>
        if ov.ty = .never then some ⟨.never, ov.ctx, ov.arr, []⟩
        else if ov.ty ≠ T then none
        -- W₄: the value outlives the clause (`handedValue`)
        else if !(ov.ctx.reach (tyOs ov.ty ov.os)).all ov.ctx.handedOk then none
        else
          let Γ' := ov.ctx.disown k
          if Γ'.mdFree p then some ⟨.never, Γ', ov.arr, []⟩ else none
    | _ => none
  | Γ, .cancel _ k =>
    match Γ.find k with
    | some (.loc (.cont _ .once) true) =>
      let Γ' := Γ.disown k
      if Γ'.mdFree p then some ⟨.never, Γ', [], []⟩ else none
    | _ => none
  -- WR (research/s6-kernel-regions.md §5 P1): a literal with fields evaluates its operands in
  -- written order, each of its field's type, pending while the later ones run
  | Γ, .fieldLit _ n fs args =>
    match (findStruct p n).bind (litTys · fs) with
    | none => none
    | some ts =>
      (chkArgs p C Γ [] ts args).map fun (Γ', arr, dead, _) =>
        ⟨if dead then .never else .struct n, Γ', arr, []⟩
  -- WR: a copy field read in place, through boxes and `Ref`s into live regions
  | Γ, .read _ (.field q f) => (fieldRead p Γ q f).map fun t => ⟨t, Γ, [], []⟩
  -- WR: `new[c] lit`, through the heap's `Alloc` or an activated owner's `o.alloc`
  | Γ, .new _ c lit => (newRegion Γ c).bind fun r => (chk p C Γ lit).map (boxOut r)
  -- WR: `arena[c]()` initialising the owner bound at level `Γ.length`
  | Γ, .arena _ c => if Γ.allocCap c then some ⟨.owner (some (lvlName Γ.length)), Γ, [], []⟩ else none
  -- WR: `with o { body }` holds the owner (it is neither moved nor destroyed) while `o.alloc` is
  -- active, under the activation's binding
  | Γ, .activate _ o body =>
    match Γ.lvl o with
    | some n =>
      if Γ.ownedOwner n then (chk p C (("with", .other) :: Γ.modAt n Entry.hold) body).bind (actOut n)
      else none
    | none => none
  -- WR: `alloc_ref(o, v)`/`leak_ref(o, v)` of a local owner whose region is live
  | Γ, .allocRef _ lk q e =>
    match q with
    | .var o => (chk p C Γ e).bind (refOut p lk o)
    | _ => none
  -- decision 8120: `&mut x` of an owned local of a scalar type (`payloadW2`: no payload, so no
  -- `match &x` binder borrows into it and no write through it changes a variant); a `let` binds
  -- it to a writing entry (`bindE`), whose writes `*r = e` kill the shared borrows of `x`
  -- (`Ctx.writtenThrough`). Taking it ends every live loan of `x` (ExclKernel's clause E3, as a
  -- write of `x` does: `Ctx.written`), so no two live `&mut x` meet; a held one (a pending
  -- operand) refuses it
  | Γ, .borrowMut _ q =>
    match q with
    | .var x =>
      match Γ.lvl x, Γ.find x with
      | some n, some (.loc t true) =>
        if payloadW2 t then (Γ.written n).map fun Γ' => ⟨.refMut t, Γ', [], [.loc n]⟩ else none
      | _, _ => none
    | _ => none
  | _, _ => none

/-- Operands left to right against the parameter types `ts`; `done` are the types of those already
evaluated, which are pending while the rest run (W₄: a borrow among them is held as a local no use
may kill, and must still be alive when all are evaluated). The result: the context after, the
abort points, whether one does not complete (then the rest are not checked), and what the
operands borrow. -/
def chkArgs (p : Program) (C : Cert) :
    Ctx → List Ty → List Ty → List Expr → Option (Ctx × List Arr × Bool × List Node)
  | Γ, _, [], [] => some (Γ, [], false, [])
  | Γ, done, t :: ts, e :: es =>
    match chk p C Γ e with
    | none => none
    | some o =>
      if o.ab && anyMd p done then none
      else if o.ty = .never then some (o.ctx, o.arr, true, [])
      else if o.ty ≠ t then none
      else if isRefTy t then
        match chkArgs p C (("", .ref ⟨t, o.os, false, true⟩) :: o.ctx) (done ++ [t]) ts es with
        | some ((_, .ref r) :: Γ', arr, dead, os) =>
          if dead || Ctx.alive p Γ' r.os then some (Γ', o.arr ++ arr.map Arr.tail, dead, r.os ++ os)
          else none
        | _ => none
      else
        match chkArgs p C o.ctx (done ++ [t]) ts es with
        | none => none
        | some (Γ', arr, dead, os) => some (Γ', o.arr ++ arr, dead, os)
  | _, _, _, _ => none

/-- The arms of a `match` on `en`, in pattern order, each checked in `Γ`: its body with its binders
pushed, which come off its outcome; its aborts leave without them. W₄: its value may not borrow a
binder (R-Escape), and a borrow that does dies. -/
def armOuts (p : Program) (C : Cert) (Γ : Ctx) (en : EnumDecl) :
    List Pat → List Expr → Option (List Out)
  | [], [] => some []
  | pat :: pats, body :: bodies =>
    match armBinds en pat with
    | none => none
    | some bs =>
      match chk p C (pushBinds bs Γ) body with
      | none => none
      | some ob =>
        match popBinds p ob.ty bs.reverse ob.ctx with
        | none => none
        | some Γ' =>
          if Ctx.reachesFrom Γ' Γ'.length (tyOs ob.ty ob.os) then none
          else
            match armOuts p C Γ en pats bodies with
            | none => none
            | some os =>
              some (⟨ob.ty, Ctx.prune Γ', ob.arr.map (fun r => { r with ctx := r.ctx.drop bs.length }),
                tyOs ob.ty ob.os⟩ :: os)
  | _, _ => none

/-- W₄: the arms of `match &q` / `&mut q`, as `armOuts` with borrow binders depending on `os`. -/
def armRefs (p : Program) (C : Cert) (Γ : Ctx) (en : EnumDecl) (mt : Bool) (sos : List Node) :
    List Pat → List Expr → Option (List Out)
  | [], [] => some []
  | pat :: pats, body :: bodies =>
    match armBinds en pat with
    | none => none
    | some bs =>
      match chk p C (pushRefs mt sos bs Γ) body with
      | none => none
      | some ob =>
        match popRefs bs.reverse ob.ctx with
        | none => none
        | some Γ' =>
          if Ctx.reachesFrom Γ' Γ'.length (tyOs ob.ty ob.os) then none
          else
            match armRefs p C Γ en mt sos pats bodies with
            | none => none
            | some os =>
              some (⟨ob.ty, Ctx.prune Γ', ob.arr.map (fun r => { r with ctx := r.ctx.drop bs.length }),
                tyOs ob.ty ob.os⟩ :: os)
  | _, _ => none

end

/-! ## WR: the inversion of `chk`'s WR arms (what each lemma over `chk` reads of them) -/

theorem Ctx.length_modAt : ∀ (Γ : Ctx) (n : Nat) (f : Entry → Entry), (Γ.modAt n f).length = Γ.length
  | [], _, _ => rfl
  | (y, e) :: Γ, n, f => by
    simp only [Ctx.modAt]
    split
    · rfl
    · simp [Ctx.length_modAt Γ n f]

theorem chk_fieldLit_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {n : String}
    {fs : List (String × Nat)} {args : List Expr} {o : Out}
    (h : chk p C Γ (.fieldLit l n fs args) = some o) :
    ∃ ts dead aos, (findStruct p n).bind (litTys · fs) = some ts ∧
      chkArgs p C Γ [] ts args = some (o.ctx, o.arr, dead, aos) ∧
      o.ty = (if dead then .never else .struct n) ∧ o.os = [] := by
  simp only [chk] at h
  split at h
  · cases h
  · rename_i ts hts
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨Γ', arr, dead, aos⟩, hc, rfl⟩ := h
    exact ⟨ts, dead, aos, hts, hc, rfl, rfl⟩

theorem chk_readField_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {q : Place} {f : String}
    {o : Out} (h : chk p C Γ (.read l (.field q f)) = some o) :
    ∃ t, fieldRead p Γ q f = some t ∧ o = ⟨t, Γ, [], []⟩ := by
  simp only [chk, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, rfl⟩

theorem chk_new_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {c : String} {lit : Expr}
    {o : Out} (h : chk p C Γ (.new l c lit) = some o) :
    ∃ r ol, newRegion Γ c = some r ∧ chk p C Γ lit = some ol ∧ o = boxOut r ol := by
  simp only [chk] at h
  cases hr : newRegion Γ c with
  | none => simp [hr] at h
  | some r =>
    cases hl : chk p C Γ lit with
    | none => simp [hr, hl] at h
    | some ol => simp [hr, hl] at h; exact ⟨r, ol, rfl, rfl, h.symm⟩

theorem chk_arena_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {c : String} {o : Out}
    (h : chk p C Γ (.arena l c) = some o) :
    Γ.allocCap c = true ∧ o = ⟨.owner (some (lvlName Γ.length)), Γ, [], []⟩ := by
  simp only [chk] at h
  split at h
  · rename_i ha; simp only [Option.some.injEq] at h; exact ⟨ha, h.symm⟩
  · cases h

theorem chk_activate_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {x : String} {body : Expr}
    {o : Out} (h : chk p C Γ (.activate l x body) = some o) :
    ∃ n ob, Γ.lvl x = some n ∧ Γ.ownedOwner n = true ∧
      chk p C (("with", .other) :: Γ.modAt n Entry.hold) body = some ob ∧ actOut n ob = some o := by
  simp only [chk] at h
  split at h
  · rename_i n hn
    split at h
    · rename_i hown
      cases hb : chk p C (("with", .other) :: Γ.modAt n Entry.hold) body with
      | none => simp [hb] at h
      | some ob => simp only [hb] at h; exact ⟨n, ob, hn, hown, hb, h⟩
    · cases h
  · cases h

theorem chk_allocRef_eq {p : Program} {C : Cert} {Γ : Ctx} {l : Nat} {lk : Bool} {q : Place}
    {e : Expr} {o : Out} (h : chk p C Γ (.allocRef l lk q e) = some o) :
    ∃ x ov, q = .var x ∧ chk p C Γ e = some ov ∧ refOut p lk x ov = some o := by
  simp only [chk] at h
  split at h
  · rename_i x
    cases hv : chk p C Γ e with
    | none => simp [hv] at h
    | some ov => simp only [hv] at h; exact ⟨x, ov, rfl, rfl, h⟩
  · cases h

theorem refOut_eq {p : Program} {lk : Bool} {x : String} {ov o : Out}
    (h : refOut p lk x ov = some o) : o.ctx = ov.ctx ∧ o.arr = ov.arr ∧ o.os = [] := by
  unfold refOut at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · cases h
    · cases h

theorem actOut_eq {n : Nat} {ob o : Out} (h : actOut n ob = some o) :
    ∃ y Γb, ob.ctx = (y, .other) :: Γb ∧ o = ⟨ob.ty, Ctx.modAt Γb n Entry.unhold,
      ob.arr.map (fun r => { r with ctx := Ctx.modAt r.ctx.tail n Entry.unhold }),
      tyOs ob.ty ob.os⟩ := by
  unfold actOut at h
  split at h
  · rename_i y Γb hc
    split at h
    · cases h; exact ⟨y, Γb, hc, rfl⟩
    · cases h
  · cases h

/-- An activation that ends names neither its level nor above in its value or a borrow local
below it. -/
theorem actOut_osFrom {n : Nat} {ob o : Out} (h : actOut n ob = some o) :
    ∃ y Γb, ob.ctx = (y, .other) :: Γb ∧ Ctx.osFrom Γb.length (tyOs ob.ty ob.os) = false ∧
      ∀ z r, (z, Entry.ref r) ∈ Γb → Ctx.osFrom Γb.length r.os = false := by
  unfold actOut at h
  split at h
  · rename_i y Γb hc
    split at h
    · rename_i hk
      simp only [actOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hk
      refine ⟨y, Γb, hc, hk.1, fun z r hm => ?_⟩
      simpa using hk.2 _ hm
    · cases h
  · cases h

/-! ## Units -/

/-- A function's context at entry, as `thenDo` builds its environment: parameters (last
innermost), then capabilities (last innermost). -/
def fnCtx (p : Program) (C : Cert) (fd : FnDecl) : Ctx :=
  fd.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++ capsCtx fd.caps (fnSigs p C fd)

/-- A function's abort point ends outside it, at a capability parameter whose bound has an abort
edge, by ops the bound lists at an aborting kind (R-Bound; every parameter of that name, as the
environment resolves the innermost). -/
def fnArrOk (fd : FnDecl) (bs : List Sig) (r : Arr) : Bool :=
  decide (r.val = .never) && (fd.caps.zip bs).any (fun (cp, _) => cp.name == r.cap) &&
    (fd.caps.zip bs).all fun (cp, b) =>
      cp.name != r.cap || (b.ab && r.ops.all fun o => (b.kinds.lookup o).any kindAb)

/-- W₄: a parameter's entry; a borrow points into storage that outlives the unit (`o`). -/
def paramE (t : Ty) (o : Node) : Entry := if isRefTy t then .ref ⟨t, [o], false, false⟩ else .loc t true

/-- W₄: parameters (last innermost), borrows pointing into `o`. -/
def paramsCtx (ps : List Param) (o : Node) : Ctx := ps.reverse.map fun q => (q.name, paramE q.ty o)

/-- W₄: capability parameters; in a program with handler state, instances of unknown reach, each
keeping the borrows the unit's loan pairs `L` name (`(m, a)`: a borrow of `m`'s state is kept
across an entry of `a`). Capability `j` is at level `j`. -/
def capsCtxW (p : Program) (L : List (Nat × Nat)) (M : List Bool) (cps : List CapParam)
    (sigs : List Sig) : Ctx :=
  if stateful p then
    ((cps.zip sigs).zipIdx.map fun ((c, s), a) =>
      (c.name, Entry.inst ⟨s, M.getD a false, none, none, (L.filter (·.2 == a)).map (·.1)⟩)).reverse
  else capsCtx cps sigs

/-- `fnCtx` as `check₂` checks a body (W₄: borrow parameters and capability instances). -/
def fnCtxW (p : Program) (C : Cert) (fd : FnDecl) : Ctx :=
  paramsCtx fd.params .ext ++
    capsCtxW p ((C.loans.lookup fd.name).getD []) ((C.modes.lookup fd.name).getD []) fd.caps (fnSigs p C fd)

/-- W₄: what a function's result may borrow: its borrow parameters' referents and the state of
the capability parameters `bs` (the certificate's `borrows`); nothing that ends with it, through
a payload or a non-unique path (R-Escape, R-ShapeStable). -/
def fnOsOk (bs : List Nat) : Node → Bool
  | .ext => true
  | .state m => bs.contains m
  | _ => false

/-- A function body: its type is the declared result (or `!`), its parameters are consumed when
it returns, and it aborts only through a capability whose bound has an abort edge. -/
def fnOk (p : Program) (C : Cert) (fd : FnDecl) : Bool :=
  (fnSigs p C fd).length == fd.caps.length && (fnCalls p C fd).length == fd.caps.length &&
  match chk p C (fnCtxW p C fd) fd.body with
  | none => false
  | some o =>
    (decide (o.ty = fd.ret) || decide (o.ty = .never)) &&
      (decide (o.ty = .never) || o.ctx.mdFree p) && o.arr.all (fnArrOk fd (fnCalls p C fd)) &&
      (o.ctx.reach (tyOs o.ty o.os)).all (fnOsOk ((C.borrows.lookup fd.name).getD []))

/-- A clause's context, as `callClause` builds its environment: the `cont k` binder of a
`linear`/`once` clause innermost (its cell comes last), parameters (last innermost), `self`, then
the handler's capabilities (last innermost). -/
def clauseCtx (p : Program) (h : HandlerDecl) (sigs : List Sig) (cl : Clause) : Ctx :=
  let base := cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
    ("self", Entry.other) :: capsCtx h.caps sigs
  match cl.cont, findOp p h.effect cl.op with
  | some k, some od => if kindS cl.kind then (k, Entry.loc (.cont od.ret cl.kind) true) :: base else base
  | _, _ => base

/-- A clause that does not suspend binds no continuation. -/
theorem clauseCtx_of_kindS {p : Program} {h : HandlerDecl} {sigs : List Sig} {cl : Clause}
    (hk : kindS cl.kind = false) : clauseCtx p h sigs cl =
      cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)) ++
        ("self", Entry.other) :: capsCtx h.caps sigs := by
  unfold clauseCtx; split <;> simp [hk]

/-- A clause's context: owned locals, then `self` and the handler's capabilities. -/
theorem clauseCtx_eq (p : Program) (h : HandlerDecl) (sigs : List Sig) (cl : Clause) :
    ∃ pre : Ctx, (∀ e ∈ pre, ∃ t, e.2 = .loc t true) ∧
      clauseCtx p h sigs cl = pre ++ ("self", Entry.other) :: capsCtx h.caps sigs := by
  have hb : ∀ e ∈ cl.params.reverse.map (fun q => (q.name, Entry.loc q.ty true)),
      ∃ t, e.2 = .loc t true := by
    intro e he
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
    exact ⟨q.ty, rfl⟩
  unfold clauseCtx
  split
  · split
    · refine ⟨_ :: _, ?_, rfl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, rfl⟩
      · exact hb e he
    · exact ⟨_, hb, rfl⟩
  · exact ⟨_, hb, rfl⟩

/-- What `finally[c]` sees of its own capability: the handler's signature without the ops that
suspend, since the delimiter they would capture to is gone (R-finally-suspend-own). -/
def finSig (p : Program) (h : HandlerDecl) : Sig :=
  ⟨h.effect, (handlerSig p h).kinds.filter fun (_, k) => !kindS k⟩

/-- `finally`'s context, as `exitWith` builds its environment: its own capability (at `finSig`;
`certOk` rejects every abort through it, since `finally` runs after the `with`'s delimiter is
gone: R-finally-raise-own), `self`, the handler's capabilities. -/
def finCtx (p : Program) (h : HandlerDecl) (sigs : List Sig) : Ctx :=
  (h.finallyCap.map fun c => (c, Entry.cap (finSig p h))).toList ++
    ("self", Entry.other) :: capsCtx h.caps sigs

/-- W₄: `self` in a clause (`fin = false`) or `finally` of a handler with fields, which owns the
non-copy ones; `.other` without fields. -/
def selfE (p : Program) (h : HandlerDecl) (fin : Bool) : Entry :=
  if h.fields.isEmpty then .other
  else .selfS h.name
    (if fin then some ((h.fields.filter fun q => !copyTy p q.ty).map fun q => (q.name, true)) else none)

/-- `clauseCtx` as `check₂` checks a clause (W₄: borrow parameters point into the perform site's
frame, gone before a `raise` clause runs, R-Clause 10; `self` of a handler with fields; capability
instances keeping what the pair's loans say). -/
def clauseCtxW (p : Program) (C : Cert) (h : HandlerDecl) (sigs : List Sig) (cl : Clause) : Ctx :=
  let ce := findCert C h.name sigs
  let base := paramsCtx cl.params (if cl.kind == .raise then .stale else .frame) ++
    ("self", selfE p h false) ::
      capsCtxW p ((ce.map (·.loans)).getD []) ((ce.map (·.modes)).getD []) h.caps sigs
  match cl.cont, findOp p h.effect cl.op with
  | some k, some od => if kindS cl.kind then (k, Entry.loc (.cont od.ret cl.kind) true) :: base else base
  | _, _ => base

/-- `finCtx` as `check₂` checks `finally` (W₄: its own capability an instance whose entry enters
`self` and Δ_inst, `self` owning the non-copy fields). -/
def finCtxW (p : Program) (C : Cert) (h : HandlerDecl) (sigs : List Sig) : Ctx :=
  let ce := findCert C h.name sigs
  let k := h.caps.length
  let ownE : Entry := if stateful p
    then .inst ⟨finSig p h, h.shared, some (k :: List.range k), ce.map (·.results), []⟩
    else .cap (finSig p h)
  (h.finallyCap.map fun c => (c, ownE)).toList ++ ("self", selfE p h true) ::
    capsCtxW p ((ce.map (·.loans)).getD []) ((ce.map (·.modes)).getD []) h.caps sigs

/-- W₄: what a clause's value may borrow (`chkClause`'s flags): a `tail`/`fallible`/`terminal`
one's, which the perform receives, what the pair's `results` say of its op (its state, Δ_inst's,
the perform site's frame); a `raise` one's, which reaches the `with`, nothing. -/
def clauseOsOk (C : Cert) (h : HandlerDecl) (sigs : List Sig) (cl : Clause) (o : Out) : Bool :=
  let r := ((((findCert C h.name sigs).map (·.results)).getD []).lookup cl.op).getD {}
  let k := h.caps.length
  (o.ctx.reach (tyOs o.ty o.os)).all fun n => match n with
    | .state m | .field m _ => cl.kind != .raise && ((m == k && r.state) || (m < k && r.inst))
    | .frame => cl.kind != .raise && r.frame
    | _ => false

/-- `n` names only capabilities of `h`, and `ops` only ops of capability `j` among `E j`: an abort
through it leaves the handler's `with` (R-With, the `with`'s escaping edges). -/
def capEsc (h : HandlerDecl) (E : Nat → List String) (n : String) (ops : List String) : Bool :=
  n != "self" && (List.range h.caps.length).all fun j =>
    h.caps[j]?.map (·.name) != some n || ops.all (E j).contains

/-- An abort point of a clause: `abort(v)` to its own `with` (a `fallible` clause only, at the
`with`'s type), or an abort through the handler's capabilities by ops among `E`. -/
def clauseArrOk (h : HandlerDecl) (wty : Ty) (E : Nat → List String) (fallible : Bool) (r : Arr) :
    Bool :=
  (fallible && r.cap == "self" && (decide (r.val = .never) || decide (r.val = wty))) ||
  (decide (r.val = .never) && capEsc h E r.cap r.ops)

/-- R-Conform per clause kind: a `tail` clause returns the op's result and does not abort; a
`terminal` one does not return or abort (terminal-return); a `fallible` one returns the op's
result or aborts; a `raise` one runs at its `with` after the unwind, so its value is the `with`'s;
a `linear`/`once` one ends in `resume` or `cancel`, so it has type `!`, and aborts only through
the handler's capabilities. Parameters are consumed when it returns. -/
def clauseOutOk (p : Program) (h : HandlerDecl) (wty : Ty) (esc : Nat → List String) (od : OpDecl) :
    Kind → Out → Bool
  | .tail, o => o.arr.isEmpty && (decide (o.ty = .never) || (decide (o.ty = od.ret) && o.ctx.mdFree p))
  | .terminal, o => o.arr.isEmpty && decide (o.ty = .never)
  | .fallible, o => o.arr.all (clauseArrOk h wty esc true) &&
      (decide (o.ty = .never) || (decide (o.ty = od.ret) && o.ctx.mdFree p))
  | .raise, o => o.arr.all (clauseArrOk h wty esc false) &&
      (decide (o.ty = .never) || (decide (o.ty = wty) && o.ctx.mdFree p))
  | .linear, o | .once, o => o.arr.all (clauseArrOk h wty esc false) && decide (o.ty = .never)

mutual
/-- The body may end in `cancel` (only tail positions hold one in W₃). -/
def cancels : Expr → Bool
  | .cancel .. => true
  | .let_ _ _ _ _ b | .seq _ _ b => cancels b
  | .if_ _ _ t e => cancels t || cancels e
  | .match_ _ _ _ _ bodies => cancelsAny bodies
  | _ => false
def cancelsAny : List Expr → Bool
  | [] => false
  | e :: es => cancels e || cancelsAny es
end

/-- A clause under the handler's capability signatures: it serves an op of the effect at the
declared kind or a stricter one (R-Conform), its parameters have the op's types, it may cancel
only if the `with` takes `()`, and its body checks at its kind, aborting outward only through
what `escs` lists for its op. That a clause binds a continuation exactly when its kind suspends
(W-Cont) is `inW3`'s. -/
def clauseOk (p : Program) (C : Cert) (h : HandlerDecl) (sigs : List Sig) (wty : Ty)
    (escs : List (String × Nat × String)) (cl : Clause) : Bool :=
  match findOp p h.effect cl.op with
  | none => false
  | some od =>
    kindLe od.kind cl.kind && decide (cl.params.map (·.ty) = od.params.map (·.ty)) &&
    (!cancels cl.body || decide (wty = .unit)) &&
    match chk p C (clauseCtxW p C h sigs cl) cl.body with
    | none => false
    | some o => clauseOutOk p h wty (escOps escs [cl.op]) od cl.kind o && clauseOsOk C h sigs cl o

/-- A handler `with` may install under `sigs`: a clause for every op, and every clause checks
(W₂/W₃: no fields, not `shared`; W₄ admits both, under `stateful`, with distinct field names,
W-Name). -/
def handlerOk (p : Program) (C : Cert) (h : HandlerDecl) (sigs : List Sig) (wty : Ty)
    (escs : List (String × Nat × String)) : Bool :=
  (stateful p && decide (h.fields.map (·.name)).Nodup || !h.shared && h.fields.isEmpty) &&
    sigs.length == h.caps.length &&
  (effOps p h.effect).all (fun od => (h.clauses.find? (·.op == od.name)).isSome) &&
  h.clauses.all (clauseOk p C h sigs wty escs)

/-- A certificate pair checks: its handler under its signatures, each clause aborting outward
only as `escs` lists for its op, and its `finally` with a value that needs no destruction,
aborting only if `finAb` says so, only as `finEscs` lists, and never to its own `with`, whose
delimiter is gone.
W₄: handler state that must be destroyed needs a `finally` that consumes it (R-Linear,
W-ExplicitDrop; `finishWith` drops what is left). -/
def certOk (p : Program) (C : Cert) (ce : HCert) : Bool :=
  match findHandler p ce.handler with
  | none => false
  | some h =>
    handlerOk p C h ce.sigs ce.wty ce.escs &&
    match h.finBody with
    | none => h.fields.all fun q => !md p q.ty
    | some fb =>
      match chk p C (finCtxW p C h ce.sigs) fb with
      | none => false
      | some o =>
        (!o.ab || ce.finAb) && (decide (o.ty = .never) || !md p o.ty) &&
        o.arr.all (fun r => clauseArrOk h ce.wty (finOps ce.finEscs) false r &&
          h.finallyCap != some r.cap) &&
        -- W₄: `finally` consumes every field that must be destroyed (R-Linear, W-ExplicitDrop)
        (decide (o.ty = .never) || !o.ctx.any fun (_, e) => match e with
          | .selfS hn (some fs) => selfOwes p hn fs
          | _ => false)

/-- Drop glue: no capabilities (glue that takes some is outside W₂), `self` is unusable, the
value is `()`, and it cannot abort. A bitcopy struct is `forget` and has no glue (R-Kinds):
consuming one consumes a copy (decision 124). -/
def glueOk (p : Program) (C : Cert) (sd : StructDecl) : Bool :=
  (sd.dropCaps.isEmpty && (!sd.copy || (decide (sd.destr = .forget) && sd.drop.isNone))) &&
  match sd.drop with
  | none => true
  | some body =>
    match chk p C [("self", .other)] body with
    | none => false
    | some o => (decide (o.ty = .unit) || decide (o.ty = .never)) && !o.ab

/-- `main` takes no value parameters (W-Root), and the root serves each of its capabilities at
its signature: the root's effect, each op at the root's kind; an op the root serves by returning
`()` is declared to return `Unit`. -/
def mainOk (p : Program) (C : Cert) : Bool :=
  match findFn p "main" with
  | some m =>
    m.params.isEmpty && (fnSigs p C m).length == m.caps.length &&
    (m.caps.zip (fnSigs p C m)).all fun (cp, sg) =>
      match rootKind cp.effect with
      | some k => (k != .tail || (effOps p cp.effect).all fun od => decide (od.ret = .unit)) &&
          sg.effect == cp.effect && sg.kinds.all fun x => kindLe x.2 k
      | none => false
  | none => false

/-- The W₂ checker: every function, drop glue and certificate pair, reachable or not, and the
enum names are distinct (W-Name). -/
def check₂ (p : Program) (C : Cert) : Bool :=
  p.fns.all (fnOk p C) && p.structs.all (glueOk p C) && mainOk p C && C.handlers.all (certOk p C) &&
    decide ((p.enums.map fun e => e.name).Nodup) &&
    decide ((p.enums.flatMap fun e => e.variants.map fun v => v.name).Nodup)

/-! ## The sub-fragment, syntactically -/

/-- The types W₂ locals have: no borrows, continuations, queues or `!`. -/
def tyW2 : Ty → Bool
  | .unit | .int | .bool | .str | .struct _ | .enum _ => true
  | _ => false

theorem isCont_of_tyW2 {t : Ty} (h : tyW2 t = true) : isCont t = false := by
  cases t <;> simp_all [tyW2, isCont]

/-- `destroy` of a W₂ value needs nothing of WR's (`destroyOk`). -/
theorem destroyOk_of_tyW2 {Γ : Ctx} {t : Ty} (h : tyW2 t = true) : destroyOk Γ t = true := by
  cases t <;> simp_all [tyW2, destroyOk]

/-- No W₂ local is an owner, whose scope end WR checks (`ownerNamed`). -/
theorem ownerNamed_of_tyW2 {v t : Ty} (h : tyW2 v = true) : ownerNamed v t = false := by
  cases v <;> simp_all [tyW2, ownerNamed]

/-- The types W₂ results have: a local's, or `!`. -/
def retW2 (t : Ty) : Bool := t == .never || tyW2 t

mutual
def exprInW2 : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read _ (.var _) | .structLit .. => true
  | .destroy .. | .discard .. | .forget .. => true
  | .let_ _ _ ann a b => ann.all tyW2 && exprInW2 a && exprInW2 b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInW2 a && exprInW2 b
  | .if_ _ c t e => exprInW2 c && exprInW2 t && exprInW2 e
  | .event _ e | .abort _ e => exprInW2 e
  | .call _ _ ts _ args => ts.isEmpty && exprsInW2 args
  | .perform _ _ _ args => exprsInW2 args
  | .with_ _ _ _ _ args body => args.isEmpty && exprInW2 body
  | .variant _ _ _ args => exprsInW2 args
  | .match_ _ none x pats bodies => (pats.length == bodies.length) && exprInW2 x && exprsInW2 bodies
  | _ => false
def exprsInW2 : List Expr → Bool
  | [] => true
  | e :: es => exprInW2 e && exprsInW2 es
end

mutual
/-- A W₂ expression never cancels. -/
theorem cancels_of_inW2 : ∀ e : Expr, exprInW2 e = true → cancels e = false
  | .let_ _ _ _ _ b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [cancels]; exact cancels_of_inW2 b h.2
  | .seq _ _ b, h => by
    simp only [exprInW2, Bool.and_eq_true] at h; simp only [cancels]; exact cancels_of_inW2 b h.2
  | .if_ _ _ t e, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [cancels, cancels_of_inW2 t h.1.2, cancels_of_inW2 e h.2, Bool.or_self]
  | .match_ _ none _ _ bodies, h => by
    simp only [exprInW2, Bool.and_eq_true] at h
    simp only [cancels]; exact cancelsAny_of_inW2 bodies h.2
  | .match_ _ (some _) _ _ _, h => by simp [exprInW2] at h
  | .cancel .., h => by simp [exprInW2] at h
  | .unit _, _ | .int .., _ | .bool .., _ | .str .., _ | .read .., _ | .bin .., _
  | .structLit .., _ | .destroy .., _ | .destroyCaps .., _ | .discard .., _ | .forget .., _
  | .borrow .., _ | .assign .., _ | .call .., _ | .perform .., _ | .with_ .., _ | .variant .., _
  | .onAbort .., _ | .abort .., _ | .resume .., _ | .coin _, _ | .event .., _ | .queue _, _
  | .push .., _ | .pop .., _ | .dropEmpty .., _ => rfl
theorem cancelsAny_of_inW2 : ∀ es : List Expr, exprsInW2 es = true → cancelsAny es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [exprsInW2, Bool.and_eq_true] at h
    simp only [cancelsAny, cancels_of_inW2 e h.1, cancelsAny_of_inW2 es h.2, Bool.or_self]
end

/-- A W₂ handler: no fields, not `shared`, clauses that do not suspend. -/
def handlerInW2 (h : HandlerDecl) : Bool :=
  !h.shared && h.fields.isEmpty &&
    h.clauses.all (fun cl => kindW2 cl.kind && cl.params.all (tyW2 ·.ty) && exprInW2 cl.body) &&
    h.finBody.all exprInW2

/-- A struct the proved fragments admit: drop glue without capabilities, and no fields (fields
as data are Kernel W's, decision 822; no proof covers them yet). -/
def _root_.KW.StructDecl.bare (s : StructDecl) : Bool := s.dropCaps.isEmpty && s.fields.isEmpty

theorem _root_.KW.StructDecl.bare_caps {s : StructDecl} (h : s.bare = true) : s.dropCaps = [] := by
  simp only [StructDecl.bare, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1

theorem _root_.KW.StructDecl.bare_fields {s : StructDecl} (h : s.bare = true) : s.fields = [] := by
  simp only [StructDecl.bare, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.2

/-- Kernel W₂: every function body, drop glue, handler clause and `finally` is a W₂ expression,
no struct has fields and no drop glue takes capabilities, every handler is a W₂ handler, every
op of every effect has a kind that does not suspend, and every declared type is a W₂ type.
Enums may be declared, with scalar payloads, built by variant literals, and taken apart by
`match` whose arms cover them. -/
def inW2 (p : Program) : Bool :=
  p.fns.all (fun fd => exprInW2 fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
    (p.structs.all fun s => s.bare && s.drop.all exprInW2) &&
    p.handlers.all handlerInW2 &&
    p.effects.all (·.ops.all fun od => kindW2 od.kind && od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)

/-- `inW2` without its enum conjunct, in the shape the proofs destructure. -/
theorem inW2_parts {p : Program} (h : inW2 p = true) :
    ((p.fns.all (fun fd => exprInW2 fd.body && fd.params.all (tyW2 ·.ty) && retW2 fd.ret) &&
      (p.structs.all fun s => s.bare && s.drop.all exprInW2)) &&
      p.handlers.all handlerInW2 &&
      p.effects.all (·.ops.all fun od => kindW2 od.kind && od.params.all (tyW2 ·.ty) && retW2 od.ret))
      = true := by
  simp only [inW2, Bool.and_eq_true] at h ⊢; exact h.1

theorem inW2_fields {p : Program} (h : inW2 p = true) {sd : StructDecl} (hsd : sd ∈ p.structs) :
    sd.fields = [] := by
  simp only [inW2, Bool.and_eq_true, List.all_eq_true] at h
  exact StructDecl.bare_fields (h.1.1.1.2 sd hsd).1

/-- In a program whose structs have no fields, a struct holds nothing by value. -/
theorem heldAny_struct_nil {p : Program} {f : Ty → Bool} {n : String}
    (h : ∀ sd ∈ p.structs, sd.fields = []) : Check.heldAny p f (.struct n) = false := by
  unfold Check.heldAny
  generalize p.structs.length + p.enums.length = k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Check.namedAny]
    cases hs : Check.structDecl p n with
    | none => rfl
    | some sd => simp [h sd (List.mem_of_find?_eq_some hs)]

theorem inW2_enum {p : Program} (h : inW2 p = true) : ∀ e ∈ p.enums,
    e.destr = .forget ∧ ∀ v ∈ e.variants, ∀ t ∈ v.payload, payloadW2 t = true := by
  simp only [inW2, Bool.and_eq_true, List.all_eq_true] at h
  intro e he
  have := h.2 e he
  refine ⟨?_, this.2⟩
  have h1 := this.1
  revert h1; cases e.destr <;> decide

theorem inW2_enums {p : Program} (h : inW2 p = true) : ∀ e ∈ p.enums, e.destr = .forget :=
  fun e he => (inW2_enum h e he).1

/-- A W₂ enum's payloads are scalars, so no walk over them finds what no scalar has. -/
theorem inW2_enumAny {p : Program} (h : inW2 p = true) {f : Ty → Bool}
    (hf : ∀ t, payloadW2 t = true → f t = false) (n : String) : Check.enumAny p f n = false := by
  unfold Check.enumAny
  cases p.enums.length with
  | zero => rfl
  | succ k =>
    simp only [Check.enumAny.go]
    cases he : Check.enumDecl p n with
    | none => rfl
    | some e =>
      have hp := (inW2_enum h e (List.mem_of_find?_eq_some he)).2
      simp only [Option.any_some]
      refine List.any_eq_false.mpr fun v hv hc => ?_
      obtain ⟨t, ht, hc⟩ := List.any_eq_true.mp hc
      have hs := hp v hv t ht
      rw [hf t hs] at hc
      cases t <;> simp_all [payloadW2]

/-- A W₂ enum need not be destroyed. -/
theorem inW2_enum_md {p : Program} (h : inW2 p = true) (n : String) :
    Check.mustDestroy p (.enum n) = false := by
  unfold Check.mustDestroy Check.isLinear
  simp only [Check.needsDrop, Check.mayBox, Bool.or_false, Bool.or_eq_false_iff]
  refine ⟨?_, inW2_enumAny h (fun t ht => by cases t <;> simp_all [payloadW2]) n⟩
  simp only [Check.destr]
  cases he : Check.enumDecl p n with
  | none => rfl
  | some e =>
    simp only [inW2_enums h e (List.mem_of_find?_eq_some he), Option.map_some, Option.getD_some]
    decide

/-- No W₂ type carries a borrow as weir sees it. -/
theorem inW2_carries {p : Program} (h : inW2 p = true) {t : Ty} (ht : tyW2 t = true) :
    Check.carriesBorrow p (Check.CTy.of t) = false := by
  cases t <;> simp_all [tyW2, Check.CTy.of, Check.carriesBorrow]
  · exact ⟨heldAny_struct_nil fun sd hsd => inW2_fields h hsd,
      heldAny_struct_nil fun sd hsd => inW2_fields h hsd⟩
  · exact ⟨inW2_enumAny h (f := Check.carriesBorrow.isBorrowTy)
      (fun t ht => by cases t <;> simp_all [payloadW2, Check.carriesBorrow.isBorrowTy]) _,
      inW2_enumAny h (f := Check.carriesBorrow.viaHandle p (Check.carriesBorrow.DEPTH p))
      (fun t ht => by
        cases t <;> simp_all [payloadW2, Check.carriesBorrow.viaHandle, Check.carriesBorrow.DEPTH]) _⟩

theorem kindS_of_kindW2 {k : Kind} (h : kindW2 k = true) : kindS k = false := by
  cases k <;> simp_all [kindW2, kindS]

theorem clause_kindW2 {p : Program} (hw : inW2 p = true) {h : HandlerDecl} (hh : h ∈ p.handlers)
    {cl : Clause} (hcl : cl ∈ h.clauses) : kindW2 cl.kind = true := by
  have hp := inW2_parts hw
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  have := hp.1.2 h hh
  simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at this
  exact (this.1.2 cl hcl).1.1

/-- A W₂ handler's signature has no suspending op. -/
theorem handlerSig_w2 {p : Program} (hw : inW2 p = true) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    ∀ x ∈ (handlerSig p h).kinds, kindW2 x.2 = true := by
  have hp := inW2_parts hw
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨-, hhs⟩, heff⟩ := hp
  intro x hx
  simp only [handlerSig, List.mem_map] at hx
  obtain ⟨od, hod, rfl⟩ := hx
  cases hf : h.clauses.find? (·.op == od.name) with
  | some cl =>
    have := hhs h hh
    simp only [handlerInW2, Bool.and_eq_true, List.all_eq_true] at this
    simpa [hf] using (this.1.2 cl (List.mem_of_find?_eq_some hf)).1.1
  | none =>
    simp only [Option.map_none, Option.getD_none]
    simp only [effOps, findEffect] at hod
    cases he : p.effects.find? (·.name == h.effect) with
    | none => simp [he] at hod
    | some ed =>
      simp only [he, Option.map_some, Option.getD_some] at hod
      exact ((heff ed (List.mem_of_find?_eq_some he)) od hod).1.1

/-- On W₂, `finally[c]` sees the handler's whole signature. -/
theorem finSig_w2 {p : Program} (hw : inW2 p = true) {h : HandlerDecl} (hh : h ∈ p.handlers) :
    finSig p h = handlerSig p h := by
  simp only [finSig]
  rw [List.filter_eq_self.mpr fun x hx => by
    simp [kindS_of_kindW2 (handlerSig_w2 hw hh x hx)]]
  rfl

end KW.W2

namespace KW.W2

/-! ## Certificates

`kw` computes the certificate `check₂` reads; soundness holds for every certificate `check₂`
accepts, so nothing here is trusted. -/

/-- A capability name in scope, by the signature it is checked at; `none` for a local that
shadows one. -/
abbrev Scope := List (String × Option Sig)

mutual
/-- The (handler, capability signatures) pairs the `with`s of an expression install. -/
def withSites (p : Program) : Scope → Expr → List (String × List Sig)
  | sc, .with_ _ c hn cs args body =>
    let here := match findHandler p hn, cs.mapM (fun x => (sc.lookup x).join) with
      | some h, some sigs => (hn, sigs) :: withSites p ((c, some (handlerSig p h)) :: sc) body
      | _, _ => []
    withSitesList p sc args ++ here
  | sc, .let_ _ x _ a b => withSites p sc a ++ withSites p ((x, none) :: sc) b
  | sc, .seq _ a b | sc, .bin _ _ a b | sc, .onAbort _ a b => withSites p sc a ++ withSites p sc b
  | sc, .if_ _ c t e => withSites p sc c ++ withSites p sc t ++ withSites p sc e
  | sc, .event _ e | sc, .abort _ e | sc, .resume _ _ e => withSites p sc e
  | sc, .match_ _ none e pats bodies => withSites p sc e ++ withSitesArms p sc pats bodies
  | sc, .match_ _ (some _) _ pats bodies => withSitesArms p sc pats bodies
  | sc, .assign _ _ e => withSites p sc e
  | sc, .variant _ _ _ args => withSitesList p sc args
  | sc, .call _ _ _ _ args | sc, .perform _ _ _ args => withSitesList p sc args
  | _, _ => []
def withSitesList (p : Program) : Scope → List Expr → List (String × List Sig)
  | _, [] => []
  | sc, e :: es => withSites p sc e ++ withSitesList p sc es
def withSitesArms (p : Program) : Scope → List Pat → List Expr → List (String × List Sig)
  | sc, pat :: pats, body :: bodies =>
    withSites p (pat.binders.map (fun b => (b.1, none)) ++ sc) body ++ withSitesArms p sc pats bodies
  | _, _, _ => []
end

def ctxScope (Γ : Ctx) : Scope :=
  Γ.map fun (x, e) => (x, match e with | .cap s => some s | .inst i => some i.sig | _ => none)

/-- The sites every unit `check₂` checks reaches under `C`. -/
def allSites (p : Program) (C : Cert) : List (String × List Sig) :=
  (p.fns.flatMap fun fd => withSites p (ctxScope (fnCtxW p C fd)) fd.body) ++
  (p.structs.flatMap fun sd => (sd.drop.map (withSites p [("self", none)])).getD []) ++
  (C.handlers.flatMap fun ce =>
    match findHandler p ce.handler with
    | none => []
    | some h =>
      (h.clauses.flatMap fun cl => withSites p (ctxScope (clauseCtxW p C h ce.sigs cl)) cl.body) ++
      ((h.finBody.map (withSites p (ctxScope (finCtxW p C h ce.sigs)))).getD []))

/-- The capabilities of `h` that the abort points `arrs` go through, each with the ops by which
(`HCert.finEscs`'s form). -/
def escIdx (h : HandlerDecl) (arrs : List Arr) : List (Nat × String) :=
  (List.range h.caps.length).flatMap fun j =>
    (arrs.filter fun r => r.cap != "self" && h.caps[j]?.map (·.name) == some r.cap).flatMap
      fun r => r.ops.map (j, ·)

/-- What `kw` reads off `KW.check`'s converged round for W₄ (hints only: the proof holds for
every certificate `check₂` accepts): per function its loan pairs and the capabilities its result
borrows, per handler what its op results borrow and its clauses' and `finally`'s loan pairs. -/
structure Facts where
  loans : List (String × List (Nat × Nat)) := []
  borrows : List (String × List Nat) := []
  results : List (String × List (String × OpRes)) := []
  hloans : List (String × List (Nat × Nat)) := []
  modes : List (String × List Bool) := []
  hmodes : List (String × List Bool) := []
  deriving Inhabited

/-- `Facts` from the summaries of `KW.check`'s last round. -/
def factsOf (p : Program) : Facts :=
  let sums := Check.summaries p
  let pairs (ls : List (Nat × Nat × Bool)) : List (Nat × Nat) := (ls.map fun (a, b, _) => (a, b)).eraseDups
  { loans := sums.filterMap fun (u, s) => match u with
      | .body f => some (f, pairs s.loans)
      | _ => none
    borrows := sums.filterMap fun (u, s) => match u with
      | .body f => some (f, s.borrowsCaps)
      | _ => none
    results := sums.filterMap fun (u, s) => match u, s.handler with
      | .handler h, some hi => some (h, hi.facts.results.map fun (op, r) =>
          (op, ({ state := r.state, inst := r.inst, frame := r.frame } : OpRes)))
      | _, _ => none
    hloans := sums.filterMap fun (u, s) => match u, s.handler with
      | .handler h, some hi =>
        some (h, pairs (hi.facts.esc.loans ++ ((hi.facts.fin.map (·.loans)).getD [])))
      | _, _ => none
    modes := sums.filterMap fun (u, s) => match u with
      | .body f => some (f, s.bounds.map (·.sig.shared))
      | _ => none
    hmodes := sums.filterMap fun (u, s) => match u with
      | .handler h => some (h, s.bounds.map (·.sig.shared))
      | _ => none }

/-- A pair under `C`: the type its `with` takes from its clauses (the first `abort(v)` operand or
`raise` clause value that completes), the capabilities its clauses and its `finally` abort
through, and whether `finally` may abort; W₄: what its op results borrow and its loans, from `F`. -/
def hcert (p : Program) (F : Facts) (C : Cert) (hn : String) (sigs : List Sig) : HCert :=
  let results := (F.results.lookup hn).getD []
  let loans := (F.hloans.lookup hn).getD []
  let modes := (F.hmodes.lookup hn).getD []
  match findHandler p hn with
  | none => { handler := hn, sigs, wty := .never, escs := [], finEscs := [], finAb := false, results,
              loans, modes }
  | some h =>
    let outs := h.clauses.filterMap fun cl => (chk p C (clauseCtxW p C h sigs cl) cl.body).map (cl, ·)
    let tys := outs.flatMap fun (cl, o) =>
      (if cl.kind == .raise then [o.ty] else []) ++ (if cancels cl.body then [.unit] else []) ++
        ((o.arr.filter (·.cap == "self")).map (·.val))
    let fin := match h.finBody with
      | some fb => ((chk p C (finCtxW p C h sigs) fb).map (·.arr)).getD []
      | none => []
    { handler := hn, sigs, wty := ((tys.filter (· ≠ .never)).head?).getD .never,
      escs := outs.flatMap (fun (cl, o) => (escIdx h o.arr).map fun (j, o') => (cl.op, j, o')),
      finEscs := escIdx h fin, finAb := !fin.isEmpty,
      results, loans, modes }

/-- One round: every pair's `with` type, escapes and `finally` flag, against the previous round's
certificate. -/
def refine (p : Program) (F : Facts) (pairs : List (String × List Sig)) (C : Cert) : Cert :=
  { C with handlers := pairs.map fun (hn, sigs) => hcert p F C hn sigs }

/-- Grows the pairs until every site has one and every flag is stable, or `fuel` runs out. -/
def certifyGo (p : Program) (F : Facts) (bounds calls : List (String × List Sig)) :
    Nat → List (String × List Sig) → Cert
  | 0, pairs =>
    refine p F pairs { bounds, calls, loans := F.loans, borrows := F.borrows, modes := F.modes }
  | n + 1, pairs =>
    -- the flags are recomputed against the previous round's certificate until they settle
    let C := (List.range 6).foldl (fun C _ => refine p F pairs C)
      { bounds, calls, loans := F.loans, borrows := F.borrows, modes := F.modes }
    let new := (allSites p C).filter (fun s => !pairs.contains s)
    if new.isEmpty then C else certifyGo p F bounds calls n (pairs ++ new.eraseDups)

def certify (p : Program) (bounds calls : List (String × List Sig)) : Cert :=
  certifyGo p (factsOf p) bounds calls 16 []

theorem lookup_mem {α : Type} {op : String} {v : α} :
    ∀ {l : List (String × α)}, l.lookup op = some v → (op, v) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; simp at he; subst he; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Sig.ab_of_abOn {s b : Sig} (h : s.abOn b = true) : s.ab = true := by
  unfold Sig.abOn at h
  obtain ⟨⟨op, kb⟩, -, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at h
  cases hs : s.kinds.lookup op with
  | none => simp [hs] at h
  | some ks =>
    simp only [hs, Option.any_some] at h
    exact List.any_eq_true.mpr ⟨(op, ks), lookup_mem hs, h.2⟩

/-- An abort point of a call: through a capability argument whose signature aborts on an op its
parameter's bound lists at an aborting kind, by those ops. -/
theorem callArrs_mem' {caps : List String} {bs : List Sig} {Γ : Ctx} {r : Arr}
    (h : r ∈ callArrs caps bs Γ) :
    ∃ c b sg, (c, b) ∈ caps.zip bs ∧
      (Γ.find c = some (.cap sg) ∨ ∃ i, Γ.find c = some (.inst i) ∧ i.sig = sg) ∧
      sg.abOn b = true ∧ r = ⟨c, Γ, .never, sg.abOps b⟩ := by
  unfold callArrs at h
  obtain ⟨⟨c, b⟩, hc, he⟩ := List.mem_filterMap.mp h
  cases hf : Γ.find c with
  | none => simp [hf] at he
  | some e =>
    cases e with
    | cap sg =>
      simp only [hf] at he
      split at he
      · cases he; exact ⟨c, b, sg, hc, .inl hf, ‹_›, rfl⟩
      · cases he
    | inst i =>
      simp only [hf] at he
      split at he
      · cases he; exact ⟨c, b, i.sig, hc, .inr ⟨i, hf, rfl⟩, ‹_›, rfl⟩
      · cases he
    | _ => simp [hf] at he

theorem callArrs_ctx {caps : List String} {bs : List Sig} {Γ : Ctx} {r : Arr}
    (h : r ∈ callArrs caps bs Γ) : r.ctx = Γ := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := callArrs_mem' h
  rfl

theorem callArrs_val {caps : List String} {bs : List Sig} {Γ : Ctx} {r : Arr}
    (h : r ∈ callArrs caps bs Γ) : r.val = .never := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := callArrs_mem' h
  rfl

/-- An abort point a `with`'s clauses take: through its handler's capability `j`, from `L`, by the
ops `E j`, some. -/
theorem escArrs_mem {E : Nat → List String} {caps : List String} {L : Ctx} {r : Arr}
    (h : r ∈ escArrs E caps L) :
    ∃ j c, caps[j]? = some c ∧ E j ≠ [] ∧ r = ⟨c, L, .never, E j⟩ := by
  unfold escArrs at h
  obtain ⟨j, -, he⟩ := List.mem_filterMap.mp h
  cases hc : caps[j]? with
  | none => simp [hc] at he
  | some c =>
    simp only [hc] at he
    split at he
    · cases he
    · rename_i hne
      cases he
      exact ⟨j, c, hc, by simpa using hne, rfl⟩

theorem escArrs_ctx {E : Nat → List String} {caps : List String} {L : Ctx} {r : Arr}
    (h : r ∈ escArrs E caps L) : r.ctx = L := by
  obtain ⟨_, _, _, _, rfl⟩ := escArrs_mem h
  rfl

theorem escArrs_val {E : Nat → List String} {caps : List String} {L : Ctx} {r : Arr}
    (h : r ∈ escArrs E caps L) : r.val = .never := by
  obtain ⟨_, _, _, _, rfl⟩ := escArrs_mem h
  rfl

theorem withEscs_mem {h : HandlerDecl} {ce : HCert} {caps : List String} {c : String}
    {arr : List Arr} {r : Arr} (hr : r ∈ withEscs h ce caps c arr) :
    ∃ r0 ∈ arr, r0.cap = c ∧ r ∈ escArrs (escOps ce.escs (r0.ops ++ raiseOps h)) caps r0.ctx.tail := by
  unfold withEscs at hr
  obtain ⟨r0, hr0, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨hr0, hc⟩ := List.mem_filter.mp hr0
  exact ⟨r0, hr0, by simpa using hc, hr⟩

theorem capSigs_length {Γ : Ctx} : ∀ {caps : List String} {sigs : List Sig},
    capSigs Γ caps = some sigs → sigs.length = caps.length
  | [], _, h => by simp only [capSigs, Option.some.injEq] at h; subst h; rfl
  | x :: xs, sigs, h => by
    simp only [capSigs] at h
    split at h
    · rename_i sg ss _ hss
      cases h
      simp [capSigs_length hss]
    · rename_i i ss _ hss
      cases h
      simp [capSigs_length hss]
    · contradiction

theorem pushBinds_length (bs : List (String × Ty)) (Γ : Ctx) :
    (pushBinds bs Γ).length = bs.length + Γ.length := by
  induction bs generalizing Γ with
  | nil => simp [pushBinds]
  | cons b bs ih =>
    rw [show pushBinds (b :: bs) Γ = pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ) from rfl, ih]
    simp only [List.length_cons]; omega

theorem Ctx.abortFree_cons {p : Program} (x : String) (e : Entry) (Γ : Ctx) :
    Ctx.abortFree p ((x, e) :: Γ) = (e.guarded p && Ctx.abortFree p Γ) := rfl

theorem Ctx.hold_cons (x : String) (e : Entry) (Γ : Ctx) (H : List String) :
    Ctx.hold ((x, e) :: Γ) H = (x, if H.contains x then e.hold else e) :: Ctx.hold Γ H := rfl

theorem Ctx.view_cons (x : String) (e : Entry) (Γ : Ctx) (H : List String) :
    Ctx.view ((x, e) :: Γ) H = (x, if H.contains x then e else e.disown) :: Ctx.view Γ H := rfl

/-! ## W₄'s additions on W₂ and W₃ code

The proofs about W₂ and W₃ read these: on a context of W₂ entries (`Ctx.Old`), with values that
borrow nothing, W₄'s rules change nothing. -/

/-- An entry W₂ and W₃ code has. -/
def Entry.old : Entry → Bool
  | .loc .. | .held _ | .cap _ | .other => true
  | _ => false

/-- A context of W₂ and W₃ entries only. -/
def Ctx.Old (Γ : Ctx) : Prop := ∀ e ∈ Γ, e.2.old = true

theorem Ctx.Old.tail {y : String} {e : Entry} {Γ : Ctx} (h : Ctx.Old ((y, e) :: Γ)) : Ctx.Old Γ :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Ctx.Old.head {y : String} {e : Entry} {Γ : Ctx} (h : Ctx.Old ((y, e) :: Γ)) : e.old = true :=
  h (y, e) List.mem_cons_self

theorem Ctx.find_old {Γ : Ctx} (h : Ctx.Old Γ) : ∀ {x : String} {e : Entry}, Γ.find x = some e → e.old = true := by
  induction Γ with
  | nil => intro x e hf; simp [Ctx.find] at hf
  | cons ye Γ ih =>
    obtain ⟨y, e'⟩ := ye
    intro x e hf
    simp only [Ctx.find] at hf
    split at hf
    · cases hf; exact h.head
    · exact ih h.tail hf

theorem Ctx.killIn_old {Δ : Ctx} {bad : Node → Bool} : ∀ {Γ : Ctx}, Ctx.Old Γ → Ctx.killIn Δ bad Γ = some Γ
  | [], _ => rfl
  | (y, e) :: Γ, h => by
    have he := h.head
    have ih := Ctx.killIn_old (Δ := Δ) (bad := bad) h.tail
    cases e <;> simp_all [Entry.old, Ctx.killIn]

theorem Ctx.kill_old {Γ : Ctx} (h : Ctx.Old Γ) (bad : Node → Bool) : Γ.kill bad = some Γ :=
  Ctx.killIn_old h

theorem Ctx.reachF_nil (Γ : Ctx) : ∀ k, Γ.reachF k [] = []
  | 0 => rfl
  | _ + 1 => by simp [Ctx.reachF]

theorem Ctx.reach_nil (Γ : Ctx) : Γ.reach [] = [] := Ctx.reachF_nil Γ _

theorem Ctx.reentryOk_old {p : Program} {E : List Nat} : ∀ {Γ : Ctx}, Ctx.Old Γ →
    Γ.reentryOk p E = true
  | [], _ => rfl
  | (y, e) :: Γ, h => by
    have he := h.head
    have ih := Ctx.reentryOk_old (p := p) (E := E) h.tail
    cases e with
    | selfS hn own => simp [Entry.old] at he
    | _ => simpa [Ctx.reentryOk] using ih

theorem Ctx.use_old {p : Program} {Γ : Ctx} {E : List Nat} (h : Ctx.Old Γ) : Γ.use p E [] = some Γ := by
  simp [Ctx.use, Ctx.reach_nil, Ctx.kill_old h, Ctx.reentryOk_old h]

theorem Ctx.reachesFrom_nil (Γ : Ctx) (n : Nat) : Γ.reachesFrom n [] = false := by
  simp [Ctx.reachesFrom, Ctx.reach_nil]

/-- `Ctx.osFrom` is the direct bound: no origin names a level at `n` or above (decision 2484). -/
theorem Ctx.osFrom_eq_false {n : Nat} {os : List Node} :
    Ctx.osFrom n os = false ↔ ∀ o ∈ os, ∀ m, o.lvl = some m → m < n := by
  simp only [Ctx.osFrom, List.any_eq_false]
  refine ⟨fun h o ho m hm => ?_, fun h o ho => ?_⟩
  · have := h o ho
    rw [hm] at this
    simp at this
    omega
  · cases hm : o.lvl with
    | none => simp
    | some m => have := h o ho m hm; simp; omega

/-- No origins name no level (decision 2484). -/
theorem Ctx.osFrom_nil (n : Nat) : Ctx.osFrom n [] = false := rfl

/-- What the origins name directly they reach: a `reachesFrom` bound is an `osFrom` one
(decision 2484). -/
theorem Ctx.osFrom_of_reachesFrom {Γ : Ctx} {n : Nat} {os : List Node}
    (h : Γ.reachesFrom n os = false) : Ctx.osFrom n os = false := by
  simp only [Ctx.reachesFrom, Ctx.reach, List.any_eq_false] at h
  simp only [Ctx.osFrom, List.any_eq_false]
  intro o ho
  apply h o
  cases Γ.length with
  | zero => exact ho
  | succ k => exact List.mem_append_left _ ho

theorem Ctx.prune_old {Γ : Ctx} (h : Ctx.Old Γ) : Γ.prune = Γ := by
  unfold Ctx.prune
  conv => rhs; rw [← List.map_id Γ]
  refine List.map_congr_left fun ye hye => ?_
  obtain ⟨y, e⟩ := ye
  have := h _ hye
  cases e <;> simp_all [Entry.old]

theorem tyOs_of_not_ref {t : Ty} {os : List Node} (h : isRefTy t = false) : tyOs t os = [] := by
  simp [tyOs, h]

theorem tyOs_nil (t : Ty) : tyOs t [] = [] := by simp [tyOs]

theorem isRefTy_of_tyW2 {t : Ty} (h : tyW2 t = true) : isRefTy t = false := by
  cases t <;> simp_all [tyW2, isRefTy]

theorem isRefTy_never : isRefTy .never = false := rfl

theorem bindE_of_not_ref {t : Ty} {os : List Node} (h : isRefTy t = false) : bindE t os = .loc t true := by
  simp [bindE, h]

/-- Off `&mut x` values (decision 8120) a `let` binds as before. -/
theorem bindE_of_not_mut {t : Ty} {os : List Node} (h : isMutRef t = false) :
    bindE t os = if isRefTy t then .ref ⟨t, os, false, false⟩ else .loc t true := by
  cases t <;> simp_all [bindE, isMutRef, shareTy]

theorem Ctx.excl_old {p : Program} {Γ : Ctx} (h : Ctx.Old Γ) (m : Nat) : Γ.excl p m = false := by
  unfold Ctx.excl Ctx.ent
  cases hm : Γ.reverse[m]? with
  | none => rfl
  | some ye =>
    have hmem : ye ∈ Γ := List.mem_reverse.mp (List.mem_of_getElem? hm)
    have := h ye hmem
    obtain ⟨y, e⟩ := ye
    cases e <;> simp_all [Entry.old]

theorem Ctx.hit_old {p : Program} {Γ : Ctx} (h : Ctx.Old Γ) (E : List Nat) (n : Nat) :
    Γ.hit p E (.state n) = false := by
  simp [Ctx.hit, Ctx.excl_old h]

theorem Ctx.modesOk_old {p : Program} {Γ : Ctx} (h : Ctx.Old Γ) (M : List Bool) (ls : List Nat) :
    Γ.modesOk p M ls = true := by
  simp [Ctx.modesOk, Ctx.excl_old h]

theorem Ctx.loanBad_old {p : Program} {Γ : Ctx} (h : Ctx.Old Γ) (own : Option Nat) (ls : List Nat)
    (ab : Nat × Nat) : Γ.loanBad p own ls ab = false := by
  unfold Ctx.loanBad
  split <;> simp [Ctx.hit_old h]

theorem callUse_old {p : Program} {C : Cert} {Γ : Ctx} {f : String} {caps : List String}
    (h : Ctx.Old Γ) : callUse p C Γ f caps [] = some Γ := by
  simp [callUse, Ctx.modesOk_old h, Ctx.loanBad_old h, Ctx.reach_nil, Ctx.use_old h]

theorem withEntry_of_stateful {p : Program} {ce : HCert} {h : HandlerDecl} {caps : List String}
    {Γ : Ctx} (hs : stateful p = false) : withEntry p ce h caps Γ = some (.cap (handlerSig p h)) := by
  simp [withEntry, hs]

theorem finUse_old {p : Program} {h : HandlerDecl} {caps : List String} {Γ : Ctx} (hΓ : Ctx.Old Γ) :
    finUse p h caps Γ [] = some Γ := by
  unfold finUse; split <;> simp [Ctx.use_old hΓ]

theorem finArrs_old {p : Program} {h : HandlerDecl} {caps : List String} :
    ∀ {rs : List Arr}, (∀ r ∈ rs, Ctx.Old r.ctx) → finArrs p h caps rs = some rs
  | [], _ => rfl
  | r :: rs, hr => by
    simp only [finArrs, finUse_old (hr r List.mem_cons_self),
      finArrs_old (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))]

theorem guardNames_old {Γ : Ctx} (h : Ctx.Old Γ) (H : List String) : guardNames Γ H = H := by
  unfold guardNames
  rw [List.flatMap_eq_nil_iff.mpr, List.append_nil]
  intro y _
  split
  · rename_i r hf; have := Ctx.find_old h hf; simp [Entry.old] at this
  · rfl

theorem guardSelfOk_old {Γ : Ctx} (h : Ctx.Old Γ) (H : List String) : guardSelfOk Γ H = true := by
  unfold guardSelfOk
  rw [List.all_eq_true]
  intro ye hye
  obtain ⟨y, e⟩ := ye
  have := h _ hye
  cases e <;> simp_all [Entry.old]

theorem paramsCtx_eq {ps : List Param} {o : Node} (h : ∀ q ∈ ps, isRefTy q.ty = false) :
    paramsCtx ps o = ps.reverse.map fun q => (q.name, Entry.loc q.ty true) := by
  unfold paramsCtx
  refine List.map_congr_left fun q hq => ?_
  simp [paramE, h q (List.mem_reverse.mp hq)]

theorem capsCtxW_eq {p : Program} {L : List (Nat × Nat)} {M : List Bool} {cps : List CapParam}
    {sigs : List Sig} (hs : stateful p = false) : capsCtxW p L M cps sigs = capsCtx cps sigs := by
  simp [capsCtxW, hs]

theorem selfE_eq {p : Program} {h : HandlerDecl} {fin : Bool} (hf : h.fields = []) : selfE p h fin = .other := by
  simp [selfE, hf]

theorem finCtxW_eq {p : Program} {C : Cert} {h : HandlerDecl} {sigs : List Sig}
    (hs : stateful p = false) (hf : h.fields = []) : finCtxW p C h sigs = finCtx p h sigs := by
  simp only [finCtxW, finCtx, capsCtxW_eq hs, selfE_eq hf, hs]
  rfl

theorem stateful_of_inW2 {p : Program} (hw : inW2 p = true) : stateful p = false := by
  have hp := inW2_parts hw
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  simp only [stateful, List.any_eq_false]
  intro h hh
  have := hp.1.2 h hh
  simp only [handlerInW2, Bool.and_eq_true, Bool.not_eq_true'] at this
  simp [this.1.1.2, this.1.1.1]

end KW.W2
