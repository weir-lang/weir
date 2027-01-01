/-
The Kernel W typing checker: core.md §3's rules for the fragment, as an executable algorithm
over a typing context and a flow state (core.md §9).

It follows the architecture of `src/check/`, cut down to the fragment:

* Declarations are checked once (W-Name, W-Type, W-Cont, R-Kinds, W-Root, malformed bounds);
  then every function, handler and drop glue, reachable or not, is checked once in its body
  instance (R-Bound): `main` under the root's signatures, any other function under its
  capability bounds; a handler's clauses and `finally` under bounds on Δ_inst, an answer bound
  and a resume envelope; glue with capabilities under bounds that start from the declared ones,
  narrowed by its blamed A edges (R-DropRow). Bounds
  are inferred by constraints (core.md R-Bound clauses 6–14): each failure lists the facts it
  needs, each fact its causes (`Cause`: a component of a capability bound, of the answer bound
  or resume envelope, or `fixed`); a failure whose first fact is caused only by the unit's own
  components narrows each of them (`constraints`), and Bᵢ₊₁ = Bᵢ ⊓ C(Bᵢ) (`UnitBounds.meet`).
  A `pub` function whose bounds narrow is R-Bound at the parameter. A `with` checks Δ_inst, its
  body's value and its body's edges against the handler's body instance, and instantiates the
  facts that instance publishes about the clauses and `finally` (`WithFacts`).
* A function call (a glue's `destroy`) reads its callee's body instance summary (which capability
  parameters' state its result borrows, which loans it holds on one capability parameter where
  it enters another, and its bounds, which each supplied capability must satisfy: R-Bound),
  facts over capability parameters that the call instantiates with the ones it supplies.
  Summaries start empty and are computed in rounds (core.md §3.7, *Rounds*): every reached
  instance is checked against the previous round's summaries until they are stable (bounded by
  `maxRounds`); rounds that repeat an earlier state start over from the bounds they went round
  (`settle`). Each check of a body instance infers its bounds from B₀, or that start, against
  those summaries (`infer`), so the bounds are a function of the summaries alone, and the
  diagnostics are those of the stable round.
* Within a code unit the checker walks the expression with a context `Ctx` (scopes, locals and
  dependency nodes, with-nesting levels, guards, pending operands, the clause or `finally` being
  checked) and a flow state `Flow` (per local: owned or not, its origins, where each origin was
  stored, and whose continuations it holds). Branches copy the flow and join it; every abort is
  a second path joined at the `with` it targets.

Every definition is total: recursion over expressions is bounded by explicit fuel (expression
depth within a code unit), and every graph walk by the number of nodes.
-/
module

public import KW.Syntax

@[expose] public section

namespace KW

namespace Check

/-! ## Types as the checker sees them -/

/-- What a handler's clauses assume of its answer type where none fixes it (R-Bound): its
destruction kind, whether it is copy and portable, and whether destroying it performs nothing. -/
structure AnswerKind where
  destr : Destr
  copy : Bool
  portable : Bool
  quiet : Bool
  deriving Repr, BEq, Inhabited

/-- The most permissive answer bound: `linear`, not copy, not portable, any drop row. -/
def ANSWER_TOP : AnswerKind := ⟨.linear, false, false, false⟩

/-- `Ty` plus the checker's own types: `err` (an already reported mistake, which matches every
type), `fresh` (`queue()` before an expected type fixes it) and `answer` (a handler's answer
type `R` as its clauses see it when none fixes it: opaque, of the kinds its bound assumes). -/
inductive CTy
  | unit | int | bool | str | never | err | fresh
  | struct (n : String)
  | ref (t : CTy)
  | enum (n : String)
  /-- `&mut T`: only a `match &mut` payload binder has it (Syntax.lean). -/
  | refMut (t : CTy)
  | cont (t : CTy) (k : Kind)
  | queue (t : CTy) (k : Kind)
  | answer (k : AnswerKind)
  /-- A type parameter of the generic `fn` being checked, abstract under its bounds
  (R-TypeBound clause 3). -/
  | param (tp : TParam)
  /-- `Box[_] T` (S6 R4): never copy, always destroyed or moved (`Owns::BOX`). -/
  | box (t : CTy)
  /-- An arena owner of region `r` (S6 R5); `none` unbranded. -/
  | owner (r : Option String)
  /-- `Ref[r] T` (S6 R5). -/
  | rref (r : String) (t : CTy)
  /-- `Box[r] T` with `r` other than `_` (S6 R5). -/
  | rbox (r : String) (t : CTy)
  /-- A tracked arena owner of region `r` and its release list (S6 R6), `none` unbranded. -/
  | tracked (r : Option String) (stores : CTy)
  /-- A pool owner of region `r` and its release list (S6 R6). -/
  | pool (r : Option String) (stores : CTy)
  /-- A release list (S6 R6, `Ty.nil`/`Ty.cons`). -/
  | nil
  | cons (hd tl : CTy)
  /-- `Gen[r] T` (S6 R6). -/
  | gen (r : String) (t : CTy)
  /-- A homed struct `N[r]` (S6 R6). -/
  | hstruct (n r : String)
  /-- A homed enum `N[r]` (S6 R6). -/
  | henum (n r : String)
  /-- `Mem[r]` (S6 R7). -/
  | mem (r : String)
  /-- `Layout` (S6 R7). -/
  | layout
  deriving Repr, BEq, Inhabited

def CTy.of : Ty → CTy
  | .unit => .unit | .int => .int | .bool => .bool | .str => .str | .never => .never
  | .struct n => .struct n
  | .ref t => .ref (CTy.of t)
  | .refMut t => .refMut (CTy.of t)
  | .cont t k => .cont (CTy.of t) k
  | .queue t k => .queue (CTy.of t) k
  | .enum n => .enum n
  | .param tp => .param tp
  | .box t => .box (CTy.of t)
  | .owner b => .owner b
  | .rref r t => .rref r (CTy.of t)
  | .rbox r t => .rbox r (CTy.of t)
  | .tracked b ts => .tracked b (CTy.of ts)
  | .pool b ts => .pool b (CTy.of ts)
  | .nil => .nil
  | .cons t ts => .cons (CTy.of t) (CTy.of ts)
  | .gen r t => .gen r (CTy.of t)
  | .hstruct n r => .hstruct n r
  | .henum n r => .henum n r
  | .mem r => .mem r
  | .layout => .layout

def CTy.hasErr : CTy → Bool
  | .err => true
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => t.hasErr
  | .gen _ t | .tracked _ t | .pool _ t => t.hasErr
  | .cons t ts => t.hasErr || ts.hasErr
  | _ => false

/-- A release list's entries (S6 R6: `Ty.nil`/`Ty.cons`, the list in an owner type). -/
def CTy.entries : CTy → List CTy
  | .cons t ts => t :: ts.entries
  | _ => []

/-- The release list of `ts`. -/
def CTy.ofEntries : List CTy → CTy
  | [] => .nil
  | t :: ts => .cons t (CTy.ofEntries ts)

/-- Each region a type names, renamed by `f` (`subst_region`). -/
def CTy.mapRegions (f : String → String) : CTy → CTy
  | .ref t => .ref (t.mapRegions f)
  | .refMut t => .refMut (t.mapRegions f)
  | .cont t k => .cont (t.mapRegions f) k
  | .queue t k => .queue (t.mapRegions f) k
  | .box t => .box (t.mapRegions f)
  | .owner b => .owner (b.map f)
  | .rref r t => .rref (f r) (t.mapRegions f)
  | .rbox r t => .rbox (f r) (t.mapRegions f)
  | .tracked b ts => .tracked (b.map f) (ts.mapRegions f)
  | .pool b ts => .pool (b.map f) (ts.mapRegions f)
  | .cons t ts => .cons (t.mapRegions f) (ts.mapRegions f)
  | .gen r t => .gen (f r) (t.mapRegions f)
  | .hstruct n r => .hstruct n (f r)
  | .henum n r => .henum n (f r)
  | .mem r => .mem (f r)
  | t => t

/-- `stored_brands`: the type with the brand of each owner held by value forgotten (`own`: the
type itself keeps its own); an owner behind a borrow keeps its brand. -/
def CTy.storedBrands (own : Bool) : CTy → CTy
  | .owner b => .owner (if own then b else none)
  | .tracked b ts => .tracked (if own then b else none) (ts.storedBrands false)
  | .pool b ts => .pool (if own then b else none) (ts.storedBrands false)
  | .ref t => .ref (t.storedBrands true)
  | .refMut t => .refMut (t.storedBrands true)
  | .cont t k => .cont (t.storedBrands false) k
  | .queue t k => .queue (t.storedBrands false) k
  | .box t => .box (t.storedBrands false)
  | .rref r t => .rref r (t.storedBrands false)
  | .rbox r t => .rbox r (t.storedBrands false)
  | .cons t ts => .cons (t.storedBrands false) (ts.storedBrands false)
  | .gen r t => .gen r (t.storedBrands false)
  | t => t

/-- An owner type with its borrows stripped (`strip_pointers`). -/
def CTy.stripPtrs : CTy → CTy
  | .ref t | .refMut t => t.stripPtrs
  | t => t

/-- A region owner type, of any class. -/
def CTy.isOwner : CTy → Bool
  | .owner _ | .tracked .. | .pool .. => true
  | _ => false

/-- The constructors of a type, release lists included: the fuel of a walk over types. -/
def CTy.depth : CTy → Nat
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t | .gen _ t =>
    t.depth + 1
  | .tracked _ ts | .pool _ ts => ts.depth + 1
  | .cons t ts => t.depth + ts.depth + 1
  | _ => 1

/-- `Ty::admits_at` (S6 R6): `a` admits `b`, below a position that may be written through
(`w`: an `&mut`) or not. Release lists are the base order, a list admitting each entry of the
other; below a written position an unbranded owner admits only one of its own list, and a
brand is never forgotten (R-Owner). A continuation or queue is contravariant in its value, a
`Gen` handle invariant (decision 238); `k` is the fuel. -/
def CTy.admitsF : Nat → Bool → CTy → CTy → Bool
  | 0, _, _, _ => false
  | k + 1, w, .tracked r a, .tracked q b | k + 1, w, .pool r a, .pool q b =>
    (b.entries.all fun t => a.entries.any fun u => CTy.admitsF k false u t) &&
    match r, q with
    | none, none => !w || a.entries.all fun t => b.entries.any fun u => CTy.admitsF k false u t
    | _, _ => r == q || (r.isNone && q.isSome && !w)
  | k + 1, w, .ref t, .ref u | k + 1, w, .box t, .box u => CTy.admitsF k w t u
  | k + 1, _, .refMut t, .refMut u => CTy.admitsF k true t u
  | k + 1, w, .rref r t, .rref q u | k + 1, w, .rbox r t, .rbox q u => r == q && CTy.admitsF k w t u
  | k + 1, w, .cont t c, .cont u d | k + 1, w, .queue t c, .queue u d =>
    c == d && CTy.admitsF k w u t
  | k + 1, _, .gen r t, .gen q u => r == q && CTy.admitsF k false t u && CTy.admitsF k false u t
  | _, _, .owner r, .owner q => r == q || r.isNone
  | _, _, a, b => a == b

def CTy.admitsAt (w : Bool) (a b : CTy) : Bool := CTy.admitsF (a.depth + b.depth) w a b

def CTy.isAnswer : CTy → Bool
  | .answer _ => true
  | _ => false

/-- Whether a type mentions the answer type `R`. -/
def CTy.hasAnswer : CTy → Bool
  | .answer _ => true
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => t.hasAnswer
  | .gen _ t | .tracked _ t | .pool _ t => t.hasAnswer
  | .cons t ts => t.hasAnswer || ts.hasAnswer
  | _ => false

/-- Whether a type names a tracked or pool owner or a `Gen` handle anywhere (S6 R6): its join
is `bound_ty`'s. -/
def CTy.ownedIn : CTy → Bool
  | .tracked .. | .pool .. | .gen .. => true
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => t.ownedIn
  | _ => false

/-- `Ty::same`: structural equality, with `err` handled by the callers; an unbranded owner
admits a branded one (`admits_at`, R-Owner); a tracked or pool owner or a `Gen` handle as
`CTy.admitsAt` says (S6 R6), and a continuation or queue of a type naming one contravariantly
(decision 238). -/
def CTy.same : CTy → CTy → Bool
  | .ref t, .ref u | .refMut t, .refMut u | .box t, .box u => t.same u
  | .rref r t, .rref q u | .rbox r t, .rbox q u => r == q && t.same u
  | a@(.cont t k), b@(.cont u l) | a@(.queue t k), b@(.queue u l) =>
    k == l && (if t.ownedIn || u.ownedIn then a.admitsAt false b else t.same u)
  | .owner r, .owner q => r == q || r.isNone
  | a@(.tracked ..), b@(.tracked ..) | a@(.pool ..), b@(.pool ..) | a@(.gen ..), b@(.gen ..) =>
    a.admitsAt false b
  | a, b => a == b

/-- `may_same`: `a` and `b` may be one type, an error, the abstract answer or a type parameter
matching any (`may_borrow_into`). An `&mut T` is no `&T` wherever it lies. -/
def CTy.maySame : CTy → CTy → Bool
  | .err, _ | _, .err | .answer _, _ | _, .answer _ | .param _, _ | _, .param _ => true
  | .struct n, .struct m | .struct n, .enum m | .enum n, .struct m | .enum n, .enum m => n == m
  | .hstruct n _, .hstruct m _ | .struct n, .hstruct m _ | .hstruct n _, .struct m => n == m
  | .ref s, .ref t | .refMut s, .refMut t => s.maySame t
  | .cont s _, .cont t _ | .queue s _, .queue t _ | .box s, .box t => s.maySame t
  | .rbox _ s, .rbox _ t | .box s, .rbox _ t | .rbox _ s, .box t | .rref _ s, .rref _ t => s.maySame t
  | .owner _, .owner _ | .tracked .., .tracked .. | .pool .., .pool .. => true
  | .gen _ s, .gen _ t => s.maySame t
  | .unit, .unit | .int, .int | .bool, .bool | .str, .str | .never, .never | .fresh, .fresh => true
  | _, _ => false

/-- The constructors of a type, which bound the borrows it nests. -/
def CTy.size : CTy → Nat
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => t.size + 1
  | _ => 1

def tySize : Ty → Nat
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => tySize t + 1
  | _ => 1

/-- How a type argument relates to the values of its type (`Variance`): read through (`co`),
consumed (`contra`), or written through a copy (`inv`). -/
inductive Variance
  | co | contra | inv
  deriving BEq, DecidableEq

/-- The variance of a position of variance `i` inside one of variance `v`. -/
def Variance.then : Variance → Variance → Variance
  | .inv, _ | _, .inv => .inv
  | .co, i => i
  | .contra, .co => .contra
  | .contra, .contra => .co

/-- `bound` (S6 R6): at a covariant position the least type admitting both, at a contravariant
one the greatest both admit, at an invariant one either if they are equal; below a constructor,
each argument at its position's variance. Two owners of one class have a bound with both
release lists (covariantly) or what both admit (contravariantly), and of two brands neither
(contravariantly, none); below a written position (`w`) owners of two brands, or two unbranded
lists, have none. -/
def CTy.bound : Variance → Bool → CTy → CTy → Option CTy
  | v, w, a, b =>
    if v == .inv then (if a.admitsAt false b && b.admitsAt false a then some a else none)
    else if (v == .co && a.admitsAt w b) || (v == .contra && b.admitsAt w a) then some a
    else if (v == .co && b.admitsAt w a) || (v == .contra && a.admitsAt w b) then some b
    else match a, b with
    | .tracked r x, .tracked q y => (ownerBound v w r q x y).map fun (o, ts) => .tracked o ts
    | .pool r x, .pool q y => (ownerBound v w r q x y).map fun (o, ts) => .pool o ts
    | .ref t, .ref u => (CTy.bound v w t u).map .ref
    | .refMut t, .refMut u => (CTy.bound v true t u).map .refMut
    | .box t, .box u => (CTy.bound v w t u).map .box
    | .rref r t, .rref q u => if r == q then (CTy.bound v w t u).map (.rref r) else none
    | .cont t k, .cont u l =>
      if k == l then (CTy.bound (v.then .contra) w t u).map (.cont · k) else none
    | .queue t k, .queue u l =>
      if k == l then (CTy.bound (v.then .contra) w t u).map (.queue · k) else none
    | .gen r t, .gen q u => if r == q then (CTy.bound .inv w t u).map (.gen r) else none
    | _, _ => none
where
  ownerBound (v : Variance) (w : Bool) (r q : Option String) (x y : CTy) :
      Option (Option String × CTy) :=
    let brand : Option (Option String) :=
      if r == q then some r
      else if w then none
      else if r.isSome && q.isSome && v == .contra then none
      else if v == .co then some none
      else some (r.orElse fun _ => q)
    match brand with
    | none => none
    | some b =>
      if w && b.isNone then none else
      let (xs, ys) := (x.entries, y.entries)
      let ts := if v == .co then xs ++ ys.filter (!xs.contains ·)
        else xs.filter (fun t => ys.any (·.admitsAt false t)) ++
          ys.filter fun t => !xs.contains t && xs.any (·.admitsAt false t)
      some (b, CTy.ofEntries ts)

/-- `join` of two types one of which is a tracked or pool owner or a `Gen` handle (S6 R6): the
one admitting the other, or their bound (`bound_ty`). A bound of error-free types has no error;
the filter states it, so `CTy.join` keeps it without a lemma over `CTy.bound`. -/
def CTy.joinOwned (a b : CTy) : Option CTy :=
  if a.same b then some a else if b.same a then some b
  else (CTy.bound .co false a b).filter fun t => !t.hasErr || a.hasErr || b.hasErr

/-- The type of a value from either of two places (`if` branches, a `with` body and its
clauses): `!` is below every type and `queue()` below every queue type; an owner or a handle,
or a type naming one, as `CTy.joinOwned` says; else the one admitting the other. -/
def CTy.join : CTy → CTy → Option CTy
  | .err, _ | _, .err => some .err
  | .never, x | x, .never => some x
  | .fresh, q@(.queue ..) | q@(.queue ..), .fresh => some q
  | a@(.tracked ..), b@(.tracked ..) | a@(.pool ..), b@(.pool ..) | a@(.gen ..), b@(.gen ..) =>
    CTy.joinOwned a b
  | a, b => if a.same b || b.same a then some a
    else if a.ownedIn && b.ownedIn then CTy.joinOwned a b else none

/-- A bound is one of its types or a constructor's (never `!` or `()`). -/
theorem CTy.bound_cases {v : Variance} {w : Bool} {a b t : CTy} (h : CTy.bound v w a b = some t) :
    t = a ∨ t = b ∨ (t ≠ .never ∧ t ≠ .unit) := by
  unfold CTy.bound at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  split at h
  · cases h; simp
  split at h
  · cases h; simp
  split at h <;> (try split at h) <;>
    first
    | (cases h; done)
    | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; simp; done)
    | (simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨_, _⟩, -, rfl⟩ := h; simp; done)
    | simp at h

/-- An owner join is one of its types or a bound. -/
theorem CTy.joinOwned_cases {a b t : CTy} (h : CTy.joinOwned a b = some t) :
    t = a ∨ t = b ∨ (t ≠ .never ∧ t ≠ .unit) := by
  unfold CTy.joinOwned at h
  split at h
  · cases h; simp
  split at h
  · cases h; simp
  cases hb : CTy.bound .co false a b with
  | none => simp [hb, Option.filter] at h
  | some x =>
    simp only [hb, Option.filter] at h
    split at h
    · cases h; exact CTy.bound_cases hb
    · cases h

/-- An owner join of types with no error in them has none. -/
theorem CTy.joinOwned_hasErr {a b : CTy} (ha : a.hasErr = false) (hb : b.hasErr = false) :
    ((CTy.joinOwned a b).getD a).hasErr = false := by
  unfold CTy.joinOwned
  split
  · exact ha
  split
  · exact hb
  cases CTy.bound .co false a b with
  | none => exact ha
  | some x =>
    simp only [Option.filter]
    split
    · rename_i hx; simp_all
    · exact ha

/-- Values the edge rules and pending operands ignore. -/
def CTy.plain : CTy → Bool
  | .unit | .int | .bool | .str | .never | .err => true
  | _ => false

structure Edges where
  a : Bool
  s : Bool
  deriving BEq, Repr, Inhabited

def Edges.none : Edges := ⟨false, false⟩

def Edges.subset (e f : Edges) : Bool := (!e.a || f.a) && (!e.s || f.s)

def kindEdges : Kind → Edges
  | .tail | .terminal => ⟨false, false⟩
  | .fallible | .raise => ⟨true, false⟩
  | .linear => ⟨false, true⟩
  | .once => ⟨true, true⟩

def suspends : Kind → Bool
  | .linear | .once => true
  | _ => false

/-- A clause kind `c` may implement an op declared `d` (R-Conform): equal, or stricter. -/
def kindConforms (d c : Kind) : Bool :=
  d == c || match d, c with
  | .raise, .terminal | .fallible, .tail | .once, .linear | .once, .tail | .linear, .tail => true
  | _, _ => false

/-- One component of a capability bound at a value (src/check/eff.rs `Narrowing`): an op's
clause kind, an attribute, or the clause row. A constraint requires it; narrowing a bound by it
is a meet. -/
inductive Narrowing
  | kind (op : String) (k : Kind)
  | attr (a : BoundAttr)
  | row (r : List String)
  deriving Repr, BEq, Inhabited

/-- One component of a handler's answer bound or resume envelope at a required value. -/
inductive IfaceStep
  | resumeWithout (e : Edges)
  | resumeNoMigrate
  | resumeTerminates
  | answerDestruct
  | answerForget
  | answerCopy
  | answerPortable
  | answerQuiet
  deriving Repr, BEq, Inhabited

/-- What a fact a rule fails on depends on (R-Bound): a component of capability `uid` that,
narrowed to the value given, removes the fact; the same of a handler's answer bound or resume
envelope; or nothing a bound narrows. -/
inductive Cause
  | cap (uid : Nat) (n : Narrowing)
  | iface (s : IfaceStep)
  | fixed
  deriving Repr, BEq, Inhabited

/-- A fact holds while any of its causes does: narrowing every cause removes it. -/
abbrev Fact := List Cause

/-- The facts one failure needs together, its event fact first: removing any one removes the
failure. No facts: no bound caused it (a body diagnostic). -/
abbrev Blame := List Fact

/-- A fact that holds with no recorded cause is `fixed`. -/
def held (f : Fact) : Fact := if f.isEmpty then [.fixed] else f

/-- The ended loan an R-Loan report of its use names (`LoanReport`, `report_ended_loan`): the loan
node, the line it was taken at, the line it ended at (its dead generation's, `renewLoan`), and the
place it lends (`base`, `path`); and where the report and the end fall among the loan ends
(`loanEnds`): how many came before the report (`ends`) and before the loan's last end (`endAt`),
its dead generation (`gen`), and whether that last end made it (`fresh`: the loan's only end).
`loanOnce` keeps one report per mistake by it. -/
structure _root_.KW.LoanKey where
  loan : Nat
  line : Nat
  endLine : Nat
  base : List Nat
  path : List String
  ends : Nat
  endAt : Nat
  gen : Nat
  fresh : Bool
  deriving Repr, BEq, Inhabited

/-- The loans of report `r` and of `k` ended in one run of ends before `r`'s report, as one write
ends every loan it lands on (`endLoans`): on one line, with no node made between the two ends but
the generations they made, which two fresh generations further apart than the ends would show
(`let w = &n; *m = 5` makes `w` between `m`'s end and `w`'s loan's). -/
def _root_.KW.LoanKey.endedWith (r k : LoanKey) : Bool :=
  let gap (a b : Nat) := if a ≤ b then b - a else a - b
  r.endLine == k.endLine && k.endAt < r.ends &&
    !(r.fresh && k.fresh && gap r.endAt k.endAt < gap r.gen k.gen)

/-- A diagnostic: the rule as weir prints it and the primary line. `msg` tells apart failures
at one line that weir reports separately (by column or message); `blame` holds one `Blame` per
failure reported there, which R-Bound inference reads (`constraints`); `loan`, for an R-Loan use of
an ended loan, that loan (`loanOnce`). `check` reports none of the three. -/
structure _root_.KW.Diag where
  rule : String
  line : Nat
  msg : String := ""
  blame : List Blame := []
  loan : Option LoanKey := none
  deriving Repr, BEq, Inhabited

/-! ## Program facts -/

section Facts
variable (p : Program)

def structDecl (n : String) : Option StructDecl := p.structs.find? (·.name == n)
def fnDecl (n : String) : Option FnDecl := p.fns.find? (·.name == n)
def handlerDecl (n : String) : Option HandlerDecl := p.handlers.find? (·.name == n)
def effectDecl (n : String) : Option EffectDecl := p.effects.find? (·.name == n)
def opDecl (e o : String) : Option OpDecl := (effectDecl p e).bind (·.ops.find? (·.name == o))
def enumDecl (n : String) : Option EnumDecl := p.enums.find? (·.name == n)
/-- The enum declaring variant `v`, and the variant (`Index::variant`). -/
def variantDecl (v : String) : Option (EnumDecl × VariantDecl) :=
  p.enums.findSome? fun e => (e.variants.find? (·.name == v)).map (e, ·)

/-- Whether a type a value of `t` holds by value, through struct fields and enum payloads,
satisfies `f` (`named_any`, `fields_own`). W-Type rejects a type holding itself by value, so
the number of declarations bounds the walk. -/
def namedAny (f : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | k + 1, .struct n | k + 1, .hstruct n _ =>
    (structDecl p n).any fun s => s.fields.any fun d => f d.ty || namedAny f k d.ty
  | k + 1, .enum n => (enumDecl p n).any fun e => e.variants.any fun v => v.payload.any fun t =>
    f t || namedAny f k t
  -- A box's contents are its holder's (S6 R6: a box in a field).
  | k + 1, .box t | k + 1, .rbox _ t => f t || namedAny f k t
  | _, _ => false

/-- `namedAny` from a declared struct or enum, with enough fuel for every declaration. -/
def heldAny (f : Ty → Bool) (t : Ty) : Bool := namedAny p f (p.structs.length + p.enums.length) t

/-- Some payload type of enum `n`, or of an enum a payload holds, satisfies `f` (`named_any`);
the fragment has no recursive enum, so the number of enums bounds the walk; a struct payload
is walked through its fields. -/
def enumAny (f : Ty → Bool) (n : String) : Bool :=
  go p.enums.length n
where
  go : Nat → String → Bool
  | 0, _ => false
  | k + 1, n => (enumDecl p n).any fun e => e.variants.any fun v => v.payload.any fun t =>
    f t || match t with
      | .enum x => go k x
      | .struct _ => heldAny p f t
      | _ => false

/-- What its destruction must reach, of a type held by value (`owns` non-empty): a linear or
glue struct, a linear enum, a continuation or a queue, or a box (S6 R6: one in a field). -/
def ownsOne (t : Ty) : Bool :=
  match t with
  | .struct s | .hstruct s _ => (structDecl p s).any fun sd => sd.destr == .linear || sd.drop.isSome
  | .enum x => (enumDecl p x).any (·.destr == .linear)
  | .cont .. | .queue .. | .tracked .. | .pool .. | .box _ | .rbox .. => true
  | _ => false

/-- How strict a destruction kind is (R-Kinds clause 3). -/
def destrRank : Destr → Nat
  | .forget => 0
  | .destruct => 1
  | .linear => 2

/-- A type parameter's destruction kind (`tp_destr`): its written `destr`, else `destruct`;
`forget` when `copy`. -/
def _root_.KW.TParam.destrOf (tp : TParam) : Destr :=
  if tp.copy then .forget else tp.destr.getD .destruct

def isCopy : CTy → Bool
  | .unit | .int | .bool | .str | .never | .err | .ref _ | .refMut _ | .rref .. | .gen .. => true
  | .struct n | .hstruct n _ => (structDecl p n).any (·.copy)
  | .enum n => (enumDecl p n).any (·.copy)
  | .answer k => k.copy
  | .param tp => tp.copy
  | _ => false

def destr : CTy → Destr
  | .struct n | .hstruct n _ => (structDecl p n).map (·.destr) |>.getD .forget
  | .enum n => (enumDecl p n).map (·.destr) |>.getD .forget
  | .cont .. | .queue .. | .fresh => .linear
  | .tracked .. | .pool .. => .destruct
  -- A storage block (S6 R7, R-Linear clause 8): given back once, through `free` or `discard`.
  | .mem _ => .linear
  | .answer k => k.destr
  | .param tp => tp.destrOf
  | .box t | .rbox _ t => destr t
  | _ => .forget

def isLinear (t : CTy) : Bool := destr p t == .linear

/-- Beside linearity (`mustDestroy`): drop glue, or what a field or payload holds that its
destruction must reach; a type parameter may own anything unless `forget` (R-TypeBound
clause 3). -/
def needsDrop : CTy → Bool
  | .struct n | .hstruct n _ =>
    (structDecl p n).any (·.drop.isSome) || heldAny p (ownsOne p) (.struct n)
  | .enum n => enumAny p (fun t => match t with
      | .struct s => (structDecl p s).any fun sd => sd.destr == .linear || sd.drop.isSome
      | .enum x => (enumDecl p x).any (·.destr == .linear)
      | .cont .. | .queue .. | .tracked .. | .pool .. => true
      | _ => false) n
  | .answer k => k.destr != .forget
  | .param tp => tp.destrOf != .forget
  | .box t | .rbox _ t => needsDrop t
  | .tracked .. | .pool .. => true
  | _ => false

/-- Fragment structs are not affine and hold no answer, so only an answer type or a type
parameter may be unportable. -/
def portable : CTy → Bool
  | .answer k => k.portable
  | .param tp => tp.portable
  | .box t | .rbox _ t | .rref _ t | .gen _ t => portable t
  | _ => true

/-- A type parameter not `copy` may own a box (`MAY_BOX`, W-ExplicitDrop clause 1), and a box
owns one (`Owns::BOX`). -/
def mayBox : CTy → Bool
  | .param tp => !tp.copy
  | .box _ | .rbox .. => true
  | _ => false

/-- Whether a value of `t` owns storage a region gives back (`Owns::STORAGE`, W-Type clause 21): a
box or a storage block, a struct with drop glue, a type parameter not `copy` (`MAY_BOX`) or an
answer type not `forget` (`MAY_DROP`), or a struct or enum holding one by value or in a box. A
linear struct, a continuation or a region owner owns none. -/
def ownsStorage (t : CTy) : Bool :=
  match t with
  | .box _ | .rbox .. | .mem _ => true
  | .param tp => !tp.copy
  | .answer k => k.destr != .forget
  | .struct n | .hstruct n _ => (structDecl p n).any (·.drop.isSome) || heldAny p one (.struct n)
  | .enum n | .henum n _ => enumAny p one n
  | _ => false
where
  one : Ty → Bool
  | .box _ | .rbox .. | .mem _ => true
  | .struct s | .hstruct s _ => (structDecl p s).any (·.drop.isSome)
  | .param tp => !tp.copy
  | _ => false

/-- `must_destroy`: linear, needs its drop glue run, or may own a box (W-ExplicitDrop). -/
def mustDestroy (t : CTy) : Bool := isLinear p t || needsDrop p t || mayBox t

/-- Whether a value of the type can hold a borrow (`carries_borrow`): a borrow, an owner, a type
parameter, or a struct or enum holding one by value, or through a box, a `Ref` or a `Gen` whose
target holds one (a field `Ref[home] S2` of an `S2` holding an `&mut`). -/
def carriesBorrow : CTy → Bool
  | .ref _ | .refMut _ | .param _ | .owner _ | .tracked .. | .pool .. => true
  | .struct n | .hstruct n _ =>
    heldAny p isBorrowTy (.struct n) || heldAny p (viaHandle DEPTH) (.struct n)
  | .enum n => enumAny p isBorrowTy n || enumAny p (viaHandle DEPTH) n
  | .box t | .rbox _ t | .rref _ t | .gen _ t => carriesBorrow t
  | _ => false
where
  isBorrowTy : Ty → Bool
  | .ref _ | .refMut _ | .owner _ | .tracked .. | .pool .. => true
  | _ => false
  /-- A handle in a field whose target holds a borrow, through handles `k` deep. -/
  viaHandle : Nat → Ty → Bool
  | 0, _ => false
  | k + 1, .rref _ t | k + 1, .gen _ t =>
    isBorrowTy t || heldAny p isBorrowTy t || heldAny p (viaHandle k) t || viaHandle k t
  | _, _ => false
  /-- The handle chains followed: as many as declarations, each a struct or enum once. -/
  DEPTH : Nat := p.structs.length + p.enums.length + 1

/-- `t` with each type parameter read as `Unit`. -/
def CTy.eraseParams : CTy → CTy
  | .param _ => .unit
  | .ref t => .ref t.eraseParams
  | .refMut t => .refMut t.eraseParams
  | .cont t k => .cont t.eraseParams k
  | .queue t k => .queue t.eraseParams k
  | .box t => .box t.eraseParams
  | .rbox r t => .rbox r t.eraseParams
  | .rref r t => .rref r t.eraseParams
  | t => t

/-- `t` with each type parameter `sub` names replaced by its type argument (`subst_ty`); the
identity for a monomorphic callee's empty `sub`. -/
def CTy.subst (sub : List (String × CTy)) (t : CTy) : CTy :=
  if sub.isEmpty then t else go t
where
  go : CTy → CTy
  | .param tp => (sub.lookup tp.name).getD (.param tp)
  | .ref t => .ref (go t)
  | .refMut t => .refMut (go t)
  | .cont t k => .cont (go t) k
  | .queue t k => .queue (go t) k
  | .box t => .box (go t)
  | .rbox r t => .rbox r (go t)
  | .rref r t => .rref r (go t)
  | t => t

@[simp] theorem CTy.subst_nil (t : CTy) : t.subst [] = t := by simp [CTy.subst]

/-- The type parameters `t` names, at any depth (`ty_params`). -/
def tyParamNames : Ty → List String
  | .param tp => [tp.name]
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t | .gen _ t
  | .tracked _ t | .pool _ t => tyParamNames t
  | .cons h t => tyParamNames h ++ tyParamNames t
  | _ => []

/-- A value of `t` holds a borrow other than through a type parameter (`borrows_concretely`). -/
def borrowsConcretely (t : CTy) : Bool := carriesBorrow p t.eraseParams

/-- Whether storage of type `t` may itself hold a value of a type parameter (`holds_param`): behind
no borrow, though past a box or a handle, and in what no type shows. -/
def holdsParam : CTy → Bool
  | .param _ | .answer _ | .cont .. | .queue .. | .owner _ | .tracked .. | .pool .. => true
  | .struct n | .hstruct n _ => heldAny p held (.struct n)
  | .enum n | .henum n _ => enumAny p held n
  | .box t | .rbox _ t | .rref _ t | .gen _ t => holdsParam t
  | _ => false
where
  held : Ty → Bool
  | .param _ | .cont .. | .queue .. | .owner _ | .tracked .. | .pool .. => true
  | .box t | .rbox _ t | .rref _ t | .gen _ t => held t
  | _ => false

/-- Whether every value of a type parameter in a parameter of declared type `t` lies behind a
borrow it brings, so that a value of one read out of it is no borrow it brought (`lends`):
`Summary.returned` says whether the result holds such a borrow all the same. -/
def lends : CTy → Bool
  | .ref _ | .refMut _ => true
  | t => borrowsConcretely p t && !holdsParam p t

/-- `t` behind every borrow (`strip_borrows`). -/
def stripBorrows : CTy → CTy
  | .ref t | .refMut t => stripBorrows t
  | t => t

/-- The type of the referent node standing behind a pointee of type `u` (`held_borrow`): the one
borrow type a struct's fields or an enum's payloads hold, when every borrow among them is that
type (decision 4572); else `u`. The fragment's structs and enums take no type arguments. -/
def heldBorrow (u : CTy) : CTy :=
  let members : List Ty := match u with
    | .struct n | .hstruct n _ => ((structDecl p n).map fun sd => sd.fields.map (·.ty)).getD []
    | .enum n => ((enumDecl p n).map fun e => e.variants.flatMap (·.payload)).getD []
    | _ => []
  match (members.map CTy.of).filter (carriesBorrow p) with
  | b@(.ref _) :: bs | b@(.refMut _) :: bs => if bs.all (· == b) then b else u
  | _ => u

/-- An `&mut` type, the field or payload part `hasMutBorrow` finds by value. -/
def hasMutBorrow.isMut : Ty → Bool
  | .refMut _ => true
  | _ => false

mutual
/-- Whether a value of `t` reaches storage through an `&mut` (`has_mut_borrow`): behind an `&`,
only interior-mutable storage does (`interiorMutBorrow`); a type parameter unless `copy`. -/
def hasMutBorrow : CTy → Bool
  | .refMut _ => true
  | .ref t => interiorMutBorrow t
  | .struct n | .hstruct n _ => heldAny p hasMutBorrow.isMut (.struct n)
  | .enum n => enumAny p hasMutBorrow.isMut n
  | .param tp => !tp.copy
  | .box t | .rbox _ t | .rref _ t | .gen _ t => hasMutBorrow t
  | _ => false

/-- Whether a value of `t`, behind an `&`, reaches storage through an `&mut`
(`interior_mut_borrow_in`): only through a handle (`Ref`, `Gen`), whose region storage every
copy of it may write (decision 6581). A struct's or enum's fields are not followed, as
`hasMutBorrow` follows none through a handle. An `&mut` held there is frozen as an `&` is and
read through as one (decision 7317). -/
def interiorMutBorrow : CTy → Bool
  | .ref t | .refMut t | .box t | .rbox _ t => interiorMutBorrow t
  | .rref _ t | .gen _ t => hasMutBorrow t
  | _ => false
end

/-- Whether a value of `t` reaches an `&mut` on no shared-reached path (`exclusive_mut`, W-Type
clause 15): through owned fields, payloads, boxes and `&mut`s only. Past an `&T`, a `Ref` or a
`Gen` an `&mut` is a shared borrow, so a copy of such a value writes nothing the place it came
from does not. -/
def exclusiveMut : CTy → Bool
  | .refMut _ => true
  | .param tp => !tp.copy
  | .struct n | .hstruct n _ => heldAny p hasMutBorrow.isMut (.struct n)
  | .enum n => enumAny p hasMutBorrow.isMut n
  | .box t | .rbox _ t => exclusiveMut t
  | _ => false

/-- The field or payload types of the struct, else the enum, named `n` (`parts_in`). -/
def namedParts (n : String) : Option (List Ty) :=
  match structDecl p n with
  | some s => some (s.fields.map (·.ty))
  | none => (enumDecl p n).map fun e => e.variants.flatMap (·.payload)

/-- The field and payload types the program declares, counted. -/
def declParts : List Ty :=
  p.structs.flatMap (·.fields.map (·.ty)) ++ p.enums.flatMap (·.variants.flatMap (·.payload))

/-- The walk of `plainThroughShared` (`noMut` false) and `plainWithoutMut` (`noMut` true). Each
declaration is walked once, and each type pushed is a part of `t` or of a declared field or
payload, which bounds the fuel; running out answers no. -/
def plainWalk (noMut : Bool) (t : CTy) : Bool :=
  go (t.size + ((declParts p).map tySize).sum + 1) [t] []
where
  go : Nat → List CTy → List String → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | k + 1, t :: rest, seen =>
    match t with
    | .unit | .int | .bool | .str | .never => go k rest seen
    | .refMut u => !noMut && go k (rest ++ [u]) seen
    | .ref u | .box u | .rbox _ u => go k (rest ++ [u]) seen
    | .struct n | .enum n | .hstruct n _ | .henum n _ =>
      if seen.contains n then go k rest seen
      else match namedParts p n with
        | some ts => go k (rest ++ ts.map CTy.of) (n :: seen)
        | none => false
    | _ => false

/-- Whether every type a value of `t` reaches, through fields, payloads, borrows of either kind
and boxes, at any depth, is plain data the code sees whole (`plain_through_shared`, R-Store
clause 9): none is a handle, a region owner or its release list, raw storage, code, an answer, a
type parameter, an error or undeclared. Then no code handed a shared borrow of it stores through
that borrow, though it know a type parameter's instance. -/
def plainThroughShared (t : CTy) : Bool := plainWalk p false t

/-- `plainThroughShared` with an `&mut` part failing instead of being looked through
(`plain_without_mut`, R-HandOut clause 8): what a handler field of such a type reaches is written
through no `&mut` the field holds. -/
def plainWithoutMut (t : CTy) : Bool := plainWalk p true t

/-- The types a value of `t` stores (`parts_in`): `t` and what it holds by value through boxes,
fields and payloads, each declaration walked once (so `t`'s size and `declParts` bound the walk);
`none` at an opaque part (a continuation, a queue, an answer, an error, an undeclared name, a
region owner or a `Ref` handle, whose region storage may hold anything), which may be anything. -/
def partsIn (t : CTy) : Option (List CTy) :=
  go ((declParts p).length + t.size + 1) [t] [] []
where
  go : Nat → List CTy → List String → List CTy → Option (List CTy)
  | _, [], _, out => some out
  | 0, _ :: _, _, _ => none
  | k + 1, t :: rest, seen, out =>
    match t with
    | .unit | .int | .bool | .str | .never | .ref _ | .refMut _ =>
      go k rest seen (out ++ [t])
    | .box u | .rbox _ u => go k (rest ++ [u]) seen (out ++ [t])
    | .struct n | .enum n | .hstruct n _ =>
      if seen.contains n then go k rest seen (out ++ [t])
      else match namedParts p n with
        | some ts => go k (rest ++ ts.map CTy.of) (n :: seen) (out ++ [t])
        | none => none
    | _ => none

/-- Whether an `&mut` of `pointee` may point into storage of type `storage` at a part this code
sees (`points_in_sight`): a type parameter is no other type, and a handle what a borrow of a handle
points at. The walk is `partsIn`'s, past an opaque part. -/
def pointsInSight (pointee storage : CTy) : Bool :=
  let param : CTy → Bool
    | .param _ => true
    | _ => false
  (go ((declParts p).length + storage.size + 1) [storage] []).any fun s =>
    if param pointee || param s then pointee == s else pointee.maySame s
where
  go : Nat → List CTy → List String → List CTy
  | _, [], _ => []
  | 0, _ :: _, _ => []
  | k + 1, t :: rest, seen =>
    match t with
    | .box u | .rbox _ u => t :: go k (rest ++ [u]) seen
    | .struct n | .enum n | .hstruct n _ =>
      if seen.contains n then t :: go k rest seen
      else t :: go k (rest ++ ((namedParts p n).getD []).map CTy.of) (n :: seen)
    | _ => t :: go k rest seen

/-- Whether a part a value of `t` holds by value is opaque and may be, or hold, any borrow
(`opaque_in`). A region owner or a handle is none: what is stored past it lies in its region
(R-Store clause 3). -/
def opaqueIn (t : CTy) : Bool :=
  (partsIn p t).isNone && (pointsInSight.go p ((declParts p).length + t.size + 1) [t] []).any
    fun s => match s with
      | .param _ | .answer _ | .err | .cont .. | .queue .. | .fresh => true
      | .struct n | .enum n | .hstruct n _ | .henum n _ => (namedParts p n).isNone
      | _ => false

/-- Whether every borrow a value of type `t` holds or reaches is shared (`shared`), or every one an
`&mut`, there being one, and no part of it opaque. -/
def borrowsAll (shared : Bool) (t : CTy) : Bool :=
  let n := (declParts p).length + 1
  match partsIn p t with
  | some parts => go ((t.size + ((declParts p).map tySize).sum + 1) * n + n) parts []
  | none => false
where
  past (v : CTy) (rest pointees : List CTy) (go : List CTy → List CTy → Bool) : Bool :=
    if pointees.contains v then go rest pointees
    else match partsIn p v with
      | some vs => go (rest ++ vs) (v :: pointees)
      | none => false
  go : Nat → List CTy → List CTy → Bool
  | 0, _, _ => false
  | _, [], pointees => !pointees.isEmpty
  | k + 1, .ref v :: rest, pointees => shared && past v rest pointees (go k)
  | k + 1, .refMut v :: rest, pointees => !shared && past v rest pointees (go k)
  | k + 1, _ :: rest, pointees => go k rest pointees

/-- Whether what a value of type `handed` borrows can be stored in no part of a value of type
`holder` (`borrows_unlike`, R-Store clause 16): no code makes an `&mut` of a shared borrow. -/
def borrowsUnlike (handed holder : CTy) : Bool :=
  borrowsAll p true handed && borrowsAll p false holder

/-- Whether a value of type `holder` may reach storage of type `storage` (`may_borrow_into`):
through the borrows among its parts and theirs, a borrow whose pointee may be one of
`storage`'s parts; an opaque part may be anything. Each pointee is walked once: the pointees are
among the nested borrows of `holder` and of the declared parts, each walk adds at most their
count plus one, which bounds the fuel. -/
def borrowsInto (holder storage : CTy) : Bool :=
  let n := (declParts p).length + 1
  let fuel := (holder.size + ((declParts p).map tySize).sum + 1) * n + n
  match partsIn p storage, partsIn p holder with
  | some parts, some reached => go parts fuel reached []
  | _, _ => true
where
  go (parts : List CTy) : Nat → List CTy → List CTy → Bool
  | 0, _, _ => true
  | _, [], _ => false
  | k + 1, t :: rest, pointees =>
    match t with
    | .ref v | .refMut v =>
      if pointees.contains v then go parts k rest pointees
      else if parts.any v.maySame then true
      else match partsIn p v with
        | some vs => go parts k (rest ++ vs) (v :: pointees)
        | none => true
    | _ => go parts k rest pointees

/-- A value of this type holds an enum in its own storage, itself or in a field: writing it
whole may change a variant a payload borrow points into (`holds_variant`). -/
def holdsVariant : CTy → Bool
  | .enum _ => true
  | .struct n | .hstruct n _ =>
    heldAny p (fun t => match t with | .enum _ => true | _ => false) (.struct n)
  | .box t | .rbox _ t => holdsVariant t
  | _ => false

/-- The types a value of `t` stores, in place and through its borrows, each with whether it lies
in a payload (`stored_parts`, R-ShapeStable clause 3): what a borrow points at is storage of its
own, outside the payloads holding the borrow. `none` at an opaque part, which may be anything.
Each pair is walked once, and each walk pushes at most a declaration's parts, which bounds the
fuel. -/
def storedParts (t : CTy) : Option (List (CTy × Bool)) :=
  go (2 * (t.size + ((declParts p).map tySize).sum + 1) * ((declParts p).length + 2))
    [(t, false)] []
where
  go : Nat → List (CTy × Bool) → List (CTy × Bool) → Option (List (CTy × Bool))
  | _, [], done => some done
  | 0, _ :: _, _ => none
  | k + 1, (t, s) :: rest, done =>
    if done.contains (t, s) then go k rest done
    else match t with
      | .unit | .int | .bool | .str | .never => go k rest (done ++ [(t, s)])
      | .ref u | .refMut u => go k (rest ++ [(u, false)]) (done ++ [(t, s)])
      | .box u | .rbox _ u => go k (rest ++ [(u, s)]) (done ++ [(t, s)])
      | .struct n | .hstruct n _ => match namedParts p n with
        | some ts => go k (rest ++ ts.map fun u => (CTy.of u, s)) (done ++ [(t, s)])
        | none => none
      | .enum n | .henum n _ => match namedParts p n with
        | some ts => go k (rest ++ ts.map fun u => (CTy.of u, true)) (done ++ [(t, s)])
        | none => none
      | _ => none

/-- Whether a call's result of type `ret`, handed a borrow of storage of type `storage`, may
borrow into a payload that storage holds or reaches through its borrows
(`may_borrow_into_shape`, R-ShapeStable clause 7): a borrow among what it stores whose pointee
may be a type lying in one. -/
def mayBorrowIntoShape (ret storage : CTy) : Bool :=
  match storedParts p storage with
  | none => true
  | some stored =>
    let shaped := (stored.filter (·.2)).map (·.1)
    if shaped.isEmpty then false
    else match storedParts p ret with
      | none => true
      | some held => held.any fun (t, _) => match t with
        | .ref v | .refMut v => shaped.any v.maySame
        | _ => false

/-- The fuel for a walk of `t` through borrows, fields and payloads: every step takes a borrow
off a type or enters a declaration, and each declaration's parts are no deeper than their
sizes. -/
def walkFuel (t : CTy) : Nat :=
  (t.size + ((declParts p).map tySize).sum + 1) * (p.structs.length + p.enums.length + 1)

/-- Whether a value of type `t` may write through what it reaches (`may_write_through`): an
`&mut`, a continuation, a queue, an answer, a type parameter, or such a type behind an `&` or
held by value. -/
def mayWriteThrough (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | _, .refMut _ | _, .cont .. | _, .queue .. | _, .answer _ | _, .fresh | _, .param _
  | _, .rref .. | _, .gen .. => true
  | k + 1, .ref u | k + 1, .box u | k + 1, .rbox _ u => go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, _ => false

/-- Whether code handed a borrow `&` of `t` may write past it (`writes_untold`, behind a shared
borrow): through a handle or code there, or, with `params`, a type parameter's value; an `&mut` there
is frozen (W-Type clause 15). -/
def writesFrozen (params : Bool) (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | _, .cont .. | _, .queue .. | _, .answer _ | _, .fresh | _, .rref .. | _, .gen .. => true
  | _, .param _ => params
  | k + 1, .ref u | k + 1, .refMut u | k + 1, .box u | k + 1, .rbox _ u => go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, _ => false

/-- Whether code handed a value of type `t` may write through it (`writes_through`, R-Footprint
clause 2): `mayWriteThrough`, but an `&mut` behind a shared borrow is frozen (`writesFrozen`). -/
def writesHeld (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | _, .ref u => writesFrozen p true u
  | k + 1, .box u | k + 1, .rbox _ u => go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, t => mayWriteThrough p t

/-- Whether a value of type `t` holds code (`holds_code`): a continuation or a queue, or such a
type behind a borrow, a box or a handle, in a region owner's release list, or held by value. -/
def holdsCode (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | _, .cont .. | _, .queue .. => true
  | k + 1, .ref u | k + 1, .refMut u | k + 1, .box u | k + 1, .rbox _ u | k + 1, .rref _ u
  | k + 1, .gen _ u | k + 1, .tracked _ u | k + 1, .pool _ u => go k u
  | k + 1, .cons h u => go k h || go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ | k + 1, .henum n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, _ => false

/-- Whether a write through a value of type `t` may change a variant (`writes_variant`): it
reaches, through an `&mut`, storage holding an enum. -/
def writesVariant (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | k + 1, .refMut u | k + 1, .rref _ u | k + 1, .gen _ u => holdsVariant p u || go k u
  | k + 1, .ref u | k + 1, .box u | k + 1, .rbox _ u => go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, _ => false

/-- Whether a value of type `holder` may write into storage of type `storage`
(`may_write_into`): an `&mut` among its parts whose pointee may be one of `storage`'s parts. -/
def mayWriteInto (holder storage : CTy) : Bool :=
  match partsIn p storage, partsIn p holder with
  | some parts, some reached => reached.any fun t => match t with
    | .refMut v => parts.any v.maySame
    | _ => false
  | _, _ => true

def ownsCont : CTy → Bool
  | .cont .. | .queue .. | .fresh => true
  | .struct n | .hstruct n _ => heldAny p (fun t => match t with | .cont .. | .queue .. => true | _ => false)
      (.struct n)
  | .answer k => k.destr != .forget
  | .param tp => tp.destrOf != .forget
  | .box t | .rbox _ t => ownsCont t
  | _ => false

/-- What `discard` of a value gives up without running anything (R-Linear clause 5,
`discard_loses`): drop glue or a tracked or pool owner in a field a struct holds by value, or a
box's own storage. -/
def glueBelow : CTy → Bool
  | .struct n | .hstruct n _ => heldAny p (fun t => match t with
      | .struct s | .hstruct s _ => (structDecl p s).any (·.drop.isSome)
      | .tracked .. | .pool .. => true
      | .box _ | .rbox .. => true
      | _ => false) (.struct n)
  | .box _ | .rbox .. => true
  | _ => false

/-- The structs whose drop glue destroying a value of `t` runs (R-DropRow clause 2,
`drop_row`): its own, then what its fields or payloads hold by value, outermost first, and what
a tracked or pool owner lists (S6 R6), each struct once. -/
def glueRow (t : Ty) : List StructDecl :=
  (go (p.structs.length + p.enums.length) t).eraseDups
where
  go : Nat → Ty → List StructDecl
  | 0, _ => []
  | k + 1, .struct n | k + 1, .hstruct n _ => match structDecl p n with
    | none => []
    | some s => (if s.drop.isSome then [s] else []) ++ s.fields.flatMap (go k ·.ty)
  | k + 1, .enum n => match enumDecl p n with
    | none => []
    | some e => e.variants.flatMap (·.payload.flatMap (go k))
  | k + 1, .box t | k + 1, .rbox _ t => go k t
  | k + 1, .tracked _ ts | k + 1, .pool _ ts => go k ts
  | k + 1, .cons t ts => go k t ++ go k ts
  | _, _ => []

/-- `glueRow` of a checked type: a tracked arena's or pool's release runs the glue of what its
release list names (`drop_row` of `Ty::Owner`, S6 R6); a homed struct or enum (`S[r]`, R-Home)
runs its type's, as `drop_row` walks `Ty::Named` whatever its home. -/
def glueRowC : CTy → List StructDecl
  | .struct n => glueRow p (.struct n)
  | .hstruct n r => glueRow p (.hstruct n r)
  | .enum n | .henum n _ => glueRow p (.enum n)
  | .box t | .rbox _ t => glueRowC t
  | .tracked _ ts | .pool _ ts => glueRowC ts
  | .cons t ts => glueRowC t ++ glueRowC ts
  | _ => []

/-- Whether releasing a value of the type may release a region owner (`Carry::released`): it
holds one by value, through fields, payloads and boxes, never what it borrows (decision 7168),
or names a type parameter or `R` an instantiation may make one. Each release, and each store
whose release reads what the value borrows, runs that owner's backing (R-Owner clauses 5, 8). -/
def holdsOwner : CTy → Bool
  | .owner _ | .tracked .. | .pool .. | .param _ | .answer _ => true
  | .struct n => heldAny p isOwnerTy (.struct n)
  | .enum n => enumAny p isOwnerTy n
  | .box t | .rbox _ t => holdsOwner t
  | .ref t | .refMut t => generic t
  | _ => false
where
  isOwnerTy : Ty → Bool
  | .owner _ | .tracked .. | .pool .. => true
  | _ => false
  /-- `Carry::generic` below a borrow: the type names a type parameter or `R`. -/
  generic : CTy → Bool
  | .param _ | .answer _ => true
  | .box t | .rbox _ t | .ref t | .refMut t | .rref _ t => generic t
  | _ => false

/-- Whether a value of the type can hold a capability instance by its own making, not through a
borrow or a type parameter (`Carry::owned`): a region owner (its backing `Alloc`), through
fields and owning or region pointers. -/
def holdsInstance : CTy → Bool
  | .owner _ | .tracked .. | .pool .. => true
  | .struct n => heldAny p isInstTy (.struct n)
  | .enum n => enumAny p isInstTy n
  | .box t | .rbox _ t | .rref _ t | .gen _ t => holdsInstance t
  | _ => false
where
  isInstTy : Ty → Bool
  | .owner _ | .tracked .. | .pool .. => true
  | .box t | .rbox _ t | .rref _ t | .gen _ t => isInstTy t
  | _ => false

/-- Whether code handed a value of type `t` may run what it carries (`may_carry`): it is, holds or
borrows a region owner, through any number of borrows and handles, or names a type parameter or `R`. -/
def mayCarry (t : CTy) : Bool :=
  go (walkFuel p t) t
where
  go : Nat → CTy → Bool
  | 0, _ => true
  | _, .owner _ | _, .tracked .. | _, .pool .. | _, .param _ | _, .answer _ | _, .fresh => true
  | k + 1, .ref u | k + 1, .refMut u | k + 1, .box u | k + 1, .rbox _ u | k + 1, .rref _ u
  | k + 1, .gen _ u | k + 1, .cont u _ | k + 1, .queue u _ => go k u
  | k + 1, .struct n | k + 1, .enum n | k + 1, .hstruct n _ =>
    ((namedParts p n).getD []).any (go k ∘ CTy.of)
  | _, _ => false

/-- Whether destroying a value of the type destroys a type parameter's (`drop_row`'s `params`). -/
def CTy.dropsParam : CTy → Bool
  | .param _ => true
  | .box t | .rbox _ t | .tracked _ t | .pool _ t => t.dropsParam
  | .cons t ts => t.dropsParam || ts.dropsParam
  | _ => false

/-- The structs and enums declaration `n` holds by value, directly. -/
def heldBy (n : String) : List String :=
  match structDecl p n, enumDecl p n with
  | some s, _ => s.fields.filterMap (named ·.ty)
  | none, some e => e.variants.flatMap (·.payload.filterMap named)
  | none, none => []
where
  named : Ty → Option String
  | .struct x | .enum x | .hstruct x _ => some x
  | _ => none

/-- Declaration `n` holds itself by value, directly or through others (`holds_by_value`). -/
def holdsItself (n : String) : Bool :=
  go (p.structs.length + p.enums.length) (heldBy p n)
where
  go : Nat → List String → Bool
  | 0, _ => false
  | k + 1, xs => xs.contains n || go k (xs.flatMap (heldBy p)).eraseDups

/-- Every struct or enum a written type names is declared (W-Name). -/
def tyWf : Ty → Bool
  | .struct n | .hstruct n _ => (structDecl p n).isSome
  | .enum n => (enumDecl p n).isSome
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => tyWf t
  | .gen _ t | .tracked _ t | .pool _ t => tyWf t
  | .cons t ts => tyWf t && tyWf ts
  | _ => true

/-- The struct a field step reads from (`deref_struct`): `t` itself, or behind its borrows. -/
def derefStruct : CTy → Option String
  | .struct n | .hstruct n _ => if (structDecl p n).isSome then some n else none
  | .ref t | .refMut t | .box t | .rref _ t | .rbox _ t => derefStruct t
  | _ => none

/-- The type of field `f` of struct `n` (`field_ty_at`). -/
def fieldTy (n f : String) : Option CTy :=
  (structDecl p n).bind fun s => (s.fields.find? (·.name == f)).map (CTy.of ·.ty)

/-- `t` under every box it is. -/
def unboxTy : CTy → CTy
  | .box u | .rbox _ u => unboxTy u
  | u => u

/-- The type of payload step `f` (`Some.0`) of enum `n` (`ty_at_path`). -/
def payloadStepTy (n f : String) : Option CTy :=
  (enumDecl p n).bind fun e => e.variants.findSome? fun v =>
    (v.payload.zipIdx.find? fun (_, i) => s!"{v.name}.{i}" == f).map (CTy.of ·.1)

/-- The type at field path `q` below a value of `t` (`foot_ty`, `ty_at_path`), a box's dereference
being no step of a footprint (R-Footprint clause 1) and `*` in a loan's path; `none` past a step no
struct or enum of `t` names. -/
def tyAtPath (t : CTy) : List String → Option CTy
  | [] => some t
  | f :: q => if f == "*" then
      match t with
      | .box u | .rbox _ u => tyAtPath u q
      | _ => none
    else match unboxTy t with
      | .struct n | .hstruct n _ => (fieldTy p n f).bind (tyAtPath · q)
      | .enum n => (payloadStepTy p n f).bind (tyAtPath · q)
      | _ => none

/-- The home a field step's struct has (S6 R6): `t`'s own, behind its borrows and boxes, when
it is homed (`N[r]`). -/
def derefHome : CTy → Option String
  | .hstruct _ r => some r
  | .ref t | .refMut t | .box t | .rref _ t | .rbox _ t => derefHome t
  | _ => none

/-- Whether a declared type names the home of the value holding it (`mentions_home`). -/
def tyNamesHome : Ty → Bool
  | .rref r t | .rbox r t => r == "home" || tyNamesHome t
  | .hstruct _ r | .henum _ r => r == "home"
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t => tyNamesHome t
  | _ => false

/-- A struct whose fields name its home (R-Home clause 1): its values are `N[r]`. -/
def homedStruct (n : String) : Bool :=
  (structDecl p n).any fun s => s.fields.any (tyNamesHome ·.ty)

/-- A declared field type read where its holder's home is `h`, in a code unit whose ambient
region is `amb` (R-Home clause 3, `field_ty_at`): `home` is `h`, and a box in `amb` is `box`. -/
def CTy.atHome (amb h : String) : CTy → CTy
  | .rbox r t =>
    let r := if r == "home" then h else r
    if r == amb then .box (t.atHome amb h) else .rbox r (t.atHome amb h)
  | .box t => .box (t.atHome amb h)
  | .rref r t => .rref (if r == "home" then h else r) (t.atHome amb h)
  | .hstruct n r => .hstruct n (if r == "home" then h else r)
  | .ref t => .ref (t.atHome amb h)
  | .refMut t => .refMut (t.atHome amb h)
  | .cont t k => .cont (t.atHome amb h) k
  | .queue t k => .queue (t.atHome amb h) k
  | t => t

/-- Field `f` of the struct a field step reads from `t` (`deref_struct`, `field_ty_at`), its home
`t`'s, in a unit whose ambient region is `amb`. -/
def fieldIn (amb : String) (t : CTy) (f : String) : Option CTy :=
  (derefStruct p t).bind fun s => (fieldTy p s f).map (CTy.atHome amb ((derefHome t).getD "home"))

/-- The borrows a value of `t` holds directly, its borrow positions one level down
(`borrow_positions`): every `&` or `&mut` among its parts, and every owner, which borrows its
backing's instance without being a borrow (`carriesBorrow`; hole 7279), through by-value fields
and payloads (each declaration once in the walk, as `seen` cuts a by-value recursion), boxes and
what a `Ref` or `Gen` handle holds, never past a borrow or into an owner; a homed struct's or
enum's fields at its home. A type parameter's value, an answer, a continuation and a queue are
opaque. The fuel bounds the walk: each type it visits is a part of `t` or of a field or payload
type. -/
def borrowPositions (t : CTy) : List CTy :=
  go (t.depth + ((declParts p).map fun u => (CTy.of u).depth).sum + 1) [t] []
where
  go : Nat → List CTy → List CTy → List CTy
  | _, [], _ => []
  | 0, _ :: _, _ => []
  | k + 1, t :: rest, seen =>
    match t with
    | .ref _ | .refMut _ | .owner _ | .tracked .. | .pool .. => t :: go k rest seen
    | .box u | .rbox _ u | .rref _ u | .gen _ u => go k (u :: rest) seen
    | .struct n | .enum n | .hstruct n _ | .henum n _ =>
      if seen.contains t then go k rest seen else
      let home (u : CTy) : CTy := match t with
        | .hstruct _ r | .henum _ r => u.atHome "" r
        | _ => u
      go k (((namedParts p n).getD []).map (home ∘ CTy.of) ++ rest) (t :: seen)
    | _ => go k rest seen

end Facts

/-- The types the borrows a value of `t` may hold point at (`borrow_targets`); `none` when one
may point at anything. W-Type rejects a type holding itself by value, so the number of
declarations bounds the walk through struct fields and enum payloads (`named_parts`). -/
def borrowTargets (p : Program) (t : CTy) : Option (List CTy) :=
  go (p.structs.length + p.enums.length) t
where
  go : Nat → CTy → Option (List CTy)
  | _, .err | _, .answer _ => none
  | k, .ref u | k, .refMut u => (go k u).map (u :: ·)
  | k, .cont u _ | k, .queue u _ | k, .box u | k, .rbox _ u | k, .rref _ u => go k u
  | k + 1, .enum n =>
    let ts := ((enumDecl p n).map fun e => e.variants.flatMap (·.payload)).getD []
    (ts.mapM fun t => go k (CTy.of t)).map List.flatten
  | k + 1, .struct n | k + 1, .hstruct n _ =>
    let ts := ((structDecl p n).map fun s => s.fields.map (·.ty)).getD []
    (ts.mapM fun t => go k (CTy.of t)).map List.flatten
  | _, _ => some []
  termination_by k t => (k, t)

/-- Whether a value of type `t` lends what its loans lend shared (`lends_shared`): a shared
borrow, or a value whose every borrow position (`borrowPositions`) is one, through none of which
it writes; an `&mut`, a value holding one, or one whose borrows no position shows (a type
parameter's value), lends exclusively. -/
def lendsShared (p : Program) : CTy → Bool
  | .ref _ => true
  | .refMut _ => false
  | t =>
    let ps := borrowPositions p t
    !ps.isEmpty && ps.all fun b => match b with
      | .ref _ => true
      | _ => false

/-! ## Programs that never write through a borrow (decision 2460), box (S6 R4) or region (S6 R5) -/

/-- Whether `t` mentions `&mut`, a type parameter, which may be one unless `copy`
(`has_mut_borrow`, R-TypeBound clause 3; decision 2760), a box (S6 R4), an owner or a `Ref`
(S6 R5). -/
def tyMut : Ty → Bool
  | .refMut _ | .param _ | .box _ | .owner _ | .rref .. | .rbox .. => true
  | .tracked .. | .pool .. | .gen .. | .hstruct .. | .henum .. | .mem _ | .layout => true
  | .ref t | .cont t _ | .queue t _ => tyMut t
  | .cons t ts => tyMut t || tyMut ts
  | _ => false

/-- The local a place is rooted at (`placeNames` without `self`'s fields), for `nonDerefNames`. -/
def placeVar : Place → List String
  | .var x => [x]
  | .selfField _ => []
  | .deref q | .field q _ => placeVar q
  | .gen pa q => pa :: placeVar q

mutual
/-- The local names `e` uses other than as the pointer of a read `*x` or a write `*x = v`
(`exprNames` without those two forms). A `match &mut` binder no arm names here is only ever
dereferenced (`exprMut`). Conservative: a binder its arm shadows, or reads through a field
(`(*x).f`) or re-borrows (`&*x`), counts as used whole. -/
def nonDerefNames : Expr → List String
  | .read _ (.deref (.var _)) => []
  | .assign _ (.deref (.var _)) e => nonDerefNames e
  | .unit _ | .int .. | .bool .. | .str .. | .structLit .. | .coin _ | .queue _ => []
  | .read _ p | .borrow _ p | .borrowMut _ p | .pop _ p | .dropEmpty _ p => placeVar p
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => nonDerefNames e ++ nonDerefNames b
  | .if_ _ c t e => nonDerefNames c ++ nonDerefNames t ++ nonDerefNames e
  | .destroy _ x | .discard _ x | .forget _ x | .cancel _ x => [x]
  | .destroyCaps _ cs x => x :: cs
  | .assign _ p e => nonDerefNames e ++ placeVar p
  | .call _ f _ cs as => nonDerefNamesList as ++ f :: cs
  | .perform _ c _ as => nonDerefNamesList as ++ [c]
  | .with_ _ _ _ cs as b => nonDerefNamesList as ++ cs ++ nonDerefNames b
  | .abort _ e | .event _ e => nonDerefNames e
  | .resume _ k e => nonDerefNames e ++ [k]
  | .push _ q k => placeVar q ++ [k]
  | .variant _ _ _ as => nonDerefNamesList as
  | .fieldLit _ _ _ as => nonDerefNamesList as
  | .match_ _ _ x _ bs => nonDerefNames x ++ nonDerefNamesList bs
  | .project _ x _ => nonDerefNames x
  | .new _ c x => nonDerefNames x ++ [c]
  | .arena _ c => [c]
  | .activate _ o b => o :: nonDerefNames b
  | .allocRef _ _ o x => placeVar o ++ nonDerefNames x
  | .tracked _ c | .pool _ c => [c]
  | .genNew _ o x | .genLive _ o x => placeVar o ++ nonDerefNames x
  | .genGet _ pa g => pa :: nonDerefNames g
  | .genSet _ pa g v => pa :: nonDerefNames g ++ nonDerefNames v
  | .genFree _ pa o g => pa :: placeVar o ++ nonDerefNames g
def nonDerefNamesList : List Expr → List String
  | [] => []
  | e :: es => nonDerefNames e ++ nonDerefNamesList es
end

/-- Whether some arm of a `match &mut` names a binder of its pattern other than as `*b` or
`*b = v` (`nonDerefNames`), or the arms do not pair with the patterns. -/
def muWhole (pats : List Pat) (bodies : List Expr) : Bool :=
  pats.length != bodies.length ||
    (pats.zip bodies).any fun (pt, bd) => pt.binders.any fun (b, _) => (nonDerefNames bd).contains b

mutual
/-- Whether `e` takes an `&mut` (`&mut p`, or a `match &mut` one of whose binders an arm uses
other than as `*b` or `*b = v`, `muWhole`), names an `&mut` type, a type parameter, a box, an
owner or a `Ref`, instantiates a generic `fn`, allocates a box (`new`), or makes, activates or
allocates through an owner (S6 R5). A `match &mut` whose binders are only dereferenced makes no
value reaching an `&mut` that code reads whole, stores or borrows: no operand, origin list or
instance node meets a binder, so the gated checks (`usesMut`) meet nothing in it (decision 3522). -/
def exprMut : Expr → Bool
  | .borrowMut .. | .new .. | .arena .. | .activate .. | .allocRef .. => true
  | .tracked .. | .pool .. | .genNew .. | .genGet .. | .genSet .. | .genFree .. | .genLive .. => true
  | .let_ _ _ ann a b => ann.any tyMut || exprMut a || exprMut b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprMut a || exprMut b
  | .if_ _ c t e => exprMut c || exprMut t || exprMut e
  | .assign _ _ e | .abort _ e | .resume _ _ e | .event _ e | .project _ e _ => exprMut e
  | .call _ _ ts _ args => !ts.isEmpty || exprsMut args
  | .fieldLit _ _ _ args | .perform _ _ _ args | .variant _ _ _ args => exprsMut args
  | .with_ _ _ _ _ args body => exprsMut args || exprMut body
  | .match_ _ b x pats bodies =>
    (b == some true && muWhole pats bodies) || exprMut x || exprsMut bodies
  | _ => false
def exprsMut : List Expr → Bool
  | [] => false
  | e :: es => exprMut e || exprsMut es
end

/-- Whether `p` has an `&mut` anywhere: in a declared type or in code, or a type parameter or
type argument (decision 2760), a box (S6 R4), or an owner or a `Ref` (S6 R5). A program with none
has no value of a type reaching an `&mut`, a box or a region, so the checks of `&mut` operands,
footprints and write-backs (`mutOperands`, `writeBack`) meet nothing in it; the checker skips them
there, and so it does R-TypeBound's checks and every check of a box or a region. A region
capability `o.alloc` needs an owner, which only `arena` makes: without one the string is no
binder's name (W-Name). -/
def usesMut (p : Program) : Bool :=
  p.fns.any (fun fd => fd.params.any (tyMut ·.ty) || tyMut fd.ret || exprMut fd.body) ||
    p.structs.any (fun s => s.fields.any (tyMut ·.ty) || s.drop.any exprMut) ||
    p.enums.any (·.variants.any (·.payload.any tyMut)) ||
    p.effects.any (·.ops.any fun od => od.params.any (tyMut ·.ty) || tyMut od.ret) ||
    p.handlers.any fun h => h.fields.any (tyMut ·.ty) || h.finBody.any exprMut ||
      h.clauses.any fun cl => cl.params.any (tyMut ·.ty) || exprMut cl.body

/-! ## Names used by code (liveness) -/

def placeNames : Place → List String
  | .var x => [x]
  | .selfField f => ["self." ++ f]
  | .deref q | .field q _ => placeNames q
  | .gen pa q => pa :: placeNames q

/-- The root of a place: a local's name, or `none` for one rooted at `self`. -/
def placeRoot : Place → Option String
  | .var x => if x == "self" then none else some x
  | .selfField _ => none
  | .deref q | .field q _ | .gen _ q => placeRoot q

def placeSelfRooted : Place → Bool
  | .var x => x == "self"
  | .selfField _ => true
  | .deref q | .field q _ | .gen _ q => placeSelfRooted q

/-- The field of `self` a place rooted at `self` starts with (`self_root_field`). -/
def placeSelfField : Place → Option String
  | .var _ => none
  | .selfField f => some f
  | .deref q | .field q _ | .gen _ q => placeSelfField q

/-- Whether a place goes through a pool node `*[pa] g` (S6 R6). -/
def placeHasGen : Place → Bool
  | .gen .. => true
  | .deref q | .field q _ => placeHasGen q
  | _ => false

/-- The field of `self` a path of fields of `self` starts with, through no dereference
(`self_field_path`). -/
def placeSelfPath : Place → Option String
  | .selfField f => some f
  | .field q _ => placeSelfPath q
  | _ => none

/-- R-SharedState's plain writes in an expression (`plain_writes`): an assignment to or `&mut`
borrow of a place rooted at `self`, `match &mut p`'s included, or `push`/`pop` on a queue there,
with its line (that borrow's `p`'s) and field (`none`: `self` whole). -/
def plainWrites (e : Expr) : List (Nat × Option String) :=
  go e
where
  write (l : Nat) (q : Place) : List (Nat × Option String) :=
    if placeSelfRooted q && !placeHasGen q then [(l, placeSelfField q)] else []
  go : Expr → List (Nat × Option String)
  | .assign l q e => write l q ++ go e
  | .push l q _ | .pop l q | .borrowMut l q => write l q
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => go e ++ go b
  | .if_ _ c t e => go c ++ go t ++ go e
  | .abort _ e | .event _ e | .resume _ _ e => go e
  | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as => goList as
  | .fieldLit _ _ _ as => goList as
  | .with_ _ _ _ _ as b => goList as ++ go b
  | .match_ _ (some true) (.read l q) _ bs => write l q ++ goList bs
  | .match_ _ _ x _ bs => go x ++ goList bs
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => go x
  | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x => go x
  | .genSet _ _ g v => go g ++ go v
  | _ => []
  goList : List Expr → List (Nat × Option String)
  | [] => []
  | e :: es => go e ++ goList es

/-- Whether an expression is a borrow, `&p` or `&mut p`: a built-in's borrow operand
(`mark_builtin`). -/
def isBorrow : Expr → Bool
  | .borrow .. | .borrowMut .. => true
  | _ => false

/-- The borrows an expression takes where R-SharedState clause 8 judges them at the borrow
(`cell_borrow`'s sites in `expr.rs`): `&p` and `&mut p` with the borrow's line, the scrutinee
of `match &p` and `match &mut p` with its place's line. A built-in's borrow operand is not one:
`check_builtin` judges it by the built-in's result (`mark_builtin`, `cellOperands`). -/
def cellSites (e : Expr) : List (Nat × Place) :=
  go e
where
  go : Expr → List (Nat × Place)
  | .borrow l q | .borrowMut l q => [(l, q)]
  | .match_ _ (some _) (.read l q) _ bs => (l, q) :: goList bs
  | .match_ _ _ x _ bs => go x ++ goList bs
  | .assign _ _ e | .abort _ e | .event _ e | .resume _ _ e => go e
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => go e ++ go b
  | .if_ _ c t e => go c ++ go t ++ go e
  | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as => goList as
  | .fieldLit _ _ _ as => goList as
  | .with_ _ _ _ _ as b => goList as ++ go b
  | .project _ x _ | .new _ _ x | .activate _ _ x => go x
  | .allocRef _ _ _ x | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x =>
    if isBorrow x then [] else go x
  | .genSet _ _ g v => (if isBorrow g then [] else go g) ++ (if isBorrow v then [] else go v)
  | _ => []
  goList : List Expr → List (Nat × Place)
  | [] => []
  | e :: es => go e ++ goList es

mutual
/-- Every name an expression uses, as weir's liveness counts them (`self.f` for a field). -/
def exprNames : Expr → List String
  | .unit _ | .int .. | .bool .. | .str .. | .structLit .. | .coin _ | .queue _ => []
  | .read _ p | .borrow _ p | .borrowMut _ p | .pop _ p | .dropEmpty _ p => placeNames p
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => exprNames e ++ exprNames b
  | .if_ _ c t e => exprNames c ++ exprNames t ++ exprNames e
  | .destroy _ x | .discard _ x | .forget _ x | .cancel _ x => [x]
  | .destroyCaps _ cs x => x :: cs
  | .assign _ p e => exprNames e ++ placeNames p
  | .call _ f _ cs as => exprNamesList as ++ f :: cs
  | .perform _ c _ as => exprNamesList as ++ [c]
  | .with_ _ _ _ cs as b => exprNamesList as ++ cs ++ exprNames b
  | .abort _ e | .event _ e => exprNames e
  | .resume _ k e => exprNames e ++ [k]
  | .push _ q k => placeNames q ++ [k]
  | .variant _ _ _ as => exprNamesList as
  | .fieldLit _ _ _ as => exprNamesList as
  | .match_ _ _ x _ bs => exprNames x ++ exprNamesList bs
  | .project _ x _ => exprNames x
  | .new _ c x => exprNames x ++ [c]
  | .arena _ c => [c]
  | .activate _ o b => o :: exprNames b
  | .allocRef _ _ o x => placeNames o ++ exprNames x
  | .tracked _ c | .pool _ c => [c]
  | .genNew _ o x | .genLive _ o x => placeNames o ++ exprNames x
  | .genGet _ pa g => pa :: exprNames g
  | .genSet _ pa g v => pa :: exprNames g ++ exprNames v
  | .genFree _ pa o g => pa :: placeNames o ++ exprNames g
def exprNamesList : List Expr → List String
  | [] => []
  | e :: es => exprNames e ++ exprNamesList es
end

/-- The names of `ns` no binder of `bound` binds (`freeNames`). -/
def outsideOf (bound ns : List String) : List String :=
  ns.filter (!bound.contains ·)

mutual
/-- The names an expression takes from outside it, `bound` in scope over it (`free_names`,
decision 7746): those `exprNames` counts, but not where a binder of its own of that name is in
scope (a `let`'s after its initialiser, a `match` arm's pattern binders in its body, a `with`'s
capability in its body). -/
def freeNames (bound : List String) : Expr → List String
  | .unit _ | .int .. | .bool .. | .str .. | .structLit .. | .coin _ | .queue _ => []
  | .read _ p | .borrow _ p | .borrowMut _ p | .pop _ p | .dropEmpty _ p =>
    outsideOf bound (placeNames p)
  | .let_ _ x _ e b => freeNames bound e ++ freeNames (x :: bound) b
  | .seq _ e b | .bin _ _ e b | .onAbort _ e b => freeNames bound e ++ freeNames bound b
  | .if_ _ c t e => freeNames bound c ++ freeNames bound t ++ freeNames bound e
  | .destroy _ x | .discard _ x | .forget _ x | .cancel _ x => outsideOf bound [x]
  | .destroyCaps _ cs x => outsideOf bound (x :: cs)
  | .assign _ p e => freeNames bound e ++ outsideOf bound (placeNames p)
  | .call _ f _ cs as => freeNamesList bound as ++ outsideOf bound (f :: cs)
  | .perform _ c _ as => freeNamesList bound as ++ outsideOf bound [c]
  | .with_ _ c _ cs as b => freeNamesList bound as ++ outsideOf bound cs ++ freeNames (c :: bound) b
  | .abort _ e | .event _ e => freeNames bound e
  | .resume _ k e => freeNames bound e ++ outsideOf bound [k]
  | .push _ q k => outsideOf bound (placeNames q ++ [k])
  | .variant _ _ _ as => freeNamesList bound as
  | .fieldLit _ _ _ as => freeNamesList bound as
  | .match_ _ _ x pats bs => freeNames bound x ++ freeArms bound pats bs
  | .project _ x _ => freeNames bound x
  | .new _ c x => freeNames bound x ++ outsideOf bound [c]
  | .arena _ c => outsideOf bound [c]
  | .activate _ o b => outsideOf bound [o] ++ freeNames bound b
  | .allocRef _ _ o x => outsideOf bound (placeNames o) ++ freeNames bound x
  | .tracked _ c | .pool _ c => outsideOf bound [c]
  | .genNew _ o x | .genLive _ o x => outsideOf bound (placeNames o) ++ freeNames bound x
  | .genGet _ pa g => outsideOf bound [pa] ++ freeNames bound g
  | .genSet _ pa g v => outsideOf bound [pa] ++ freeNames bound g ++ freeNames bound v
  | .genFree _ pa o g => outsideOf bound (pa :: placeNames o) ++ freeNames bound g
def freeNamesList (bound : List String) : List Expr → List String
  | [] => []
  | e :: es => freeNames bound e ++ freeNamesList bound es
/-- The arms of a `match`, each body under its pattern's binders, paired as the check pairs
them (`List.zip`). -/
def freeArms (bound : List String) : List Pat → List Expr → List String
  | p :: ps, b :: bs => freeNames (p.binders.map (·.1) ++ bound) b ++ freeArms bound ps bs
  | _, _ => []
end

/-- The local a place is rooted at, or `self`, with the generation's cells it goes through. -/
def placeVars : Place → List String
  | .var x => [x]
  | .selfField _ => ["self"]
  | .deref q | .field q _ => placeVars q
  | .gen pa q => pa :: placeVars q

mutual
/-- The locals an expression names from outside it (`freeNames`), without the functions it calls and
the capabilities it uses. -/
def freeVars : Expr → List String
  | .unit _ | .int .. | .bool .. | .str .. | .structLit .. | .coin _ | .queue _ | .arena .. |
    .tracked .. | .pool .. => []
  | .read _ p | .borrow _ p | .borrowMut _ p | .pop _ p | .dropEmpty _ p => placeVars p
  | .let_ _ x _ e b => freeVars e ++ (freeVars b).filter (· != x)
  | .seq _ e b | .bin _ _ e b | .onAbort _ e b => freeVars e ++ freeVars b
  | .if_ _ c t e => freeVars c ++ freeVars t ++ freeVars e
  | .destroy _ x | .discard _ x | .forget _ x | .cancel _ x | .destroyCaps _ _ x => [x]
  | .assign _ p e => placeVars p ++ freeVars e
  | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as | .fieldLit _ _ _ as => freeVarsList as
  | .with_ _ c _ _ as b => freeVarsList as ++ (freeVars b).filter (· != c)
  | .abort _ e | .event _ e | .project _ e _ | .new _ _ e => freeVars e
  | .resume _ k e => freeVars e ++ [k]
  | .push _ q k => placeVars q ++ [k]
  | .match_ _ _ x pats bs => freeVars x ++ freeVarsArms pats bs
  | .activate _ o b => o :: freeVars b
  | .allocRef _ _ o x | .genNew _ o x | .genLive _ o x => placeVars o ++ freeVars x
  | .genGet _ pa g => pa :: freeVars g
  | .genSet _ pa g v => pa :: freeVars g ++ freeVars v
  | .genFree _ pa o g => pa :: placeVars o ++ freeVars g
def freeVarsList : List Expr → List String
  | [] => []
  | e :: es => freeVars e ++ freeVarsList es
def freeVarsArms : List Pat → List Expr → List String
  | p :: ps, b :: bs => (freeVars b).filter (fun y => !p.binders.any (·.1 == y)) ++ freeVarsArms ps bs
  | _, _ => []
end

/-- Whether guarded expression `x` names a local its guard `g` names, which it may give anew. -/
def sharesLocal (x g : Expr) : Bool :=
  (freeVars x).any (freeVars g).contains

/-- The names guard block `g` only assigns before reading them (`assigned_first`): each whose
first mention in evaluation order is the target of a whole assignment `x = e` on the block's
`;` and `let` chains (its statements, and those of blocks nested there as one), `e`
(evaluated first) not naming it. A mention anywhere else is a read, and a `let` binding the
name first leaves it out, since a later `x =` may be the binding's. -/
def assignedFirst (g : Expr) : List String :=
  (go g ([], [])).2
where
  go : Expr → List String × List String → List String × List String
  | .seq _ a b, s => go b (go a s)
  | .let_ _ x _ e b, (seen, out) => go b (seen ++ exprNames e ++ [x], out)
  | .assign _ (.var x) e, (seen, out) =>
    let seen := seen ++ exprNames e
    if seen.contains x then (seen, out) else (seen ++ [x], out ++ [x])
  | e, (seen, out) => (seen ++ exprNames e, out)

/-- Whether an expression writes `resume` anywhere. -/
def writesResume (e : Expr) : Bool :=
  go e
where
  go : Expr → Bool
  | .resume .. => true
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => go e || go b
  | .if_ _ c t e => go c || go t || go e
  | .assign _ _ e | .abort _ e | .event _ e => go e
  | .call _ _ _ _ as | .perform _ _ _ as => goList as
  | .with_ _ _ _ _ as b => goList as || go b
  | .variant _ _ _ as => goList as
  | .fieldLit _ _ _ as => goList as
  | .match_ _ _ x _ bs => go x || goList bs
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => go x
  | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x => go x
  | .genSet _ _ g v => go g || go v
  | _ => false
  goList : List Expr → Bool
  | [] => false
  | e :: es => go e || goList es

/-- Whether an expression takes a payload borrow: a `match &p` or `match &mut p` anywhere in it
(`shapeNodes`). -/
def takesPayload (e : Expr) : Bool :=
  go e
where
  go : Expr → Bool
  | .match_ _ b x _ bs => b.isSome || go x || goList bs
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => go e || go b
  | .if_ _ c t e => go c || go t || go e
  | .assign _ _ e | .abort _ e | .event _ e | .resume _ _ e => go e
  | .call _ _ _ _ as | .perform _ _ _ as => goList as
  | .with_ _ _ _ _ as b => goList as || go b
  | .variant _ _ _ as => goList as
  | .fieldLit _ _ _ as => goList as
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => go x
  | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x => go x
  | .genSet _ _ g v => go g || go v
  | _ => false
  goList : List Expr → Bool
  | [] => false
  | e :: es => go e || goList es

/-- The `self.f` fields an expression names. -/
def selfFieldsOf (e : Expr) : List String :=
  ((exprNames e).filter (·.startsWith "self.")).map (·.drop 5 |>.toString)

/-- The line of a block's value: the tail of its `let`/`;` chain. -/
def tailLine : Expr → Nat
  | .let_ _ _ _ _ b | .seq _ _ b => tailLine b
  | e => e.line

/-- The line of a block's closing `}`, where the scopes of its `let`s end (`leave_block`'s and
`end_scope`'s `end`): `weir kernel` writes it as the line of the `()` that ends a chain without
a tail, or of the tail marker `(); e` (decision 3770). -/
def closeLine : Expr → Nat
  | .let_ _ _ _ _ b => closeLine b
  | .seq _ (.unit c) _ => c
  | .seq _ _ b => closeLine b
  | e => e.line

/-! ## Effects -/

/-- An effect: abort and suspend edges by the with-nesting level of their target, and
`diverge`, each with the line of the innermost expression that first took it (`none` until an
enclosing expression marks it) and its causes (R-Bound; src/check/eff.rs `EffWhy`: entries
outlive what `withoutLevel` removes, so lookups go through the current edges, and one that holds
with nothing recorded is `fixed`); the instances (capability uids) it may enter; and loans of a
capability parameter's state held where another capability parameter is entered, each with
whether the borrow may be exclusive (R-Loan). -/
structure Eff where
  aborts : List (Int × Option Nat) := []
  susp : List (Int × Option Nat) := []
  diverge : Bool := false
  divSite : Option Nat := none
  enters : List Nat := []
  /-- Instances whose suspending clauses this code may run (`Eff::susp_on`, R-FrameAlloc). -/
  suspOn : List Nat := []
  /-- Instances whose suspending clauses cleanup on an abort may run (`Eff::cleanup_on`). -/
  cleanupOn : List Nat := []
  loans : List (Nat × Nat × Bool) := []
  whyA : List (Int × Fact) := []
  whyS : List (Int × Fact) := []
  whyDiv : Fact := []
  /-- Some point may be a scheduling point, where a pending child may start (R-Loan clause 7;
  `Eff::sched`): every suspension, an entry of a capability whose clauses may reach one, a
  callee's or glue's own, a drive. It outlives the S edge that caused it (`withoutLevel` keeps
  it), so a `with` whose body suspends on its own handler stays one past the `with`. -/
  sched : Bool := false
  whySched : Fact := []
  /-- The ops this code takes an S edge through, each with its instance (`Eff::takes`): what a
  summary's `pauses` are read off. -/
  pauses : List (Nat × String) := []
  deriving Repr, BEq, Inhabited

def addLevel (xs : List (Int × Option Nat)) (l : Int) (s : Option Nat) : List (Int × Option Nat) :=
  match xs.find? (·.1 == l) with
  | none => xs ++ [(l, s)]
  | some (_, none) => xs.map fun x => if x.1 == l then (l, s) else x
  | some _ => xs

def uniq {α} [BEq α] (xs : List α) : List α := xs.eraseDups

def factAt (w : List (Int × Fact)) (l : Int) : Fact := (w.lookup l).getD []

/-- `EffWhy::add`: the fact of an edge or flag the other side holds (`theirs`) joined into this
side's (`mine`), which counts only where this side holds it, and as `fixed` if unannotated. -/
def joinFact (holds : Bool) (mine theirs : Fact) : Fact :=
  uniq ((if holds then held mine else []) ++ held theirs)

def joinWhy (xs ys : List (Int × Option Nat)) (wx wy : List (Int × Fact)) : List (Int × Fact) :=
  ys.foldl (fun acc (l, _) =>
    (acc.filter (·.1 != l)) ++ [(l, joinFact (xs.any (·.1 == l)) (factAt acc l) (factAt wy l))]) wx

def Eff.join (e o : Eff) : Eff :=
  { aborts := o.aborts.foldl (fun acc (l, s) => addLevel acc l s) e.aborts
    susp := o.susp.foldl (fun acc (l, s) => addLevel acc l s) e.susp
    diverge := e.diverge || o.diverge
    divSite := e.divSite.orElse fun _ => o.divSite
    enters := uniq (e.enters ++ o.enters)
    suspOn := uniq (e.suspOn ++ o.suspOn)
    cleanupOn := uniq (e.cleanupOn ++ o.cleanupOn)
    loans := uniq (e.loans ++ o.loans)
    whyA := joinWhy e.aborts o.aborts e.whyA o.whyA
    whyS := joinWhy e.susp o.susp e.whyS o.whyS
    whyDiv := if o.diverge then joinFact e.diverge e.whyDiv o.whyDiv else e.whyDiv
    sched := e.sched || o.sched
    whySched := if o.sched then joinFact e.sched e.whySched o.whySched else e.whySched
    pauses := uniq (e.pauses ++ o.pauses) }

/-- `join` for code checked elsewhere (clauses, `finally`): its edges arise here. -/
def Eff.joinHere (e o : Eff) : Eff :=
  let strip : List (Int × Option Nat) → List (Int × Option Nat) := List.map fun (l, _) => (l, none)
  e.join { o with aborts := strip o.aborts, susp := strip o.susp, divSite := none }

def Eff.mark (e : Eff) (line : Nat) : Eff :=
  let m : List (Int × Option Nat) → List (Int × Option Nat) :=
    List.map fun (l, s) => (l, s.orElse fun _ => some line)
  { e with aborts := m e.aborts, susp := m e.susp,
           divSite := if e.diverge then e.divSite.orElse (fun _ => some line) else e.divSite }

def Eff.withoutLevel (e : Eff) (l : Int) : Eff :=
  { e with aborts := e.aborts.filter (·.1 != l), susp := e.susp.filter (·.1 != l) }

def Eff.edges (e : Eff) : Edges := ⟨!e.aborts.isEmpty, !e.susp.isEmpty⟩

/-- Why the A edges to the levels `pick` selects hold. -/
def Eff.abortsWhy (e : Eff) (pick : Int → Bool) : Fact :=
  uniq ((e.aborts.filter (pick ·.1)).flatMap fun (l, _) => held (factAt e.whyA l))

/-- Why the S edges to the levels `pick` selects hold. -/
def Eff.suspWhy (e : Eff) (pick : Int → Bool) : Fact :=
  uniq ((e.susp.filter (pick ·.1)).flatMap fun (l, _) => held (factAt e.whyS l))

def Eff.divWhy (e : Eff) : Fact := if e.diverge then held e.whyDiv else []

/-- Why some point may be a scheduling point (`sched_why`). -/
def Eff.schedWhy (e : Eff) : Fact := if e.sched then held e.whySched else []

/-- A scheduling point caused by `f` (`Eff::schedule`): a new one takes `f`, an old one joins it;
none when `f` is empty (`supplied` kept no cause). -/
def Eff.addSched (e : Eff) (f : Fact) : Eff :=
  { e with sched := e.sched || !f.isEmpty,
           whySched := uniq ((if e.sched then e.whySched else []) ++ f) }

/-- Why the edges `w` hold, at any level. -/
def Eff.edgesWhy (e : Eff) (w : Edges) : Fact :=
  uniq ((if w.a then e.abortsWhy fun _ => true else []) ++ (if w.s then e.suspWhy fun _ => true else []))

/-- Only the edges of this effect to the levels `pick` selects, with their causes and no sites
(`edges_to`); each S edge is a scheduling point by its causes (`Eff::suspend`). The ops it pauses
through come along (weir reads them off the clauses themselves, which a handler's facts join). -/
def Eff.edgesTo (e : Eff) (pick : Int → Bool) : Eff :=
  let as := (e.aborts.filter (pick ·.1)).map fun (l, _) => (l, (none : Option Nat))
  let ss := (e.susp.filter (pick ·.1)).map fun (l, _) => (l, (none : Option Nat))
  { aborts := as, susp := ss,
    whyA := as.map fun (l, _) => (l, held (factAt e.whyA l)),
    whyS := ss.map fun (l, _) => (l, held (factAt e.whyS l)),
    pauses := e.pauses,
    sched := !ss.isEmpty, whySched := uniq (ss.flatMap fun (l, _) => held (factAt e.whyS l)) }

def minOpt (xs : List (Option Nat)) : Option Nat :=
  (xs.filterMap id).foldl (fun acc x => some (match acc with | none => x | some y => min x y)) none

/-- Where the first of edges `w` this effect has arose (the least line, as weir's span order). -/
def Eff.edgeSite (e : Eff) (w : Edges) : Option Nat :=
  minOpt ((if w.a then e.aborts.map (·.2) else []) ++ (if w.s then e.susp.map (·.2) else []))

def Eff.levelSite (e : Eff) (l : Int) : Option Nat :=
  minOpt (((e.aborts ++ e.susp).filter (·.1 == l)).map (·.2))

/-- An A edge to `t` caused by `f` (`Eff::abort`): a new level takes `site`, an old one keeps its
own unless it has none; the causes join. -/
def Eff.addAbort (e : Eff) (t : Int) (f : Fact) (site : Option Nat) : Eff :=
  let old := if e.aborts.any (·.1 == t) then factAt e.whyA t else []
  { e with aborts := addLevel e.aborts t site,
           whyA := (e.whyA.filter (·.1 != t)) ++ [(t, uniq (old ++ f))] }

/-- An S edge to `t` caused by `f` (`Eff::suspend`): a scheduling point by the same cause. -/
def Eff.addSusp (e : Eff) (t : Int) (f : Fact) (site : Option Nat) : Eff :=
  let old := if e.susp.any (·.1 == t) then factAt e.whyS t else []
  { e.addSched f with susp := addLevel e.susp t site,
                      whyS := (e.whyS.filter (·.1 != t)) ++ [(t, uniq (old ++ f))] }

/-- The level of the edges a `resume` takes through capabilities outside the `with`, and of a
function's capability parameters. -/
def OUTER : Int := -1

/-- A renaming of an effect's levels, instance uids and causes (src/check/eff.rs `Renaming`): a
level or uid mapped to `none` is dropped, and so is an edge or flag whose causes map to none.
`reach`: what entering instance `uid` enters (`none`: the instance alone); `loans`: whether loans
are renamed (else left empty, for the caller to instantiate); `outer`: what the edges to `OUTER`
stand for (a `with`'s handled body; `none` keeps them). -/
structure Renaming where
  level : Int → Option Int
  uid : Nat → Option Nat
  reach : Option (Nat → List Nat)
  fact : Fact → Fact
  loans : Bool
  outer : Option Eff

/-- `Eff::rename`: an edge to `OUTER` becomes each of `r.outer`'s edges of that kind, at its
level and with its causes. -/
def Eff.rename (e : Eff) (r : Renaming) : Eff := Id.run do
  let mut out : Eff := {}
  for (l, site) in e.aborts do
    let f := r.fact (e.abortsWhy (· == l))
    if f.isEmpty then continue
    let targets : List (Int × Fact) := match l == OUTER, r.outer with
      | true, some o => o.aborts.map fun (t, _) => (t, o.abortsWhy (· == t))
      | _, _ => (r.level l).toList.map (·, f)
    for (t, g) in targets do
      out := out.addAbort t g site
  for (l, site) in e.susp do
    let f := r.fact (e.suspWhy (· == l))
    if f.isEmpty then continue
    let targets : List (Int × Fact) := match l == OUTER, r.outer with
      | true, some o => o.susp.map fun (t, _) => (t, o.suspWhy (· == t))
      | _, _ => (r.level l).toList.map (·, f)
    for (t, g) in targets do
      out := out.addSusp t g site
  if e.diverge then
    let f := r.fact e.divWhy
    if !f.isEmpty then
      out := { out with diverge := true, whyDiv := uniq (out.whyDiv ++ f), divSite := e.divSite }
  if e.sched then
    let f := r.fact e.schedWhy
    if !f.isEmpty then out := out.addSched f
  let insts (us : List Nat) : List Nat := match r.reach with
    | some rf => uniq (us.flatMap rf)
    | none => uniq (us.filterMap r.uid)
  let enters := insts e.enters
  let loans := if r.loans then
      uniq (e.loans.filterMap fun (a, b, x) => match r.uid a, r.uid b with
        | some a', some b' => some (a', b', x)
        | _, _ => none)
    else []
  let pauses := uniq (e.pauses.filterMap fun (u, op) => (r.uid u).map (·, op))
  return { out with enters, loans, suspOn := insts e.suspOn, cleanupOn := insts e.cleanupOn, pauses }

/-- What a clause's result or handed value may borrow of its handler (R-Escape, R-Loan). -/
structure OpRes where
  state : Bool := false
  deps : Bool := false
  frame : Bool := false
  /-- The state of a Δ_inst capability, or of one it reaches (decision 122). -/
  inst : Bool := false
  /-- Another argument: what the clause stores through a parameter may borrow what the perform
  passes for another one (`keep`). Without it a perform crosses no arguments (R-HandOut). -/
  args : Bool := false
  deriving Repr, BEq, Inhabited

def OpRes.join (a b : OpRes) : OpRes :=
  ⟨a.state || b.state, a.deps || b.deps, a.frame || b.frame, a.inst || b.inst, a.args || b.args⟩

/-- Every component of `a` is one of `b`'s (`OpResult::within`). -/
def OpRes.within (a b : OpRes) : Bool :=
  (!a.state || b.state) && (!a.deps || b.deps) && (!a.frame || b.frame) && (!a.inst || b.inst)
    && (!a.args || b.args)

/-- The values a clause or `finally` hands out: resume values of its own continuation, of
others, and `abort` values. -/
structure Handed where
  own : OpRes := {}
  other : OpRes := {}
  abort : OpRes := {}
  deriving Inhabited

/-! ## Capabilities, locals, context, flow -/

/-- What code given a capability sees (core.md §1.2), as far as the fragment needs: the
handler's clause kind per op, its receiver and whether its state is portable (a `shared`
receiver with portable state is a portable token, R-ShareCap), its clause row (`*` and
`*\Diverge` are a bound's open rows), whether it is `forget` and whether it is `fix`; and whether
its clauses may reach a scheduling point (`sched`, R-Loan clause 7), which a non-suspending entry
of it then is. -/
structure CapSig where
  effect : String
  kinds : List (String × Kind)
  shared : Bool
  portable : Bool
  row : List String
  forget : Bool
  fixed : Bool
  sched : Bool := false
  deriving Repr, BEq, Inhabited

def CapSig.edges (s : CapSig) : Edges :=
  s.kinds.foldl (fun e (_, k) => let f := kindEdges k; ⟨e.a || f.a, e.s || f.s⟩) Edges.none

def ROW_ANY : String := "*"
def ROW_TERMINATES : String := "*\\Diverge"
def DIVERGE : String := "Diverge"

/-- `row_may(Diverge)`: the clause row may hold `Diverge`. -/
def CapSig.diverge (s : CapSig) : Bool := s.row.contains DIVERGE || s.row.contains ROW_ANY

/-- A `shared` receiver over portable state and a `Δ_inst` of such tokens: what a `shared` bound
admits (`CapSig::shared_portable`). weir's `portable_token` also admits a stateless exclusive
handler's token (R-ShareCap clause 1, decision 6125), read only where a token may go to another
thread (a `portable` bound, migration, spawning, `par`, `Slots`), all outside the
fragment, so `portable` here is weir's `portable_state` and `inst_shared` together. -/
def CapSig.portableToken (s : CapSig) : Bool := s.shared && s.portable

/-- Whether a supplied clause row `s` is within a bound's row `b` (src/check/eff.rs `row_within`). -/
def rowWithin (s b : List String) : Bool :=
  b.contains ROW_ANY || s.all fun a =>
    b.contains a || (b.contains ROW_TERMINATES && a != DIVERGE && a != ROW_ANY && a != ROW_TERMINATES)

/-- R-Bound's `CapBound`: an upper bound on what is supplied for a capability parameter, read as
the signature the body is checked against (`sig`: per op the most permissive kind, the row,
`shared`, `forget`, `fix`, and `sched`, which narrowing by `quiet` clears). `any`, `quiet` and
`local_` say that the bound was narrowed by that attribute. `any` and `local_` are inert in the
fragment, which has no migration and no spawning (a `pub` function whose `migrates` would matter
is outside, Syntax.lean), so no failure is blamed on them and only a declared bound or a `pub`
default narrows them; `quiet` is read through `sig.sched` (`violations`). -/
structure Bound where
  sig : CapSig
  any : Bool := false
  quiet : Bool := false
  local_ : Bool := false
  deriving Repr, BEq, Inhabited

/-- The bound that admits only `sig` (a call's supplied capability, the root's for `main`). -/
def Bound.exact (sig : CapSig) : Bound := { sig, any := true, quiet := true, local_ := true }

def sortStrings (xs : List String) : List String := xs.eraseDups.mergeSort (fun a b => decide (a ≤ b))

/-- The bound admitting every handler of an effect whose ops are declared `kinds`: the declared
kinds (by op name, as weir's map), row `*`, an exclusive receiver, `fix`, not `forget`, and a
scheduling point in its clauses unless it is an allocator's (`Alloc`/`Free`, whose clauses never
reach one, decision 139). Its other components no handler has by rule (none inline for
`raise`/`terminal` ops) are not modelled: a raise-only effect still records ops that may pin, so
weir's top is not `any` either. -/
def Bound.top (effect : String) (kinds : List (String × Kind)) : Bound :=
  { sig := { effect, kinds := kinds.mergeSort (fun a b => decide (a.1 ≤ b.1)), shared := false,
             portable := false, row := [ROW_ANY], forget := false, fixed := true,
             sched := !(effect == "Alloc" || effect == "Free") } }

/-- The meet of two clause rows (`row_meet`): what both admit. -/
def rowMeet (a b : List String) : List String :=
  let noDiverge (r : List String) := r.filter (· != DIVERGE)
  if a.contains ROW_ANY then b
  else if b.contains ROW_ANY then a
  else match a.contains ROW_TERMINATES, b.contains ROW_TERMINATES with
    | true, true => [ROW_TERMINATES]
    | true, false => noDiverge b
    | false, true => noDiverge a
    | false, false => a.filter b.contains

/-- This bound met with `n`: each component the stricter of the two (`CapBound::narrow`). -/
def Bound.narrow (b : Bound) : Narrowing → Bound
  | .kind op k => { b with sig := { b.sig with kinds := b.sig.kinds.map fun (o, x) =>
      (o, if o == op && kindConforms x k then k else x) } }
  | .attr .any => { b with any := true }
  | .attr .quiet => { b with quiet := true, sig := { b.sig with sched := false } }
  | .attr .local_ => { b with local_ := true }
  | .attr .shared => { b with sig := { b.sig with shared := true, portable := true } }
  | .attr .movable => { b with sig := { b.sig with fixed := false } }
  | .attr .forget => { b with sig := { b.sig with forget := true } }
  | .attr .terminates => { b with sig := { b.sig with row := sortStrings (rowMeet b.sig.row [ROW_TERMINATES]) } }
  | .row r => { b with sig := { b.sig with row := sortStrings (rowMeet b.sig.row r) } }

/-- Whether this bound already requires `n`. -/
def Bound.satisfies (b : Bound) (n : Narrowing) : Bool := b.narrow n == b

/-- The components of `b` that `s` does not satisfy (src/check/eff.rs `violations`), each at
the bound's value; the row only if `row`. `quiet` is missed by a signature that may reach a
scheduling point (`sched`) under a bound that admits none. `any` and `local` are not checked:
every capability the fragment supplies satisfies them but a parameter's own bound, which a
failure blamed on it would narrow by the same component (inert, as above). -/
def Bound.violations (b : Bound) (s : CapSig) (row : Bool) : List Narrowing :=
  let ks := b.sig.kinds.filterMap fun (op, bk) => match s.kinds.lookup op with
    | some sk => if !kindConforms bk sk then some (.kind op bk) else none
    | none => none
  let rowNeed : Narrowing :=
    if b.sig.row == [ROW_TERMINATES] then .attr .terminates else .row b.sig.row
  ks
  ++ (if row && !rowWithin s.row b.sig.row then [rowNeed] else [])
  ++ (if b.sig.shared && !s.portableToken then [.attr .shared] else [])
  ++ (if s.sched && !b.sig.sched then [.attr .quiet] else [])
  ++ (if s.fixed && !b.sig.fixed then [.attr .movable] else [])
  ++ (if !s.forget && b.sig.forget then [.attr .forget] else [])

/-- Why a `with`'s handler instance has a non-portable token, may reach a scheduling point or may
diverge: what it does itself is `fixed`, what its Δ_inst does is Δ_inst's causes (src/check/eff.rs
`SigWhy`). -/
structure SigWhy where
  portable : Fact := []
  diverge : Fact := []
  sched : Fact := []
  deriving Inhabited

structure CapInfo where
  sig : CapSig
  level : Int
  uid : Nat
  /-- The instance node a use depends on (R-Escape). -/
  node : Option Nat
  /-- The node of the handler's state, which an op result that borrows it depends on. -/
  state : Option Nat
  /-- Per op whose result can hold a borrow, what it borrows; `none`: unknown (a parameter). -/
  results : Option (List (String × OpRes))
  /-- The capabilities, by uid, whose clauses this one's clauses may run (Δ_inst, transitively),
  each with its `excl` fact: a loan of this capability's state may be a loan of theirs. -/
  reach : List (Nat × Fact)
  /-- A handler instance's: why its properties that come from its Δ_inst hold; `none` for a
  capability parameter, whose properties are its bound's. -/
  why : Option SigWhy := none
  /-- Per op whose clause runs on its perform site (`tail`, `fallible`, `terminal`), the A edges
  that clause takes through what its instance was given, at their levels here, with their causes
  (R-With's ω_esc): wherever the op runs, those aborts start there (R-Conform clause 3). Empty for
  a capability parameter, whose clauses its caller knows (`CapInfo::escapes`). -/
  escapes : List (String × List (Int × Fact)) := []
  /-- A `with`'s own instance (`Ctx::with_scopes`): it holds what its fields borrow until the
  `with` ends, whatever its clauses read later (R-Loan clause 16). -/
  withHeld : Bool := false
  /-- The region a capability parameter declared `Alloc[r]`/`Free[r]` serves (`sig.region`,
  R-Owner clause 4; S6 R6). -/
  region : Option String := none
  deriving Inhabited

/-- The fact that capability `c` has component `n` wider than `n`: its own component (a cause
of the unit only if `c` is one of its capability parameters), or what a handler instance's
comes from. -/
def CapInfo.cause (c : CapInfo) (n : Narrowing) : Fact :=
  match c.why, n with
  | some w, .attr .shared => held w.portable
  | some w, .attr .terminates => held w.diverge
  | some w, .attr .quiet => held w.sched
  | _, _ => [.cap c.uid n]

/-- Why entering `c` with an S edge (`s`) or without is a scheduling point (`enter_cap`): a
suspension is one, `fixed` (`Eff::suspend`); a non-suspending entry is one where `c`'s clauses may
reach one, by `c`'s `quiet` component. Empty when it is none. -/
def CapInfo.entrySched (c : CapInfo) (s : Bool) : Fact :=
  if s then [.fixed] else if c.sig.sched then c.cause (.attr .quiet) else []

/-- The fact that the instance's own receiver is exclusive, so that even a shared borrow of its
state conflicts with entering it (R-Loan, Mode); empty under `shared` (`excl`). -/
def CapInfo.excl (c : CapInfo) : Fact := if c.sig.shared then [] else c.cause (.attr .shared)

/-- What entering `c` enters: `c` and its Δ_inst (`entered`). -/
def CapInfo.entered (c : CapInfo) : List Nat := c.uid :: c.reach.map (·.1)

/-- The instances a loan of `c`'s state may borrow, each with its `excl` fact: its own, or,
through an op result of its clauses, one of its Δ_inst (`lent`). A loan conflicts in the mode of
the instance whose state it borrows, never `c`'s (decision 294). -/
def CapInfo.lent (c : CapInfo) : List (Nat × Fact) := (c.uid, c.excl) :: c.reach

/-- What a callee's or a clause's pair record's loan of the state of `c` may be a loan of
(`handed_lent`): the code took it through an op result or store of `c`'s ops, so where `c` is a
handler instance whose clauses are known here, of its own state only if one of them may hand that
out, and of its Δ_inst's only if one may hand out one of theirs. Elsewhere `lent`: a capability
whose clauses are unknown, and a region capability (no state node; `results` here, none in
`weir`). -/
def CapInfo.handedLent (c : CapInfo) : List (Nat × Fact) :=
  match c.results, c.state with
  | some rs, some _ =>
    (if rs.any (·.2.state) then [(c.uid, c.excl)] else []) ++
      (if rs.any (·.2.inst) then c.reach else [])
  | _, _ => c.lent

/-- The most permissive kind that conforms to `k` and takes none of edges `e`; `none` when no
kind does. -/
def kindWithout (k : Kind) (e : Edges) : Option Kind :=
  go 4 k
where
  go : Nat → Kind → Option Kind
  | 0, _ => none
  | n + 1, c =>
    let ed := kindEdges c
    if !(e.a && ed.a || e.s && ed.s) then some c
    else match c with
      | .raise => go n .terminal
      | .fallible => go n .tail
      | .once => go n .linear
      | .linear => go n .tail
      | _ => none

/-- The fact that `op`'s clause may take one of edges `e`: narrowing its kind removes them,
unless no kind does. -/
def CapInfo.kindCause (c : CapInfo) (op : String) (e : Edges) : Fact :=
  match (c.sig.kinds.lookup op).bind (kindWithout · e) with
  | some k => c.cause (.kind op k)
  | none => [.fixed]

/-- The fact that some op of `c` takes one of edges `e`. -/
def CapInfo.kindsCause (c : CapInfo) (e : Edges) (ops : Option (List String) := none) : Fact :=
  uniq ((c.sig.kinds.filter fun (op, k) =>
    let ed := kindEdges k
    ops.all (·.contains op) && (e.a && ed.a || e.s && ed.s)).flatMap fun (op, _) => c.kindCause op e)

/-- `e` with the escapes of the inline clauses of ops `ops` (`none`: any), which run where an A
edge enters this capability (`escape_into`). -/
def CapInfo.escapeInto (c : CapInfo) (ops : Option (List String)) (e : Eff) : Eff :=
  ((c.escapes.filter fun (op, _) => ops.all (·.contains op)).flatMap (·.2)).foldl
    (fun e (l, why) => e.addAbort l why none) e

/-- The fact that a value of type `t` lacks an answer-bound component: narrowing the answer
bound by `s` removes it if `t` is the unit's abstract answer `R`. -/
def answerCause (t : CTy) (s : IfaceStep) : Fact := if t.isAnswer then [.iface s] else [.fixed]

def ONLY_A : Edges := ⟨true, false⟩
inductive LKind
  | var | pending | selfField
  | inst | state | frame | generation
  | referent | selfState
  /-- The current variant of a storage node, which a payload borrow into it depends on; it
  dies by being renamed to its `replaced` node, always dead (R-ShapeStable). -/
  | variant | replaced
  /-- The code unit's non-unique storage (a `shared` handler's state, R-ShapeStable). -/
  | shared
  /-- The loan one borrow expression takes of its place (R-Loan, *Exclusivity*): every value
  holding that borrow has it among its origins. A write that may change the place ends it by
  renaming it to a dead `generation`; no storage of its own, never dead itself. -/
  | loan
  /-- The borrow a parameter is, in a function whose result a type parameter types: among the
  origins of the parameter and of every borrow made through it, and of no value read out of what
  it points to (`pastBorrow`), so the result says which of the two it holds (R-Store clause 19;
  `LocalKind::Lent`). No storage. -/
  | lent
  deriving BEq, Inhabited

/-- Dependency nodes die with their storage, whatever their type. -/
def LKind.isNode : LKind → Bool
  | .inst | .state | .frame | .generation | .replaced => true
  | _ => false

structure Local where
  name : String
  kind : LKind
  ty : CTy
  level : Int
  decl : Nat
  deriving Inhabited

inductive Binding
  | loc (id : Nat)
  | cap (c : CapInfo)
  deriving Inhabited

/-- How a place is reached by name from the value a local holds (`Route`, R-Loan clause 30): the
local `of_`, the fields, payloads, boxes and borrows on the way `at_` (the last two a `*`), and the
storage the borrows on the way lie in, `by_`. While nothing writes there, two places are apart where
their routes part: each `&mut` in one value is alone in leading where it does. -/
structure Route where
  of_ : Nat
  at_ : List String := []
  by_ : List Nat := []
  deriving BEq, Inhabited

/-- Whether it says more than the last borrow on the way does: that lies at a field
(`Route::tells`). -/
def Route.tells (r : Route) : Bool :=
  !r.by_.isEmpty && ((r.at_.zipIdx.filter (·.1 == "*")).getLast?.map (·.2)).getD 0 > 0

/-- Whether a write of `written` may lead it elsewhere (`Route::is_lost`). -/
def Route.lost (r : Route) (written : List Nat) : Bool :=
  written.contains r.of_ || r.by_.any written.contains

/-- A place as loans see it (`LoanPlace`): the storage it lies in, the part of it behind the
`&mut`s held at the place (`Loan.behind`), its field path there, the loans it is reached
through, the borrows it lies below (`Loan.below`), and how it is written, where that is asked. -/
structure LoanPlace where
  base : List Nat := []
  path : List String := []
  through : List Nat := []
  behind : List Nat := []
  below : List (Nat × Nat) := []
  /-- Where the borrow it was reached through may lend one of several places, the loans it holds
  that lend them (`LoanPlace::lent_by`): a use may go by any one of these alone. -/
  lentBy : List Nat := []
  route : Option Route := none

/-- An `on_abort` guard in force (weir's `GuardFrame`): an abort path that crosses it runs its
block (`unwind`, `runGuard`) in its own lexical context (`LexMark`): the scopes, `with`s and
pending operands around it, by count, its level, what the code after it uses and its block's
locals; the guards outside it are those after it in `Ctx.guards`. -/
structure GuardFrame where
  level : Int
  consumed : List Nat
  touched : List Nat
  /-- The scope count at the guard: the scopes above it belong to the guarded expression, whose
  blocks have ended when an abort path runs the guard. -/
  depth : Nat := 0
  /-- Its block. -/
  body : Expr := .unit 0
  withs : Nat := 0
  pending : Nat := 0
  later : List String := []
  block : List Nat := []
  keepBlock : Bool := false
  /-- The guarded expression names a local the guard names (`sharesLocal`): each run says so
  (`markRun`, weir's `ran`). -/
  shares : Bool := false

/-- The fields of `*p` a function may write through `&mut` parameter `p` (`Footprint`): field
paths, each covering the paths it prefixes, or every one. -/
inductive Footprint
  | all
  | paths (ps : List (List String))
  deriving BEq, Inhabited

/-- `Footprint::NONE`: writes nothing. -/
def Footprint.none : Footprint := .paths []

/-- Adds the writes of `other`, each under field path `pre` (`add_under`); a path is cut to
its first 8 steps (`MAX_PATH`). -/
def Footprint.addUnder (self : Footprint) (pre : List String) (other : Footprint) : Footprint :=
  match self, other with
  | .all, _ => .all
  | .paths mine, .all => if pre.isEmpty then .all else .paths (uniq (mine ++ [pre]))
  | .paths mine, .paths ps => ps.foldl (fun acc q => match acc with
      | .all => .all
      | .paths m => if pre.isEmpty && q.isEmpty then .all else .paths (uniq (m ++ [(pre ++ q).take 8])))
      (.paths mine)

/-- An `&mut` parameter of the function being checked, by index and local, what it pointed to
at entry, and what the body writes through it (`ParamFoot`). -/
structure ParamFoot where
  index : Nat
  local_ : Nat
  referents : List Nat
  /-- `referents` and what the `&mut`s there pointed to at entry: storage a write through the
  parameter may land on. -/
  written : List Nat := []
  foot : Footprint := .none
  moves : Bool := false

structure ClauseCtx where
  shared : Bool
  /-- With-nesting level of the clause body; S edges below it leave the clause (R-Loan). -/
  base : Int
  kind : Kind
  withTy : CTy
  fields : List Param
  /-- The fields declared `mut`. -/
  mutFields : List String := []

/-- The uid of the own capability in the silent check of `finally`, which no code enters. -/
def noUid : Nat := 1000000000
def BELOW_OUTER : Int := -2

/-- The path step a loan does not know (`ANY`): the place lies somewhere below the path before
it (a borrow a call returned). No field has its spelling. -/
def ANY_STEP : String := ".."

/-- A place as the storage it lies in and its field path there (`Spot`). -/
abbrev Spot := List Nat × List String

/-- The loan one borrow expression takes (`src/check/loans.rs` `Loan`): the place it lends, as
the storage nodes it lies in and its field path there (`self.f`'s `f`; a prefix covers its
extensions), the loans the place was reached through, which this one refines, the part of
`base` behind the `&mut`s held at the place (`behindMut`), which loans meet but no write through
the borrow lands on directly (`frontierBy`), and the borrows the place lies below that lend one no
path names, each the loan its holder has and how much of `path` is that loan's (`Below`), and the
places of the `&mut`s its borrow went through (`past`: `w` of `&*w`), by which it meets an exclusive
loan of one of them in one value (`heldBeside`). -/
structure Loan where
  excl : Bool
  base : List Nat
  path : List String
  via : List Nat
  behind : List Nat := []
  below : List (Nat × Nat) := []
  past : List Spot := []
  deriving Inhabited

/-- The borrows a place below that of loan `l`, `ln`, lies below (`Loan::under`): `l`'s holder
among them where it lends a place no path names. -/
def Loan.under (ln : Loan) (l : Nat) : List (Nat × Nat) :=
  ln.below ++ if ln.path.getLast? == some ANY_STEP then [(l, ln.path.length)] else []

structure Ctx where
  locals : Array Local := #[]
  scopes : List (List (String × Binding)) := []
  level : Int := 0
  withs : List Int := []
  guards : List GuardFrame := []
  pending : List Nat := []
  clause : Option ClauseCtx := none
  selfFields : Option (List (String × Nat)) := none
  selfTy : Option CTy := none
  selfState : Option Nat := none
  selfDeps : Option Nat := none
  /-- The stand-ins below `*self` (`Ctx::self_stands`, `receiveSelf`): what the borrows its fields
  hold point to, at every depth, storage that outlives this code as `*self` does. -/
  selfStands : List Nat := []
  frame : Option Nat := none
  /-- In a clause or `finally`: what a `resume`'s value, the answer, borrows (`Ctx::answer`),
  storage outside the `with` typed by the answer type. -/
  answer : Option Nat := none
  /-- In a clause with an `&mut` parameter, its borrow parameters' referents in the perform
  site's frame (`clause_param_refs`), which `is_frame` counts as that frame. -/
  clauseRefs : List Nat := []
  instStates : List Nat := []
  ownCap : Option Nat := none
  resumeSite : Bool := false
  resumeEff : Eff := {}
  resumeTy : Option CTy := none
  /-- `self.f` fields a clause names: resuming from `finally` may re-enter it (W-Move). -/
  reentry : List String := []
  /-- In `finally`, the handler declares a `mut` field: entering the own capability's clauses
  may write `self` (R-ShapeStable clause 5). -/
  ownWrites : Bool := false
  /-- Names the code after the current point uses, within the code unit (liveness). -/
  later : List String := []
  /-- The locals of the innermost Core W block declared so far: a block's `let` chain shares
  one scope, so they are not holders of one another at its end (R-Escape). -/
  block : List Nat := []
  /-- The expression checked next continues the current block (`chkChain`). -/
  keepBlock : Bool := false
  /-- Per storage node, the `variant` node payload borrows into it depend on (`NodeFacts::variants`). -/
  variants : List (Nat × Nat) := []
  /-- Per `variant` node, its `replaced` generation (`NodeFacts::gens`). -/
  replaced : List (Nat × Nat) := []
  /-- The `shared` node (`NodeFacts::shared`). -/
  shared : Option Nat := none
  /-- Per `loan` node, the place it lends (`NodeFacts::loans`), in creation order. -/
  loans : List (Nat × Loan) := []

  /-- Per ended `loan` node, its dead generation (`NodeFacts::loan_gens`, keyed by the loan). -/
  loanGens : List (Nat × Nat) := []
  /-- Per instance a `with` in view made, by uid, what its clauses may store within
  (`Summary.within`, `noteInstance`). -/
  instWithin : List (Nat × List (Option (String × Nat))) := []
  /-- Per ended `loan` node, the line of the last end, latest first (`NodeFacts::loan_ends`): its
  reports' key (`Ctx.loanKey`). -/
  loanEnds : List (Nat × Nat) := []
  /-- In a function body, what its borrow parameters referred to at entry: storage that outlives
  the call (`Ctx::referents`). -/
  referents : List Nat := []
  /-- The loans of the `&mut p` and place operands of the calls, performs and `with`s still
  checking their operands (`two_phase_loans`, R-Loan clause 16): no shared borrow ends them
  (`sharedEndsExclusive`); the call activates them, and drops its own once it has taken them
  (`callOperands`, `opsChecked`, decision 7386). Only a program with `&mut` has any. -/
  twoPhase : List Nat := []
  /-- The `&mut` parameters of the function or clause being checked, by local, each with its
  referents (`ParamFoot`): what a store through one lands in outlives the unit. -/
  muts : List (Nat × List Nat) := []
  /-- The `Ty::Borrow(Mut)` parameters of the function being checked and what its body writes
  through each (`param_foots`, R-Footprint). -/
  foots : List ParamFoot := []
  /-- The expression being checked is a call's argument the call judges by its footprint
  (`CallArg::footed`: a variable or an `&mut`, whose loan the call activates). Only a call with an
  `&mut` argument, or in a unit with `&mut` parameters, marks its arguments. -/
  footed : Bool := false
  /-- The next `chkArgs` checks a call's, perform's or `with`'s operands, which mark their footed
  and reserved ones (`footed`, `reservedArg`). -/
  footing : Bool := false
  /-- Per call, perform or `with` checking its operands in a program with `&mut`, innermost first:
  whether its operands are only reserved (a perform's or `with`'s, `check_args`), not judged by a
  callee's footprint (a call's, `footed`). -/
  argLists : List Bool := []
  /-- The expression being checked is a place or `&mut` operand of a call, perform or `with` still
  checking its operands (`ArgUse::reserved`, `reserve_operands`): a place's copy of an `&mut` is
  reserved until the call activates it (`copyReborrow`), and an `&mut`'s loan, as the copy's, is
  two-phase meanwhile (`borrowR`, R-Loan clause 16). -/
  reservedArg : Bool := false
  /-- The `let`s of the function body's own block, when it has `&mut` parameters (`blockLets`):
  that block's end leaves their stores to the exit check (`out_params`). -/
  bodyLets : List (String × Nat) := []
  /-- `(holder, node)` pairs a block end reported (R-Escape, R-Store): the exit check skips them. -/
  escaped : List (Nat × Nat) := []
  /-- An `on_abort` guard's block is being checked (`guard_scope`). -/
  inGuard : Bool := false
  /-- While an abort's guards run (`unwind`): it lands at a `with` of this unit (`guard_lands`). -/
  guardLands : Bool := false
  /-- Why the abort paths leaving the unit (recorded at `OUTER` in `aborted` while `muts` is
  non-empty) are taken (`abort_why`). -/
  exitWhy : Fact := []
  /-- The type parameters a value of which this unit destroys, directly or by instantiating a
  callee that does (`destroyed_tparams`, R-TypeBound clause 9). -/
  destroyed : List String := []
  /-- The regions whose `alloc` is ambient here, by identity: one per enclosing `with o { … }`
  (`ctx.active`, R-Owner clause 3). -/
  active : List String := []
  /-- Per `with` instance (uid) of an effect whose ops name a region, the region its `_` was fixed
  to there (`sig.region`, R-Home). -/
  instRegions : List (Nat × String) := []
  /-- Per `with` instance node that binds a region, that region: the instance's `_`, which its
  owner field owns (`set_region` in `instance_cap`, R-Home clause 15), bound as an owner local
  binds its brand (R-Escape clause 5). -/
  regionNodes : List (Nat × String) := []
  /-- Per `with` checking its operands, innermost first, the region its owner field will own
  (`moving_home`, R-Home clause 15): what a value depends on through that region is not the owner
  moved into the field (`regionReach`). -/
  movingHome : List (Option String) := []
  /-- The region `new[c]` or `alloc_ref` places the struct literal it is checking in
  (`check_expr_in`'s `placed`), taken by that literal (R-Home clauses 9–11). -/
  placed : Option String := none

/-- Whose `Cont` or `Queue` value this is (R-Escape, Owners): a fresh empty one, one carrying the
state of the handler whose clause or `finally` this code is, or a foreign one, which crossed an
op, call or `with` boundary or was read through a borrow. `ownCont` is the clause's own
continuation itself, the `cont k` binder; a value read of it is an ordinary `own` (a copy is not
the own continuation), and a join keeps `ownCont` only where every path holds the binder. -/
inductive Owner
  | fresh | ownCont | own | foreign
  deriving Repr, BEq, DecidableEq

instance : Inhabited Owner := ⟨.foreign⟩

def Owner.join : Owner → Owner → Owner
  | .fresh, x | x, .fresh => x
  | .ownCont, .ownCont => .ownCont
  | .own, .own | .ownCont, .own | .own, .ownCont => .own
  | _, _ => .foreign

/-- The owner of a value read of a local: a read of the `cont k` binder is an owned copy. -/
def Owner.ofRead : Owner → Owner
  | .ownCont => .own
  | o => o

structure Flow where
  owned : Array Bool := #[]
  origins : Array (List Nat) := #[]
  /-- (holder, origin, line of the store that gave it). -/
  stores : List (Nat × Nat × Nat) := []
  dead : Bool := false
  /-- Per local holding continuations, its owner; a local not here is foreign (R-Escape). -/
  owners : List (Nat × Owner) := []
  /-- The locals a join left unowned that one of its paths still owned (`Flow::maybe`), kept for a
  field drop glue stores to again and for an owner released where its scope ends. -/
  maybe : List Nat := []
  /-- How each loan was reached from a local not written since (`Flow::routes`, `loanRoute`), and the
  value a pattern moved into a local, from what it took apart (`noteParts`). -/
  routes : List (Nat × Route) := []
  /-- The place whose value the `match` being checked takes apart, which each of its arms starts
  with (`noteScrut`). -/
  scrut : Option Place := none
  deriving Inhabited

def Flow.get (f : Flow) (i : Nat) : Bool := f.owned.getD i false
def Flow.orig (f : Flow) (i : Nat) : List Nat := f.origins.getD i []

def setAt {α} (a : Array α) (i : Nat) (v d : α) : Array α :=
  if i < a.size then a.set! i v else (a ++ Array.replicate (i - a.size) d).push v

def Flow.set (f : Flow) (i : Nat) (b : Bool) : Flow := { f with owned := setAt f.owned i b false }
def Flow.setOrig (f : Flow) (i : Nat) (o : List Nat) : Flow :=
  { f with origins := setAt f.origins i o [] }

/-- The join of two paths leaving the code unit (`join_aborted` at `OUTER`): what each holder
holds, and the stores that gave it, on either. -/
def Flow.joinExit (a b : Flow) : Flow :=
  let n := max a.origins.size b.origins.size
  { origins := (Array.range n).map fun i => uniq (a.orig i ++ b.orig i),
    stores := uniq (a.stores ++ b.stores) }

def Flow.owner (f : Flow) (i : Nat) : Owner := (f.owners.lookup i).getD .foreign
def Flow.setOwner (f : Flow) (i : Nat) (o : Owner) : Flow :=
  let rest := f.owners.filter (·.1 != i)
  { f with owners := if o == .foreign then rest else rest ++ [(i, o)] }

/-- Everything `os` reaches through current origins. Each node is expanded once, so the work
list never takes more items than `os` plus every origin list: that bounds the fuel. -/
def Flow.reach (f : Flow) (os : List Nat) : List Nat :=
  go (os.length + f.origins.foldl (fun n o => n + o.length) 0) os []
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, o :: work, seen =>
    if seen.contains o then go n work seen
    else go n (work ++ f.orig o) (seen ++ [o])

/-- Where `holder` came to borrow `origin`, directly or through what it borrows. -/
def Flow.storeSite (f : Flow) (holder origin : Nat) : Option Nat :=
  (f.reach [holder]).findSome? fun h =>
    (f.stores.find? fun (h', o, _) => h' == h && o == origin).map (·.2.2)


/-- A moved-from local `id` gets a new value: what borrowed the old one holds generation `g`, and no
route from it is known. -/
def renameOrigin (id g : Nat) (f : Flow) : Flow :=
  { f with
    origins := f.origins.map fun os => if os.contains id then uniq (os.filter (· != id) ++ [g]) else os
    routes := f.routes.filter (·.1 != id) }

/-- `renameOrigin`, except for the holders in `keep` (`rename_but`). -/
def renameOriginBut (id g : Nat) (keep : List Nat) (f : Flow) : Flow :=
  { f with origins := f.origins.mapIdx fun h os => if os.contains id && !keep.contains h then uniq (os.filter (· != id) ++ [g]) else os }

def Flow.recordStores (f : Flow) (holder : Nat) (os : List Nat) (line : Nat) (replace : Bool) :
    Flow :=
  let st := if replace then f.stores.filter (·.1 != holder) else f.stores
  let st := os.foldl (fun st o =>
    if st.any (fun (h, o', _) => h == holder && o' == o) then st else st ++ [(holder, o, line)]) st
  { f with stores := st }

/-- An owner type's brand, through borrows (`owner_brand`). -/
def CTy.ownerBrand : CTy → Option String
  | .owner b | .tracked b _ | .pool b _ => b
  | .ref t | .refMut t => t.ownerBrand
  | _ => none

/-- The region a local binds (`is_region_binder`): an owner local, its brand; a borrow of an
owner binds none. -/
def Local.binds (l : Local) : Option String :=
  match l.kind, l.ty with
  | .var, .owner b | .var, .tracked b _ | .var, .pool b _ => b
  | _, _ => none

/-- The region local `i` binds (`is_region_binder`): an owner local its brand, a `with` instance
node the region its owner field owns (`regionNodes`). -/
def Ctx.bindsAt (c : Ctx) (i : Nat) : Option String :=
  (c.locals.getD i default).binds.orElse fun _ => c.regionNodes.lookup i

/-- The binder of region `r` (`region_binder`): a move hands an identity only to a later local,
so the last local binding it; one whose scope ended is still found, unowned. -/
def binderIn (c : Ctx) (r : String) : Option Nat :=
  (List.range c.locals.size).reverse.find? fun i => c.bindsAt i == some r

/-- The regions a type names, but the ambient one a `Box[_]` is in, which no binder binds
(`regions`); a release list's `home` is its owner's own region. -/
def CTy.regions : CTy → List String
  | .rref r t | .rbox r t | .gen r t => r :: t.regions
  | .owner b => b.toList
  | .tracked b ts | .pool b ts => b.toList ++ ts.regions.filter (· != "home")
  | .cons t ts => t.regions ++ ts.regions
  | .hstruct _ r => [r]
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t => t.regions
  | _ => []

/-- The regions a value of the type depends on: an owner's own brand moves with it
(`held_regions`, R-Owner clause 1). -/
def CTy.heldRegions : CTy → List String
  | .owner _ => []
  | .tracked _ ts | .pool _ ts => ts.regions.filter (· != "home")
  | t => t.regions

/-- A field step's auto-dereference from a value of this type passes a `Ref` (`in_handle_target`'s
`handle`): the field lies in region storage. -/
def CTy.autoHandle : CTy → Bool
  | .rref .. => true
  | .ref t | .refMut t | .box t | .rbox _ t => t.autoHandle
  | _ => false

/-- The storage boundaries a field step's auto-dereference from a value of this type passes,
outermost first (`visit_cells`): a `Ref` target's region (`some r`), a borrow's referent (`none`);
a box is its holder's. -/
def CTy.autoCells : CTy → List (Option String)
  | .rref r t => some r :: t.autoCells
  | .ref t | .refMut t => none :: t.autoCells
  | .box t | .rbox _ t => t.autoCells
  | _ => []

/-- Whether a field step from a value of this type passes an `&` or a `Ref` target. -/
def CTy.autoShared : CTy → Bool
  | .rref .. | .ref _ => true
  | .refMut t | .box t | .rbox _ t => t.autoShared
  | _ => false

/-- A pointer to other storage (`points_away`): a borrow, a `Ref` or a `Gen` handle. -/
def CTy.pointsAway : CTy → Bool
  | .ref _ | .refMut _ | .rref .. | .gen .. => true
  | _ => false

/-- Whether storage reached through the pointers of this type, from a path already behind an `&T`
(`acc`), is frozen (`pure_place`'s `shared`): an `&` freezes, a `Ref` read out is a copy whose
target is not (decision 124). -/
def sharedHopR (acc : Bool) : CTy → Bool
  | .ref t => sharedHopR true t
  | .refMut t | .box t | .rbox _ t => sharedHopR acc t
  | .rref _ t => sharedHopR false t
  | _ => acc

/-! ## Place loans (R-Loan, *Exclusivity*; `src/check/loans.rs`)

A borrow expression (`&p`, `&mut p`, and a by-borrow `match` scrutinee) takes a loan of its
place, a node the borrow's value holds. Exclusivity holds both ways (R-Loan clause 14, decisions
7180-7199): an `&mut`, `match &mut p` or a write `p = v` ends every loan of an overlapping place but
those they are taken or made through, and a shared loan ends every live exclusive one of an
overlapping place it is not reached through (`sharedEndsExclusive`), by renaming it to its dead
generation; a use of a value holding an `&mut` ends the reborrows taken through it
(`movedEndsReborrows`). A later use of what holds a dead generation is R-Loan, reported once per
ended loan (`loanOnce`, decision 7207). Kernel W has no closures, loops or element ranges, so
`loans.rs`'s loop, element and closure loans never arise. -/

/-- The loan `o` is the dead generation of (`ended_loan`). -/
def Ctx.endedLoan (c : Ctx) (o : Nat) : Option Nat := (c.loanGens.find? (·.2 == o)).map (·.1)

/-- `o` is a loan, a loan's dead generation or the borrow a parameter is (`LKind.lent`): no
storage (`loan_marker`). -/
def Ctx.loanMarker (c : Ctx) (o : Nat) : Bool :=
  (c.locals.getD o default).kind == .loan || (c.locals.getD o default).kind == .lent ||
    (c.endedLoan o).isSome

/-- The key of a report of a use of dead generation `o` (`report_ended_loan`'s `(loan.span, at)`
and its `LoanReport`): its loan, where that was taken and where it last ended (`loanEnds`), and its
place. -/
def Ctx.loanKey (c : Ctx) (o : Nat) : Option LoanKey :=
  (c.endedLoan o).map fun l =>
    let ln := (c.loans.lookup l).getD default
    let n := c.loanEnds.length
    { loan := l, line := (c.locals.getD l default).decl, endLine := (c.loanEnds.lookup l).getD 0,
      base := ln.base, path := ln.path, ends := n, gen := o,
      endAt := n - 1 - ((c.loanEnds.findIdx? (·.1 == l)).getD 0),
      fresh := (c.loanEnds.filter (·.1 == l)).length == 1 }

/-- The ended loan a use of what reaches `r` reports (`lost_loan`): its first dead generation, by
node, as weir's ordered set has it. -/
def Ctx.lostLoan (c : Ctx) (r : List Nat) : Option Nat :=
  (r.filter fun x => (c.endedLoan x).isSome).min?

/-- Whether node `x` is storage an `&mut` the unit received may point to (`received_mut`, R-Loan
clause 11): a stand-in not typed `&`. No loan here lends it, yet a write through that `&mut` lands
there. -/
def Ctx.receivedMut (c : Ctx) (x : Nat) : Bool :=
  let l := c.locals.getD x default
  l.kind == .referent && !(match l.ty with | .ref _ => true | _ => false)

/-- The loans a write reached through `through` goes through, which it never ends: the exclusive
ones (`gone_through`, decision 7194). No write goes through a shared loan, which freezes what it
lends (W-Type clause 15). Every write's keep set starts here. -/
def goneThrough (c : Ctx) (through : List Nat) : List Nat :=
  through.filter fun x => ((c.loans.lookup x).map (·.excl)).getD false

/-- The storage only the shared loans among `loans` lend, and none of their exclusive ones
(`frozen_storage`, decision 7194): frozen while those live, so no write through a value holding
them lands there; never storage an `&mut` the unit received may point to (`receivedMut`,
decision 7199). -/
def frozenStorage (c : Ctx) (loans : List Nat) : List Nat :=
  let lent (excl : Bool) : List Nat := loans.flatMap fun x => match c.loans.lookup x with
    | some ln => if ln.excl == excl then ln.base else []
    | none => []
  let ex := lent true
  uniq ((lent false).filter fun x => !ex.contains x && !c.receivedMut x)

/-- The local `x` names (`var_local`). -/
def Ctx.localOf (c : Ctx) (x : String) : Option Nat :=
  match c.scopes.findSome? fun s => (s.reverse.find? (·.1 == x)).map (·.2) with
  | some (Binding.loc id) => some id
  | _ => none

/-- A place's type (`pure_place`'s), where it is a typed place. A field step auto-dereferences
the borrows its base holds; drop glue's `self` is the struct it destroys, and `self.f` a field of
it (decision 7352). -/
def Ctx.placeTyOf (c : Ctx) (p : Program) : Place → Option CTy
  | .var x =>
    if x == "self" then c.selfTy else (c.localOf x).map fun id => (c.locals.getD id default).ty
  | .selfField f =>
    match c.selfTy with
    | some t => fieldIn p "_" t f
    | none => c.clause.bind fun cl => (cl.fields.find? (·.name == f)).map (CTy.of ·.ty)
  | .deref r =>
    match c.placeTyOf p r with
    | some (.ref u) | some (.refMut u) | some (.box u) | some (.rbox _ u) | some (.rref _ u) => some u
    | _ => none
  | .field r f => (c.placeTyOf p r).bind fun t => fieldIn p "_" t f
  | .gen _ r =>
    match c.placeTyOf p r with
    | some (.gen _ u) => some u
    | _ => none

/-- R-SharedState clause 8 (`cell_field`): the `mut` field of the clause's state whose storage
`q` lies in, reached from `self` through fields and `Box` dereferences only: past a borrow or a
handle (`CTy.pointsAway`) it is other storage. -/
def cellField (p : Program) (c : Ctx) : Place → Option String
  | .selfField f => c.clause.bind fun cl =>
    if cl.fields.any (·.name == f) && cl.mutFields.contains f then some f else none
  | .field r _ =>
    match c.placeTyOf p r with
    | some t => if (unboxTy t).pointsAway then none else cellField p c r
    | none => none
  | .deref r =>
    match c.placeTyOf p r with
    | some (.box _) | some (.rbox ..) => cellField p c r
    | _ => none
  | _ => none

/-- The storage of a path of `self` (`place_storage`): the handler's state and what its fields
borrow. -/
def Ctx.selfStorage (c : Ctx) : List Nat := c.selfState.toList ++ c.selfDeps.toList

/-- The place `self` denotes for loans (`loan_place`): the handler's state, what its fields
borrow (`*self`) being a place of its own (decision 1460); without a state node, its storage. -/
def Ctx.selfPlace (c : Ctx) : List Nat := match c.selfState with
  | some s => [s]
  | none => c.selfStorage

/-- The type of the storage node `x` stands for, as what a borrow may point into or be stored in
(`stood_ty`): a local's or a field's own, or a stand-in's, the pointee of the borrow position it is
typed by (`receiveUnder`); `none` for a by-value parameter's referent, which stands for what several
positions point to, and for a `resume` value's, which stands for all it reaches. -/
def Ctx.stoodTy (c : Ctx) (x : Nat) : Option CTy :=
  let l := c.locals.getD x default
  match l.kind, l.ty with
  | .var, t | .selfField, t => some t
  | .referent, .ref t | .referent, .refMut t => if c.answer == some x then none else some t
  | _, _ => none

/-- Whether storage of type `held` may come to hold a borrow of node `o`, by the type of the
storage `o` stands for (`may_hold`, `Ctx.stoodTy`, `borrowsInto`); where either has none, it may. A
loan is held where a borrow of its base, or of what lies behind the `&mut`s there (`Loan.behind`),
can be (decision 15420), and a variant node where one of the storage it is of can. A stand-in is
held with any below it: a unit's exits read what came from a parameter off its referent. -/
def mayHold (p : Program) (c : Ctx) (f : Flow) (held : Option CTy) (o : Nat) : Bool :=
  match held with
  | none => true
  | some ht =>
    let into (x : Nat) : Bool := match c.stoodTy x with
      | some xt => borrowsInto p ht xt
      | none => true
    match c.loans.lookup o with
    | some ln => ln.base.any into || ln.behind.any into
    | none =>
      let stands (x : Nat) : Bool := (c.locals.getD x default).kind == .referent
      let x := ((c.variants.find? (·.2 == o)).map (·.1)).getD o
      into x || stands x && (f.reach [x]).any fun y => stands y && into y

/-- The storage that outlives handler code, which `self` and what its fields borrow may come to
borrow (`outer_storage`, R-Store clause 6): what `*self` reaches, the instances and states at
`OUTER` (Δ_inst's, `finally`'s own, drop glue's capability parameters), a loan or a shape; never
a local, the perform site's frame or `self` itself. -/
def outerStorage (c : Ctx) (f : Flow) (o : Nat) : Bool :=
  let l := c.locals.getD o default
  (f.reach c.selfDeps.toList).contains o || c.referents.contains o || c.instStates.contains o
    || ((l.kind == .inst || l.kind == .state) && l.level == OUTER) || c.loanMarker o
    || l.kind == .variant || l.kind == .replaced || l.kind == .shared

/-- Whether a clause may store a borrow through a parameter of type `t` (`writes_through`):
through an `&mut` it reaches, but not an `&mut T` whose `T` holds no borrow. -/
def writesThrough (p : Program) : CTy → Bool
  | .refMut t => carriesBorrow p t
  | t => hasMutBorrow p t

/-- A field or payload `&mut` whose pointee can hold a borrow (`lendsPosition` of a field). -/
def lendsField (p : Program) : Ty → Bool
  | .refMut t => carriesBorrow p (CTy.of t)
  | _ => false

mutual
/-- Whether a value of `t` handed out lends storage a borrow may be stored into
(`lends_position`, R-Store clause 14): an `&mut` whose pointee can hold a borrow, reached on no
shared path, through boxes, handles and fields; past an `&` only a handle's payload is written
(`lendsFrozen`). The fragment has no `Mutex`. -/
def lendsPosition (p : Program) : CTy → Bool
  | .refMut t => carriesBorrow p t || lendsPosition p t
  | .ref t => lendsFrozen p t
  | .struct n | .hstruct n _ => heldAny p (lendsField p) (.struct n)
  | .enum n => enumAny p (lendsField p) n
  | .box t | .rbox _ t | .rref _ t | .gen _ t => lendsPosition p t
  | _ => false
/-- `lendsPosition` past a shared borrow (`holder_positions`' frozen walk). -/
def lendsFrozen (p : Program) : CTy → Bool
  | .rref _ t | .gen _ t => lendsPosition p t
  | .ref t | .refMut t | .box t | .rbox _ t => lendsFrozen p t
  | _ => false
end

/-- Per op of capability `ci`'s effect, each type it hands out that lends storage
(`op_handouts`, `lendsPosition`; R-Store clauses 14, 15): its result and the pointee of each
`&mut` parameter. No fragment effect has type parameters, so every type shows what it lends. -/
def opHandouts (p : Program) (ci : CapInfo) : List (OpDecl × CTy) :=
  ((effectDecl p ci.sig.effect).map (·.ops)).getD [] |>.flatMap fun od =>
    let outs := od.params.filterMap fun q => match CTy.of q.ty with
      | .refMut t => some t
      | _ => none
    ((CTy.of od.ret :: outs).filter (lendsPosition p)).map (od, ·)

/-- Whether capability state `s` stands for holder positions (`state_holds`): its capability
has one (`opHandouts`). A state no capability in scope names is any capability's. -/
def stateHolds (p : Program) (c : Ctx) (s : Nat) : Bool :=
  let caps := c.scopes.flatMap fun sc => sc.filterMap fun (_, b) => match b with
    | .cap ci => some ci
    | _ => none
  match caps.find? (·.state == some s) with
  | none => true
  | some ci => !(opHandouts p ci).isEmpty

/-- Whether node `x` is a holder position of this unit's seam (`seam_position`, R-Store clauses
6, 14): storage outside the unit that keeps what is stored there to every exit. A received
value's stand-in, `self` or `*self`, or the state of a capability this code was handed (a
capability parameter's, a Δ_inst one's in handler code), which stands for that capability's
positions (clause 15). -/
def seamPosition (c : Ctx) (x : Nat) : Bool :=
  let l := c.locals.getD x default
  l.kind == .referent || c.selfStorage.contains x ||
    l.kind == .state && (l.level == OUTER || c.instStates.contains x)

/-- Storage nodes a store may land in, each with the type of the place stored into there, `none`
where no type says it (`Landed`). -/
abbrev Landed := List (Nat × Option CTy)


/-- What the code stored into a position of its seam (`seamPosition`), storage that outlives it,
is held after it returns whatever its own code uses later (`borrowers`): per such holder not live
here (`lv`), what its stores reach. -/
def keptReach (c : Ctx) (f : Flow) (lv : List Nat) : List (List Nat) :=
  (keptHolders c f lv).map fun h => f.reach (f.stores.filterMap fun (h', o, _) => if h' == h then some o else none)
where
  keptHolders (c : Ctx) (f : Flow) (lv : List Nat) : List Nat :=
    uniq (f.stores.filterMap fun (h, _, _) =>
      if seamPosition c h && !lv.contains h then some h else none)

/-- `keptReach` with whether each holder is exclusive there (`Borrower::excl`): its storage, a
referent typed by its pointee, reaches an `&mut`. -/
def keptBorrowers (p : Program) (c : Ctx) (f : Flow) (lv : List Nat) : List (Bool × List Nat) :=
  (keptReach.keptHolders c f lv).map fun h =>
    let t := match (c.locals.getD h default).ty with
      | .ref u | .refMut u => u
      | u => u
    (hasMutBorrow p t, f.reach (f.stores.filterMap fun (h', o, _) => if h' == h then some o else none))

/-- What the storage a borrow holding `os` points to holds borrows of (`contents`). -/
def loanContents (c : Ctx) (f : Flow) (os : List Nat) : List Nat :=
  uniq ((os.filter (!c.loanMarker ·)).flatMap fun y => f.reach (f.orig y))

/-- Of a borrow holding `os`, those of a value of a type parameter read out of what it points to
(`past_borrow`): all but the marks of the borrow itself (`LKind.lent`), unless storage it reaches
that may hold such a value (`holdsParam`) came to hold one. -/
def pastBorrow (p : Program) (c : Ctx) (f : Flow) (os : List Nat) : List Nat :=
  let mark (x : Nat) : Bool := (c.locals.getD x default).kind == .lent
  if !os.any mark then os
  else
    let held := ((f.reach (os.filter (!mark ·))).filter fun x =>
      !mark x && !c.loanMarker x && (c.stoodTy x).all (holdsParam p)).flatMap f.orig
    os.filter fun x => !mark x || held.contains x

/-- `p` up to its first unknown step (`known`). -/
def knownPath (p : List String) : List String := p.takeWhile (· != ANY_STEP)

/-- Whether an `&mut` of type `borrow` may point into what lies at `path` in storage of type `t`
(`may_write_at`): past a step no loan knows, into what the steps after it name in any of its
parts. -/
def mayWriteAt (p : Program) (borrow t : CTy) (path : List String) : Bool :=
  let past := (path.reverse.takeWhile (· != ANY_STEP)).reverse
  let inPart (known : CTy) : Bool := (partsIn p known).all fun parts =>
    let named := parts.filterMap (tyAtPath p · past)
    named.isEmpty || named.any (mayWriteInto p borrow)
  (tyAtPath p t (knownPath path)).all fun known =>
    mayWriteInto p borrow known &&
      (past.isEmpty || past.length == path.length || inPart known)

/-- Whether a write through a value of type `wt` (none: no type says) lands on node `x`
(`frontier`): a node one type says (`stoodTy`) only if `may_write_into` admits it. -/
def writePoints (p : Program) (c : Ctx) (wt : Option CTy) (x : Nat) : Bool :=
  match wt, c.stoodTy x with
  | some t, some s => mayWriteInto p t s
  | some t, none => hasMutBorrow p t
  | none, _ => true

/-- What a value holding `os` may point at directly, its frontier, kept apart from what it reaches
(`frontier`, decision 1141): not what a live shared loan held behind an origin lends whole, but
for storage an `&mut` the unit received points to (`Ctx.receivedMut`, decision 16737), nor a
loan held behind an origin, nor a handler instance. Of the rest, what a write through the type
`wt` stored or written through may land on (`writePoints`, any with none): its own loans' places,
what lies behind no place of theirs, and beside those what a borrow of the type points at itself
(`borrowed`), as two storages may each hold the other (R-Store clause 9). A capability's state
with a holder position (`stateHolds`) is never cut as lying under an own loan's place: an op
result may point into it directly beside a borrow parameter's place the same perform made reach it
(R-Store clause 15). A borrow just taken or copied (`fresh`) points where its own loan says, and
what else it depends on lies below that; what storage holds grew by weak stores, so no order says
which of two it points at. An `&` code writes through (`cell`) may point where shared loans lend. -/
def frontierBy (p : Program) (wt : Option CTy) (c : Ctx) (f : Flow) (os : List Nat)
    (fresh cell : Bool := false) : List Nat :=
  let behind := uniq (os.flatMap fun y => f.reach (f.orig y))
  -- A shared loan taken only through shared loans, of a whole place.
  let frozen (l : Nat) : Bool :=
    go (c.loans.length * c.loans.length + 2) [l] [] &&
      ((c.loans.lookup l).map (·.path.isEmpty)).getD false
  let lent := ((behind.filter frozen).flatMap fun l =>
    ((c.loans.lookup l).map (·.base)).getD []).filter (!c.receivedMut ·)
  let own := (os.filter (!behind.contains ·)).flatMap fun l =>
    ((c.loans.lookup l).map fun ln => ln.base.filter (!ln.behind.contains ·)).getD []
  let under := (own.filter (writePoints p c wt)).flatMap fun b => f.reach (f.orig b)
  let lentState (x : Nat) : Bool := (c.locals.getD x default).kind == .state && stateHolds p c x
  let borrowed (x : Nat) : Bool := match wt, c.stoodTy x with
    | some t, some s => (borrowPositions p t).any fun
      | .ref u => pointsInSight p u s && mayWriteInto p (.ref u) s
      | .refMut u => pointsInSight p u s && mayWriteInto p (.refMut u) s
      | _ => false
    | _, _ => false
  os.filter fun x => (cell || !lent.contains x) && !(behind.contains x && c.loanMarker x)
    && (c.locals.getD x default).kind != .inst && writePoints p c wt x
    && (own.contains x || !under.contains x || lentState x || !fresh && borrowed x)
where
  go : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _, [], _ => true
  | n + 1, v :: work, seen =>
    match c.loans.lookup v with
    | some ln => if ln.excl then false
      else go n (work ++ ln.via.filter (!seen.contains ·)) (seen ++ ln.via)
    | none => false

/-- `frontierBy` with no type to judge by. -/
def frontier (p : Program) (c : Ctx) (f : Flow) (os : List Nat) : List Nat :=
  frontierBy p none c f os

/-- Whether a write through storage node `x` may reach past it, through an `&mut` it holds
(`holds_mut`): by its type, a stand-in's the one it stands for, but handler storage has no type of
its own (`selfStorage`): `self`
holds its fields, glue's `self` is the struct it destroys (a field that is itself an `&mut` points
at `*self`, hole 7690), and `*self` holds an `&mut` where a stand-in below it is one
(`receiveSelf`). Without an `&mut` in the program no type reaches one (`holdsMut_free`). -/
def holdsMut (p : Program) (c : Ctx) (f : Flow) (x : Nat) : Bool :=
  let pointed (n : Nat) : Bool := hasMutBorrow p (c.locals.getD n default).ty
  let typed (n : Nat) : Bool := if usesMut p then
      match (c.locals.getD n default).kind, c.stoodTy n with
      | .referent, some t => hasMutBorrow p t
      | _, _ => pointed n
    else pointed n
  if usesMut p && c.selfState == some x then
    match c.selfTy, c.clause with
    | some t, _ => hasMutBorrow p t
    | none, some cl => cl.fields.any fun fp => hasMutBorrow p (CTy.of fp.ty)
    | none, none => false
  else typed x || (usesMut p && c.selfDeps == some x && (f.orig x).any pointed)

theorem holdsMut_free {p : Program} (h : usesMut p = false) (c : Ctx) (f : Flow) (x : Nat) :
    holdsMut p c f x = hasMutBorrow p (c.locals.getD x default).ty := by
  simp [holdsMut, h]

/-- What storage node `x` holds, which a write through it reaches (`held_in`, `mutReach`): its
origins, and of the handler's state, which in a clause or `finally` holds none of what its fields
borrow but the loan of it (decision 1460), `*self`, what they borrow. Without an `&mut` in the
program, its origins (`heldIn_free`). -/
def heldIn (p : Program) (c : Ctx) (f : Flow) (x : Nat) : List Nat :=
  match usesMut p, c.selfState == some x, c.selfDeps with
  | true, true, some d => if (f.orig x).contains d then f.orig x else f.orig x ++ [d]
  | _, _, _ => f.orig x

theorem heldIn_free {p : Program} (h : usesMut p = false) (c : Ctx) (f : Flow) (x : Nat) :
    heldIn p c f x = f.orig x := by
  simp [heldIn, h]

/-- `seen` and the storage behind the `&mut`s its nodes hold, followed on through the `&mut`s that
storage holds (`mut_reach`, `holdsMut`): each holder's frontier (R-Store clause 9) of what it holds
(`heldIn`, but itself: a node depending on itself holds no storage through that mark, R-Escape
clause 4), judged by the holder's storage type. The one walk of where a write through an `&mut`
lands (R-Loan clause 15): a call's `behindMut` and code handed a value (`valueWrites`). -/
def mutReach (p : Program) (c : Ctx) (f : Flow) (seen : List Nat) : List Nat :=
  go (2 * c.locals.size + 2) (seen.filter (holdsMut p c f)) seen
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, o :: work, seen =>
    let xs :=
      frontierBy p (c.stoodTy o) c f ((heldIn p c f o).filter (· != o))
    let new := uniq (xs.filter (!seen.contains ·))
    go n (work ++ new.filter (holdsMut p c f)) (seen ++ new)

/-- What capability state `s` holds (`held_by_state`): a known instance's, where it has a holder
position (`stateHolds`), what its fields borrow. -/
def heldByState (p : Program) (c : Ctx) (f : Flow) (s : Nat) : List Nat :=
  let lends := stateHolds p c s
  uniq ((f.orig s).flatMap fun x =>
    if lends && (c.locals.getD x default).kind == .inst then f.orig x else [x])

/-- The storage an op of the capability of state `s` may lend besides it (`lent_by_state`): what
the state holds points to, and on through the `&mut`s there. -/
def lentByState (p : Program) (c : Ctx) (f : Flow) (s : Nat) : List Nat :=
  (mutReach p c f (uniq (frontier p c f (heldByState p c f s)))).filter (!c.loanMarker ·)

/-- Where a value of type `t` holding `held` is written through, one dereference (`written_past`):
at each of its `&mut`s, or an `&` to storage code may write through it (`plainThroughShared`), the
storage that borrow may point to directly, with the type it points at. An opaque part (a type
parameter's value, `opaqueIn`) may be any borrow to code that knows it: all it reaches. -/
def writtenPast (p : Program) (c : Ctx) (f : Flow) (t : CTy) (held : List Nat) : Landed :=
  let hidden : Landed := if carriesBorrow p t && opaqueIn p t then
      ((f.reach held).filter (!c.loanMarker ·)).map (·, none)
    else []
  let at_ (u : CTy) (cell : Bool) : Landed :=
    ((frontierBy p (some (.refMut u)) c f held false cell).filter (!c.loanMarker ·)).map
      (·, some u)
  uniq (hidden ++ (borrowPositions p t).flatMap fun b => match b with
    | .refMut u => at_ u false
    | .ref u => if plainThroughShared p u then [] else at_ u true
    | _ => [])

/-- `landed` and where a callee handed it may store past it (`store_reach`), one dereference at a
time by the types of the places there (`writtenPast`): the holder positions below (R-Store clause
14), never past a shared borrow, whose referent is frozen (W-Type clause 15), but one to storage
written through it. Past storage no type says, all it reaches; past a capability's state, what its
ops may lend (`lentByState`). The fuel bounds the pairs of a node and a type below the landed
places' or a local's. -/
def storeReach (p : Program) (c : Ctx) (f : Flow) (landed : Landed) : Landed :=
  let types := ((declParts p).map tySize).sum
    + (c.locals.toList.map (·.ty.size)).sum
    + (landed.map fun (_, t) => (t.map CTy.size).getD 0).sum + 1
  go ((c.locals.size + 1) * types + landed.length) (uniq landed) (uniq landed)
where
  go : Nat → Landed → Landed → Landed
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, (x, ty) :: work, seen =>
    let state := (c.locals.getD x default).kind == .state
    let held := if state then heldByState p c f x else heldIn p c f x
    let xs := match ty.orElse fun _ => c.stoodTy x with
      | some t => writtenPast p c f t held
      | none => (if state then lentByState p c f x else f.reach held).map (·, none)
    let new := uniq (xs.filter (!seen.contains ·))
    go n (work ++ new) (seen ++ new)

/-- Where a store of type `ty` at the end of a walk, `lp`, lands (`landing`): the storage it ends
in. A capability's state it ends in stands for what the capability's ops lend, so for what an
instance's fields borrow (R-Store clause 15), at steps no one names. -/
def landing (p : Program) (c : Ctx) (f : Flow) (lp : LoanPlace) (ty : CTy) : Landed :=
  let lent := lp.base.flatMap fun x =>
    if (c.locals.getD x default).kind == .state then
      (lentByState p c f x).filter fun y => (c.stoodTy y).all (mayWriteInto p (.refMut ty))
    else []
  (uniq (lp.base ++ lent)).map (·, some ty)

/-- What a value of type `t` holding `os` may write when the code it is handed to runs
(`value_writes`, at atoms and places): what an `&mut` reaches, through `&mut`s only. A write
lands on a frontier judged by the type written through (a handler instance given an `&mut` has
type `&mut ()`, which describes nothing), and past it on `mutReach`. A value holding an `&mut`
beside a shared borrow writes nothing that only the borrow lends, but through a cell there. -/
def valueWrites (p : Program) (c : Ctx) (f : Flow) (t : CTy) (os : List Nat) : List Nat :=
  let seen :=
    let borrow := match t with
      | .ref _ | .refMut _ => t != .refMut .unit
      | _ => false
    if borrow && hasMutBorrow p t then frontierBy p (some t) c f os true
    else if t == .refMut .unit || hasMutBorrow p t then
      -- Storage only its shared loans lend (`frozen_storage`) it writes only through a cell there.
      let below := loanContents c f os
      let frozen := frozenStorage c (os.filter (!below.contains ·))
      (frontierBy p (if t == .refMut .unit then none else some t) c f os).filter fun x =>
        !frozen.contains x || (c.stoodTy x).all fun u => hasMutBorrow p (.ref u)
    else match t with
      | .ref _ => []
      | _ => (f.reach os).filter (holdsMut p c f)
  mutReach p c f seen

/-- What instance node `h` may write when its code runs (`held_writes`): a Δ_inst instance, whose
node in handler-local code is `*self`, writes nothing that code received (R-Loan clause 27). -/
def heldWrites (p : Program) (c : Ctx) (f : Flow) (h : Nat) : List Nat :=
  if c.clause.isSome && c.selfDeps == some h then []
  else valueWrites p c f (c.locals.getD h default).ty (f.orig h)

/-- What code writing below a place in storage `base` may write past it (`behind_mut`): the
storage the `&mut`s held there point to (`mutReach`); never `base` itself, a loan or a frame. -/
def behindMut (p : Program) (c : Ctx) (f : Flow) (base : List Nat) : List Nat :=
  (mutReach p c f (uniq base)).filter fun x =>
    !base.contains x && !c.loanMarker x && (c.locals.getD x default).kind != .frame

/-- The storage a borrow holding `os` points to directly (`direct_storage`): its frontier's
storage. -/
def directStorage (p : Program) (c : Ctx) (f : Flow) (os : List Nat) : List Nat :=
  (frontier p c f os).filter (!c.loanMarker ·)

/-- The loans a value holding `os`, read out of storage `src`, holds itself (`own_loans`,
`loans_held_in`): those not held in what it points to. What `src` holds is the value's own,
though it depends on itself (R-Escape clause 4). -/
def ownLoans (c : Ctx) (f : Flow) (os : List Nat) (src : List Nat := []) : List Nat :=
  let below := if os.any src.contains then
      go (os.length + f.origins.foldl (fun n o => n + o.length) 0)
        (os.filter fun y => !src.contains y && !c.loanMarker y) []
    else loanContents c f os
  uniq (os.filter fun x => !below.contains x && (c.loans.lookup x).isSome)
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, out => out
  | _, [], out => out
  | n + 1, y :: work, out =>
    let new := uniq ((f.orig y).filter fun x =>
      !(os.contains x && src.contains x) && !out.contains x)
    go n (work ++ new) (out ++ new)

/-- The one loan of `own` no other of them is taken through, if one is and its place is known
(`direct_loan`). -/
def directLoan (c : Ctx) (own : List Nat) : Option Nat :=
  let refined := own.flatMap fun l => ((c.loans.lookup l).map (·.via)).getD []
  match own.filter (!refined.contains ·) with
  | [l] => if ((c.loans.lookup l).map (·.base.isEmpty)).getD true then none else some l
  | _ => none

/-- The loans those of `own` were taken through, at every depth (`gone_past`). Each loan is walked
once. -/
def gonePast (c : Ctx) (own : List Nat) : List Nat :=
  go (own.length + c.loans.length + 1) own []
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, out => out
  | _, [], out => out
  | n + 1, l :: work, out =>
    match c.loans.lookup l with
    | none => go n work out
    | some ln =>
      let new := uniq (ln.via.filter (!out.contains ·))
      go n (work ++ new) (out ++ new)

/-- Those of `own` no other was taken through, at any depth (`outermost`). Two taken through each
other, as a loop's passes took them, both stay: either may be the last. -/
def outermost (c : Ctx) (own : List Nat) : List Nat :=
  let gone := gonePast c own
  let own := own.filter fun l => !gone.contains l || (gonePast c [l]).contains l
  own.filter fun l => !gone.contains l ||
    !own.any fun o => !(gonePast c [l]).contains o && (gonePast c [o]).contains l

/-- Whether an `&mut` `t` may point at the place loan `l` lends, by the type of that place
(`lies_in`): where no type is known, it may. -/
def liesIn (p : Program) (c : Ctx) (l : Nat) (t : Option CTy) : Bool :=
  let ln := (c.loans.lookup l).getD default
  let places := ln.base.filter (!ln.behind.contains ·)
  places.isEmpty || places.any fun x => match t, c.stoodTy x with
    | some t, some s => mayWriteAt p t s ln.path
    | _, _ => true

/-- The loans a pointer of type `t`, an `&mut`, that holds `loan` may be lent by where `loan` lends
one of several places (`lending`, `LoanPlace.lentBy`): those it was taken through whose place it
may point at. -/
def lending (p : Program) (c : Ctx) (loan : Loan) (t : Option CTy) : List Nat :=
  if t.isNone || !loan.path.contains ANY_STEP then [] else
  loan.via.filter fun l => ((c.loans.lookup l).map (·.excl)).getD false && liesIn p c l t

/-- Where a borrow of type `ty` holding `os`, read out of storage `src`, points (`target_of`), one
dereference of R-Store clause 9's walk: its loan's place when it holds one not refined by another
it holds and may point besides at no storage no loan lends (an `&mut` parameter's referent or a
clause's frame, which a parameter reassigned on one path only still points to), else all the
storage its loans lend and that storage, whole, below an unknown step when it holds loans; with no
loan, the storage it points to directly by the pointee's type (`frontierBy`). `through` gains
its loans and the exclusive ones those were taken through (`gonePast`). Of an `&mut` only the
exclusive loans lend where it points (decision 7205): a holder `S { m: &mut p.x, a: &p.y }`'s `m`
points at `p.x` alone; and one none of whose places its type admits is a sibling's, or one the
borrow was read from, which names no place (decision 15303). Nor is a parameter's referent the loan
was taken past, all it lends lying behind it, a place an `&mut` of a part's type points to beside
it (`passed`, decision 16246). A loan held below is its own as well
where its type may point there: a callee may have stored either in either. -/
def targetOf (p : Program) (c : Ctx) (f : Flow) (os : List Nat) (ty : Option CTy)
    (src through : List Nat) : LoanPlace :=
  let itself := ownLoans c f os src
  let isExcl (x : Nat) : Bool := ((c.loans.lookup x).map (·.excl)).getD false
  let through := uniq (through ++ itself ++ (gonePast c itself).filter isExcl)
  let (mutable, wt) : Bool × Option CTy := match ty with
    | some (.refMut u) => (true, some (.refMut u))
    | some (.ref u) => (false, some (.refMut u))
    | _ => (false, none)
  let liesIn := liesIn p c
  let own := (uniq os).filter fun l => match c.loans.lookup l with
    | none => false
    | some ln => (!mutable || ln.excl) &&
      if itself.contains l then liesIn l (if mutable then wt else none)
      else !src.isEmpty && wt.isSome && !ln.base.isEmpty && liesIn l wt
  let gone := gonePast c own
  let own := own.filter (!gone.contains ·)
  let through := uniq (through ++ own ++ (gonePast c own).filter isExcl)
  let loanless (x : Nat) : Bool := match (c.locals.getD x default).kind with
    | .referent | .frame | .state => true
    | _ => false
  let shape (x : Nat) : Bool := match (c.locals.getD x default).kind with
    | .variant | .replaced | .shared => true
    | _ => false
  let storage := (frontierBy p wt c f os src.isEmpty).filter fun x => !c.loanMarker x && !shape x
  let storage := if own.isEmpty then storage else uniq (storage.filter loanless ++
    own.flatMap fun l => ((c.loans.lookup l).map (·.base)).getD [])
  match directLoan c own with
  | some l =>
    let loan := (c.loans.lookup l).getD default
    let passed (x : Nat) : Bool :=
      (match ty, c.stoodTy x with
        | some (.refMut u), some s => !u.maySame s
        | _, _ => false) &&
      (c.locals.getD x default).kind == .referent &&
      (let behind := f.reach (f.orig x); loan.base.all behind.contains)
    if storage.all (fun x => loan.base.contains x || passed x) then
      let lentBy := lending p c loan (if mutable then wt else none)
      -- A value holding a loan of what holds `l`, not `l` itself, points some unknown steps below
      -- `l`'s place.
      let past := gonePast c [l]
      let holds (m : Nat) : Bool :=
        let ln := (c.loans.lookup m).getD default
        (ln.base.filter (!ln.behind.contains ·)).any fun x => (f.reach (f.orig x)).contains l
      if itself.any fun m => m != l && !past.contains m && holds m then
        let path := if loan.path.getLast? == some ANY_STEP then loan.path
          else loan.path ++ [ANY_STEP]
        let refined := itself.flatMap fun m => ((c.loans.lookup m).map (·.via)).getD []
        let below := match itself.filter (!refined.contains ·) with
          | [of] => [(of, path.length)]
          | _ => []
        { base := loan.base, path, through, behind := loan.behind, below, lentBy }
      else
        { base := loan.base, path := loan.path, through, behind := loan.behind,
          below := loan.under l, lentBy }
    else
      { base := storage, path := [ANY_STEP], through, lentBy := own }
  | none =>
    { base := if storage.isEmpty then os.filter (!c.loanMarker ·) else storage,
      path := if own.isEmpty then [] else [ANY_STEP], through, lentBy := own }

/-- Where a borrow held in this unit's handler state points when the flow names no storage it does
(`state_target`, decision 7359): `lp`, its target so far, is empty and `held`, the place holding it,
lies in the state's own storage (a field of `self`, a field inside one, a box's payload there, a
`Ref` held there whose payload holds it), whose node holds none of what its fields borrow
(decision 1460). What those borrow is `*self`'s storage at a path no loan knows, unless the borrow
is a field of `self` that is a shared borrow not declared `mut` (`frozen`, `frozenField`). -/
def stateTarget (c : Ctx) (held : List Nat) (frozen : Bool) (lp : LoanPlace) : LoanPlace :=
  match lp.base, c.selfState, c.selfDeps with
  | [], some s, some d =>
    if !frozen && held.contains s then { lp with base := [d], path := [ANY_STEP] } else lp
  | _, _, _ => lp

/-- Whether field `fld` of the handler whose clause or `finally` this is holds a shared borrow and
is not declared `mut` (`frozen_field`): no code re-points it (R-SharedState), so it borrows its
constructor argument's referent, frozen while the instance lives: no `&mut` reached through it is
written (W-Type clause 15; decision 7369). -/
def frozenField (c : Ctx) (fld : String) : Bool :=
  c.clause.any fun cl =>
    !cl.mutFields.contains fld && cl.fields.any fun prm => prm.name == fld &&
      match prm.ty with
      | .ref _ => true
      | _ => false

/-- What the borrow held at place `b` (whose own place is `held`) lends (`borrow_target`). A field
of `self` points into `*self`, never wherever `self`'s storage reaches: a borrow held in the
state's storage points where `stateTarget` says. Of several storages a place may lie in, the borrow
is read out of one that holds a borrow of its type: `r.h` of `r = id(&mut g)` out of `g`, not out
of the struct behind. -/
def borrowTarget (p : Program) (c : Ctx) (f : Flow) (b : Place) (held : LoanPlace) : LoanPlace :=
  let ty := c.placeTyOf p b
  let stores (x : Nat) : Bool := match ty, c.stoodTy x with
    | some t, some s => (partsIn p s).all (·.any t.maySame)
    | _, _ => true
  let kept := held.base.filter stores
  let src := if kept.isEmpty then held.base else kept
  let os := match b with
    | .selfField _ => []
    | _ => uniq (src.flatMap f.orig)
  let lp := targetOf p c f os ty src held.through
  let frozen := match b with
    | .selfField fld => frozenField c fld
    | _ => false
  stateTarget c held.base frozen lp

/-- `lp`, the place `b` of type `t`, dereferenced until it holds a struct (`auto_deref`): through
the first borrow to what it lends, past it to what the storage reached holds borrows of,
whole. -/
def autoDerefLoan (p : Program) (c : Ctx) (f : Flow) (b : Place) : CTy → Bool → LoanPlace → LoanPlace
  | .ref u, first, lp =>
    autoDerefLoan p c f b u false (if first then borrowTarget p c f b lp
      else targetOf p c f (uniq (lp.base.flatMap f.orig)) (some (.ref u)) lp.base lp.through)
  | .refMut u, first, lp =>
    autoDerefLoan p c f b u false (if first then borrowTarget p c f b lp
      else targetOf p c f (uniq (lp.base.flatMap f.orig)) (some (.refMut u)) lp.base lp.through)
  -- A box's contents are the path `*` below its storage, before or past a borrow (`deref_loan`,
  -- `deref_unknown`).
  | .box u, _, lp | .rbox _ u, _, lp => autoDerefLoan p c f b u false { lp with path := lp.path ++ ["*"] }
  | _, _, lp => lp

/-- Whether place `q` lies past a handle on its way from its root (`handle_held`): a field read
through a `Ref` (auto-dereferenced through borrows and boxes), or the dereference of a `Ref` or a
`Gen` (`*[pa] g`). -/
def handleHeld (p : Program) (c : Ctx) : Place → Bool
  | .field b _ => ((c.placeTyOf p b).map CTy.autoHandle).getD false || handleHeld p c b
  | .deref b | .gen _ b =>
    (match c.placeTyOf p b with
      | some (.rref ..) | some (.gen ..) => true
      | _ => false) || handleHeld p c b
  | _ => false

/-- The place `q` denotes for loans (`loan_place`); `none` where it is no place of storage, or
lies past a handle (region storage, which handles share by their type). A path of `self` lies in
the handler's state, and in `finally` or drop glue a non-copy field of `self` is a node of its
own, holding what it borrows: a place in it lies there too; a field step auto-dereferences its
base and adds its field to the path. -/
def loanPlace (p : Program) (c : Ctx) (f : Flow) : Place → Option LoanPlace
  | .var x =>
    if x == "self" then some { base := c.selfPlace }
    else (c.localOf x).map fun id => { base := [id] }
  | .selfField fld =>
    if c.selfTy.isSome || c.clause.isSome then
      let own := ((c.selfFields.getD []).lookup fld).toList
      some { base := uniq (c.selfPlace ++ own), path := [fld] }
    else none
  | .deref b => do
    let lp ← loanPlace p c f b
    match c.placeTyOf p b with
    | some (.ref _) | some (.refMut _) => some (borrowTarget p c f b lp)
    | some (.box _) | some (.rbox ..) => some { lp with path := lp.path ++ ["*"] }
    | _ => none
  | .field b fld => do
    let lp ← loanPlace p c f b
    let t ← c.placeTyOf p b
    if t.autoHandle then none
    let lp := autoDerefLoan p c f b t true lp
    some { lp with path := lp.path ++ [fld] }
  -- `*[pa] g` lies in region storage.
  | .gen .. => none

/-- The exclusive loans of `held`, a handle's origins, held in the storage of no other
(`own_exclusive`): the `&mut`s its payload holds. -/
def ownExclusive (c : Ctx) (f : Flow) (held : List Nat) : List Nat :=
  let excl := held.filter fun x => ((c.loans.lookup x).map (·.excl)).getD false
  let lent := excl.flatMap fun l => ((c.loans.lookup l).map (·.base)).getD []
  let below := loanContents c f lent
  uniq (excl.filter (!below.contains ·))

/-- The field `self.f` place `q`, rooted at `self` through fields and dereferences, lies under
(`held_mut_target`'s walk); `none` for `self` itself. -/
def selfFieldPlace : Place → Option Place
  | .selfField f => some (.selfField f)
  | .field q _ | .deref q => selfFieldPlace q
  | _ => none

/-- `tp`, where a write through `&mut`s held in storage no loan freezes lands, cut to what an
`&mut` made outside a handle points to (`made_outside`, `heldMutTarget`): only an exclusive
loan's base the write goes through, or a stand-in for what an `&mut` the unit received points
to, is kept. One made past a handle into its storage holds no loan (`loanPlace`), and what it
points to is the handle's, which every copy of it may write (R-Loan clause 17). `none` where
nothing is left. -/
def madeOutside (c : Ctx) (tp : LoanPlace) : Option LoanPlace :=
  let lent := (goneThrough c tp.through).flatMap fun l => ((c.loans.lookup l).map (·.base)).getD []
  let base := tp.base.filter fun x => lent.contains x || (c.locals.getD x default).kind == .referent
  if base.isEmpty then none else some { tp with base }

/-- Where a write through an `&mut` held at or below place `q` lands when no loan of `q` freezes
it (`held_mut_target`, `behindLoan`, decision 7210): in the handler's state, as `borrowTarget`
resolves one through the field of `self` it lies under (what its fields borrow, `*self`). `none`
where `q`'s type reaches no `&mut`, where it lies past a handle (`handleHeld`) or elsewhere, or
where the write lands on no storage an `&mut` made outside a handle points to (`madeOutside`). -/
def heldMutTarget (p : Program) (c : Ctx) (f : Flow) (q : Place) : Option LoanPlace := do
  let t ← c.placeTyOf p q
  if !hasMutBorrow p t || handleHeld p c q then none
  let tp ← if placeSelfRooted q && c.selfState.isSome then
      match selfFieldPlace q with
      | some fq => (loanPlace p c f fq).map (borrowTarget p c f fq)
      | none => some { base := c.selfDeps.toList, path := [ANY_STEP] }
    else none
  madeOutside c tp

/-- Whether one field path covers part of the other (`paths_meet`); past an unknown step, every
path does. A box holds one value, so its dereference steps (`*`) are no part of the comparison: a
callee's footprint names fields only (decision 3910). -/
def pathsMeet (a b : List String) : Bool :=
  let fields (p : List String) := (knownPath p).filter (· != "*")
  ((fields a).zip (fields b)).all fun (x, y) => x == y

/-- Whether two places these routes lead to share nothing (`Route::parts`, R-Loan clause 30): they
start at one value, and one path is not on the way of the other. A box's dereference and a borrow's
name no part, as in `pathsMeet`. -/
def Route.parts (a b : Route) : Bool := a.of_ == b.of_ && !pathsMeet a.at_ b.at_

/-- Whether loan `l` was reached from the value `r` starts at, not written since, by a route that
parts from it (`Flow::parted`). -/
def Flow.parted (f : Flow) (l : Nat) (r : Option Route) : Bool :=
  match r, f.routes.lookup l with
  | some a, some b => a.parts b
  | _, _ => false

/-- The route of the one loan local `x`, a borrow, holds, where it points nowhere else
(`held_route`): of several, which two branches took, all have one route or none is known; and it
holds nothing the unit received that no loan stands for, but what the route leads by. -/
def heldRoute (c : Ctx) (f : Flow) (x : Nat) : Option Route := do
  if f.routes.isEmpty then none
  let held := f.orig x
  let own := ownLoans c f held
  let own := match directLoan c own with
    | some l => [l]
    | none => own
  let r ← f.routes.lookup (← own.head?)
  let lent (y : Nat) : Bool := (match (c.locals.getD y default).kind with
      | .var | .variant | .generation | .loan => true
      | _ => false) || r.by_.contains y ||
    own.any fun l => ((c.loans.lookup l).map (·.base.contains y)).getD false
  if own.all (fun l => f.routes.lookup l == some r) && held.all lent then some r else none

/-- The route to what place `b`, which `r` leads to, leads to in turn (`route_past`): through one box
or borrow, or (`all`, a field step's) through each up to the value holding the field. A borrow local
holding one loan that has a route goes on from there (`heldRoute`); past any other borrow the route
says where that borrow lies. None where no storage does. -/
def routePast (p : Program) (c : Ctx) (f : Flow) (b : Place) (all : Bool) (r : Route) :
    Option Route := do
  go (← c.placeTyOf p b) true (← loanPlace p c f b) r
where
  borrowed (first : Bool) (lp : LoanPlace) (r : Route) : Option Route :=
    let held := match first, b with
      | true, .var x => (c.localOf x).bind (heldRoute c f)
      | _, _ => none
    match held with
    | some h => some h
    | none => if lp.base.isEmpty then none else
      some { r with at_ := r.at_ ++ ["*"], by_ := uniq (r.by_ ++ lp.base) }
  go : CTy → Bool → LoanPlace → Route → Option Route
  | .box u, _, lp, r | .rbox _ u, _, lp, r =>
    let r := { r with at_ := r.at_ ++ ["*"] }
    if all then go u false { lp with path := lp.path ++ ["*"] } r else some r
  | .ref u, first, lp, r => do
    let r ← borrowed first lp r
    if all then go u false (if first then borrowTarget p c f b lp
      else targetOf p c f (uniq (lp.base.flatMap f.orig)) (some (.ref u)) lp.base lp.through) r
    else some r
  | .refMut u, first, lp, r => do
    let r ← borrowed first lp r
    if all then go u false (if first then borrowTarget p c f b lp
      else targetOf p c f (uniq (lp.base.flatMap f.orig)) (some (.refMut u)) lp.base lp.through) r
    else some r
  | _, _, _, r => if all then some r else none

/-- The route place `q` is written by (`route`): from the value a local holds, which a pattern may
have moved out of another (`Flow.routes`). None from `self`, nor through a `Gen`. -/
def routeOf (p : Program) (c : Ctx) (f : Flow) : Place → Option Route
  | .var x => if x == "self" then none else
    (c.localOf x).map fun id => (f.routes.lookup id).getD { of_ := id }
  | .field b fld => do
    let r ← routePast p c f b true (← routeOf p c f b)
    some { r with at_ := r.at_ ++ [fld] }
  | .deref b => do routePast p c f b false (← routeOf p c f b)
  | .selfField _ | .gen .. => none

/-- The route a borrow of place `q`, which lies at `lp`, is taken by (`place_loan`): asked where it
may say more than `lp` does, past a field or a dereference below another, where `lp` names no one path
of one storage, or where a route is known already. -/
def loanRoute (p : Program) (c : Ctx) (f : Flow) (q : Place) (lp : LoanPlace) : Option Route :=
  let deep : Place → Bool
    | .field .. | .deref _ | .selfField _ => true
    | _ => false
  match q with
  | .field b _ | .deref b =>
    if lp.base.length != 1 || lp.path.contains ANY_STEP || !f.routes.isEmpty || deep b then
      routeOf p c f q
    else none
  | _ => none

/-- Whether two places, each with the borrows it lies below, are apart by their steps past one of
those, wherever it points (`apart_below`, R-Loan clause 30): distinct fields of what one value
points to. The fragment has no loop and no closure, so each loan is taken once. -/
def apartBelow (a : List (Nat × Nat)) (ap : List String) (b : List (Nat × Nat))
    (bp : List String) : Bool :=
  a.any fun x => b.contains x && !pathsMeet (ap.drop x.2) (bp.drop x.2)

/-- Whether `loan`'s place and `lp` may share storage (`places_meet`): a storage node in both, on
paths one of which covers the other, not apart below one borrow (`apartBelow`). -/
def placesMeet (c : Ctx) (loan : Loan) (lp : LoanPlace) : Bool :=
  loan.base.any (fun x => lp.base.contains x && (c.locals.getD x default).kind != .frame) &&
    pathsMeet loan.path lp.path && !apartBelow loan.below loan.path lp.below lp.path

/-- What the nodes `hs` names gain by a store of a value borrowing `os` (`gains`: a weak update).
Each, in order, whose place can carry a borrow (one with no type said is typed by the node, a
parameter's referent by its pointee; `self`, `*self` and a capability's state may then hold any,
but a state without a holder position, `stateHolds`, holds none) gains what of `os` the place's type
may hold (`mayHold`); a loan, a shape, an instance or a frame gains nothing (`storedInto`). Not what
`again` says is held already: its second part by those the first names that hold it, and its third,
what a callee may store in one storage the value reaches out of another, by each that holds or lends
it itself (R-Store clause 18). -/
def storeGains (p : Program) (c : Ctx) (f : Flow) (hs : Landed) (os : List Nat)
    (again : List Nat × List Nat × List Nat := ([], [], [])) : List (Nat × List Nat) :=
  (hs.mergeSort (fun a b => a.1 ≤ b.1)).filterMap fun (h, ty) =>
    let l := c.locals.getD h default
    if !storedInto c h || (l.kind == .state && !stateHolds p c h) then none else
    let carries := match ty with
      | some t => carriesBorrow p t
      | none => c.selfStorage.contains h || l.kind == .state || (match l.kind, l.ty with
        | .referent, .ref t | .referent, .refMut t => carriesBorrow p t
        | _, t => carriesBorrow p t)
    if !carries then none else
    let typed := ty.orElse fun _ => c.stoodTy h
    let here (o : Nat) : Bool :=
      let own := f.orig h
      o == h || own.contains o || (gonePast c own).contains o ||
        -- None moves into storage the `&mut` that reaches it.
        (c.loans.lookup o).any fun ln => ln.excl && (f.reach ln.base).contains h
    some (h, os.filter fun o => mayHold p c f typed o &&
      !(again.1.contains h && again.2.1.contains o && (f.orig h).contains o ||
        again.2.2.contains o && here o))
where
  /-- Whether a store through a place or a call's `&mut` may land in node `x` (`stored_into`). -/
  storedInto (c : Ctx) (x : Nat) : Bool :=
    !c.loanMarker x && match (c.locals.getD x default).kind with
      | .variant | .replaced | .shared | .inst | .frame => false
      | _ => true

/-- Whether `self`, `*self`, a stand-in below it (`selfStands`) or the state of a capability this
code was handed (`seamPosition`, R-Store clause 15) gains in `kept` a node that does not outlive this
code (`outerStorage`), owned or not (one moved on some path may be live on another), or the answer
(`Ctx.answer`) anything but a loan or a shape: R-Store. A parameter's referent is judged at the exits
instead (`storedThrough`). -/
def gainBad (c : Ctx) (f : Flow) (h : Nat) (kept : List Nat) : Bool :=
  let seam := c.selfStorage.contains h || c.selfStands.contains h ||
    seamPosition c h && (c.locals.getD h default).kind != .referent
  seam && kept.any (fun o => !outerStorage c f o) ||
    c.answer == some h && kept.any fun o =>
      let k := (c.locals.getD o default).kind
      !(c.loanMarker o || k == .variant || k == .replaced || k == .shared)

/-- The places of the `&mut`s a borrow of place `q` goes through (`passed_muts`, `Loan.past`). -/
def passedMuts (p : Program) (c : Ctx) (f : Flow) : Place → List Spot
  | .deref b | .field b _ | .gen _ b => (match c.placeTyOf p b with
      | some (.refMut _) => (loanPlace p c f b).toList.map fun lp => (lp.base, lp.path)
      | _ => []) ++ passedMuts p c f b
  | _ => []

/-- R-Loan clause 32 (`held_beside`, decision 16910): what one storage reaches, through its parts and
the `&mut`s it holds, holds no exclusive loan of a place beside a live borrow taken through an `&mut`
that place holds: code handed the storage writes by the one what the other borrows, and nothing says
which part a write goes by. Asked of a value being made (`into` none), whose `gained` are its parts'
origins, and of storage `into` gaining `gained`, but for the `&mut`s the store replaces (`written`,
the place stored into: `at.cur = &mut (*at.cur).next`). Returns the loans it refuses, none where it holds. -/
def heldBeside (p : Program) (c : Ctx) (f : Flow) (into : Option Nat) (written : List Spot)
    (gained : List Nat) : List Nat :=
  if c.loans.all fun (_, l) => l.past.isEmpty && (l.excl || l.behind.isEmpty) then [] else
  let loan (l : Nat) : Loan := (c.loans.lookup l).getD default
  let above (l : Nat) : List Nat := uniq (l :: gonePast c [l])
  let taken (os : List Nat) : List Nat :=
    ((uniq os).filter fun l => (c.loans.lookup l).isSome).mergeSort
  -- A shared loan of a place holding `&mut`s freezes what they point to: what holds it may borrow
  -- through them. One past a handle is a shared borrow (W-Type clause 15).
  let writes (x : Nat) : Bool := (c.stoodTy x).all (exclusiveMut p)
  let past (ls : List Nat) : List Spot := ls.flatMap fun l =>
    let ln := loan l
    ln.past ++
      if !ln.excl && !ln.behind.isEmpty && ln.base.any writes then [(ln.base, ln.path)] else []
  -- Of the locals a value depends on, it reaches those a loan held on the way lends, one another
  -- there was taken through being that one's origin alone (`q = &mut *(*x).r` reaches no `*x`).
  let behind (from_ : List Nat) : List Nat :=
    let reached := mutReach p c f from_
    let lent := reached.flatMap fun x =>
      let own := taken (f.orig x)
      let refined := own.flatMap fun l => (loan l).via
      (own.filter (!refined.contains ·)).flatMap fun l => (loan l).base ++ (loan l).behind
    reached.filter fun x =>
      (c.locals.getD x default).kind != .var || from_.contains x || lent.contains x
  let replaced (s : Spot) : Bool :=
    written.any fun w => w.1.length == 1 && w.1 == s.1 && w.2.isPrefixOf s.2
  let gained := taken gained
  let passed : List (Nat × List Spot) := gained.filterMap fun y =>
    let ps := (past (above y)).filter (!replaced ·)
    if ps.isEmpty then none else some (y, ps)
  -- One of a place that holds an `&mut` itself, whatever lies beside it (`&mut s.seen`).
  let holds (x : Nat) (path : List String) : Bool :=
    writes x && ((c.stoodTy x).bind (tyAtPath p · path)).all (exclusiveMut p)
  let excl := gained.filter fun x => (loan x).excl && (loan x).base.any (holds · (loan x).path)
  if passed.isEmpty && excl.isEmpty then [] else
  -- Storage that gains, with each that reaches it.
  let holders : List (Nat × List Nat) := match into with
    | some h => (((List.range c.locals.size).filter fun x =>
        x == h || !(f.orig x).isEmpty && holdsMut p c f x).map fun x => (x, behind [x])).filter
          (·.2.contains h)
    | none => []
  let through := passed.findSome? fun (y, ps) =>
    if holders.any fun (h, reached) =>
        -- A pointer that is all its holder holds is beside nothing (`first(j, d)`).
        let pointer := match (c.locals.getD h default).ty with
          | .ref _ | .refMut _ => true
          | _ => false
        ps.any fun s => !(pointer && s.2.isEmpty && s.1 == [h]) && s.1.any reached.contains
    then some y else none
  let beside := uniq (gained ++ holders.flatMap fun (_, reached) =>
    reached.flatMap fun x => taken (f.orig x))
  let meets (x : Nat) : Bool :=
    let ln := loan x
    let own := above x
    let reached := (behind ln.base).filter (!ln.base.contains ·)
    (uniq (beside ++ reached.flatMap fun n => taken (f.orig n))).any fun y =>
      let up := above y
      !up.contains x && (past (up.filter (!own.contains ·))).any fun s =>
        -- In one storage the paths say whether the two meet (`(&e.key, &mut e.value)`).
        !s.1.any ln.base.contains && s.1.any reached.contains ||
          placesMeet c ln { base := s.1, path := s.2 }
  excl.filter meets ++ through.toList

/-! ## Instances and summaries -/

/-- One instance per code unit: a function's, a handler's or drop glue's *body instance* checks
it once under its bounds and reports its diagnostics (R-Bound); its summary is facts over its
capability parameters, which each call (`destroy`) instantiates with the capabilities it
supplies. -/
inductive Inst where
  | body (name : String)
  | handler (name : String)
  | drop (name : String)
  deriving BEq, Inhabited

/-- The call graph's name of instance `u`'s unit (`callGraph`). -/
def Inst.key : Inst → String
  | .body f => "fn:" ++ f
  | .handler h => "h:" ++ h
  | .drop d => "drop:" ++ d

/-- What a resumed continuation may do through capabilities outside its `with` (R-Bound). -/
structure ResumeEnv where
  edges : Edges
  migrates : Bool
  diverges : Bool
  deriving BEq, Inhabited

def ResumeEnv.top : ResumeEnv := ⟨⟨true, true⟩, true, true⟩

/-- A handler's answer type as its clauses see it: fixed by a clause, or open, of the kinds its
answer bound assumes. -/
inductive Answer
  | fixed (t : CTy)
  | open_ (k : AnswerKind)
  deriving BEq, Inhabited

def Answer.ty : Answer → CTy
  | .fixed t => t
  | .open_ k => .answer k

/-- What a `with` learns of its handler's clauses and `finally` (src/check/eff.rs `WithFacts`,
decision 334): their body instance's facts, in which Δ_inst capability `i` is level
`i`, uid `i` and cause index `i`, the own instance level and uid `n` (Δ_inst's length), and an
edge to `OUTER` or a `.iface` cause stands for the handled body (`resume`) or the `with`'s type.
Migration, callbacks and regions are not modelled, so `self_held`, `fin_moves`, `holds_args`,
`pins_args`, `resumed` and `puts` are not either. -/
structure WithFacts where
  /-- Per clause, its own effect (`precheck`'s; `none`: no such op). -/
  own : List (Option Eff) := []
  /-- Per op whose result can hold a borrow: what it may borrow. -/
  results : List (String × OpRes) := []
  /-- The part of the clauses' joined effect each `with` takes at its own site (`at_with`):
  every clause's but the A edges of one that runs on its perform site and resumes no body, which
  each perform of its op takes instead (`CapInfo.escapes`, R-Conform clause 3). -/
  esc : Eff := {}
  /-- Per clause, the effect its check takes (`none`: no such op), from which a `with` reads the
  escapes of a clause that runs on its perform site and resumes no body (weir reads `own`, the
  muted `precheck` run of the same clause, whose A edges are the same: `with_ty` and `resume_eff`
  reach only `resume` and diagnostics). -/
  clauses : List (Option Eff) := []
  /-- What the values of non-tail clauses and the `abort` values of `fallible` ones may borrow. -/
  returned : OpRes := {}
  /-- `finally`'s effect. -/
  fin : Option Eff := none
  deriving BEq, Inhabited

/-- What a handler's body instance assumes of each `with` besides Δ_inst's bounds, and what it
tells it. -/
structure HandlerIface where
  answer : Answer
  resume : ResumeEnv
  facts : WithFacts := {}
  deriving BEq, Inhabited

/-- What a call needs of its callee instance: the capability parameters (by index) whose state
its result borrows, (loaned, entered, exclusive) loans of capability parameters (R-Loan), the
bound of each capability parameter (R-Bound; a body instance's), per capability parameter the op
components its A edges come from (`aborts`, decision 341: `.cap i (.kind op k)` causes, or
`[.fixed]` for any op); of a handler, its interface. -/
structure Summary where
  borrowsCaps : List Nat := []
  loans : List (Nat × Nat × Bool) := []
  bounds : List Bound := []
  aborts : List (Nat × Fact) := []
  /-- The ops of its capability parameters the body may pause through (`InstSummary::pauses`,
  R-Call clause 2). -/
  pauses : List (Nat × String) := []
  /-- Capability parameters whose suspending clauses the body's cleanup may run. -/
  cleanupOn : List Nat := []
  handler : Option HandlerIface := none
  /-- Of a handler's body instance: the clauses (by line) that hand out more than their op
  declares (R-Escape clause 15), which the handler's unit reports. -/
  excess : List Nat := []
  /-- Per `&mut` parameter it may write through, its footprint (R-Footprint). -/
  writes : List (Nat × Footprint) := []
  /-- The `&mut` parameters behind which it may change a shape (R-Footprint clause 4). -/
  moves : List Nat := []
  /-- Parameters it may write through, each with the parameters whose storage what it points to
  may borrow where the body leaves (`InstSummary::gains`, R-Store clause 4), every other for one of
  no plain type (`plainThroughShared`), and itself where the body stores in one part of what it
  brings a borrow of another (clause 18); one absent may come to hold anything. -/
  gains : List (Nat × List Nat) := []
  /-- Parameters whose own storage the result may borrow though its type is a type parameter's: the
  body stored a borrow of it in such a value, where an op lent it (`InstSummary::returned`,
  R-Store clause 19). -/
  returned : List Nat := []
  /-- A handler's ops, each with the parameters in one part of what they bring its clause may store
  a borrow of another (`InstSummary::within`, R-Store clause 18); `none`: its clauses or `finally`
  may store so in what its fields bring. -/
  within : List (Option (String × Nat)) := []
  /-- Of a generic function's body instance: the type parameters it destroys (`destroys`,
  R-TypeBound clause 9), sorted. -/
  destroys : List String := []
  /-- Why the body may reach a scheduling point (R-Loan clause 7; `InstSummary::sched`), as a
  fact over its capability parameters by index (`param_fact`): a cause naming none of them, a
  handler it installs, a callee, glue it runs or a suspension, is `fixed`. Empty when it may not. -/
  sched : Fact := []
  deriving BEq, Inhabited

/-- The ops of capability parameter `i` the callee's A edges come from (`abort_ops`); `none`
when some cause names no op (any op). -/
def Summary.abortOps (s : Summary) (i : Nat) : Option (List String) :=
  ((s.aborts.lookup i).getD []).mapM fun c => match c with
    | .cap _ (.kind op _) => some op
    | _ => none

/-- `pause_ops`: the ops of the capability parameters `uids`, by index, that `e` takes an S edge
through, in a fixed order: they are a set. -/
def pauseOps (e : Eff) (uids : List Nat) : List (Nat × String) :=
  (e.pauses.filterMap fun (u, op) => (uids.idxOf? u).map (·, op)).mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && decide (a.2 ≤ b.2))

/-- `abort_facts`: per capability parameter (uids `uids`), the op components that cause `e`'s A
edges; every parameter `[.fixed]` when some cause is not an op of one. -/
def abortFacts (e : Eff) (uids : List Nat) : List (Nat × Fact) :=
  let why := e.abortsWhy fun _ => true
  let ofOp (c : Cause) : Option (Nat × Cause) := match c with
    | .cap u (.kind op k) => (uids.idxOf? u).map fun i => (i, .cap i (.kind op k))
    | _ => none
  if why.any (ofOp · |>.isNone) then (List.range uids.length).map (·, [.fixed])
  else
    let cs := why.filterMap ofOp
    (uniq (cs.map (·.1))).mergeSort (· ≤ ·) |>.map fun i =>
      (i, uniq ((cs.filter (·.1 == i)).map (·.2)))

/-- Whether `s` has a component wider than `n` (`CapBound::narrowing_matters`): the bound
admitting only `s`, narrowed by `n`, misses `s` at the component `n` moves. A `shared` receiver
whose token is not portable misses `shared` of the very bound it is, which says nothing of
another `n` (decision 16532). -/
def CapSig.wider (s : CapSig) (n : Narrowing) : Bool :=
  ((Bound.exact s).narrow n |>.violations s true).any fun m =>
    m != .attr .shared || n == .attr .shared

/-- Where a cause sorts in a fact (weir's derived `Ord` on `Cause`): a capability's by its uid,
then an interface step's, then `fixed`. Causes of one uid keep their order (`mergeSort` is
stable): renaming permutes uids only. -/
def Cause.rank : Cause → Nat
  | .cap u _ => u
  | .iface _ => 1000000
  | .fixed => 1000001

/-- A fact with its causes in `Cause.rank` order: a fact is a set (weir's `VecSet`). -/
def canonFact (f : Fact) : Fact := f.mergeSort fun a b => a.rank ≤ b.rank

/-- `e` with its instance lists and facts sorted: they are sets (weir's `VecSet`), so facts
naming the same instances or causes in another order are the same facts, and rounds over a
handler that installs itself with its Δ_inst permuted reach their fixpoint. -/
def Eff.canon (e : Eff) : Eff :=
  { e with enters := e.enters.mergeSort (· ≤ ·), suspOn := e.suspOn.mergeSort (· ≤ ·),
           cleanupOn := e.cleanupOn.mergeSort (· ≤ ·),
           pauses := e.pauses.mergeSort fun a b =>
             a.1 < b.1 || (a.1 == b.1 && decide (a.2 ≤ b.2)),
           whyA := e.whyA.map fun (l, f) => (l, canonFact f),
           whyS := e.whyS.map fun (l, f) => (l, canonFact f),
           whyDiv := canonFact e.whyDiv, whySched := canonFact e.whySched }

/-- Fact `f` over capability parameters `uids` as a summary states it (`param_fact`): a cause of
parameter `uids[i]` as one of index `i`, any other cause `fixed`. -/
def paramFact (f : Fact) (uids : List Nat) : Fact :=
  canonFact (uniq (f.map fun c => match c with
    | .cap u n => match uids.idxOf? u with
      | some i => .cap i n
      | none => .fixed
    | _ => .fixed))

/-- Summary fact `f` at a call, `destroy` or `with` that supplies `got` (`supplied`): a cause of
parameter `i` holds, as the supplied capability's own causes, only where that capability has the
component (`supplied_cause`); any other cause, and one of a parameter nothing is supplied for, is
`fixed`. Empty when the fact does not hold there. -/
def suppliedFact (f : Fact) (got : List CapInfo) : Fact :=
  uniq (f.flatMap fun c => match c with
    | .cap i n => match got[i]? with
      | some g => if g.sig.wider n then g.cause n else []
      | none => [.fixed]
    | _ => [.fixed])

/-- The code unit with summary `s` may reach a scheduling point by itself (`Acts::own`'s `sched`):
by a fact over no capability parameter. -/
def Summary.ownSched (s : Summary) : Bool := s.sched.contains .fixed

/-- The facts of a handler's body instance in the terms `WithFacts` states them
(`export_with_facts`): causes, uids and loans of Δ_inst capability `uids[i]` by index `i`, the
own instance `own` as index `uids.length`; any other cause `fixed`, any other uid dropped. -/
def exportFacts (f : WithFacts) (uids : List Nat) (own : Nat) : WithFacts :=
  let n := uids.length
  let idx (u : Nat) : Option Nat := if u == own then some n else uids.idxOf? u
  let fact (g : Fact) : Fact := uniq (g.map fun c => match c with
    | .cap u x => match idx u with
      | some i => .cap i x
      | none => .fixed
    | c => c)
  let r : Renaming := { level := some, uid := idx, reach := none, fact, loans := true, outer := none }
  { f with own := f.own.map (·.map (·.rename r |>.canon)), esc := (f.esc.rename r).canon,
           clauses := f.clauses.map (·.map (·.rename r |>.canon)),
           fin := f.fin.map (·.rename r |>.canon) }

/-- What one `with` supplies for its handler's facts (`WithSite`): Δ_inst, its own instance and
level, the handled body's effect past it, and the answer-bound components the `with`'s type
lacks, each with its fact (`answer_lacks`). -/
structure WithSite where
  inst : List CapInfo
  own : CapInfo
  level : Int
  body : Eff
  answer : List (IfaceStep × Fact)

/-- Δ_inst capability `i`, or the own instance at `i = |Δ_inst|`. -/
def WithSite.cap (w : WithSite) (i : Nat) : Option CapInfo :=
  match w.inst[i]? with
  | some c => some c
  | none => if i == w.inst.length then some w.own else none

/-- Why the handled body `o`, or the `with`'s type, lacks what step `s` requires (`iface_fact`).
Kernel W has no migration, so nothing lacks `resumeNoMigrate`. -/
def ifaceFact (s : IfaceStep) (o : Eff) (answer : List (IfaceStep × Fact)) : Fact :=
  match s with
  | .resumeWithout e => o.edgesWhy e
  | .resumeNoMigrate => []
  | .resumeTerminates => o.divWhy
  | _ => (answer.lookup s).getD []

/-- Fact `f` of a handler's facts at `w` (`site_fact`): a cause of Δ_inst capability `i` holds if
the one supplied has that component, as its own cause (`supplied_cause`, a call's instantiation);
a cause of the resume envelope or answer bound if the handled body or the `with`'s type has that
property. -/
def siteFact (w : WithSite) (f : Fact) : Fact :=
  uniq (f.flatMap fun c => match c with
    | .cap i n => match w.cap i with
      | some g => if g.sig.wider n then g.cause n else []
      | none => [.fixed]
    | .iface s => ifaceFact s w.body w.answer
    | .fixed => [.fixed])

/-- An A edge of a handler's facts `e` through Δ_inst capability `i` runs the clause of the op it
performs there, and that clause, run inline, escapes from there too (`CapInfo.escapes`): the ops
its causes name of capability `i`, every op if another cause holds it; `out` is `e` at the site,
which must keep the edge (`site_eff`'s last loop). -/
def siteEscapes (inst : List CapInfo) (e out : Eff) : Eff :=
  inst.zipIdx.foldl (fun out (c, i) =>
    if !(e.aborts.any (·.1 == (i : Int))) || !(out.aborts.any (·.1 == c.level)) then out
    else
      let why := e.abortsWhy (· == (i : Int))
      let ops := why.filterMap fun cause => match cause with
        | .cap j (.kind op _) => if j == i then some op else none
        | _ => none
      let any := why.any fun cause => match cause with
        | .cap j (.kind _ _) => j != i
        | _ => true
      c.escapeInto (if any then none else some ops) out) out

/-- Effect `e` of a handler's facts at `w`, renamed (`site_eff` without Δ_inst's escapes): level
`i` is Δ_inst capability `i`'s, level `n` the own instance's, an edge to `OUTER` each of the
handled body's edges of its kind; entering parameter `i` enters the supplied instance and its
Δ_inst; loans are left to `siteLoans`. -/
def siteRen (w : WithSite) (e : Eff) : Eff :=
  let n := w.inst.length
  let level (l : Int) : Option Int :=
    if 0 ≤ l && l < n then (w.inst[l.toNat]?).map (·.level)
    else if l == n then some w.level
    else if l == OUTER then some OUTER
    else none
  e.rename { level, uid := fun u => (w.cap u).map (·.uid),
             reach := some fun u => ((w.cap u).map (·.entered)).getD [],
             fact := siteFact w, loans := false, outer := some w.body }

/-- Effect `e` of a handler's facts at `w` (`site_eff`): renamed, and with what Δ_inst's inline
clauses escape with where an edge runs them. -/
def siteEff (w : WithSite) (e : Eff) : Eff := siteEscapes w.inst e (siteRen w e)

/-- Effect `e` of a handler's facts at a `with` of level `level` before its body and instance
(`site_eff` at weir's `before` site): Δ_inst's levels and causes as at `siteEff`, the own
instance's causes `fixed`, and edges to `OUTER` and causes of the resume envelope or answer bound
kept, since no body is known yet. -/
def preSiteEff (inst : List CapInfo) (level : Int) (e : Eff) : Eff :=
  let n := inst.length
  let lv (l : Int) : Option Int :=
    if 0 ≤ l && l < n then (inst[l.toNat]?).map (·.level)
    else if l == n then some level
    else if l == OUTER then some OUTER
    else none
  let fact (f : Fact) : Fact := uniq (f.flatMap fun c => match c with
    | .cap i m => match inst[i]? with
      | some g => if g.sig.wider m then g.cause m else []
      | none => [.fixed]
    | .iface s => [.iface s]
    | .fixed => [.fixed])
  let uid (u : Nat) : Option Nat := (inst[u]?).map (·.uid)
  let reach (u : Nat) : List Nat := ((inst[u]?).map (·.entered)).getD []
  let r : Renaming :=
    { level := lv, uid := uid, reach := some reach, fact := fact, loans := false, outer := none }
  siteEscapes inst e (e.rename r)

/-- `(answer, resume)` narrowed by the step; `none` when it changes neither. -/
def IfaceStep.apply (k : AnswerKind) (r : ResumeEnv) : IfaceStep → Option (AnswerKind × ResumeEnv)
  | s =>
    let (k2, r2) : AnswerKind × ResumeEnv := match s with
      | .resumeWithout e =>
        (k, { r with edges := ⟨r.edges.a && !e.a, r.edges.s && !e.s⟩ })
      | .resumeNoMigrate => (k, { r with migrates := false })
      | .resumeTerminates => (k, { r with diverges := false })
      | .answerDestruct => (if k.destr == .linear then { k with destr := .destruct } else k, r)
      | .answerForget => ({ k with destr := .forget }, r)
      | .answerCopy => ({ k with copy := true, destr := .forget, quiet := true }, r)
      | .answerPortable => ({ k with portable := true }, r)
      | .answerQuiet => ({ k with quiet := true }, r)
    if k2 != k || r2 != r then some (k2, r2) else none

/-- What a unit's bounds must give (R-Bound): a component of capability parameter `i`, or of the
handler's answer bound or resume envelope. -/
inductive Need
  | cap (i : Nat) (n : Narrowing)
  | iface (s : IfaceStep)
  deriving BEq, Inhabited

/-- What a body instance is checked under (R-Bound): bounds on its capability parameters and,
for a handler, its answer bound and resume envelope. -/
structure UnitBounds where
  caps : List Bound
  answer : AnswerKind := ANSWER_TOP
  resume : ResumeEnv := ResumeEnv.top

/-- Whether the bounds already require `n`. -/
def UnitBounds.satisfies (b : UnitBounds) : Need → Bool
  | .cap i n => (b.caps[i]?).all (·.satisfies n)
  | .iface s => (s.apply b.answer b.resume).isNone

/-- Bᵢ₊₁ = Bᵢ ⊓ ⋀C: the bounds met with every constraint of `ns` (`UnitBounds::meet`). -/
def UnitBounds.meet (b : UnitBounds) (ns : List Need) : UnitBounds :=
  (ns.filter (!b.satisfies ·)).foldl (fun b n => match n with
    | .cap i m => { b with caps := b.caps.mapIdx fun j c => if j == i then c.narrow m else c }
    | .iface s => match s.apply b.answer b.resume with
      | some (answer, resume) => { b with answer, resume }
      | none => b) b

/-- The bounds a unit's inference starts from: `caps`, met with what the rounds settled the unit
at (`settle`), if they did. -/
def UnitBounds.start (caps : List Bound) : List Need → UnitBounds
  | [] => { caps }
  | floor => UnitBounds.meet { caps } floor

/-- What a `pub` function's bound on `cp` assumes where it declares nothing (`pub_defaults`):
`any` unless `migrates`, and `local_` unless `cross`. -/
def pubDefaults (cp : CapParam) : List Narrowing :=
  let opted := cp.bound.optIn.getD []
  (if opted.contains .migrates then [] else [.attr .any])
  ++ (if opted.contains .cross then [] else [.attr .local_])

/-- Whether bound `got`, inferred for a `pub` function's `cp`, is `declared` but for a `Panic`
that must halt, which a signature declaring no kind leaves to inference (`infers_halt`). -/
def haltInferred (cp : CapParam) (got declared : Bound) : Bool :=
  cp.effect == "Panic" && cp.bound.kinds.isEmpty
    && got == declared.narrow (.kind "panic" .terminal)

/-- The bounds capability parameters `cps` start from (`start_bounds`): each one's declared
bound over the default, and for a `pub` function the `pub` defaults. Malformed parts are left
out (W-Name/W-Type in `checkDecls`). The fragment has no aliases, so the default row is `*`. -/
def startBounds (p : Program) (cps : List CapParam) (isPub : Bool := false) : List Bound :=
  cps.map fun cp =>
    let declared := ((effectDecl p cp.effect).map (·.ops.map fun o => (o.name, o.kind))).getD []
    let b := Bound.top cp.effect declared
    let b := cp.bound.kinds.foldl (fun b (op, k) =>
      if (declared.lookup op).any (kindConforms · k) then b.narrow (.kind op k) else b) b
    let b := cp.bound.attrs.foldl (fun b a => b.narrow (.attr a)) b
    let b := match cp.bound.row with
      | some r => b.narrow (.row (sortStrings r))
      | none => b
    if isPub then (pubDefaults cp).foldl Bound.narrow b else b

def declaredBounds (p : Program) (f : FnDecl) : List Bound := startBounds p f.caps f.isPub

mutual
/-- The lines of the `resume`s of `e` outside its tail position, `tail` saying whether `e` is
in it (`non_tail_resumes`, R-FrameAlloc clause 7). -/
def nonTailResumes : Bool → Expr → List Nat
  | t, .resume l _ v => (if t then [] else [l]) ++ nonTailResumes false v
  | t, .let_ _ _ _ e b | t, .seq _ e b => nonTailResumes false e ++ nonTailResumes t b
  | t, .if_ _ c a b => nonTailResumes false c ++ nonTailResumes t a ++ nonTailResumes t b
  | t, .match_ _ _ x _ bs => nonTailResumes false x ++ nonTailResumesList t bs
  | _, .bin _ _ a b | _, .onAbort _ a b => nonTailResumes false a ++ nonTailResumes false b
  | _, .assign _ _ e | _, .abort _ e | _, .event _ e => nonTailResumes false e
  | _, .call _ _ _ _ as | _, .perform _ _ _ as | _, .variant _ _ _ as => nonTailResumesList false as
  | _, .fieldLit _ _ _ as => nonTailResumesList false as
  | _, .project _ x _ | _, .new _ _ x | _, .allocRef _ _ _ x => nonTailResumes false x
  | _, .genNew _ _ x | _, .genGet _ _ x | _, .genFree _ _ _ x | _, .genLive _ _ x => nonTailResumes false x
  | _, .genSet _ _ g v => nonTailResumes false g ++ nonTailResumes false v
  | _, .activate _ _ b => nonTailResumes false b
  | _, .with_ _ _ _ _ as b => nonTailResumesList false as ++ nonTailResumes false b
  | _, _ => []
def nonTailResumesList : Bool → List Expr → List Nat
  | _, [] => []
  | t, e :: es => nonTailResumes t e ++ nonTailResumesList t es
end

mutual
/-- The lines of the `cancel`s of `e` outside its tail position (`non_tail_cancels`,
R-FrameAlloc clause 8), as `nonTailResumes`. -/
def nonTailCancels : Bool → Expr → List Nat
  | t, .cancel l _ => if t then [] else [l]
  | _, .resume _ _ v => nonTailCancels false v
  | t, .let_ _ _ _ e b | t, .seq _ e b => nonTailCancels false e ++ nonTailCancels t b
  | t, .if_ _ c a b => nonTailCancels false c ++ nonTailCancels t a ++ nonTailCancels t b
  | t, .match_ _ _ x _ bs => nonTailCancels false x ++ nonTailCancelsList t bs
  | _, .bin _ _ a b | _, .onAbort _ a b => nonTailCancels false a ++ nonTailCancels false b
  | _, .assign _ _ e | _, .abort _ e | _, .event _ e => nonTailCancels false e
  | _, .call _ _ _ _ as | _, .perform _ _ _ as | _, .variant _ _ _ as => nonTailCancelsList false as
  | _, .fieldLit _ _ _ as => nonTailCancelsList false as
  | _, .project _ x _ | _, .new _ _ x | _, .allocRef _ _ _ x => nonTailCancels false x
  | _, .genNew _ _ x | _, .genGet _ _ x | _, .genFree _ _ _ x | _, .genLive _ _ x => nonTailCancels false x
  | _, .genSet _ _ g v => nonTailCancels false g ++ nonTailCancels false v
  | _, .activate _ _ b => nonTailCancels false b
  | _, .with_ _ _ _ _ as b => nonTailCancelsList false as ++ nonTailCancels false b
  | _, _ => []
def nonTailCancelsList : Bool → List Expr → List Nat
  | _, [] => []
  | t, e :: es => nonTailCancels t e ++ nonTailCancelsList t es
end

/-- A clause of `h` cancels outside its tail position and `h`'s Δ_inst has no `Alloc`
(`cancel_nests`, R-FrameAlloc clause 8). -/
def cancelNests (h : HandlerDecl) : Bool :=
  !(h.caps.any (·.effect == "Alloc")) && h.clauses.any fun cl => !(nonTailCancels true cl.body).isEmpty

/-- A clause of `h` runs code of its own after a `resume` or `cancel` returns, at the end of
the body it drove: one outside its tail position (`runs_at_exit`; a child pending at a clause's
end needs a `Spawn`, outside the fragment). -/
def runsAtExit (h : HandlerDecl) : Bool :=
  h.clauses.any fun cl => !(nonTailResumes true cl.body).isEmpty || !(nonTailCancels true cl.body).isEmpty

mutual
/-- A `resume` or `cancel` of `e` runs inside a guard, a `with` or an activation, whose code runs
where an abort or an exit unwinds it (`drives_covered`). -/
def drivesCovered : Expr → Bool
  | .onAbort _ a b => drives a || drivesCovered b
  | .with_ _ _ _ _ as b => drives b || drivesCoveredList as
  | .activate _ _ b => drives b
  | .resume _ _ v => drivesCovered v
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .genSet _ _ e b => drivesCovered e || drivesCovered b
  | .if_ _ c a b => drivesCovered c || drivesCovered a || drivesCovered b
  | .match_ _ _ x _ bs => drivesCovered x || drivesCoveredList bs
  | .assign _ _ e | .abort _ e | .event _ e | .project _ e _ | .new _ _ e | .allocRef _ _ _ e
  | .genNew _ _ e | .genGet _ _ e | .genFree _ _ _ e | .genLive _ _ e => drivesCovered e
  | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as | .fieldLit _ _ _ as => drivesCoveredList as
  | _ => false
def drivesCoveredList : List Expr → Bool
  | [] => false
  | e :: es => drivesCovered e || drivesCoveredList es
/-- `e` resumes or cancels, anywhere. -/
def drives (e : Expr) : Bool := !(nonTailResumes false e).isEmpty || !(nonTailCancels false e).isEmpty
end

/-- Code of `h` runs where an abort leaves its `with` (`unwinds_code`): `finally`, or what covers a
clause's `resume` or `cancel`. The rest of the clause does not: the unwind skips it. -/
def runsAtUnwind (h : HandlerDecl) : Bool :=
  h.finBody.isSome || h.clauses.any fun cl => drivesCovered cl.body

/-- R-FrameAlloc clause 8 at a `with` of `h` (instance `uid`, level `lv`): its body's cleanup
may suspend on the instance (`e.cleanupOn`) while a clause's non-tail `cancel` unwinds it. -/
def frameAllocCancelBad (h : HandlerDecl) (e : Eff) (uid : Nat) (lv : Int) : Bool :=
  cancelNests h && e.aborts.any (·.1 == lv) && e.cleanupOn.contains uid

mutual
/-- `e`, a clause's body or tail of one, resumes in tail position a continuation other than the
clause's own, `k` where no binder of the clause shadows it. -/
def resumesOther (k : Option String) : Expr → Bool
  | .resume _ x _ => k != some x
  | .let_ _ x _ _ b => resumesOther (if k == some x then none else k) b
  | .seq _ _ b => resumesOther k b
  | .if_ _ _ a b => resumesOther k a || resumesOther k b
  | .match_ _ _ _ ps bs => resumesOtherArms k (ps.map (·.binders.map (·.1))) bs
  | _ => false
def resumesOtherArms (k : Option String) : List (List String) → List Expr → Bool
  | xs :: xss, b :: bs =>
    resumesOther (if xs.any (k == some ·) then none else k) b || resumesOtherArms k xss bs
  | [], b :: bs => resumesOther k b || resumesOtherArms k [] bs
  | _, [] => false
end

/-- What a `resume` of clause `cl` gives may be taken for the answer of a cancelled body
(`answers_with_resume`): one outside its tail position is, by the clause; one in it goes to the
`cancel` the clause runs under, unless the clause ran one itself and resumes another
continuation than its own. -/
def answersWithResume (cl : Clause) : Bool :=
  !(nonTailResumes true cl.body).isEmpty
    || !(nonTailCancels false cl.body).isEmpty && resumesOther cl.cont cl.body

/-- R-Clause clause 13 at a `with` of `h` (instance `uid`, level `lv`) of answer type `ans`: `h`
may cancel the body and resume it (`resumes_cancelled`; a `slot_submit` is outside the fragment)
where its cleanup suspended, which gives `()`. -/
def cancelledAnswerBad (h : HandlerDecl) (e : Eff) (uid : Nat) (lv : Int) (ans : CTy) : Bool :=
  let code := h.clauses.map (·.body) ++ h.finBody.toList
  !(ans == .unit || ans == .err) && e.aborts.any (·.1 == lv) && e.cleanupOn.contains uid
    && code.any (fun b => !(nonTailCancels false b).isEmpty)
    && (h.clauses.any answersWithResume
      || h.finBody.any fun b => !(nonTailResumes false b).isEmpty)

structure St where
  prog : Program
  diverging : List String
  diags : List Diag := []
  mute : Nat := 0
  nextUid : Nat := 0
  ctx : Ctx := {}
  flow : Flow := {}
  aborted : List (Int × Flow) := []
  handed : List Handed := []
  abortTys : List CTy := []
  /-- Summaries from the previous round. -/
  known : List (Inst × Summary) := []
  /-- Instances reached in this round, in discovery order. -/
  reached : List Inst := []
  /-- In `clauseWithTy`'s probe (`some`): the first concrete type the answer `R` met. -/
  answerHint : Option (Option CTy) := none
  /-- In a body instance (`unitStart`): the uids of its capability parameters, which `bindCaps`
  fills, and whether it has an answer bound and a resume envelope; its failures blamed only on
  those are constraints (`constraints`). -/
  unit : Option (List Nat × Bool) := none
  /-- What each code unit reaches in one or more steps of the call graph (`reachMap`). -/
  reach : List (String × List String) := []
  /-- The code unit whose body instance is being checked (`runRound`), as the call graph names it. -/
  checking : String := ""
  /-- Facts every failure reported now also needs (`under`): code that runs only while they hold,
  as a `new`'s destruction of its value where the allocation aborts (R-Edge clause 11). -/
  under : List Fact := []
  /-- The (kind, line) points `release` and `enterBackings` visited (`walkVisits`). -/
  visits : List (String × Nat) := []
  /-- The abort paths stopped at a `with` of this unit they cross, by its level, each on the state
  the guards inside it leave (`Flow::unwinding`), and its abort point's line: that `with`'s exit
  runs `finally` on each. -/
  crossing : List (Int × Flow × Nat) := []
  /-- What the clauses and `finally` checked since the handler's body instance took it last may
  store within (`noteWithin`, `Summary.within`). -/
  within : List (Option (String × Nat)) := []

abbrev M := StateM St

/-- A failure that needs the facts `blame`, event fact first (`err_blamed`), and those it is
reported under. -/
def errBlamed (rule : String) (line : Nat) (msg : String) (blame : Blame) : M Unit :=
  modify fun s =>
    if s.mute == 0 then { s with diags := s.diags ++ [{ rule, line, msg, blame := [blame ++ s.under] }] }
    else s

/-- A failure no bound causes: a body diagnostic. -/
def errMsg (rule : String) (line : Nat) (msg : String) : M Unit := errBlamed rule line msg []

def err (rule : String) (line : Nat) : M Unit := errMsg rule line ""

/-- R-Loan at `line` for a use of an ended loan, its report keyed by `key` (`report_ended_loan`):
`loanOnce` keeps the first report per mistake. -/
def errLoan (line : Nat) (key : Option LoanKey) : M Unit :=
  modify fun s =>
    if s.mute == 0 then
      { s with diags := s.diags ++ [{ rule := "R-Loan", line, blame := [s.under], loan := key }] }
    else s

/-- W-Move: a use of moved local `x` of type `t`; were `t` the abstract answer `R`, a copy
answer bound would not have moved it (`moved_use`). -/
def movedUse (x : String) (t : CTy) (line : Nat) : M Unit :=
  errBlamed "W-Move" line s!"use of moved value `{x}`" [answerCause t .answerCopy]

def prog : M Program := return (← get).prog
def getCtx : M Ctx := return (← get).ctx
def modifyCtx (f : Ctx → Ctx) : M Unit := modify fun s => { s with ctx := f s.ctx }
def getFlow : M Flow := return (← get).flow
def modifyFlow (f : Flow → Flow) : M Unit := modify fun s => { s with flow := f s.flow }
def owned (i : Nat) : M Bool := return (← getFlow).get i
def setOwned (i : Nat) (b : Bool) : M Unit := modifyFlow (·.set i b)
def origins (i : Nat) : M (List Nat) := return (← getFlow).orig i
def reach (os : List Nat) : M (List Nat) := return (← getFlow).reach os
def local_ (i : Nat) : M Local := return (← getCtx).locals.getD i default
def freshUid : M Nat := modifyGet fun s => (s.nextUid, { s with nextUid := s.nextUid + 1 })

def withMute {α} (m : M α) : M α := do
  modify fun s => { s with mute := s.mute + 1 }
  let r ← m
  modify fun s => { s with mute := s.mute - 1 }
  return r

/-- The name among what the code after a `let`'s initialiser uses (`Ctx.later`) that says a `let` names
the place or the borrow of one it is (`Ctx::named`, R-Footprint clause 12); no local has its
spelling. -/
def LET_NAMED : String := "let"

/-- What code uses after the initialiser `init` of a `let` with the rest `body`, and whether the `let`
names a place (`LET_NAMED`). A place holds no expression, so only `init` itself is checked with it. -/
def letLater (init body : Expr) : List String :=
  (match init with
    | .read .. | .borrow .. | .borrowMut .. => [LET_NAMED]
    | _ => []) ++ exprNames body

def withLater {α} (names : List String) (m : M α) : M α := do
  let old := (← getCtx).later
  modifyCtx fun c => { c with later := names ++ old }
  let r ← m
  modifyCtx fun c => { c with later := old }
  return r

/-- Runs `m` as code that runs only while `f` holds: each failure it reports also needs `f`, so
inference may narrow it away instead (`under`). -/
def withUnder {α} (f : Fact) (m : M α) : M α := do
  let old := (← get).under
  modify fun s => { s with under := old ++ [f] }
  let r ← m
  modify fun s => { s with under := old }
  return r

/-- A new local or node, in no scope. -/
def newLocal (l : Local) (own : Bool) (os : List Nat) : M Nat := do
  let id := (← getCtx).locals.size
  modifyCtx fun c => { c with locals := c.locals.push l }
  modifyFlow fun f => (f.set id own).setOrig id os
  return id

def pushScope (sc : List (String × Binding)) : M Unit := modifyCtx fun c => { c with scopes := sc :: c.scopes }
def popScope : M (List (String × Binding)) := do
  let c ← getCtx
  match c.scopes with
  | s :: rest => modifyCtx (fun c => { c with scopes := rest }); return s
  | [] => return []

/-- A variable in the innermost scope. -/
def declare (x : String) (t : CTy) (line : Nat) : M Nat := do
  let c ← getCtx
  let id ← newLocal ⟨x, .var, t, c.level, line⟩ true []
  modifyCtx fun c => match c.scopes with
    | s :: rest => { c with scopes := (s ++ [(x, .loc id)]) :: rest }
    | [] => { c with scopes := [[(x, .loc id)]] }
  return id

def lookup (x : String) : M (Option Binding) := do
  return (← getCtx).scopes.findSome? fun s => (s.reverse.find? (·.1 == x)).map (·.2)

def lookupLocal (x : String) : M (Option Nat) := do
  match ← lookup x with
  | some (.loc id) => return some id
  | _ => return none

/-- Locals in scope: `self`'s owned fields, every scope's, outermost first, then pending values. -/
def inScope : M (List Nat) := do
  let c ← getCtx
  let fields := (c.selfFields.getD []).map (·.2)
  let inScopes := c.scopes.reverse.flatMap fun s => s.filterMap fun (_, b) =>
    match b with | .loc id => some id | _ => none
  return fields ++ inScopes ++ c.pending.reverse

/-- Capabilities in scope, once per instance. -/
def scopeCaps : M (List (String × CapInfo)) := do
  let c ← getCtx
  let all := c.scopes.reverse.flatMap fun s => s.filterMap fun (n, b) =>
    match b with | .cap ci => some (n, ci) | _ => none
  return all.foldl (fun acc (n, ci) => if acc.any (·.2.uid == ci.uid) then acc else acc ++ [(n, ci)]) []

def owes (l : Local) : M Bool := return mustDestroy (← prog) l.ty

def liveLater (l : Local) : M Bool := do
  let c ← getCtx
  match l.kind with
  | .var => return c.later.contains l.name
  | .selfField => return c.later.contains ("self." ++ l.name)
  | .pending => return true
  | _ => return false

/-- Locals live after this point: owned and owed, named later, or pending. -/
def live : M (List Nat) := do
  let mut out := []
  for id in ← inScope do
    let l ← local_ id
    if (← owned id) && ((← owes l) || (← liveLater l)) then out := out ++ [id]
  return out

/-- Storage `o` is gone on this path: an unowned node, or an unowned non-copy value. -/
def isDead (o : Nat) : M Bool := do
  let l ← local_ o
  return !(← owned o) && (l.kind.isNode || !isCopy (← prog) l.ty)

/-- R-Escape at `line` for a use of what reaches `r`, R-Loan where an ended loan among it explains
the loss, keyed by the first (`lost_loan`, `report_ended_loan`). -/
def lossErr (r : List Nat) (line : Nat) : M Unit := do
  let c ← getCtx
  match c.lostLoan r with
  | some o => errLoan line (c.loanKey o)
  | none => err "R-Escape" line

/-- R-Escape at a use: every node `os` reaches must still be owned. An ended loan among them
explains the loss before any other (`lost_loan`): R-Loan. -/
def valueDeps (os : List Nat) (self_ : Option Nat) (line : Nat) : M Unit := do
  let r ← reach os
  let r := r.filter (some · != self_)
  for o in r do
    if ← isDead o then
      lossErr r line
      return

/-- What a value of type `t` holding `os` depends on (`lost_dep`): what its origins reach, and the
binders of the regions its type names and theirs, transitively; `own` aside, and the region a
`with`'s owner field is taking while its operands are checked (`movingHome`). Each round adds a
new local, so the number of locals bounds the walk. -/
def regionReach (c : Ctx) (f : Flow) (t : CTy) (os : List Nat) (own : Option Nat) : List Nat :=
  go (c.locals.size + 1) (os ++ owners t) own.toList
where
  owners (t : CTy) : List Nat :=
    (t.heldRegions.filter fun r => some r != c.movingHome.head?.join).filterMap (binderIn c)
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | k + 1, front, seen =>
    let new := uniq (front.filter (!seen.contains ·))
    if new.isEmpty then seen
    else go k (new.flatMap fun o => f.orig o ++ owners (c.locals.getD o default).ty) (seen ++ new)

/-- R-Escape (R-Loan where an ended loan explains it) where a value of type `t` holding `os`
depends on storage gone on this path (`value_deps`, `local_deps`): a node, or a non-copy value
not owned, among `regionReach`. `onlyRegions`: only where its origins alone reach none, which
`valueDeps` reports; without a type naming a region that is never. A loan that ended in what the
region's storage holds (`x.f = &y` of a `Ref`, then `&mut y`) is R-Loan as one the value holds. -/
def regionDeps (t : CTy) (os : List Nat) (own : Option Nat) (line : Nat) (onlyRegions := false) :
    M Unit := do
  let c ← getCtx
  let f ← getFlow
  let p ← prog
  let gone (o : Nat) : Bool :=
    let l := c.locals.getD o default
    some o != own && !f.get o && (l.kind.isNode || !isCopy p l.ty)
  let lost := (regionReach c f t os own).filter gone
  if lost.isEmpty then return
  let r := f.reach os
  if onlyRegions && r.any gone then return
  lossErr (if (c.lostLoan r).isNone then lost else r) line

/-- `local_deps`: what local `id` depends on, by its origins and its type. -/
def localDeps (id line : Nat) : M Unit := do
  regionDeps (← local_ id).ty (← origins id) (some id) line

/-- `check_deps`: what local `id` depends on must still be there, by its origins and by the
regions its type names (S6 R5). -/
def checkDeps (id : Nat) (line : Nat) : M Unit := do
  valueDeps (← origins id) (some id) line
  regionDeps (← local_ id).ty (← origins id) (some id) line true

/-- Whether a value of type `t` holds a type parameter's value or the answer type's where its
destruction reaches them (`drop_row`'s `params` and `unseen`): glue no type here names
(R-Unseen). -/
def CTy.unseenGlue : CTy → Bool
  | .param _ | .answer _ => true
  | .box t | .rbox _ t | .tracked _ t | .pool _ t => t.unseenGlue
  | .cons t ts => t.unseenGlue || ts.unseenGlue
  | _ => false

/-- Whether the drop glue destroying a value of type `t` runs can see a borrow it holds
(`glue_sees_borrows`): a `drop` body of a struct carrying one, in a field at any depth. -/
def glueSeesBorrows (p : Program) (t : CTy) : Bool :=
  (glueRowC p t).any fun sd => carriesBorrow p (.struct sd.name)

/-- Whether releasing a value of type `t` uses the borrows it holds (`release_sees_borrows`,
R-Loan clause 1, decision 7203) [from Rust's drop check, RFC 1238]: only code that can see them
does, glue that holds one (`glueSeesBorrows`) or glue whose type is unseen (`unseenGlue`).
Releasing storage alone reads no borrow. -/
def releaseSees (p : Program) (t : CTy) : Bool := glueSeesBorrows p t || t.unseenGlue

/-- `release_deps` where `destroy` releases local `id` at `line` and no glue it runs sees the
borrows it holds (`loans` false, decision 7203): an ended loan it holds is no use of it, and only
what it depends on past its dead generations must still be owned (R-Escape). -/
def releaseDeps (id line : Nat) : M Unit := do
  let c ← getCtx
  let f ← getFlow
  let p ← prog
  let gone (o : Nat) : Bool :=
    let l := c.locals.getD o default
    some o != some id && !f.get o && (l.kind.isNode || !isCopy p l.ty) && (c.endedLoan o).isNone
  if (regionReach c f (c.locals.getD id default).ty (f.orig id) (some id)).any gone then
    err "R-Escape" line

def capUse (c : CapInfo) (line : Nat) : M Unit := do
  if let some n := c.node then valueDeps [n] none line

/-- In `clauseWithTy`'s probe, the abstract answer `R` used as a concrete type fixes it. -/
def answerMeets (a b : CTy) : M Unit := do
  let some none := (← get).answerHint | return
  let concrete (t : CTy) : Bool :=
    !(t.isAnswer || t == .never || t == .err || t == .fresh || t.hasErr || t.hasAnswer)
  let t? := match a, b with
    | .answer _, t => if concrete t then some t else none
    | t, .answer _ => if concrete t then some t else none
    | _, _ => none
  if let some t := t? then modify fun s => { s with answerHint := some (some t) }

def expectTy (want got : CTy) (line : Nat) : M Unit := do
  let freshQ := got == .fresh && (match want with | .queue .. => true | _ => false)
  if got != .never && !freshQ && !want.hasErr && !got.hasErr && !want.same got then
    answerMeets want got
    err "W-Type" line

/-- A value nothing receives (R-Linear, W-ExplicitDrop); were it the abstract answer `R`, a
`forget` answer bound would drop it. -/
def droppedValue (t : CTy) (line : Nat) : M Unit := do
  let p ← prog
  let forget := [answerCause t .answerForget]
  if isLinear p t then errBlamed "R-Linear" line "discarded" forget
  else if mustDestroy p t then errBlamed "W-ExplicitDrop" line "discarded" forget

/-! ## Joins -/

/-- The routes known where paths `a` and `b` join (`merge`): those both say alike, and those of a loan
one path alone took, or the other holds no more. -/
def joinRoutes (c : Ctx) (a b : Flow) : List (Nat × Route) :=
  let alone (o : Flow) (l : Nat) : Bool :=
    (c.loans.lookup l).isSome && !o.origins.any (·.contains l)
  let kept := a.routes.filter fun (l, r) => b.routes.lookup l == some r || alone b l
  kept ++ b.routes.filter fun (l, _) => alone a l && (kept.lookup l).isNone

def mergePaths (a b : Flow) (line : Nat) : M Flow := do
  if a.dead then return b
  if b.dead then return a
  let n := max a.owned.size b.owned.size
  let bStores := b.stores.filter fun (h, o, _) => !a.stores.any fun (h', o', _) => h == h' && o == o'
  -- A missing owner is foreign, which joins to foreign.
  let owners := a.owners.filterMap fun (id, o) => (b.owners.lookup id).map fun q => (id, o.join q)
  let maybe := uniq (a.maybe ++ b.maybe ++ (List.range n).filter fun id => a.get id != b.get id)
  let mut out : Flow := { stores := a.stores ++ bStores, owners, maybe }
  let c ← getCtx
  for id in List.range n do
    let (x, y) := (a.get id, b.get id)
    if x != y && id < c.locals.size then
      let l := c.locals.getD id default
      if ← owes l then
        errBlamed (if isLinear (← prog) l.ty then "R-Linear" else "W-ExplicitDrop") line
          s!"`{l.name}` consumed on one path" [answerCause l.ty .answerForget]
    out := out.set id (x && y)
  for id in List.range (max a.origins.size b.origins.size) do
    let j := uniq (a.orig id ++ b.orig id)
    if !j.isEmpty then out := out.setOrig id j
  return { out with routes := joinRoutes c a b }

def mergeAborted (xs ys : List (Int × Flow)) (line : Nat) : M (List (Int × Flow)) := do
  let mut out := xs
  for (t, fb) in ys do
    match out.lookup t with
    | some fa =>
      let j ← mergePaths fa fb line
      out := out.map fun (t', f) => if t' == t then (t, j) else (t', f)
    | none => out := out ++ [(t, fb)]
  return out

/-! ## R-Edge, R-Loan -/

/-- R-Store where a scope end ends `nodes` on `state` (`scope_end_escape`'s referent holders,
decision 3664): the referents of the `&mut` parameters (`muts`, the unit's, weir's
`out_referents`) outlive every scope of the unit, so one holding a node that ends, the first, is
reported at its store if that node is among `ends` (the `let` ends of one block report it once),
unless its parameter holds that node itself (reported as a holder). None is judged on a dead path
(R-Escape clause 13), nor in a guard's code (`inGuard`) but on an abort landing in this unit
(`guardLands`): the exit check judges the others (`stored_through`). Returns the (referent, node)
pairs reported. -/
def referentEnd (muts : List (Nat × List Nat)) (state : Flow) (nodes ends : List Nat) (line : Nat) :
    M (List (Nat × Nat)) := do
  let c ← getCtx
  if state.dead || (c.inGuard && !c.guardLands) then return []
  let mut out := []
  for (p, rs) in muts do
    for r in rs do
      if let some x := (nodes.filter (state.orig r).contains).min? then
        if ends.contains x && !(state.orig p).contains x then
          err "R-Store" ((state.storeSite r x).getD line)
          out := out ++ [(r, x)]
  return out

/-- R-Escape for holders of copy locals an abort to `t` unwinds: reported at their store; R-Store
for the `&mut` parameters' referents (`referentEnd`). -/
def unwoundHolders (state : Flow) (t : Int) (line : Nat) : M Unit := do
  let sc ← inScope
  let mut ended := []
  for id in sc do
    let l ← local_ id
    if l.level > t && l.kind == .var && isCopy (← prog) l.ty then ended := ended ++ [id]
  if ended.isEmpty then return
  for id in sc do
    let l ← local_ id
    if l.level <= t then
      if let some x := (state.orig id).find? ended.contains then
        err "R-Escape" ((state.storeSite id x).getD line)
  let _ ← referentEnd (← getCtx).muts state ended ended line

/-- A storage node `id` depends on that `state` no longer owns. -/
def lostDep (state : Flow) (id : Nat) : M (Option Nat) := do
  let r := (state.reach (state.orig id)).filter (· != id)
  for o in r do
    let l ← local_ o
    if !state.get o && (l.kind.isNode || !isCopy (← prog) l.ty) then return some o
  return none

/-! ## Expression results and helpers -/

structure Info where
  ty : CTy
  eff : Eff := {}
  origins : List Nat := []
  /-- Whose continuations the value holds (R-Escape, Owners); foreign unless known. -/
  owner : Owner := .foreign
  deriving Inhabited

def Info.of (t : CTy) : Info := { ty := t }

/-- R-OnAbort on a guard block's check `gi` (`check_guard_block`): it is `()` or `!`, and takes
no A edge, since cleanup cannot unwind. -/
def guardBlockCheck (gi : Info) (g : Expr) : M Unit :=
  (if gi.ty == .unit || gi.ty == .never || gi.ty == .err then pure () else err "R-OnAbort" g.line) >>=
    fun _ => if gi.eff.aborts.isEmpty then pure () else
      errBlamed "R-OnAbort" ((gi.eff.edgeSite ONLY_A).getD g.line) "on_abort aborts"
        [gi.eff.abortsWhy fun _ => true]

/-- The mark a run of the guard with `outer` guards outside it leaves among the diagnostics, which
alone outlive a `probe`: `heldStart` takes it out. -/
def runMark (outer : Nat) : String := s!"ran {outer}"

/-- Marks a run of guard `g`, with `outer` guards outside it (`GuardFrame::ran`). -/
def markRun (g : GuardFrame) (outer : Nat) : M Unit :=
  if g.shares then err (runMark outer) 0 else pure ()

/-- `first`, a guard's check where it is written, then `rest`, its guarded expression's, which may
run the guard with `outer` guards outside it. Where they share a local (`shares`), `first`'s
diagnostics count only if no abort point ran the guard (`check_on_abort`). -/
def heldStart {α β} (shares : Bool) (outer : Nat) (first : M α) (rest : α → M β) : M β :=
  if shares then do
    let before := (← get).diags
    let a ← first
    let held := (← get).diags.drop before.length
    modify fun s => { s with diags := before }
    let b ← rest a
    modify fun s =>
      let (runs, own) := (s.diags.drop before.length).partition (·.rule == runMark outer)
      { s with diags := before ++ (own ++ if runs.isEmpty then held else []) }
    return b
  else first >>= rest

theorem heldStart_apart {α β} (outer : Nat) (first : M α) (rest : α → M β) :
    heldStart false outer first rest = first >>= rest := rfl

/-- Runs `m` and keeps only its diagnostics: the checker state is as before otherwise. -/
def probe {α} (m : M α) : M α := do
  let s0 ← get
  let r ← m
  modify fun s1 => { s0 with diags := s1.diags }
  return r

/-- Guard `g`, with the guards `outer` outside it, run on `state` at an abort point inside its
guarded expression (`run_guard`): its block checked by `blk` as code at its own site (its
scopes, level, `with`s, pending operands, what the code after it uses), on the ownership,
origins and loans the abort reaches it with. The abort paths recorded to `with`s inside the
guarded expression (at or above the guard's level) are set aside while it runs: a `with` of the
guard at one of their levels joins only its own body's paths, as weir's `check_with` sets the
earlier ones aside (`earlier`). Returns the flow it leaves; the lexical context, the flow and the
recorded abort paths are put back, the nodes its run made kept. -/
def runGuard (blk : Expr → M Info) (g : GuardFrame) (outer : List GuardFrame) (state : Flow) :
    M Flow := do
  markRun g outer.length
  let s0 ← get
  let c := s0.ctx
  modifyCtx fun c =>
    { c with
      scopes := c.scopes.drop (c.scopes.length - g.depth)
      level := g.level
      withs := c.withs.drop (c.withs.length - g.withs)
      guards := outer
      pending := c.pending.drop (c.pending.length - g.pending)
      later := g.later
      block := g.block
      keepBlock := g.keepBlock
      inGuard := true }
  modify fun s => { s with flow := state, aborted := s.aborted.filter (·.1 < g.level) }
  guardBlockCheck (← blk g.body) g.body
  let out ← getFlow
  modifyCtx fun c' =>
    { c' with
      scopes := c.scopes, level := c.level, withs := c.withs, guards := c.guards
      pending := c.pending, later := c.later, block := c.block, keepBlock := c.keepBlock
      inGuard := c.inGuard }
  modify fun s => { s with flow := s0.flow, aborted := s0.aborted }
  return out

/-- R-Loan when what `id` lost is an ended loan, else R-Escape (`lost_rule`). -/
def lostRule (o : Nat) : M String :=
  return if ((← getCtx).endedLoan o).isSome then "R-Loan" else "R-Escape"

/-- The instances of the `with`s inside a guarded expression of level `level`, and their states:
such a node is in no scope (`sc`). -/
def crossedIds (sc : List Nat) (locals : Array Local) (level : Int) : List Nat :=
  (List.range locals.size).filter fun id =>
    let l := locals.getD id default
    (l.kind == .inst || l.kind == .state) && decide (level ≤ l.level) && !sc.contains id

/-- `state` where an abort has left those `with`s, each ended on its way (`leave_with`'s `gone`). -/
def endCrossed (sc : List Nat) (locals : Array Local) (level : Int) (state : Flow) : Flow :=
  (crossedIds sc locals level).foldl (fun st x => st.set x false) state

/-- The state an abort to level `t` leaves (`unwind`): each guard it crosses has run, innermost
first, on the state the abort reaches it in (`runGuard`, checking its block with `blk`), after
the guarded expression's blocks around the abort point have ended; then the locals it unwinds
are gone. With it, each local it ends still owed where it ends it (`ends_owing`): a guarded
expression's block local where the crossing ends it, before that guard runs, and a local in scope
(`inScope`) at the path's end, after every crossed guard ran (R-Edge clause 3). A path that leaves
the code unit is not recorded, so its guard's run keeps only its diagnostics (`probe`), but where it
crosses another: that one finds what the first left, and the nodes the first made for it.
`.error none`: a crossed guard names a moved value (W-GuardMoved);
`.error (some rule)`: one names a value whose dependency is gone (`lostRule`). -/
def unwind (blk : Expr → M Info) (t : Int) : M (Except (Option String) (Flow × List Nat)) := do
  let f ← getFlow
  let mut state : Flow :=
    { owned := f.owned, origins := f.origins, stores := f.stores, owners := f.owners,
      routes := f.routes }
  let mut ended : List Nat := []
  let c ← getCtx
  let sc ← inScope
  let crossed := c.guards.zipIdx.filter (·.1.level > t)
  let kept := c.withs.contains t || 1 < crossed.length
  for (g, i) in crossed do
    let inner := (c.scopes.take (c.scopes.length - g.depth)).flatMap fun s => s.filterMap fun (_, b) =>
      match b with
      | .loc i => some i
      | .cap _ => none
    -- The guarded expression's block locals end here, and so do its operands pending at the
    -- abort point, which the guard, run at its site, cannot see.
    for x in inner ++ c.pending.take (c.pending.length - g.pending) do
      if state.get x && (← owes (← local_ x)) then ended := ended ++ [x]
      state := state.set x false
    state := endCrossed sc c.locals g.level state
    for id in g.touched do
      let l ← local_ id
      if !state.get id && !isCopy (← prog) l.ty then return .error none
      if let some o ← lostDep state id then return .error (some (← lostRule o))
      -- A copy local is never dead to `lostDep`; its block ended here all the same.
      if let some o := (state.reach (state.orig id)).find? inner.contains then
        return .error (some (← lostRule o))
    let run := runGuard blk g (c.guards.drop (i + 1)) state
    state ← if kept then run else probe run
  for id in List.range (← getCtx).locals.size do
    if ((← getCtx).locals.getD id default).level > t then
      if sc.contains id && state.get id && (← owes (← local_ id)) then ended := ended ++ [id]
      state := state.set id false
  return .ok (state, ended)

/-- A point of `release` or `enterBackings` (`visit`): what `walkVisits` collects. -/
def visit (kind : String) (line : Nat) : M Unit :=
  modify fun s => { s with visits := s.visits ++ [(kind, line)] }

/-- Whether implicitly dropping a value of type `t` releases an owner (`releases`, R-Owner
clauses 5, 10): an owner, a struct or enum holding one, or a clause's answer type `R` under a
bound that lets the clause drop it, which a `with` may make an owner (clause 8), when it needs no
`destroy`. -/
def releases (p : Program) (t : CTy) : Bool :=
  let held := match t with
    | .answer k => !k.copy
    | .owner _ => true
    | .struct n | .hstruct n _ => holdsOwner p (.struct n)
    | .enum n | .henum n _ => holdsOwner p (.enum n)
    | _ => false
  held && !mustDestroy p t

/-- A local (a `let` or a pending operand) whose drop may release an owner (`released_owner`):
some path into the point owns it (`may_own`). -/
def releasedOwner (id : Nat) : M Bool := do
  let l ← local_ id
  let f ← getFlow
  return (l.kind == .var || l.kind == .pending) && (f.get id || f.maybe.contains id) &&
    releases (← prog) l.ty

/-- An abort to level `t` unwinds the owners in scope above it (`unwind_on`'s `released`): each is
released where the abort is taken (`release` and `backing` visits at its declaration), and one
whose dependencies are gone there is R-Escape (`Unwound::Release`). The R-Loan entry of their
backings is not judged here: in the fragment a backing is the root's heap or an `Alloc`
parameter, whose state nothing borrows. -/
def unwindRelease (p : Program) (t : Int) (state : Flow) (line : Nat) : M Unit := do
  if !usesMut p then return
  if (← getFlow).dead then return
  -- The last declared first, each gone for those before it (R-Owner clause 13).
  let f ← getFlow
  for id in (← inScope).reverse do
    let l ← local_ id
    if l.level > t && (← releasedOwner id) then
      regionDeps l.ty (state.orig id) (some id) line
      visit "release" l.decl
      visit "backing" l.decl
      setOwned id false
  modifyFlow fun _ => f

theorem unwindRelease_free {p : Program} (h : usesMut p = false) (t state line) :
    unwindRelease p t state line = pure () := by
  simp [unwindRelease, h]

/-- An abort to level `t` stops at each `with` of this unit it crosses (`unwind_on`'s `stop`),
whose exit runs `finally` on the path there (`crossFinally`): the state the guards inside that
`with` leave (`unwind` to its level, its reports kept only, `probe`), with the abort's `line`. -/
def recordCrossing (blk : Expr → M Info) (t : Int) (line : Nat) : M Unit := do
  for w in (← getCtx).withs.filter (· > t) do
    if let .ok (st, _) ← probe (unwind blk w) then
      modify fun s => { s with crossing := s.crossing ++ [(w, st, line)] }

/-- R-Edge for A edges at one point: each abort is a path (`unwind`), and what it ends still owed,
judged where it ends it after the guards it crossed by then ran, is reported here; each abort to
a `with` of this unit is recorded as a path that `with` joins, and as a path stopped at each
`with` of this unit it crosses (`recordCrossing`). `site` names the point in the
message (weir tells such diagnostics apart by their column, which the model does not have). Each
failure needs the A edge, then (a `forget` answer bound) the ended value's need of destruction. -/
def edgeCheck (blk : Expr → M Info) (here : Eff) (site : String) (line : Nat) : M Unit := do
  for (t, _) in here.aborts do
    let abort := here.abortsWhy (· == t)
    if (← getFlow).dead then continue
    -- The guards it runs judge the `&mut` parameters' referents if it lands in this unit
    -- (`guard_lands`, `referentEnd`).
    let lands := (← getCtx).guardLands
    modifyCtx fun c => { c with guardLands := c.withs.contains t }
    let unwound ← unwind blk t
    recordCrossing blk t line
    modifyCtx fun c => { c with guardLands := lands }
    match unwound with
    | .error none => errBlamed "W-GuardMoved" line s!"{site}: guard" [abort]
    | .error (some rule) => errBlamed rule line s!"{site}: guard" [abort]
    | .ok (state, ended) =>
      -- Each owner the abort unwinds is released where it is taken (S6 R5).
      unwindRelease (← prog) t state line
      for id in ended do
        let l ← local_ id
        errBlamed (if isLinear (← prog) l.ty then "R-Edge" else "W-ExplicitDrop") line
          s!"{site}: A edge, `{l.name}` ended owed" [abort, answerCause l.ty .answerForget]
      if (← getCtx).withs.contains t then
        unwoundHolders state t line
        let ab := (← get).aborted
        let ab ← mergeAborted ab [(t, state)] line
        modify fun s => { s with aborted := ab }
      else if !(← getCtx).muts.isEmpty then
        -- A path leaving the unit, kept for the exit check of its `&mut` parameters, with why
        -- it is taken (`unwind_on`'s exit, `abort_why`).
        let exit : Flow := { origins := state.origins, stores := state.stores }
        let ab := (← get).aborted
        let joined := match ab.lookup OUTER with
          | some prev => prev.joinExit exit
          | none => exit
        modify fun s => { s with aborted := (ab.filter (·.1 != OUTER)) ++ [(OUTER, joined)] }
        modifyCtx fun c => { c with exitWhy := uniq (c.exitWhy ++ abort) }

/-- R-Loan for the clause's or `finally`'s own state, which a use lends to code that may enter
the instance: a live borrow of `self`, or one the code stored into `*self` (`keptReach`),
conflicts; under a `shared` receiver only an exclusive one (Mode, `Borrower::of`): one whose
type reaches an `&mut`. -/
def selfConflict (shared : Bool) (blame : Blame) (site : String) (line : Nat) : M Unit := do
  let some s := (← getCtx).selfState | return
  let p ← prog
  let lv ← live
  for id in lv do
    if (← reach (← origins id)).contains s && (!shared || hasMutBorrow p (← local_ id).ty) then
      errBlamed "R-Loan" line s!"{site}: borrow of `self`" blame
  for (ex, r) in keptBorrowers p (← getCtx) (← getFlow) lv do
    if r.contains s && (!shared || ex) then errBlamed "R-Loan" line s!"{site}: borrow of `self`" blame

/-- The node standing for every earlier variant of variant node `v`, which stays dead
(`generation`). -/
def replacedNode (v : Nat) : M Nat := do
  if let some g := (← getCtx).replaced.lookup v then return g
  let l ← local_ v
  let g ← newLocal ⟨l.name, .replaced, .unit, l.level, l.decl⟩ false []
  modifyCtx fun c => { c with replaced := c.replaced ++ [(v, g)] }
  return g

/-- R-Footprint clause 4: a write that may change a shape in `targets` changes one behind each
`&mut` parameter it could be written through at entry (`note_shape_write`). -/
def noteShapeWrite (targets : List Nat) : M Unit := do
  if (← getCtx).foots.isEmpty then return
  let upd (pf : ParamFoot) : ParamFoot :=
    if pf.written.any targets.contains then { pf with moves := true } else pf
  modifyCtx fun c => { c with foots := c.foots.map upd }

/-- A write that may change a variant of the storage `targets` (`retire_variants`): what borrows
into a payload of it depends on the dead generation of its variant node from here. -/
def retireVariants (targets : List Nat) : M Unit := do
  noteShapeWrite targets
  for t in targets do
    if let some v := (← getCtx).variants.lookup t then
      let g ← replacedNode v
      modifyFlow (renameOrigin v g)

/-- W-Move: in `finally`, re-entering a clause that reads a field `finally` moved out. -/
def reentryCheck (line : Nat) : M Unit := do
  let c ← getCtx
  let some fs := c.selfFields | return
  for f in c.reentry do
    if let some id := fs.lookup f then
      if !(← owned id) then err "W-Move" line

/-- What a `resume` or `cancel` in context `c` takes besides its body's edges (`drive`'s result):
its loans, and the scheduling point its body's entry is (`Unseen::Opaque`), which the code that runs
this code inherits only outside a suspending clause: a suspending clause's perform is one by its
own S edge (decision 2181). -/
def driveEff (c : Ctx) (loans : List (Nat × Nat × Bool)) : Eff :=
  if c.clause.any (suspends ·.kind) then { loans } else { loans, sched := true, whySched := [.fixed] }

/-- R-Edge at a point taking `here`'s edges: A (above), and R-Loan at a scheduling point inside a
clause or `finally` (`point_check`, `own_entry`): an outer S edge may start a task that enters
this instance while an exclusive clause holds its state; under a `shared` receiver any scheduling
point lets the caller's pending children enter it, so it conflicts with an `&mut` borrow of
`self` (blamed on an S edge's causes, or, with none, on the point's `sched` causes, decision
2202). In `finally`, the point's code enters the own instance's clauses as it starts (its own
capability, or a resumed or cancelled body), before its abort paths (decision 844). -/
def pointCheck (blk : Expr → M Info) (here : Eff) (site : String) (line : Nat) : M Unit := do
  let c ← getCtx
  if c.ownCap.any here.enters.contains then
    reentryCheck line
    -- Its clauses write the fields the handler declares `mut` (R-SharedState): a write of `self`.
    if c.ownWrites then retireVariants c.selfStorage
  edgeCheck blk here site line
  let c ← getCtx
  if here.susp.isEmpty && !here.sched then return
  let some cl := c.clause | return
  if cl.shared then
    if here.susp.isEmpty then
      selfConflict true [here.schedWhy] s!"a scheduling point inside {site}" line
    else selfConflict true [here.suspWhy fun _ => true] s!"{site}'s S edge" line
  else if here.susp.any (·.1 < cl.base) then
    errBlamed "R-Loan" line s!"{site}: outer S edge" [here.suspWhy (· < cl.base)]

/-- `pointCheck`'s R-Loan for what the point hands its code (`own_entry`'s `handed`, `Met`): in
a `shared` clause, at a scheduling point, a handed value that may write `self`'s state lends it
to the caller's pending children as a live borrow does. `handed` pairs each value's origins with
whether it is exclusive: an `&mut` by its type (a call's or perform's arguments, `Met::Typed`), or
any value whose type the point does not know (a destroyed value, `new`'s, `Met::Untyped`,
decision 147). -/
def handedConflict (here : Eff) (handed : List (Bool × List Nat)) (site : String) (line : Nat) :
    M Unit := do
  if here.susp.isEmpty && !here.sched then return
  let c ← getCtx
  let some cl := c.clause | return
  if !cl.shared then return
  let some s := c.selfState | return
  let (what, blame) := if here.susp.isEmpty then (s!"a scheduling point inside {site}", here.schedWhy)
    else (s!"{site}'s S edge", here.suspWhy fun _ => true)
  for (ex, os) in handed do
    if ex && (← reach os).contains s then
      errBlamed "R-Loan" line s!"{what}: an argument borrows `self`" [blame]

/-- What a borrow of `ci`'s state node may be a loan of here: `ci` alone where its clauses are
known (an op result borrowing a Δ_inst instance's state also reaches the node of each Δ_inst
instance in scope, `opDeps`), else `ci` and its whole Δ_inst (`node_lent`). -/
def nodeLent (ci : CapInfo) : List (Nat × Fact) :=
  if ci.results.isSome then [(ci.uid, ci.excl)] else ci.lent

/-- The instances of `lent` that `entered` enters (`hits`). -/
def hits (lent : List (Nat × Fact)) (entered : List Nat) : List (Nat × Fact) :=
  lent.filter fun (u, _) => entered.contains u

/-- The instances of `lent` whose mode a borrow, exclusive if `excl`, conflicts with: every one
under an exclusive borrow, else the exclusive ones (`conflicting`). -/
def conflicting (lent : List (Nat × Fact)) (excl : Bool) : List Nat :=
  lent.filterMap fun (u, f) => if excl || !f.isEmpty then some u else none

/-- R-Loan for a borrow, exclusive if `excl`, that a use entering the instances `hit` it may be a
loan of meets: in their modes (Mode), it conflicts under any exclusive one, under `shared` ones
only if it is exclusive. Blamed on their exclusive receivers. -/
def reportLoan (hit : List (Nat × Fact)) (excl : Bool) (msg : String) (line : Nat) : M Unit := do
  let modes := uniq (hit.flatMap (·.2))
  if excl then
    if modes.isEmpty then errMsg "R-Loan" line msg else errBlamed "R-Loan" line msg [[.fixed]]
  else if !modes.isEmpty then errBlamed "R-Loan" line msg [modes]

/-- The clauses of an instance a use enters may keep what its fields borrow there (a borrow held
across `resume`, an op result), so the instance depends on it from then on, like any value's
origins: its node gains what its origins reach now (`entry_check`, decision 344). -/
def keepEntered (here : Eff) : M Unit := do
  for (_, ci) in ← scopeCaps do
    let some nd := ci.node | continue
    if !here.enters.contains ci.uid then continue
    let os ← origins nd
    let lent := (← reach os).filter fun x => x != nd && !os.contains x
    if !lent.isEmpty then modifyFlow fun f => f.setOrig nd (os ++ lent)

/-- R-Loan at a use that may enter the instances `here.enters`: no borrow of one's state may be
live across it, stored into a parameter's referent or `*self` (`keptReach`), or handed to it; a
handed value may be an exclusive borrow (decision 147). Returns the loans only the caller can
check, by instance (a summary keeps capability parameters'). -/
def entryLoans (here : Eff) (args : List (List Nat)) (line : Nat) : M (List (Nat × Nat × Bool)) := do
  let caps ← scopeCaps
  let c ← getCtx
  let p ← prog
  let mut out := []
  for (n, ci) in caps do
    let s? := match ci.state with
      | some s => some s
      | none => if c.ownCap == some ci.uid then c.selfState else none
    let some s := s? | continue
    -- A borrower is exclusive where its type reaches an `&mut` (`Borrower::excl`).
    let mut held := false
    let mut heldExcl := false
    let lv ← live
    for id in lv do
      if (← reach (← origins id)).contains s then
        if hasMutBorrow p (← local_ id).ty then heldExcl := true else held := true
    for (ex, r) in keptBorrowers p (← getCtx) (← getFlow) lv do
      if r.contains s then
        if ex then heldExcl := true else held := true
    -- A `with`'s instance holds what its fields borrow until the `with` ends (R-Loan clause 16).
    for (_, w) in caps do
      let some nd := w.node | continue
      if !w.withHeld || !(← owned nd) then continue
      if (← reach (← origins nd)).contains s then
        if hasMutBorrow p (← local_ nd).ty then heldExcl := true else held := true
    let mut excl := false
    for a in args do
      if (← reach a).contains s then excl := true
    if !held && !heldExcl && !excl then continue
    let lent := nodeLent ci
    let hit := hits lent here.enters
    if !hit.isEmpty then
      if held then reportLoan hit false s!"borrow of `{n}`'s state" line
      if heldExcl then reportLoan hit true s!"exclusive borrow of `{n}`'s state" line
      if excl then reportLoan hit true s!"handed borrow of `{n}`'s state" line
    -- By instance: a `with`'s clause check sees a capability parameter of the code around it
    -- only through a Δ_inst's `reach` (`exportLoans` keeps parameters).
    for u in conflicting lent (excl || heldExcl) do
      for b in here.enters do
        if b != u then out := out ++ [(u, b, excl || heldExcl)]
  return out

/-- The entry of the instances `here.enters` (`entry_check`): they first keep what their fields
reach (`keepEntered`), then R-Loan (`entryLoans`). -/
def entryCheck (here : Eff) (args : List (List Nat)) (line : Nat) : M (List (Nat × Nat × Bool)) := do
  keepEntered here
  entryLoans here args line

/-- The abort paths stopped at the `with` at level `w` (`recordCrossing`), at its exit
(`unwind_past`): on each, `finally`, of effect `fin`, runs on the path's own state with nothing
held (`leave_with`'s `exit`), what instance `used`'s fields borrow still owned, asked at the abort
(`state_lost`, `ended_state_loan`), its entry and its point reported only (`probe`, decision 3751). The
paths stopped at the `with`s outside it stay, with those set aside before its body (`earlier`). -/
def crossFinally (blk : Expr → M Info) (fin : Eff) (used : Option CapInfo) (w : Int)
    (earlier : List (Int × Flow × Nat)) (line : Nat) : M Unit := do
  let cross := (← get).crossing
  modify fun s => { s with crossing := cross.filter (·.1 != w) ++ earlier }
  for (w', st, at_) in cross do
    if w' == w then
      probe do
        modifyFlow fun _ => st
        if let some ci := used then capUse ci at_
        let _ ← entryCheck fin [] line
        pointCheck blk fin "finally" line

/-- R-Loan at `resume` and `cancel`: the body runs on `self`'s state, lent in the receiver's
mode, and may enter Δ_inst (decision 146). -/
def lendCheck (what : String) (line : Nat) : M (List (Nat × Nat × Bool)) := do
  let c ← getCtx
  if let some cl := c.clause then selfConflict cl.shared [] what line
  let enters := (← scopeCaps).filterMap fun (_, ci) =>
    if ci.state.any c.instStates.contains then some ci.uid else none
  entryCheck { enters } [] line

/-- Holds an evaluated operand its parent has not consumed yet (R-Edge sees it). -/
def hold (t : CTy) (os : List Nat) (line : Nat) : M Unit := do
  if t.plain then return
  let c ← getCtx
  let id ← newLocal ⟨"pending", .pending, t, c.level, line⟩ true os
  modifyCtx fun c => { c with pending := id :: c.pending }

/-- The parent takes the values held since `mark`: their pending locals hold nothing more. -/
def release (mark : Nat) : M Unit := do
  let c ← getCtx
  let n := c.pending.length - mark
  for id in c.pending.take n do
    setOwned id false
    modifyFlow (·.setOrig id [])
  modifyCtx fun c => { c with pending := c.pending.drop n }

/-! ## Places -/

/-- `self` whole, in `finally` or drop glue: every field must still be there; the first one moved
is W-Move (`place_walk`). -/
def selfFieldsHere (line : Nat) : List (String × Nat) → M Unit
  | [] => pure ()
  | (_, id) :: rest => do
    if !(← owned id) then
      let l ← local_ id
      movedUse l.name l.ty line
    else selfFieldsHere line rest

/-- The identity the code unit's `_` has in its body (`ambient_id`): `heap` in `main`. -/
def ambientId : M String := return if (← get).checking == "fn:main" then "heap" else "_"

/-- The region parameters `<r: region>` of the function being checked (S6 R6): each names
itself in its body (R-Home clause 6). -/
def unitRegions : M (List String) := do
  let u := (← get).checking
  if !u.startsWith "fn:" then return []
  return ((fnDecl (← prog) (u.drop 3).toString).map fun f => f.regions.map (·.1)).getD []

/-- A use of `self` checks what its storage holds, as a parameter's use checks its own
(`self_held`): the state's node and `*self`, whose stand-ins a handler's state does not hold
(decision 7315). -/
def selfHeld (line : Nat) : M Unit := do
  let c ← getCtx
  if let some s := c.selfState then localDeps s line
  if let some d := c.selfDeps then localDeps d line

/-- The type of a place without moving it, and whether it is rooted at a clause's `self`. A
field step auto-dereferences its base to a struct (`place_walk`, `deref_struct`); drop glue's
`self.f` is a field of the struct it destroys, whose moved-out fields are W-Move. -/
def placeTy (q : Place) (line : Nat) : M (CTy × Bool) := do
  let c ← getCtx
  let p ← prog
  match q with
  | .var "self" =>
    selfFieldsHere line (c.selfFields.getD [])
    selfHeld line
    match c.selfTy, c.clause with
    | some t, _ => return (t, false)
    | none, some _ => return (.struct "self", true)
    | none, none => err "W-Name" line; return (.err, false)
  | .var x =>
    match ← lookupLocal x with
    | some id =>
      let l ← local_ id
      if !(← owned id) && !isCopy p l.ty then movedUse x l.ty line
      checkDeps id line
      return (l.ty, false)
    | none => err "W-Name" line; return (.err, false)
  | .selfField f =>
    selfHeld line
    match c.selfTy, c.clause with
    | some t, _ =>
      if let some id := (c.selfFields.getD []).lookup f then
        if !(← owned id) then err "W-Move" line
      match derefStruct p t with
      | none => err "W-Type" line; return (.err, false)
      | some s =>
        match fieldTy p s f with
        | some ft => return (ft.atHome (← ambientId) ((derefHome t).getD "home"), false)
        | none => err "W-Name" line; return (.err, false)
    | none, some cl =>
      if let some id := (c.selfFields.getD []).lookup f then
        if !(← owned id) then err "W-Move" line
      match cl.fields.find? (·.name == f) with
      | some fp => return (CTy.of fp.ty, true)
      | none => err "W-Name" line; return (.err, true)
    | none, none => err "W-Name" line; return (.err, false)
  | .deref r =>
    let (t, _) ← placeTy r line
    match t with
    | .ref u | .refMut u | .box u | .rbox _ u | .rref _ u => return (u, false)
    | .never => return (.never, false)
    -- `*g` of a `Gen` handle names no `Panic` capability (`gen_node_site`, R-GenCheck).
    | .gen _ u => errMsg "R-GenCheck" line "`*g` on a `Gen` handle names a `Panic` capability"; return (u, false)
    | .err => return (.err, false)
    | _ => err "W-Type" line; return (.err, false)
  | .field r f =>
    let (t, fromSelf) ← placeTy r line
    -- An already-reported value (typed `!`) projects silently.
    if t == .never || t == .err then return (t, fromSelf)
    match derefStruct p t with
    | none => err "W-Type" line; return (.err, fromSelf)
    | some s =>
      match fieldTy p s f with
      | some ft => return (ft.atHome (← ambientId) ((derefHome t).getD "home"), fromSelf)
      | none => err "W-Name" line; return (.err, fromSelf)
  | .gen _ r =>
    -- `*[pa] g`: the node in place (its panic site is `placeGenSites`'s).
    let (t, _) ← placeTy r line
    match t with
    | .gen _ u => return (u, false)
    | .never => return (.never, false)
    | .err => return (.err, false)
    | _ => err "W-Type" line; return (.err, false)

/-- A place's declared type, without `placeTy`'s checks (`none`: not a typed place). -/
def placeDeclTy : Place → M (Option CTy)
  | .var x => do
    match ← lookupLocal x with
    | some id => return some (← local_ id).ty
    | none => return none
  | .selfField f => do
    let c ← getCtx
    match c.selfTy with
    | some t => return fieldIn (← prog) (← ambientId) t f
    | none =>
      match c.clause with
      | some cl => return (cl.fields.find? (·.name == f)).map (CTy.of ·.ty)
      | none => return none
  | .deref r => do
    match ← placeDeclTy r with
    | some (.ref u) | some (.refMut u) | some (.box u) | some (.rbox _ u) | some (.rref _ u) =>
      return some u
    | _ => return none
  | .field r f => do
    match ← placeDeclTy r with
    | some t => return fieldIn (← prog) (← ambientId) t f
    | none => return none
  | .gen _ r => do
    match ← placeDeclTy r with
    | some (.gen _ u) => return some u
    | _ => return none

/-- Whether a write to `q` goes through an `&T` (`shared_write`, W-Type clause 15): a dereference,
or a field step's auto-dereference, of a shared borrow on its path, after any `Ref`: one read out
of shared storage is a copy, whose target may be written (decision 124). -/
def placeShared : Place → M Bool
  | .var _ | .selfField _ => return false
  | .deref r => do
    match ← placeDeclTy r with
    | some (.ref _) => return true
    | some (.rref ..) => return false
    | _ => placeShared r
  | .field r _ => do
    let t := (← placeDeclTy r).getD .unit
    if t.autoHandle then return sharedHopR false t
    if ← placeShared r then return true
    return sharedHop t
  | .gen .. => return false
where
  sharedHop : CTy → Bool
  | .ref _ => true
  | .refMut t | .box t | .rbox _ t => sharedHop t
  | _ => false

/-- One dereference on `pure_place`'s walk (`PurePlace::deref`), from storage frozen (`fz`, its
`shared` set) or crossed (`cr`) to what a pointer of type `t` reaches; `none` past a non-pointer.
An `&T` freezes and crosses; a `Ref` or a `Gen` crosses and unfreezes, its target being a copy's
(decision 124); an `&mut` dereferenced after a crossing on an unfrozen path is a shared borrow
there (`Frozen::Handle`, K1, design decision 82); an `&mut` or a box otherwise keeps both. -/
def derefK (fz cr : Bool) : CTy → Option (Bool × Bool)
  | .ref _ => some (true, true)
  | .refMut _ => some (if cr && !fz then (true, true) else (fz, cr))
  | .box _ | .rbox .. => some (fz, cr)
  | .rref .. | .gen .. => some (false, true)
  | _ => none

/-- A field step's auto-dereference on `pure_place`'s walk: `derefK` through every pointer of `t`
down to the struct. -/
def autoK (fz cr : Bool) : CTy → Option (Bool × Bool)
  | .struct _ | .hstruct .. => some (fz, cr)
  | .ref u => autoK true true u
  | .refMut u => if cr && !fz then autoK true true u else autoK fz cr u
  | .box u | .rbox _ u => autoK fz cr u
  | .rref _ u | .gen _ u => autoK false true u
  | _ => none

/-- `pure_place`'s frozen and crossed flags of `q` (`PurePlace::shared` set, `crossed`): the path
dereferenced an `&T`, a `Ref` or a `Gen`, or starts at a `shared` receiver's state in a clause
(not `finally`), which every clause entered beside this one reaches (K1). `none` where a type on
the path is unknown or no pointer is dereferenced. -/
def placeK : Place → M (Option (Bool × Bool))
  | .var _ => return some (false, false)
  | .selfField _ => do
    let c ← getCtx
    match c.selfTy, c.clause with
    | some t, _ => return autoK false false t
    | none, some cl => return some (false, cl.shared && cl.base != BELOW_OUTER)
    | none, none => return none
  | .deref r => do
    match ← placeK r, ← placeDeclTy r with
    | some (fz, cr), some t => return derefK fz cr t
    | _, _ => return none
  | .field r _ => do
    match ← placeK r, ← placeDeclTy r with
    | some (fz, cr), some t => return autoK fz cr t
    | _, _ => return none
  | .gen _ g => do
    match ← placeK g, ← placeDeclTy g with
    | some (fz, cr), some t => return derefK fz cr t
    | _, _ => return none

/-- Whether `q` is frozen past a crossing (`Frozen::Handle`, K1): a write through it writes
through an `&mut` that is a shared borrow there. Without an `&mut` (`usesMut`) no path
dereferences one past a crossing (`handleFrozen_free`). -/
def handleFrozen (p : Program) (q : Place) : M Bool := do
  if !usesMut p then return false
  return ((← placeK q).map (·.1)).getD false

theorem handleFrozen_free {p : Program} (h : usesMut p = false) (q : Place) :
    handleFrozen p q = pure false := by
  simp [handleFrozen, h]

/-- Whether `q` lies in shared-reached storage (`PurePlace::shared` or `crossed`, K1), whose copy
values reaching an `&mut` are not copied out. Without an `&mut` (`usesMut`) none reaches one
(`handleCrossed_free`). -/
def handleCrossed (p : Program) (q : Place) : M Bool := do
  if !usesMut p then return false
  return ((← placeK q).map fun (fz, cr) => fz || cr).getD false

theorem handleCrossed_free {p : Program} (h : usesMut p = false) (q : Place) :
    handleCrossed p q = pure false := by
  simp [handleCrossed, h]

/-- W-Type: a write (assignment, `&mut`, `match &mut`, `push`/`pop`) through an `&T`, or through
an `&mut` reached past a handle or a `shared` receiver's state (`shared_write`, K1). -/
def sharedWrite (q : Place) (line : Nat) : M Unit := do
  if (← placeShared q) || (← handleFrozen (← prog) q) then err "W-Type" line

/-- `*r = v`'s `shared_write` where `r` holds an `&mut`: through an `&T` before it, or past a
crossing (K1). -/
def derefFrozen (r : Place) : M Bool := do
  if ← placeShared r then return true
  handleFrozen (← prog) (.deref r)

/-- The copy-out judgement's value side (`copy_out`, W-Type clause 15): a copy of `t` that reaches
an `&mut` on no shared-reached path of its own (`exclusiveMut`); a handle or an `&` read out
writes nothing the place does not. -/
def copiesMut (p : Program) (t : CTy) : Bool :=
  isCopy p t && exclusiveMut p t

/-- W-Type: a copy value reaching an `&mut`, read out of storage behind an `&T`, would write what
the shared borrow freezes, and one read out of shared-reached storage what other copies reach
(`frozen_copy`, W-Type clause 15, K1). -/
def frozenCopy (q : Place) (t : CTy) (line : Nat) : M Unit := do
  let p ← prog
  if copiesMut p t then
    if (← placeShared q) || (← handleCrossed p q) then err "W-Type" line

/-- W-Type: `gen_get`'s copy of node type `t` out of a `Gen` node, storage every copy of the handle
reaches (`node_copy`, W-Type clause 15). Only `gen_get` (`usesMut`) reaches it. -/
def nodeCopy (t : CTy) (line : Nat) : M Unit := do
  if copiesMut (← prog) t then err "W-Type" line

/-- A value named for consumption (`destroy`, `discard`, `forget`, `drop_empty`, `resume`). -/
def ownedValue (x : String) (line : Nat) : M (Option (Nat × CTy)) := do
  match ← lookupLocal x with
  | some id =>
    if !(← owned id) then
      movedUse x (← local_ id).ty line
      return none
    checkDeps id line
    return some (id, (← local_ id).ty)
  | none =>
    err "W-Name" line
    return none

/-- `ownedValue` without its dependency check, the caller's (`owned_local`): `destroy` judges it
by what the release uses (`releaseCheck`). -/
def ownedLocal (x : String) (line : Nat) : M (Option (Nat × CTy)) := do
  match ← lookupLocal x with
  | some id =>
    if !(← owned id) then
      movedUse x (← local_ id).ty line
      return none
    return some (id, (← local_ id).ty)
  | none =>
    err "W-Name" line
    return none

/-- What `destroy` of local `id` of type `t` at `line` depends on (`check_destroy`'s
`release_deps`): an ended loan it holds is a use only where the release sees it (`releaseSees`,
decision 7203), else only the storage it depends on must still be owned (`releaseDeps`). Then
R-Escape clause 4 (decision 12631): a value reaching its own node, a loan of its own storage, is
moved into glue that sees it (`release_sees_borrows`, `glue_seeing`), which would read the place
it was moved out of. -/
def releaseCheck (p : Program) (id : Nat) (t : CTy) (line : Nat) : M Unit := do
  let c ← getCtx
  let f ← getFlow
  (if (c.lostLoan (f.reach (f.orig id))).isNone || releaseSees p t then checkDeps id line
    else releaseDeps id line)
  if releaseSees p t && (f.reach (f.orig id)).contains id then
    let x := (← local_ id).name
    errMsg "R-Escape" line s!"destroying `{x}` runs drop glue that can see a borrow on its value, moved out of `{x}`, but `{x}` may hold a borrow of its own storage, which that glue could read where `{x}` was"

/-- Reading a variable copies a copy value and moves anything else (W-Move, R-Escape). -/
def checkVar (x : String) (line : Nat) : M Info := do
  if x == "self" then
    err "W-Type" line
    return .of .err
  match ← lookup x with
  | some (.loc id) =>
    let l ← local_ id
    let os ← origins id
    checkDeps id line
    if !isCopy (← prog) l.ty then
      if !(← owned id) then movedUse x l.ty line
      setOwned id false
    let owner := ((← getFlow).owner id).ofRead
    return { ty := l.ty, origins := os, owner }
  | some (.cap c) =>
    -- A `fix` instance cannot be moved; only a bound is `fix` in the fragment.
    err (if c.sig.fixed then "R-NoMove" else "W-Cap") line
    return .of .err
  | none =>
    err "W-Name" line
    return .of .err

/-- K4 [from Rust: a reborrow through `&'a mut &'b mut T` lives for `'a`]: the field of `self` a
borrow of `q` reaches its storage from through fields, `&mut`s and boxes only
(`unique_self_field`). Such a reborrow is a borrow of the state holding that `&mut` (R-Loan
clause 3), as `&self.f` is: `none` once the path dereferences anything else (an `&`, a handle),
past which nothing writes through the state and the reborrow keeps the target's origins. -/
def uniqueSelfField (p : Program) (c : Ctx) : Place → Option String
  | .selfField f => some f
  | .field q _ => uniqueSelfField p c q
  | .deref q =>
    match c.placeTyOf p q with
    | some (.refMut _) | some (.box _) | some (.rbox _ _) => uniqueSelfField p c q
    | _ => none
  | _ => none

/-- The field of `self` whose origins a borrow of `self` path `q` takes (`place_origins`): the
one its path of fields starts with (`placeSelfPath`), else the one it reaches through `&mut`s and
boxes (`uniqueSelfField`). A program without `&mut` or box dereferences neither
(`selfOriginField_free`). -/
def selfOriginField (p : Program) (c : Ctx) (q : Place) : Option String :=
  match placeSelfPath q with
  | some f => some f
  | none => if usesMut p then uniqueSelfField p c q else none

theorem selfOriginField_free {p : Program} (h : usesMut p = false) (c q) :
    selfOriginField p c q = placeSelfPath q := by
  unfold selfOriginField; cases placeSelfPath q <;> simp [h]

/-- Origins of `&q`: its root and what the root reaches, or only the latter through a borrow;
a path of `self` depends on what the fields borrow, a path of fields of it, or one reaching a
field's storage through `&mut`s and boxes (`selfOriginField`), also on the state and, in `finally`
and drop glue, on the field's own node, and `self` whole on the state and every field's node
(`self_origins`). -/
def placeOrigins (q : Place) : M (List Nat) := do
  let c ← getCtx
  if placeSelfRooted q then
    let p ← prog
    let base := c.selfDeps.toList
    let owned := c.selfFields.getD []
    return match selfOriginField p c q, q with
      | some f, _ => base ++ c.selfState.toList ++ (owned.lookup f).toList
      | none, .var _ => base ++ c.selfState.toList ++ owned.map (·.2)
      | none, _ => base
  match placeRoot q with
  | none => return []
  | some x =>
    match ← lookupLocal x with
    | none => return []
    | some id =>
      let r ← reach (← origins id)
      let l ← local_ id
      let isRef := match l.ty with | .ref _ | .refMut _ => true | _ => false
      let isVar := match q with | .var _ => true | _ => false
      return if isRef && !isVar then r else uniq (r ++ [id])

/-- The storage boundaries a place passes, step by step from the leaf, each step's innermost
first (`visit_cells`): a `Gen` node's or `Ref` target's region (`some r`), whose binder holds
what is stored there, or a borrow's referent (`none`). A store lands in the first; a read carries
what each region's binder holds. -/
def storageCells : Place → M (List (Option String))
  | .field b _ => do
    let rest ← storageCells b
    return (((← placeDeclTy b).map CTy.autoCells).getD []).reverse ++ rest
  | .deref b => do
    let rest ← storageCells b
    match ← placeDeclTy b with
    | some (.rref r _) => return some r :: rest
    | some (.ref _) | some (.refMut _) => return none :: rest
    | _ => return rest
  | .gen _ g => do
    let rest ← storageCells g
    match ← placeDeclTy g with
    | some (.gen r _) => return some r :: rest
    | _ => return rest
  | _ => return []

/-- Whether a shared borrow of a place is one of a pool node: it lies in the node, or behind an
`&mut` the node holds, with no `&` or `Ref` past the node (`borrows_node`). -/
def borrowsNode : Place → M Bool
  | .field b _ => do
    if ((← placeDeclTy b).map CTy.autoShared).getD false then return false else borrowsNode b
  | .deref b => do
    match ← placeDeclTy b with
    | some (.rref ..) | some (.ref _) => return false
    | _ => borrowsNode b
  | .gen _ _ => return true
  | _ => return false

/-- What a value of `t` read out of a node of pool region `r` or a `Ref` target of region `r`
reaches besides the handle it is read through (`stored_in`, R-Store clause 3): what every store
there gave the region's binder, which every copy of the handle reaches; nothing for a value that
holds no borrow. -/
def storedIn (r : String) (t : CTy) : M (List Nat) := do
  if !carriesBorrow (← prog) t then return []
  match binderIn (← getCtx) r with
  | some id => reach (← origins id)
  | none => return []

/-- `storedIn` over the regions `rs`. -/
def storedInAll (t : CTy) : List String → M (List Nat)
  | [] => return []
  | r :: rs => return (← storedIn r t) ++ (← storedInAll t rs)

/-- Origins `os` of a value read out of place `q`, without the marks of the borrow the place reaches
through where the value borrows only inside a type parameter's: it holds what the storage held,
not a borrow of it (R-Store clause 19; the end of `root_read`). -/
def valueRead (q : Place) (os : List Nat) : M (List Nat) := do
  let p ← prog
  let c ← getCtx
  let some x := placeRoot q | return os
  let some id ← lookupLocal x | return os
  match (← local_ id).ty with
  | .ref _ | .refMut _ =>
    match ← placeDeclTy q with
    | some t =>
      let f ← getFlow
      return if borrowsConcretely p t then os else pastBorrow p c f os
    | none => return os
  | _ => return os

/-- Origins of a value read out of a place: what its root reaches now, and, past a handle, what
stores through other copies of it gave each region the path passes (`storedIn`). A program that
names no `Ref` or `Gen` (`usesMut`) passes none, and marks no parameter's borrow
(`valueRead`). -/
def readOrigins (q : Place) : M (List Nat) := do
  let c ← getCtx
  let root ← if placeSelfRooted q then pure c.selfDeps.toList else
    match placeRoot q with
    | none => pure []
    | some x =>
      match ← lookupLocal x with
      | none => pure []
      | some id => reach (← origins id)
  match q with
  | .var _ | .selfField _ => return root
  | _ =>
    if !usesMut (← prog) then return root
    let rs := (← storageCells q).filterMap id
    if rs.isEmpty then return (← valueRead q root)
    match ← placeDeclTy q with
    | some t => valueRead q (uniq (root ++ (← storedInAll t rs)))
    | none => return root

/-! ## Enum payloads (R-ShapeStable) -/

/-- A node the shape check reports rather than the escape checks (`shape_node`). -/
def shapeNode (x : Nat) : M Bool := do
  match (← local_ x).kind with
  | .variant | .replaced | .shared => return true
  | _ => return false

/-- The storage a borrow of `q` points into and a write to it lands in (`place_storage`): its
root, and what the root borrows when the place may reach through a borrow it holds; for a path
of `self`, the handler's state and what its fields borrow. -/
def placeStorage (q : Place) : M (List Nat) := do
  let c ← getCtx
  if placeSelfRooted q then return c.selfState.toList ++ c.selfDeps.toList
  match placeRoot q with
  | none => return []
  | some x =>
    match ← lookupLocal x with
    | none => return []
    | some id =>
      if let .var _ := q then return [id]
      let l ← local_ id
      let out := match l.ty with
        | .ref _ | .refMut _ => []
        | _ => [id]
      if carriesBorrow (← prog) l.ty then return uniq (out ++ (← reach (← origins id)))
      return out

/-- A borrow into a value of this type may be re-pointed into a shape (`repoints_to_place`
with `shape`, on the fragment's types). -/
def repointsToShape (p : Program) : CTy → Bool
  | .ref t | .refMut t => holdsVariant p t || repointsToShape p t
  | _ => false

/-- Storage node `s` may hold a shape a borrow points into (`variant_storage`): a parameter's
referent by its pointee, what `self`'s fields borrow whatever their type. -/
def variantStorage (s : Nat) : M Bool := do
  let l ← local_ s
  match l.kind with
  | .var | .selfField => return holdsVariant (← prog) l.ty
  | .referent =>
    if (← getCtx).selfDeps == some s then return true
    let behind := match l.ty with
      | .ref t | .refMut t => t
      | t => t
    let p ← prog
    return holdsVariant p behind || repointsToShape p behind
  | .selfState | .state | .frame => return true
  | _ => return false

/-- The node standing for the current variant of storage `s` (`variant_node`). -/
def variantNode (s : Nat) : M Nat := do
  if let some v := (← getCtx).variants.lookup s then return v
  let l ← local_ s
  let v ← newLocal ⟨l.name, .variant, .unit, l.level, l.decl⟩ false []
  modifyCtx fun c => { c with variants := c.variants ++ [(s, v)] }
  return v

/-- The code unit's `shared` node (`shared_node`). -/
def sharedNode : M Nat := do
  if let some s := (← getCtx).shared then return s
  let s ← newLocal ⟨"", .shared, .unit, OUTER, 0⟩ false []
  modifyCtx fun c => { c with shared := some s }
  return s

/-- What a borrow into a shape held by `storage` depends on (`shape_of`, R-ShapeStable clause
3): each storage node's variant node, and `Shared` through a non-unique path. -/
def shapeOf (storage : List Nat) (shared : Bool) : M (List Nat) := do
  let mut out := []
  for s in storage do
    if ← variantStorage s then out := uniq (out ++ [← variantNode s])
  if shared then out := uniq (out ++ [← sharedNode])
  return out

/-- The holders a write through the `&mut` locals `ws` leaves their variant nodes besides them
(`retire_variants_by`, R-ShapeStable clause 5, decision 15300): every holder whose loans are all
the writer's, one exclusive, is what its `&mut` was made from or was made beside it, which R-Loan
clause 14 kept out of what it points to. -/
def writerKeep (c : Ctx) (f : Flow) (ws : List Nat) : List Nat :=
  let loansOf (x : Nat) : List Nat := (f.reach (f.orig x)).filter fun l => (c.loans.lookup l).isSome
  -- Reaching a node that depends on itself (R-Escape clause 4): a store through it may have
  -- borrowed into `*w` under that node instead of a loan.
  let selfish (x : Nat) : Bool := (x :: f.reach (f.orig x)).any fun n => (f.orig n).contains n
  let excl (l : Nat) : Bool := ((c.loans.lookup l).map (·.excl)).getD false
  ws.flatMap fun w =>
    let own := loansOf w
    (List.range c.locals.size).filter fun h =>
      let held := loansOf h
      h != w && !selfish h && !held.isEmpty && held.all own.contains && held.any excl

/-- Whether all holder `h` borrows of storage `t` lies apart from the places `at_` (`base` nodes, a
path), by the loans it was taken through (`borrowed_spots`, `shape_spots`, R-ShapeStable clause 11):
a write there moves no shape `h` borrows into. Not where one of them lends `t` only behind an
`&mut`, where `h` reaches a node that depends on itself (R-Escape clause 4), nor in storage of no
type of its own (handler state). -/
def shapeApart (c : Ctx) (f : Flow) (at_ : List (List Nat × List String)) (h t : Nat) : Bool :=
  let reached := f.reach (f.orig h)
  let loans := reached.filterMap fun l => (c.loans.lookup l).map (l, ·)
  let held := loans.filter fun (l, x) => !(x.excl && loans.any (·.2.via.contains l))
  let on := held.filter (·.2.base.contains t)
  let there := at_.filter (·.1.contains t)
  (c.stoodTy t).isSome && !(h :: reached).any (fun n => (f.orig n).contains n)
    && !held.any (·.2.behind.contains t) && !on.isEmpty && !there.isEmpty
    && on.all fun (_, x) => there.all fun (_, path) => !pathsMeet x.path path

/-- `retireVariants` for a write through the `&mut` locals `keep` (`retire_variants_but`,
R-ShapeStable clause 9): the write lands inside what they point to, so they keep their variant
nodes; a caller passing writers adds the holders `writerKeep` names. `at_`, where it lands if known:
a holder borrowing apart from there keeps them too (`shapeApart`). -/
def retireVariantsBut (targets keep : List Nat) (at_ : List (List Nat × List String) := []) :
    M Unit := do
  noteShapeWrite targets
  for t in targets do
    let c ← getCtx
    if let some v := c.variants.lookup t then
      let f ← getFlow
      let apart := if at_.isEmpty then [] else
        (List.range c.locals.size).filter fun h => (f.orig h).contains v && shapeApart c f at_ h t
      let g ← replacedNode v
      modifyFlow (renameOriginBut v g (keep ++ apart))

/-- The holders a write of storage of type `written`, whole, leaves their variant nodes: those
whose type can borrow into no shape of it (R-ShapeStable clause 11). -/
def keepsShapeOf (p : Program) (c : Ctx) (written : CTy) : List Nat :=
  let ls := c.locals
  (List.range ls.size).filter fun h =>
    let l := ls.getD h default
    (l.kind == .var || l.kind == .pending || l.kind == .selfField)
      && !mayBorrowIntoShape p l.ty written

/-- What `keepsShapeOf` says of a callee handed an operand of type `t` (`callee_shapes`,
R-ShapeStable clause 14): handed an `&mut` of storage holding no borrow, it changes the shapes
inside that storage alone. -/
def calleeKeeps (p : Program) (c : Ctx) : CTy → List Nat
  | .refMut u => if carriesBorrow p u then [] else keepsShapeOf p c u
  | _ => []

/-- `retireVariantsBut` for an assignment of a place of type `written` (`retire_variants_by`,
R-ShapeStable clauses 4 and 11): it changes the shapes inside that place and no other, so a holder
whose type can borrow into none of them keeps its variant nodes. -/
def retireVariantsBy (targets keep : List Nat) (written : CTy) (q : Place) : M Unit := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  retireVariantsBut targets (keep ++ keepsShapeOf p c written)
    ((loanPlace p c f q).toList.map fun lp => (lp.base, lp.path))

/-- The `&mut` local a store into `*r` goes through, when what it points to holds no borrow
(`place_writer`, R-ShapeStable clause 9), with the holders `writerKeep` names beside it: what
keeps its variant nodes at the store (`retire_variants_by`). -/
def placeWriter (r : Place) : M (List Nat) := do
  let some x := placeRoot r | return []
  let some id ← lookupLocal x | return []
  match (← local_ id).ty with
  | .refMut t =>
    if carriesBorrow (← prog) t then return []
    return [id] ++ writerKeep (← getCtx) (← getFlow) [id]
  | _ => return []

/-- Loan `l` ends at `line` (`end_loan`, `renew_node`): what holds it holds its dead generation
from here, and its reports name this end (`loanEnds`). Every ender goes through here, as every
one goes through `end_loan` in the checker; the one report `end_loan` makes where a loan ends, of
a loan an allocator's instance holds for its life (`lend_to_region`), has no Kernel W form. -/
def renewLoan (l line : Nat) : M Unit := do
  let g ← match (← getCtx).loanGens.lookup l with
    | some g => pure g
    | none => do
      let loc ← local_ l
      let g ← newLocal ⟨loc.name, .generation, .unit, loc.level, loc.decl⟩ false []
      modifyCtx fun c => { c with loanGens := c.loanGens ++ [(l, g)] }
      pure g
  modifyCtx fun c => { c with loanEnds := (l, line) :: c.loanEnds }
  modifyFlow (renameOrigin l g)


/-- A write of the storage `written` may lead elsewhere every route by it, and gives a local of it
another value (`end_loans`' part of `Flow::routes`). -/
def loseRoutes (written : List Nat) : M Unit :=
  modifyFlow fun f =>
    { f with routes := f.routes.filter fun (l, r) => !written.contains l && !r.lost written }

/-- Ends at `line` every loan of a place overlapping `lp` but those in `keep` (`end_loans`,
`ended_by`); one nothing holds ends nothing anyone can see. The write lands on `lp`'s storage but
what only the shared loans it is reached through lend (`frozenStorage`). The `&mut`s it goes
through (`excl_through`) are the exclusive loans it is reached through and those from outside this
code, which no loan here stands for: held in a parameter's referent, they stand for the referent
nodes the write lands on (`**x = v`, `x: &mut &mut Int`; decision 6724). A loan reached by a route that
parts from `lp`'s is apart from it wherever the two lead (R-Loan clause 30), and a route by what is
written is known no more. -/
def endLoans (lp : LoanPlace) (keep : List Nat) (line : Nat) : M Unit := do
  let c ← getCtx
  let f0 ← getFlow
  loseRoutes lp.base
  let frozen := frozenStorage c lp.through
  let lp := { lp with base := lp.base.filter (!frozen.contains ·) }
  let exclThrough := goneThrough c lp.through ++
    lp.base.filter fun x => (c.locals.getD x default).kind == .referent
  -- A shared loan of storage holding an `&mut` the write goes through ends too: a shared borrow
  -- freezes what its storage holds (`freezes`, `contents`, W-Type clause 15).
  let freezes (loan : Loan) : Bool := !exclThrough.isEmpty &&
    (loanContents c f0 (loan.base.filter fun b => (c.locals.getD b default).kind != .frame)).any
      exclThrough.contains
  for (l, loan) in c.loans do
    if keep.contains l || !(!f0.parted l lp.route && placesMeet c loan lp ||
        (!loan.excl && freezes loan)) then continue
    if !(← getFlow).origins.any (·.contains l) then continue
    renewLoan l line

/-- Storage `h` gains `kept` by a store at `line` (`gain_origins`), judged where it lands (`gainBad`,
R-Store); what one storage would then hold both of, an `&mut` and a borrow taken through it, is
R-Loan and is not gained (`heldBeside`, clause 32; `written` as there). -/
def gainOrigins (p : Program) (h : Nat) (written : List Spot) (kept : List Nat) (line : Nat) :
    M Unit := do
  let c ← getCtx
  let f ← getFlow
  if gainBad c f h kept then err "R-Store" line
  if !(heldBeside p c f (some h) written kept).isEmpty then
    err "R-Loan" line
    return
  modifyFlow fun f => (f.recordStores h kept line false).setOrig h (uniq (f.orig h ++ kept))

/-- `gainOrigins` of each node of `gains` (`storeGains`), in order. -/
def gainAll (p : Program) (gains : List (Nat × List Nat)) (written : List Spot) (line : Nat) :
    M Unit := do
  for (h, kept) in gains do gainOrigins p h written kept line

/-- A value literal at `line` that `i` describes is asked what one value may hold (`heldBeside`,
R-Loan clause 32), once, and holds the loans refused no longer: a value made of it is not asked
again. A program without `&mut` has nothing to ask (`literalApart_free`). -/
def literalApart (p : Program) (i : Info) (line : Nat) : M Info := do
  if !usesMut p then return i
  let met := heldBeside p (← getCtx) (← getFlow) none [] i.origins
  if met.isEmpty then return i
  err "R-Loan" line
  return { i with origins := i.origins.filter (!met.contains ·) }

theorem literalApart_free {p : Program} (h : usesMut p = false) (i line) :
    literalApart p i line = pure i := by
  simp [literalApart, h]

/-- The loans loan `l` of place `lp` is taken through, which it never ends (`reached_through`):
those `lp` is reached through, those `l` refines, and `l` itself. -/
def reachedThrough (c : Ctx) (lp : LoanPlace) (l : Nat) : List Nat :=
  lp.through ++ [l] ++ ((c.loans.lookup l).map (·.via)).getD []

/-- Whether `lp` is handler state a clause under a `shared` receiver borrows (`unfrozen_state`,
R-Loan clause 4): no clause there writes it, so no shared borrow freezes it against an `&mut`. -/
def unfrozenState (c : Ctx) (lp : LoanPlace) : Bool :=
  c.clause.any (·.shared) && (c.selfState.toList ++ c.selfDeps.toList).any lp.base.contains

/-- R-Loan clause 14, both ways (`shared_ends_exclusive`, decision 7180) [from Rust NLL, RFC
2094]: shared loan `l` of place `lp`, just taken at `line` (`&p`, `match &p`, a call or op result
lending shared), ends every live exclusive loan of an overlapping place, as a write does, so an
`&mut` and a shared borrow of one place are never both used. Exempt: the loans it is taken
through (`reachedThrough`: `&*m` keeps `m`'s), the `&mut` operands of a call, perform or `with`
still checking its operands (`Ctx.twoPhase`, clause 16), and handler state a `shared` receiver's
clause borrows (`unfrozenState`). Storage past a handle never reaches here: `loanPlace` gives it
no loan. -/
def sharedEndsExclusive (lp : LoanPlace) (l line : Nat) : M Unit := do
  let c ← getCtx
  if unfrozenState c lp then return
  let f0 ← getFlow
  let keep := reachedThrough c lp l ++ c.twoPhase
  for (x, ln) in c.loans do
    if keep.contains x || !ln.excl || f0.parted x lp.route ||
        !placesMeet c ln lp then continue
    if !(← getFlow).origins.any (·.contains x) then continue
    renewLoan x line

/-- R-Loan clause 14 (`moved_ends_reborrows`, decision 7181) [from Rust NLL, RFC 2094]: a value
holding `os` is used at `line` other than by a read or a reborrow through it (copied or moved out
of its place into a block, a struct, a `let`, a non-footed operand): every loan taken through an
exclusive loan it holds ends but those the value holds itself, and those taken by another route from
the value it was read out of (`route`, R-Loan clause 30). Through the exclusive loans other
of them refine (a `match &mut s`'s, below a payload binder's) only reborrows of an overlapping
path end. -/
def movedEndsReborrows (os : List Nat) (route : Option Route) (line : Nat) : M Unit := do
  let c ← getCtx
  if c.loans.isEmpty then return
  let f ← getFlow
  let reach := f.reach os
  let excl := reach.filter fun x => ((c.loans.lookup x).map (·.excl)).getD false
  if excl.isEmpty then return
  let above := excl.filter fun a => excl.any fun l => ((c.loans.lookup l).map (·.via.contains a)).getD false
  let direct : List LoanPlace := (excl.filter (!above.contains ·)).map fun l =>
    let d := (c.loans.lookup l).getD default
    { base := d.base, behind := d.behind, path := d.path, through := d.via, below := d.below }
  for (x, ln) in c.loans do
    if reach.contains x || f.parted x route then continue
    if !(← getFlow).origins.any (·.contains x) then continue
    if ln.via.any (fun v => excl.contains v && !above.contains v) ||
        (ln.via.any above.contains && direct.any (placesMeet c ln ·)) then
      renewLoan x line

/-- `movedEndsReborrows` for the `&mut`s the unit received among what a value of type `t` holding
`os` holds (`received_ends_reborrows`, decision 16738): no loan here stands for one, so what was
taken through it is each loan of the storage it points to that no exclusive loan of the value
lends, but the operands of a call still checking them (`Ctx.twoPhase`), its handing check's. A type
parameter's `&mut` is none this code can borrow through. -/
def receivedEndsReborrows (p : Program) (t : CTy) (os : List Nat) (line : Nat) : M Unit := do
  let c ← getCtx
  if c.loans.isEmpty || !os.any c.receivedMut || !(borrowPositions p t).any (hasMutBorrow p) then
    return
  let f ← getFlow
  let own := if c.loans.isEmpty then [] else
    (f.reach os).filter fun x => (c.locals.getD x default).kind == .loan
  let lent := own.flatMap fun l => match c.loans.lookup l with
    | some ln => if ln.excl then ln.base else []
    | none => []
  let base := (valueWrites p c f t os).filter fun x => c.receivedMut x && !lent.contains x
  if base.isEmpty then return
  endLoans { base := base } (own ++ c.twoPhase) line

/-- R-Loan clause 14 at a place `q` read as a value (`value_use_ends_reborrows`): a value of type `t`
holding `os` that holds an `&mut` without being one ends the reborrows made through it
(`movedEndsReborrows`, `receivedEndsReborrows`); a copy of an `&mut` is a reborrow through it
instead (`copyReborrow`). A
call operand the callee's footprint judges is not one (the caller takes `footed`). A program
without `&mut` has no value holding one (`useEndsReborrows_free`). -/
def useEndsReborrows (p : Program) (t : CTy) (q : Option Place) (os : List Nat) (line : Nat) :
    M Unit := do
  if !usesMut p || !hasMutBorrow p t then return
  if let .refMut _ := t then return
  let f ← getFlow
  let c ← getCtx
  let route := if f.routes.isEmpty then none else q.bind (routeOf p c f)
  movedEndsReborrows os route line
  receivedEndsReborrows p t os line

theorem useEndsReborrows_free {p : Program} (h : usesMut p = false) (t q os line) :
    useEndsReborrows p t q os line = pure () := by
  simp [useEndsReborrows, h]

/-- The loans the operands `oss` hold (`handed_loans`). -/
def handedLoans (c : Ctx) (f : Flow) (oss : List (List Nat)) : List Nat :=
  if c.loans.isEmpty then [] else
  (f.reach oss.flatten).filter fun x => (c.locals.getD x default).kind == .loan

/-- The loans that say where the operands `oss` point (`operand_loans`), which the handing check
judges: those each holds but not what another it holds was taken through. -/
def operandLoans (c : Ctx) (f : Flow) (oss : List (List Nat)) : List Nat :=
  uniq (oss.flatMap fun os => outermost c (handedLoans c f [os]))

/-- The exclusive loans a value holding `own` reaches (`exclusive_loans`): the `&mut`s it holds,
through which its code writes; by node. -/
def exclusiveLoans (c : Ctx) (f : Flow) (own : List Nat) : List Nat :=
  ((handedLoans c f [own]).filter fun l => ((c.loans.lookup l).map (·.excl)).getD false).mergeSort

/-- Code writing through the exclusive loans `excl` (`writer_ends_loans_as`): the place each of
them lends (a field path kept), and of `written`, what it may write (`valueWrites`), the storage
no such loan lends. Every loan of those places ends but those exclusive loans and `keep`. -/
def writerEndsLoansAs (excl written keep : List Nat) (line : Nat) : M Unit := do
  let c ← getCtx
  let f ← getFlow
  let keep := uniq (keep ++ excl)
  let lents : List LoanPlace := excl.filterMap fun l => (c.loans.lookup l).map fun ln =>
    { base := ln.base, behind := ln.behind, path := ln.path, through := keep, below := ln.below,
      route := f.routes.lookup l }
  let lent := lents.flatMap (·.base)
  let rest := uniq (written.filter fun x =>
    !lent.contains x && (c.locals.getD x default).kind != .loan)
  let places := lents ++ (if rest.isEmpty then [] else [{ base := rest, through := keep }])
  for lp in places do endLoans lp keep line

/-- The loans `through` names and those they refine, at every depth (`held_mut_ends_loans`'s
`reached`); each round adds a loan some `via` names, so the fuel suffices. -/
def viaClosure (c : Ctx) (through : List Nat) : List Nat :=
  go ((c.loans.flatMap (·.2.via)).length + 1) (uniq through)
where
  go : Nat → List Nat → List Nat
  | 0, s => s
  | n + 1, s =>
    let s' := uniq (s ++ s.flatMap fun l => ((c.loans.lookup l).map (·.via)).getD [])
    if s'.length == s.length then s else go n s'

/-- R-Loan clause 14 (`held_mut_ends_loans`, decisions 13710, 13714): a loan of place `lp` lends
too what the `&mut`s held there point to, so taking it ends the loans of the places they lend
(`writerEndsLoansAs`), a `shared` one only the exclusive ones, but `keep` and what the storage
holds itself (`held`). Not a loan the place is reached through, or one they refine (`reached`,
but those the storage holds), nor a loan of that storage, nor one behind a shared borrow held
there (`frozen`), which writes nothing (W-Type clause 15). Of the rest, the places of the loans no
other of them refines (`direct`): `wx = &mut (*w).x` lends `x` alone. What they write past the
storage (`behindMut`) is not the storage the reached loans lend (`around`) nor frozen. -/
def heldMutEndsLoans (lp : LoanPlace) (keep : List Nat) (shared : Bool) (line : Nat) : M Unit := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  let own := uniq (lp.base.flatMap f.orig)
  let held := handedLoans c f [own]
  let reached := (viaClosure c lp.through).filter (!held.contains ·)
  let frozen := uniq ((held.filter fun l => (c.loans.lookup l).any (!·.excl)).flatMap fun l =>
    (((c.loans.lookup l).map (·.base)).getD []).flatMap fun b => f.reach (f.orig b) ++ [b])
  let excl := (exclusiveLoans c f own).filter fun l =>
    let ln := (c.loans.lookup l).getD default
    !reached.contains l && !frozen.contains l && !ln.base.any lp.base.contains &&
      !placesMeet c ln lp
  let above := excl.filter fun a =>
    excl.any fun l => ((c.loans.lookup l).map (·.via.contains a)).getD false
  let direct := excl.filter (!above.contains ·)
  let shareds := if shared then (c.loans.filter (!·.2.excl)).map (·.1) else []
  let keep := uniq (keep ++ held ++ shareds)
  let around := reached.flatMap fun l => ((c.loans.lookup l).map (·.base)).getD []
  let written := (behindMut p c f lp.base).filter fun x => !around.contains x && !frozen.contains x
  writerEndsLoansAs direct written keep line

/-- `place_loan`'s clause-14 step for loan `l` of place `lp` (`heldMutEndsLoans`): an exclusive
one's (`excl`) keeps what its own write kept (`keep`); a shared one's ends only exclusive loans and
keeps those it is taken through and the two-phase operands, as `sharedEndsExclusive`, and is
exempt where that is (`unfrozenState`). -/
def heldMutStep (lp : LoanPlace) (keep : List Nat) (l : Nat) (excl : Bool) (line : Nat) :
    M Unit := do
  if excl then heldMutEndsLoans lp keep false line
  else
    let c ← getCtx
    if unfrozenState c lp then return
    heldMutEndsLoans lp (reachedThrough c lp l ++ c.twoPhase) true line

/-- Loan `l` of place `lp`, just taken, is known by the route it was taken by, where that says more
than the place does (`place_loan`, R-Loan clause 30): the place is none one path of one storage names,
or the last borrow on the way lies at a field. The fragment has no loop, so nothing holds the loan
yet. A program without `&mut` writes nothing past a borrow, so no route is asked for
(`noteRoute_free`). -/
def noteRoute (p : Program) (l : Nat) (lp : LoanPlace) : M Unit := do
  if !usesMut p then return
  if let some r := lp.route then
    let vague := lp.base.length != 1 || lp.path.contains ANY_STEP
    if vague && !r.by_.isEmpty || r.tells then
      modifyFlow fun f => { f with routes := f.routes ++ [(l, r)] }

theorem noteRoute_free {p : Program} (h : usesMut p = false) (l lp) :
    noteRoute p l lp = pure () := by
  simp [noteRoute, h]

/-- The result's loan `l`, taken below what one argument lends (`srcs`, no state), lies somewhere below
where that argument's route leads (`result_loan`). -/
def noteResultRoute (p : Program) (l : Nat) (srcs : List Nat) (state : Option Nat) : M Unit := do
  if !usesMut p then return
  if let ([s], none) := (srcs, state) then
    if let some r := (← getFlow).routes.lookup s then
      modifyFlow fun f =>
        { f with routes := f.routes ++ [(l, { r with at_ := r.at_ ++ [ANY_STEP] })] }

theorem noteResultRoute_free {p : Program} (h : usesMut p = false) (l srcs state) :
    noteResultRoute p l srcs state = pure () := by
  simp [noteResultRoute, h]

/-- Borrow expression `&q` or `&mut q` (`excl`, also `match &mut q`) takes its loan of `q` at
`line` (`take_loan`'s `place_loan`): returns the node the borrow's value holds. An exclusive one was
taken through exclusive loans alone (R-Loan clause 28): what one holder holds beside the `&mut` it
goes through is no way to it. It
ends every loan of an overlapping place but those it goes through (`goneThrough`), a call's `&mut`
operand when the call activates it (`reserved`); a shared one every exclusive one it is not taken
through (`sharedEndsExclusive`). Where `behind` (`place_loan`'s: the place's type holds an
`&mut`, `hasMutBorrow`, and the borrow is no operand a call, perform or `with` reserves, which the
caller ensures implies `!reserved`), either also ends the loans taken through the `&mut`s held
there (`heldMutStep`, R-Loan clause 14). `take_loan`'s other half, a shared borrow's
`behindLoan`, is taken by `borrowR` and `scrutR` alone, the borrows of a program with `&mut`:
without one no type reaches an `&mut`, and `heldMutTarget` finds nothing. They, and a copy of an
`&mut` (`copyReborrow`), say what `&mut`s the borrow goes through (`past`, `passedMuts`). -/
def takeLoan (q : Place) (excl : Bool) (line : Nat) (reserved : Bool := false)
    (behind : Bool := false) (past : List Spot := []) : M (Option Nat) := do
  let c ← getCtx
  let p ← prog
  let f ← getFlow
  let some lp := loanPlace p c f q | return none
  let lp := { lp with route := loanRoute p c f q lp }
  let l ← newLocal ⟨"loan", .loan, .unit, c.level, line⟩ false []
  noteRoute p l lp
  -- A shared loan freezes what the `&mut`s at its place point to (R-Loan clause 14), its
  -- `behind`, kept apart from the place (clause 21, decision 15420).
  let held := if behind && !excl then
      lp.behind ++ (behindMut p c f lp.base).filter (!lp.base.contains ·)
    else lp.behind
  let via := if excl then goneThrough c lp.through else lp.through
  modifyCtx fun c => { c with
    loans := c.loans ++ [(l, ⟨excl, lp.base, lp.path, via, held, lp.below, past⟩)] }
  if excl && !reserved then endLoans lp (goneThrough c lp.through ++ [l]) line
  if !excl then sharedEndsExclusive lp l line
  if behind then heldMutStep lp (goneThrough c lp.through ++ [l]) l excl line
  return some l



/-- The storage a copy of the holder in storage `base` reborrows through its `&mut`s
(`copied_storage`): what they point to (`behindMut`), of which a local only where an exclusive
loan held there lends it, as an `&mut`'s own loan is where it points (`target_of`). -/
def copiedStorage (p : Program) (c : Ctx) (f : Flow) (base : List Nat) : List Nat :=
  let behind := behindMut p c f base
  let lent := ((f.reach ((base ++ behind).flatMap f.orig)).filter fun x =>
    ((c.loans.lookup x).map (·.excl)).getD false).flatMap fun l =>
      ((c.loans.lookup l).map (·.base)).getD []
  behind.filter fun x => (c.locals.getD x default).kind != .var || lent.contains x

/-- `copyReborrow` of a value read out of place `q` that holds `&mut`s without being one (a
`copy` struct, an enum; `holder_copy`): an exclusive loan of the storage they point to
(`copiedStorage`), taken through the exclusive loans `q`'s storage holds, which a later write
through `q` ends. Unless `reserved` it ends every loan of that storage it is not taken through. -/
def holderCopy (q : Place) (reserved : Bool) (line : Nat) : M (Option Nat) := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  let some lp := loanPlace p c f q | return none
  let behind := copiedStorage p c f lp.base
  if behind.isEmpty then return none
  let held := (f.reach (lp.base.flatMap f.orig)).filter fun x =>
    ((c.loans.lookup x).map (·.excl)).getD false
  let through := uniq (lp.through ++ held)
  let l ← newLocal ⟨"loan", .loan, .unit, c.level, line⟩ false []
  -- The copy's `&mut`s are those the holder copied still holds.
  let past := [(lp.base, lp.path)]
  modifyCtx fun c => { c with loans := c.loans ++ [(l, ⟨true, behind, [], through, [], [], past⟩)] }
  if !reserved then
    endLoans { base := behind, through := through } (goneThrough c through ++ [l]) line
  return some l

/-- Whether the place read being checked is a reserved operand (`reservedArg`), which it takes. -/
def takeReservedArg : M Bool := do
  let c ← getCtx
  if !c.reservedArg then return false
  modifyCtx fun c => { c with reservedArg := false }
  return true

/-- R-Loan clause 14 (`copy_reborrow`, design decision 86) [from Rust: an `&mut` is moved or
implicitly reborrowed, never copied]: a value `i` read out of place `q` at `line`, of an `&mut`,
is the reborrow `&mut *q` (`takeLoan`); one of a `copy` value holding `&mut`s reborrows through
them (`holderCopy`). The value gains that loan, taken through the loans `q` holds, so a later
write or `&mut` through `q` ends it (clause 15). A call's footed operand (`footed`) or a place
operand of a call, perform or `with` still checking its operands (`reservedArg`) is reserved
until the call activates it, and two-phase meanwhile (clause 16, `Ctx.twoPhase`). A value
reaching an ended loan is reported where it is read: its copy is that report's use and takes no
loan (clause 22). weir's `&*q` where a shared borrow is expected is not transcribed: the model
checks an expression with no expected type, and an `&mut` where an `&T` is expected is W-Type
(decision 7962). A program without `&mut` copies none (`copyReborrow_free`). -/
def copyReborrow (p : Program) (q : Place) (footed : Bool) (i : Info) (line : Nat) : M Info := do
  if !usesMut p then return i
  let reserved := (← takeReservedArg) || footed
  let c ← getCtx
  if ((← getFlow).reach i.origins).any fun o => (c.endedLoan o).isSome then return i
  let own ← match i.ty with
    | .refMut u =>
      let past := passedMuts p c (← getFlow) (.deref q)
      takeLoan (.deref q) true line reserved (!reserved && hasMutBorrow p u) past
    | .ref _ => pure none
    | t => if isCopy p t && hasMutBorrow p t then holderCopy q reserved line else pure none
  let some l := own | return i
  if reserved then modifyCtx fun c => { c with twoPhase := c.twoPhase ++ [l] }
  return { i with origins := uniq (i.origins ++ [l]) }

theorem copyReborrow_free {p : Program} (h : usesMut p = false) (q footed i line) :
    copyReborrow p q footed i line = pure i := by
  simp [copyReborrow, h]

/-- R-Loan clause 17 (`behind_loan`, decision 7210): shared borrow `&q` (or `match &q`) at `line`,
whose own loan is `own`, of storage no loan of `q` freezes against the `&mut`s held there
(storage past a handle, which no loan lends; handler state, apart from what its fields borrow),
reborrows what they point to: it takes a shared loan of the place a write through them lands on
(`heldMutTarget`, the write's own resolver), taken through their exclusive loans and `own`. So a
write through any copy of the handle, in another clause or by a callee, ends it (clause 15), as a
use of what holds one of those `&mut`s but a read or a reborrow does (clause 14), and it ends the
exclusive loans of that place it is not taken through (`sharedEndsExclusive`). -/
def behindLoan (q : Place) (own : Option Nat) (line : Nat) : M (Option Nat) := do
  let c ← getCtx
  let some tp := heldMutTarget (← prog) c (← getFlow) q | return none
  let tp := { tp with through := uniq (tp.through ++ own.toList) }
  let l ← newLocal ⟨"loan", .loan, .unit, c.level, line⟩ false []
  modifyCtx fun c => { c with
    loans := c.loans ++ [(l, ⟨false, tp.base, tp.path, tp.through, tp.behind, tp.below, []⟩)] }
  sharedEndsExclusive tp l line
  return some l

/-- The loans a result holding own loans `own` refines (`result_sources`): the one no other of
them is taken through (`directLoan`); where several are, each exclusive one, whose places the
result's loan lends at once (R-Loan clause 14, decision 1311): a write through another value
holding them goes through those `&mut`s and ends none of them, so only the result's own loan
meets it (`f(&mut q, &d)` reborrowing through `q`), one cut to no storage among them adding no
place. A shared one lends no place of the result's own: a write there ends it, and a shared
borrow there ends nothing the result writes through. A program without `&mut` holds no
exclusive loan, so only its direct loan (`resultSources_free`). -/
def resultSources (p : Program) (c : Ctx) (own : List Nat) : List Nat :=
  match directLoan c own with
  | some l => [l]
  | none =>
    let refined := own.flatMap fun l => ((c.loans.lookup l).map (·.via)).getD []
    let top := own.filter (!refined.contains ·)
    if !usesMut p || top.length < 2 then []
    else top.filter fun l => ((c.loans.lookup l).map (·.excl)).getD false

theorem resultSources_free {p : Program} (h : usesMut p = false) (c : Ctx) (own : List Nat) :
    resultSources p c own = (directLoan c own).toList := by
  unfold resultSources; cases directLoan c own <;> simp [h]

/-- The loan a call's or perform's result takes (`result_loan`), `excl` or shared: below the
places of loans `srcs` (`resultSources`), at an unknown step, refining them, and below an
exclusive one's place what the `&mut`s held there point to too (`behindMut`), which the callee
may reach through them and hand out, or a write through the result may reach: the loan covers
that storage whole, as its `behind`. One loan's place keeps its known path, whole where it lies
below a borrow (`Loan.below`); several places share none, nor does `self`'s state, which a result
reaching it through the own capability lends (`state`) at a path no loan knows. The callee may have
borrowed through the `&mut`s held where an exclusive one lends (`Loan.past`). -/
def resultLoanOf (p : Program) (c : Ctx) (f : Flow) (excl : Bool) (srcs : List Nat)
    (state : Option Nat) : Loan :=
  let lns := srcs.map fun s => (s, (c.loans.lookup s).getD default)
  let behinds := lns.map fun (_, ln) => if ln.excl then behindMut p c f ln.base else []
  let path := match lns, behinds, state with
    | [(_, ln)], [[]], none =>
      if ln.below.isEmpty then knownPath ln.path ++ [ANY_STEP]
      else if ln.path.getLast? == some ANY_STEP then ln.path
      else ln.path ++ [ANY_STEP]
    | _, _, _ => [ANY_STEP]
  -- A path ending in unknown steps has no room for the result's own past it, so a borrow whose
  -- steps end there says nothing of the result.
  let under := lns.map fun (s, ln) =>
    if ln.path == path then ln.below.filter fun (x : Nat × Nat) => x.2 < path.length
    else if ln.path.isPrefixOf path then ln.under s else []
  let below := match under, state with
    | u :: us, none => u.filter fun x => us.all (·.contains x)
    | _, _ => []
  -- Below an `&mut` held there it was taken through the loans held there now (`lends_behind`).
  let past := (lns.zip behinds).flatMap fun ((_, ln), b) => if b.isEmpty then [] else
    ((ln.base ++ b).flatMap f.orig).filter fun x => ((c.loans.lookup x).map (·.excl)).getD false
  ⟨excl, uniq (lns.flatMap (·.2.base) ++ behinds.flatten ++ state.toList), path,
    uniq ((lns.flatMap fun (s, ln) => ln.via ++ [s]) ++ past),
    uniq (lns.flatMap (·.2.behind) ++ behinds.flatten), below,
    (lns.zip behinds).filterMap fun ((_, ln), b) =>
      if b.isEmpty then none else some (ln.base, ln.path)⟩

/-- The exclusive loans the `&mut`s an instance's state among `os` holds were taken by
(`result_loan`'s `own_exclusive` of what each state node not below another origin reaches),
which a result borrowing that state refines (`resultLoan`). A program without `&mut` holds no
exclusive loan (`stateHeldLoans_free`). -/
def stateHeldLoans (p : Program) (c : Ctx) (f : Flow) (os : List Nat) : List Nat :=
  if !usesMut p then [] else
  let below := loanContents c f os
  let states := os.filter fun x => (c.locals.getD x default).kind == .state && !below.contains x
  ownExclusive c f (uniq (states.flatMap fun s => f.reach (f.orig s)))



theorem stateHeldLoans_free {p : Program} (h : usesMut p = false) (c f os) :
    stateHeldLoans p c f os = [] := by
  simp [stateHeldLoans, h]

/-- The result of a call or perform at `line`, of type `t`, holding `os`, lends a place below
the ones its own loans lend (an argument's, what an instance's fields borrow), at a path the
callee chose (`resultLoanOf`), shared where its type lends shared (`lendsShared`). Refining
them, it ends no exclusive loan: the borrow it refines ended each one of its place it is not
taken through where it was taken, and an `&mut` taken since ended that borrow (`refining_loan`,
decision 7340). A result borrowing an instance's state reborrows through the `&mut`s that state
holds (R-Loan clause 3): it refines their loans too (`stateHeldLoans`), so a use of what they were
taken from (an `&mut` handed to the instance's constructor, then written through) ends it. A
result reaching `self`'s state that no loan of a `self` path among its own lent it reached it
through a capability standing for the own instance (`finally`'s, R-Loan clause 6): its loan lends
that state at a path no loan knows (clause 3), so a write of any `self` path ends it (clause
15). -/
def resultLoan (t : CTy) (os : List Nat) (line : Nat) : M (List Nat) := do
  let c ← getCtx
  if c.loans.isEmpty && c.selfState.all (!os.contains ·) then return os
  let f ← getFlow
  let p ← prog
  let own := uniq (ownLoans c f os ++ stateHeldLoans p c f os)
  let srcs := resultSources p c own
  let state := (c.selfState.filter os.contains).filter fun s =>
    !(loanContents c f os).contains s
      && !own.any fun l => ((c.loans.lookup l).map (·.base.contains s)).getD false
  if srcs.isEmpty && state.isNone then return os
  let excl := !lendsShared p t
    && (state.isSome || srcs.any fun s => ((c.loans.lookup s).map (·.excl)).getD false)
  let ln := resultLoanOf p c f excl srcs state
  let l ← newLocal ⟨"loan", .loan, .unit, c.level, line⟩ false []
  modifyCtx fun c => { c with loans := c.loans ++ [(l, ln)] }
  noteResultRoute p l srcs state
  return uniq (os ++ [l])

/-- Where the storage a unit receives lives (`Home`): the caller's (a function parameter's, whose
stand-ins are declared at `line`), the perform site's frame `node` (a clause parameter's, `live`
but in a `raise` clause, which runs after it unwound), or `*self` (`self`'s fields'). -/
inductive Home
  | caller (line : Nat)
  | frame (node : Nat) (live : Bool)
  | selfDeps

/-- `receiveUnder`'s fuel, for Lean alone: each call below the first makes a stand-in of a position
type none was made for, so the walk ends by itself once every position type the received types
reach has one, far fewer than this in any fragment program. Rust's walk has no fuel. -/
def RECEIVE_FUEL : Nat := 1024

/-- Node `holder` gains origin `n`. -/
def addOrigin (holder n : Nat) : M Unit :=
  modifyFlow fun f => f.setOrig holder (uniq (f.orig holder ++ [n]))

/-- A stand-in for storage received from `home`, named `name`, typed `t` by the borrow pointing at
it (`receiving`): outside the unit, live for all of it; in the frame, depending on it. -/
def receiving (home : Home) (name : String) (t : CTy) : M Nat := do
  match home with
  | .caller line => newLocal ⟨name, .referent, t, (← getCtx).level, line⟩ true []
  | .frame node live => newLocal ⟨name, .referent, t, OUTER, 0⟩ live [node]
  | .selfDeps => newLocal ⟨name, .referent, t, OUTER, 0⟩ true []

/-- `receive_under`: below stand-in `holder` at depth `k - 1` of what `x` received, standing for
the storage the borrows among `held` point to, one stand-in per type of borrow position that
storage holds (`borrowPositions`), down to storage that holds no borrow, each held by every
stand-in whose storage holds a position of its type: a position whose type has one already
(`made`, each made so far with its type, those of the received types' own positions `top`) takes
that one, so a recursive type's storage is one node and the walk makes one per position type
(decision 7266). Returns the stand-ins made, in order, and `made` grown. -/
def receiveUnder (home : Home) (x : String) : Nat → Nat → Nat → List CTy → List (CTy × Nat) →
    M (List Nat × List (CTy × Nat))
  | 0, _, _, _, made => return ([], made)
  | fuel + 1, holder, k, held, made => do
    let p ← prog
    let below := held.flatMap fun
      | .ref u | .refMut u => borrowPositions p u
      | _ => []
    let mut behind : List Nat := []
    let mut made := made
    let mut seen : List CTy := []
    for c in below do
      if seen.contains c then continue
      seen := seen ++ [c]
      match (made.find? (·.1 == c)).map (·.2) with
      | some n => addOrigin holder n
      | none =>
        let n ← receiving home ("".pushn '*' (k - 1) ++ x) c
        behind := behind ++ [n]
        addOrigin holder n
        let (b, m) ← receiveUnder home x fuel n (k + 1) [c] (made ++ [(c, n)])
        behind := behind ++ b
        made := m
    return (behind, made)

/-- `receive_below`: below stand-in `top` of what local `x` received from `home`, standing for
the storage the borrows among `held` (the received types) point to, a stand-in per borrow
position at every depth (`receiveUnder`). -/
def receiveBelow (home : Home) (x : String) (top : Nat) (held : List CTy) : M (List Nat) := do
  let p ← prog
  let first := held.flatMap (borrowPositions p)
  return (← receiveUnder home x RECEIVE_FUEL top 2 first (first.map (·, top))).1

/-- What a clause's borrow-carrying parameter `x` (of type `t`, its referent `r` in the perform
site's frame `frame`, `live` but in a `raise` clause) receives below its referent (`receive`
with `Home::Frame`): storage outside the clause as a function parameter's is, its stand-ins
among the clause's referents. A program without `&mut` has none (`usesMut`). -/
def clauseReceive (p : Program) (x : String) (t : CTy) (frame : Nat) (live : Bool) (r : Nat) :
    M Unit := do
  if !usesMut p then return
  let behind ← receiveBelow (.frame frame live) x r [t]
  modifyCtx fun c => { c with referents := c.referents ++ behind }

theorem clauseReceive_free {p : Program} (h : usesMut p = false) (x t frame live r) :
    clauseReceive p x t frame live r = pure () := by
  simp [clauseReceive, h]

/-- `self`'s fields' types `fields`, received in `*self` (`receive_self`): below `*self`, a
stand-in per borrow position as for a parameter's referent (`receiveBelow`). A struct being
destroyed holds what its fields borrow, as a by-value parameter holds its referent; so does each
field `finally` or drop glue owns that may hold a borrow (`own_self_fields`). A program without
`&mut` has none (`usesMut`). -/
def receiveSelf (p : Program) (fields : List CTy) : M Unit := do
  if !usesMut p then return
  let c ← getCtx
  let (some s, some d) := (c.selfState, c.selfDeps) | return
  for (_, id) in c.selfFields.getD [] do
    if carriesBorrow p (c.locals.getD id default).ty then addOrigin id d
  let tys := fields.filter (carriesBorrow p)
  if tys.isEmpty then return
  if c.selfTy.isSome then addOrigin s d
  let below ← receiveBelow .selfDeps "self" d tys
  modifyCtx fun c => { c with selfStands := below }

theorem receiveSelf_free {p : Program} (h : usesMut p = false) (fields) :
    receiveSelf p fields = pure () := by
  simp [receiveSelf, h]

/-- The borrow `q` is written through: the base of the dereference below its field steps. -/
def derefBase : Place → Option Place
  | .field b _ => derefBase b
  | .deref b | .gen _ b => some b
  | _ => none

/-- A write of `q` at `line` ends every loan of an overlapping place but those it goes through
(`write_ends_loans`, `goneThrough`). -/
def writeEndsLoans (q : Place) (line : Nat) : M Unit := do
  let c ← getCtx
  let p ← prog
  let f ← getFlow
  if let some lp := loanPlace p c f q then
    let route := if f.routes.isEmpty then none else routeOf p c f q
    endLoans { lp with route } (goneThrough c lp.through) line

/-- Moving a field out of `self`: only `finally` owns `self` (a clause's state outlives it). The
move ends the loans of the field's place as a write does (`move_ends_loans`, R-Loan clauses 6, 15,
decision 15421) but those of the field local itself, which what depends on it holds. -/
def takeSelfField (f : String) (t : CTy) (line : Nat) : M Unit := do
  match (← getCtx).selfFields with
  | some fs => if let some id := fs.lookup f then
      let c ← getCtx
      -- No place: the empty one, which meets and freezes nothing.
      let lp := (loanPlace (← prog) c (← getFlow) (.selfField f)).getD {}
      let own := (c.loans.filter fun (_, ln) => ln.base.contains id).map (·.1)
      endLoans lp (goneThrough c lp.through ++ own) line
      setOwned id false
  | none => if isLinear (← prog) t then err "R-Linear" line else err "W-Move" line

/-- The write of `q` by an assignment storing `i` (`check_assign`): `writeEndsLoans`, with the
stored value held pending across it, so a loan of the written place the value holds ends in it as
in any other holder (`s = S { b: &s.a }`, decision 10791). The origins the value is left holding,
which it is stored with. Plain data holds nothing (`hold`). -/
def storeEndsLoans (q : Place) (i : Info) (line : Nat) : M (List Nat) := do
  if i.ty.plain then
    writeEndsLoans q line
    return i.origins
  let mark := (← getCtx).pending.length
  hold i.ty i.origins line
  writeEndsLoans q line
  let c ← getCtx
  let f ← getFlow
  let os := match c.pending.head? with
    | some id => f.orig id
    | none => i.origins
  release mark
  return os

/-- `non_unique_place`: `q` is a path of `self` in a clause of a `shared` handler, or its
storage reaches the `shared` node. -/
def nonUnique (q : Place) (fromSelf : Bool) : M Bool := do
  let c ← getCtx
  if fromSelf && c.clause.any (fun cl => cl.shared && cl.base != BELOW_OUTER) then return true
  match c.shared with
  | some s => return (← placeStorage q).contains s
  | none => return false

/-- R-ShapeStable at a value of type `t`, which reaches `reached`, leaving this code unit: it
may not borrow into an enum payload (a variant node, its generation) nor through a non-unique
path (`shape_exit`). -/
def shapeExit (t : CTy) (reached : List Nat) (line : Nat) : M Unit := do
  if !carriesBorrow (← prog) t then return
  for x in reached do
    if ← shapeNode x then
      err "R-ShapeStable" line
      return

/-! ## `&mut` operands (R-Footprint, R-Loan *Handing*, R-Store write-back) -/

/-- The local `q` writes through, with the field path after its first dereference, when the place
is that local's pointee and fields of it (`param_path`). -/
def paramPath : Place → M (Option (Nat × List String))
  | .deref (.var x) => return (← lookupLocal x).map (·, [])
  | .field (.var x) fld => do
    let some id ← lookupLocal x | return none
    match (← local_ id).ty with
    | .ref _ | .refMut _ => return some (id, [fld])
    | _ => return none
  | .field q fld => return (← paramPath q).map fun (r, ps) => (r, ps ++ [fld])
  | _ => return none

/-- Records that the body may write `q`, and every field below it, for each `&mut` parameter whose
referent the place's storage includes: the path after `*p` when the place reads through `p`
itself, else everything (`note_write`). -/
def noteWrite (q : Place) (foot : Footprint) : M Unit := do
  if (← getCtx).foots.isEmpty then return
  let storage ← placeStorage q
  let path ← paramPath q
  let upd (pf : ParamFoot) : ParamFoot :=
    if pf.foot == .all || !pf.referents.any storage.contains then pf else
    match path with
    | some (root, ps) => if root == pf.local_ then { pf with foot := pf.foot.addUnder ps foot }
      else { pf with foot := .all }
    | none => { pf with foot := .all }
  modifyCtx fun c => { c with foots := c.foots.map upd }

/-- Code given a writer that reaches `reached` may write anything behind each `&mut` parameter
whose referent it reaches (`note_reaches_all`). -/
def noteReachesAll (reached : List Nat) : M Unit :=
  let upd (pf : ParamFoot) : ParamFoot :=
    if pf.referents.any reached.contains then { pf with foot := .all } else pf
  modifyCtx fun c => { c with foots := c.foots.map upd }

/-- The place an `&mut` operand lends (`facts::lent`): `&mut q`'s `q`, or `*x` of an `&mut`
variable passed on. -/
def lentPlace : Expr → CTy → Option Place
  | .borrowMut _ q, _ => some q
  | .read _ (.var x), .refMut _ => some (.deref (.var x))
  | _, _ => none

/-- `noteWrite` of a place lent to code that may write `foot` of it (`note_lent`): it writes past the
`&mut`s the place holds too, which a parameter's own path covers and no name of the way there has said
(`let q = p.r; let m = &mut q; w(&mut m)`, R-Footprint clause 12). A borrow a `let` names writes where
the name is used. -/
def noteLent (q : Place) (foot : Footprint) : M Unit := do
  let c ← getCtx
  if c.foots.isEmpty || c.later.contains LET_NAMED then return
  noteWrite q foot
  if foot == .none then return
  let past := mutReach (← prog) c (← getFlow) (← placeStorage q)
  let root := (← paramPath q).map (·.1)
  let upd (pf : ParamFoot) : ParamFoot :=
    if root != some pf.local_ && pf.referents.any past.contains then { pf with foot := .all } else pf
  modifyCtx fun c => { c with foots := c.foots.map upd }

/-- Records what a value handed on may write (`note_handed`): through an `&mut` place or variable
whose callee footprint is `foot`, below the place handed; through anything else it reaches,
everything. A borrow the callee writes nothing through, or an `&mut` a `let` names, is only read here
(R-Footprint clause 12). -/
def noteHanded (a : Expr) (t : CTy) (os : List Nat) (foot : Footprint) : M Unit := do
  let c ← getCtx
  let read := foot == .none && match t with
    | .ref _ | .refMut _ => true
    | _ => false
  if c.foots.isEmpty || c.later.contains LET_NAMED || read || !writesHeld (← prog) t then return
  match lentPlace a t with
  | some q => noteLent q foot
  | none => noteReachesAll (← reach os)

/-- Whether the next `chkArgs` checks a call's, perform's or `with`'s operands that mark their
footed and reserved ones, which it takes (`footing`). -/
def takeFooting : M Bool := do
  let c ← getCtx
  if !c.footing then return false
  modifyCtx fun c => { c with footing := false }
  return true

/-- Operand `a` of the call, perform or `with` checking its operands when `footing`: a place read
or an `&mut` is reserved (`reserve_operands`, `reservedArg`): a place read's copy of an `&mut` is
the call's to activate, and an `&mut`'s loan is two-phase while the later operands are checked
(`two_phase_loans`, `borrowR`); a call judges a variable, a place read or an `&mut` by its
footprint (`CallArg::footed`); a perform's or `with`'s operands are not footed (`argLists`). -/
def markFooted (footing : Bool) (a : Expr) : M Unit := do
  if !footing then return
  let reserveOnly := ((← getCtx).argLists.head?).getD false
  let place := match a with
    | .read _ (.var _) | .read _ (.deref _) | .read _ (.field ..) | .read _ (.selfField _) => true
    | _ => false
  let foot := place || match a with | .borrowMut .. => true | _ => false
  modifyCtx fun c => { c with reservedArg := foot, footed := c.footed || (foot && !reserveOnly) }

/-- Whether this expression is a call argument whose footprint the call records, which it takes
(`call_args`'s `footed`). -/
def takeFooted : M Bool := do
  let c ← getCtx
  if !c.footed then return false
  modifyCtx fun c => { c with footed := false }
  return true

/-- An `&mut` read out of a place (`*q`, `q.f`), a copy, may write anything it reaches unless a
call judges it by its parameter (`note_mut_read`). A value read out of a path of `self` holds what
`*self` reaches at every depth, as one read out of a parameter's place does (`read_origins`,
decision 7315): the stand-in below a shared position it lies in among them. An `&mut` read out of
`self`'s storage by a field step is a reborrow through the path it was reached by, a borrow of
the state as `&mut *self.h` is (R-Loan clause 3): it holds the place's origins too
(`placeOrigins`). The read is then a copy, a reborrow through the place (`copyReborrow`). -/
def noteMutRead (p : Program) (a : Expr) (i : Info) : M Info := do
  if !usesMut p then return i
  let os ← match a with
    | .read _ q => if placeSelfRooted q then reach i.origins else pure i.origins
    | _ => pure i.origins
  let os ← match a, i.ty with
    | .read _ (.selfField f), .refMut _ => do pure (uniq (os ++ (← placeOrigins (.selfField f))))
    | .read _ (.field q f), .refMut _ =>
      if placeSelfRooted q then do pure (uniq (os ++ (← placeOrigins (.field q f)))) else pure os
    | _, _ => pure os
  let footed ← takeFooted
  if !footed then
    if let .refMut _ := i.ty then noteHanded a i.ty os .all
    -- A value holding an `&mut` used other than as a footed operand ends its reborrows.
    let q := match a with
      | .read _ q => some q
      | _ => none
    useEndsReborrows p i.ty q os a.line
  match a with
  | .read l q => copyReborrow p q footed { i with origins := os } l
  | _ => return { i with origins := os }

/-- With no `&mut` in the program there is no `&mut` read and no footed argument
(`callFooting_free`): `noteMutRead` returns its value. -/
theorem noteMutRead_free {p : Program} (h : usesMut p = false) (a : Expr) (i : Info) :
    noteMutRead p a i = pure i := by
  simp [noteMutRead, h]

/-- Where borrow operand `a`, whose value of type `t` holds `os`, points (`lent_place`): `&q`'s
place (in `finally` or drop glue a field of `self`'s own node too, `loanPlace`), what the borrow
held at place `a` lends, and for any other operand (a block, an `if`, a field of a temporary, a
call's result) where its value's origins point (`targetOf`; decision 7195). `none` past a handle,
storage no loan lends. -/
def lentAt (a : Expr) (t : CTy) (os : List Nat) : M (Option LoanPlace) := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  let lp : Option LoanPlace := match a with
    | .borrow _ q | .borrowMut _ q => loanPlace p c f q
    | .read _ q => (loanPlace p c f q).map (borrowTarget p c f q ·)
    | _ => some (targetOf p c f os (some t) [] [])
  return lp.filter (!·.base.isEmpty)

/-- What an argument of type `t` holding `os` points at itself (`pointed`): the storage its place
lies in (an `&mut`'s `lent` place too) and, for an `&mut`, the shapes that place lies in. -/
def pointed (p : Program) (c : Ctx) (f : Flow) (t : CTy) (os : List Nat)
    (lent : Option (List Nat)) : List Nat × List Nat :=
  match t with
  | .refMut _ =>
    (uniq (directStorage p c f os ++ lent.getD []), os.filter fun x =>
      match (c.locals.getD x default).kind with
      | .variant | .replaced | .shared => true
      | _ => false)
  | _ => (directStorage p c f os, [])

/-- Whether node `x` is what an argument points at (`points_at`): its own storage, a shape that
storage lies in, or a loan of it. -/
def pointsAt (c : Ctx) (own shapes : List Nat) (x : Nat) : Bool :=
  own.contains x || shapes.contains x || (c.loans.lookup x).any fun ln => ln.base.any own.contains

/-- Whether some storage a value of type `t` is or reaches holds two borrows side by side
(`borrows_beside`, R-Store clause 18), so that code may store in one part of the value a borrow
another part brings. Where each holds at most one (`&mut S`, `S { r: &mut Int }`), what a part may
take is what it holds already. A part no type shows counts as two, a region owner's as none (clause
3). Running out of fuel answers yes. -/
def borrowsBeside (p : Program) (t : CTy) : Bool :=
  levels size [t] []
where
  size : Nat := t.size + ((declParts p).map tySize).sum + 1
  /-- The storage types to walk, those walked. -/
  levels : Nat → List CTy → List CTy → Bool
  | _, [], _ => false
  | 0, _ :: _, _ => true
  | k + 1, t :: rest, seen =>
    if seen.contains t then levels k rest seen else
    match inside size [t] [] [] with
    | none => true
    | some past => levels k (rest ++ past) (t :: seen)
  /-- What the borrows one storage holds point to; none where it holds two, or a part no type
  shows. A type met twice by value holds its borrows twice. -/
  inside : Nat → List CTy → List CTy → List CTy → Option (List CTy)
  | _, [], _, past => some past
  | 0, _ :: _, _, _ => none
  | k + 1, t :: rest, named, past =>
    let one (past : List CTy) : Option (List CTy) :=
      if past.length > 1 then none else inside k rest named past
    match t with
    | .ref u | .refMut u => one (past ++ [u])
    | .box u | .rbox _ u | .rref _ u | .gen _ u => inside k (rest ++ [u]) named past
    | .struct n | .enum n | .hstruct n _ | .henum n _ =>
      if named.contains t then if carriesBorrow p t then one (past ++ [t]) else inside k rest named past
      else match namedParts p n with
        | some ts => inside k (rest ++ ts.map CTy.of) (t :: named) past
        | none => none
    | .param _ | .answer _ | .cont .. | .queue .. | .fresh | .mem _ => none
    | _ => inside k rest named past

/-- Whether a value of type `t` holds an `&mut` past no handle, shared borrow or type parameter (a
`Mut` holder position with no handle, R-Store clause 14). -/
def holdsMutInPlace (p : Program) : CTy → Bool
  | .box t | .rbox _ t => holdsMutInPlace p t
  | .param _ => false
  | t => exclusiveMut p t

/-- Whether code handed `kept` may store past `self` where `hs` says, in drop glue (R-Store clause
19): what `self` points to is the caller's, who sees no call, so a borrow of anything there is
R-Store as the glue's own store is. One of this code's own storage is `gainOrigins`' to name. -/
def gluePast (p : Program) (c : Ctx) (f : Flow) (hs : Landed) (kept : List Nat) : Bool :=
  let stored (o : Nat) : Bool :=
    (f.reach (o :: ((c.loans.lookup o).map (·.base)).getD [])).all (outerStorage c f)
  hs.any fun (x, ty) =>
    let typed := ty.orElse fun _ => c.stoodTy x
    (c.selfStorage.contains x || c.selfStands.contains x) &&
      typed.all (fun t => borrowsConcretely p t || opaqueIn p t) &&
      kept.any fun o => stored o && mayHold p c f typed o

/-- R-Store across a call or perform (`write_back`): the code it runs may store anything it is
handed (`handed`, what each argument reaches; `extra`, what it hands besides) through any `&mut`
argument, so where each one's store lands (`holders`) and past there (`storeReach`) gains it; not
what the argument itself points at when only it hands that, nor what its storage already points at
(`again`). Where the callee's summary says which arguments one may come to hold (`gains`,
`Summary.gains`), no other is stored through it. One that brings several pointers hands the storage
of each what the others bring, where the callee may store so and it has parts to store between
(`within`, `borrowsBeside`, R-Store clause 18); else it hands itself nothing, but the instances an
owner came from, which say whose code it runs (R-BoundSupply clause 2). -/
def writeBack (tys : List CTy) (holders : List Landed) (oss : List (List Nat))
    (lents : List (Option (List Nat))) (handed : List (List Nat)) (extra : List Nat)
    (line : Nat) (gains : List (Nat × List Nat) := []) : M Unit := do
  let p ← prog
  if extra.isEmpty && handed.all (·.isEmpty) then return
  for (t, i) in tys.zipIdx do
    if !hasMutBorrow p t then continue
    let into := match t with
      | .ref u | .refMut u => u
      | t => t
    -- An argument whose borrows are all shared hands an `&mut`'s storage none.
    let holds := hasMutBorrow p into
    let handed := handed.zipIdx.map fun (s, j) =>
      if holds && j != i && (tys[j]?).any (borrowsUnlike p · into) then [] else s
    let c ← getCtx
    let f ← getFlow
    -- Whether the callee may store in one part of what this argument brings a borrow of another:
    -- where its summary says, or nothing does.
    let within := (gains.lookup i).all (·.contains i) && borrowsBeside p t
    let handed := handed.zipIdx.map fun (s, j) =>
      if j == i then
        if within then s
        else if holdsOwner p into then s.filter fun o => (c.locals.getD o default).kind == .inst
        else []
      else if (gains.lookup i).any (!·.contains j) then [] else s
    let all := uniq (handed.flatten ++ extra)
    let (own, shapes) := pointed p c f t (oss.getD i []) (lents.getD i none)
    let onlyHere (o : Nat) : Bool :=
      !extra.contains o && handed.zipIdx.all fun (s, j) => j == i || !s.contains o
    let each := within && match t with | .param _ => false | _ => true
    let several := each && match t with | .ref _ | .refMut _ => false | _ => true
    let kept := all.filter fun o => several || !pointsAt c own shapes o || !onlyHere o
    let again := kept.filter fun o =>
      !several && onlyHere o && own.any fun x => (f.orig x).contains o
    let alone := kept.filter fun o => each && onlyHere o
    let hs := storeReach p c f (holders.getD i [])
    if c.selfTy.isSome && holdsMutInPlace p t && gluePast p c f hs kept then err "R-Store" line
    -- Such a store is this code's own too, for its summary to say, though what the storage holds
    -- already it does not gain; storage that holds no `&mut` gains none (`unseenStore`).
    if within && holds && !(handed.getD i []).isEmpty then
      for (x, _) in hs do
        if storeGains.storedInto c x then modifyFlow fun f => f.recordStores x [x] line false
    gainAll p (storeGains p c f hs kept (own, again, alone)) [] line

/-- R-Store clause 18 where the code run is not seen here, an op's clause (`unseen_store`): what each
argument points to may gain what that argument itself brings. One whose storage holds no `&mut`
gains nothing new, as what it holds freezes all it reaches; nor does a type parameter's value, in
which this code sees no storage. `stores`: whether it may in argument `i`, where its code is known. -/
def unseenStore (tys : List CTy) (holders : List Landed) (oss : List (List Nat))
    (lents : List (Option (List Nat))) (stores : Nat → Bool) (line : Nat) : M Unit := do
  let p ← prog
  let f ← getFlow
  let reached := (tys.zip oss).zipIdx.map fun ((t, o), i) => if !stores i then [] else match t with
    | .ref (.param _) | .refMut (.param _) | .param _ => []
    | .ref u | .refMut u => if hasMutBorrow p u then f.reach o else []
    | _ => f.reach o
  writeBack tys holders oss lents reached [] line ((List.range tys.length).map fun i => (i, [i]))

/-- Whether a capability whose instance is among `held` hands out storage a borrow may be stored
into (`cap_holds`, `opHandouts`). -/
def heldLends (p : Program) (c : Ctx) (held : List Nat) : Bool :=
  c.scopes.any fun sc => sc.any fun (_, b) => match b with
    | .cap ci => ci.node.any held.contains && !(opHandouts p ci).isEmpty
    | _ => false

/-- The loan what a callee stores of operand `i`, of type `t` holding `os`, holds (`kept_loan`,
R-Store clause 4): past an `&mut` it is or holds, beside another operand a borrow may be stored
through (`lendsPosition`) or a capability of `held` lending such storage (`heldLends`), what the
`&mut`s there point to is lent too (R-Loan clause 14), as by a result handed back through it
(`resultLoanOf`). `none` where nothing lies behind. -/
def keptLoan (p : Program) (c : Ctx) (f : Flow) (tys : List CTy) (held : List Nat) (i : Nat)
    (t : CTy) (os : List Nat) : Option Loan :=
  let past := match t with
    | .refMut u => hasMutBorrow p u
    | t => hasMutBorrow p t
  let beside := tys.zipIdx.any (fun (t', j) => j != i && lendsPosition p t') || heldLends p c held
  if !past || !beside then none
  else
    let own := (ownLoans c f os).filter fun l => ((c.loans.lookup l).map (·.excl)).getD false
    let behind := own.any fun l =>
      !(behindMut p c f (((c.loans.lookup l).map (·.base)).getD [])).isEmpty
    if behind then some { resultLoanOf p c f true own none with past := [] } else none

/-- What each operand of a call hands its code (`cross_args`): what it reaches here. -/
def handedBy (oss : List (List Nat)) : M (List (List Nat)) := do
  let mut out := []
  for o in oss do out := out ++ [← reach o]
  return out

/-- Where an `&mut` call operand `a`, whose value of type `t` holds `os`, writes through
(`operand_target`): where its reservation lends, else where it points (`lentAt`), through the
operand's own loan. `none` is storage no loan lends (region storage past a handle), where a write
ends no loan. -/
def operandTarget (a : Expr) (t : CTy) (os : List Nat) : M (Option LoanPlace) := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  -- The loan an `&mut q` or place operand took when it was evaluated (its reservation) lends
  -- where it writes, whatever its source place holds by now (R-Loan clause 16; decision 8080).
  -- weir reads it at the operand's own site (`loan_sites`); the newest loan its value holds is
  -- that one, but `&mut q`, or the reborrow `&mut *q` of a place operand (`copyReborrow`), of a
  -- place no loan lends (a `Ref` target, `loanPlace`) took none, and an older `&mut` its value
  -- holds through the handle is not its reservation.
  let own := (os.filter fun x => (c.loans.lookup x).isSome).foldl max 0
  let ownLoan : Option LoanPlace := match c.loans.lookup own with
    | some ln =>
      if ln.excl && !ln.base.isEmpty then
        some { base := ln.base, behind := ln.behind, path := ln.path,
               through := uniq (ln.via ++ [own]), below := ln.below,
               lentBy := lending p c ln (some t), route := f.routes.lookup own }
      else none
    | none => none
  let reserved : Option LoanPlace := match a with
    | .borrowMut _ q => if (loanPlace p c f q).isSome then ownLoan else none
    | .read _ q => if (loanPlace p c f (.deref q)).isSome then ownLoan else none
    | _ => none
  if let some lp := reserved then return some lp
  -- A copy of the `&mut` held at a place is a reborrow through it (`copyReborrow`), which the
  -- write goes through.
  let place := match a with
    | .borrowMut _ _ | .read _ _ => own != 0
    | _ => false
  return (← lentAt a t os).map fun lp =>
    if place then { lp with through := uniq (lp.through ++ [own]) } else lp

/-- `writerEndsLoansAs` through the exclusive loans `own` reaches (`exclusiveLoans`): code a value
holding `own` runs here writes through the `&mut`s it holds (an instance's clauses, drop glue, a
callee it is handed to by value; `writer_ends_loans`, R-Loan clause 15). -/
def writerEndsLoans (own written keep : List Nat) (line : Nat) : M Unit := do
  let c ← getCtx
  if c.loans.isEmpty then return
  writerEndsLoansAs (exclusiveLoans c (← getFlow) own) written keep line

/-- Code of the instance whose node is `node` runs at `line` (`instance_ends_loans`): its clauses
where it is entered (`entryEnds`), its `finally` and glue at its `with`'s exit (`exitEnds`). It
writes through the `&mut`s its state holds (`held_writes`; the node of an instance given an `&mut`
is typed `&mut ()`, `writerEndsLoans`), but for `keep` and the loans taken through those: a borrow
made through the state (an op result lending what a field points to) is the receiver's. Only the
state's own loans count (`ownExclusive`): not the outer ones they refine (a field `&mut *q` refines
`q`'s loan), nor those held in the storage one of them lends (state holding `&mut t0` reaches the
`&mut n` in `t0`, and a borrow `&*t0` beside the instance is the code's own; decision 9080). One
ended since still says which it refines (decision 17139). -/
def instanceEndsLoans (node : Nat) (keep : List Nat) (line : Nat) : M Unit := do
  let p ← prog
  let c ← getCtx
  if c.loans.isEmpty then return
  let f ← getFlow
  let held := f.reach [node]
  let all := ownExclusive c f held
  let outer := (all ++ held.filterMap c.endedLoan).flatMap fun l => ((c.loans.lookup l).map (·.via)).getD []
  let fields := all.filter (!outer.contains ·)
  let through := (c.loans.filter fun (_, ln) => ln.via.any fields.contains).map (·.1)
  let written := heldWrites p c f node
  writerEndsLoans [node] written (uniq (keep ++ through)) line

/-- A use entering the instances `here.enters` runs their clauses, which write through the `&mut`s
each state holds (`entry_check`, R-Loan clause 15): every loan of what those point to ends but the
state's and those the use is handed (`args`), which the handing check meets. Without an `&mut`
(`usesMut`) no state holds one. -/
def entryEnds (p : Program) (here : Eff) (args : M (List (List Nat))) (line : Nat) : M Unit := do
  if !usesMut p then return
  let c ← getCtx
  if c.loans.isEmpty then return
  let keep := operandLoans c (← getFlow) (← args)
  let nodes := (← scopeCaps).filterMap fun (_, ci) =>
    if here.enters.contains ci.uid then ci.node else none
  for nd in nodes do instanceEndsLoans nd keep line

theorem entryEnds_free {p : Program} (h : usesMut p = false) (here args line) :
    entryEnds p here args line = pure () := by
  simp [entryEnds, h]

/-- At a `with`'s exit at `line`, code of the instance whose node is `node` runs when it has any
(`writer`: a `finally`, a clause's code after its `resume`, its fields' glue), writing through the
`&mut`s its state holds (`run_finally`, R-Loan clause 15). Without an `&mut` (`usesMut`) none. -/
def exitEnds (p : Program) (writer : Bool) (node line : Nat) : M Unit := do
  if !usesMut p || !writer then return
  instanceEndsLoans node [] line

theorem exitEnds_free {p : Program} (h : usesMut p = false) (writer node line) :
    exitEnds p writer node line = pure () := by
  simp [exitEnds, h]

/-- What the value held since `mark` holds once the exit's code ran (`run_finally`'s read-back): a
loan that code's writes ended is its dead generation there; `os` when it was not held (a plain
value). Without an `&mut` (`usesMut`) the exit ends no loan. -/
def heldAfter (p : Program) (mark : Nat) (os : List Nat) : M (List Nat) := do
  if !usesMut p then return os
  let c ← getCtx
  if c.pending.length ≤ mark then return os
  match c.pending.head? with
  | some id => origins id
  | none => return os

theorem heldAfter_free {p : Program} (h : usesMut p = false) (mark os) :
    heldAfter p mark os = pure os := by
  simp [heldAfter, h]

/-- Destroying at `line` a value of type `t` whose origins `os` reads runs its drop glue, which
writes through the `&mut`s the value holds what they point to (`check_destroy_value`'s
`writer_ends_loans`, R-Loan clause 15) where it can see them (`glueSeesBorrows`, decision 7203):
every loan of that ends but the value's exclusive ones. Those it keeps are all an `&mut`-holding
value may hold of that storage, so `os` read again where the glue is handed it is what weir hands.
Without an `&mut` (`usesMut`) the value holds none. -/
def destroyEnds (p : Program) (t : CTy) (os : M (List Nat)) (line : Nat) : M Unit := do
  if !usesMut p || !glueSeesBorrows p t then return
  let o ← os
  let c ← getCtx
  let written := valueWrites p c (← getFlow) t o
  writerEndsLoans o written [] line
  -- The glue's body is not followed here: it may write whatever a parameter lent the value.
  if !written.isEmpty then noteReachesAll (← reach o)

theorem destroyEnds_free {p : Program} (h : usesMut p = false) (t os line) :
    destroyEnds p t os line = pure () := by
  simp [destroyEnds, h]

/-- Code writing below a place of `target`'s storage unseen (a callee, by its footprint) may go on
through the `&mut`s held there (`write_behind`): it writes the storage behind them (`behindMut`)
whole, ending every loan of it but those in `keep` and the exclusive loans the storage holds,
which it goes through. -/
def writeBehind (target : LoanPlace) (keep : List Nat) (line : Nat) : M Unit := do
  let p ← prog
  let c ← getCtx
  let f ← getFlow
  let behind := behindMut p c f target.base
  if !behind.isEmpty then
    let held := (f.reach (target.base.flatMap f.orig)).filter fun x => (c.loans.lookup x).isSome
    endLoans { base := behind, path := [], through := uniq (target.through ++ held) }
      (uniq (keep ++ goneThrough c held)) line

/-- At a call at `line` its `&mut` operands are activated (`activate_operands`): through each, the
callee writes what its footprint covers, which ends every loan of an overlapping place but those
the operand goes through (`goneThrough`) and those another operand holds (the handing check's): a
loan only this operand's value holds (a shared reborrow `t.a = &*t.m` stored beside `t.m`) ends as
a direct write's (decision 7204). Below a path that may hold an `&mut` it may go on through those
the storage holds (`writeBehind`), but every operand's loans, the handing check's. -/
def activateOperands (args : List Expr) (tys : List CTy) (foots : List Footprint)
    (oss : List (List Nat)) (line : Nat) : M Unit := do
  if (← getCtx).loans.isEmpty then return
  for ((a, t), i) in (args.zip tys).zipIdx do
    let .refMut u := t | continue
    let some target ← operandTarget a (tys.getD i .err) (oss.getD i []) | continue
    let c0 ← getCtx
    let f0 ← getFlow
    let others := (oss.zipIdx.filter (·.2 != i)).map (·.1)
    let handed := operandLoans c0 f0 others
    let mine := handedLoans c0 f0 [oss.getD i []]
    let handedAll := uniq (mine ++ handed)
    let paths := match foots[i]? with
      | some (.paths ps) => ps
      | _ => [[]]
    for q in paths do
      let lp := { target with path := target.path ++ q }
      let through := goneThrough (← getCtx) lp.through
      endLoans lp (uniq (through ++ handed)) line
      let p ← prog
      if (tyAtPath p u q).all (hasMutBorrow p) then
        writeBehind target (through ++ handedAll) line

/-- The place a borrow of type `t` holding `os` lends as *Handing* compares it (`handed_place`):
its own loan's place, through every loan that one refines. -/
def handedPlace (c : Ctx) (f : Flow) (t : CTy) (os : List Nat) : Option LoanPlace :=
  match t with
  | .ref _ | .refMut _ =>
    if c.loans.isEmpty then none else
    (directLoan c (ownLoans c f os)).bind fun l => (c.loans.lookup l).map fun ln =>
      { base := ln.base, path := ln.path, through := go (c.loans.length + 1) ln.via [],
        behind := ln.behind, below := ln.below, route := f.routes.lookup l }
  | _ => none
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | n + 1, v :: work, acc =>
    if acc.contains v then go n work acc
    else go n (work ++ ((c.loans.lookup v).map (·.via)).getD []) (acc ++ [v])

/-- What two handed borrows lending places `a` and `b` share only as those places, where their
paths are apart (`places_apart`): the storage both lie in, its variant nodes, and the loans both
are taken through. -/
def placesApart (c : Ctx) (f : Flow) (a b : LoanPlace) : List Nat :=
  let parted := match a.route, b.route with
    | some x, some y => x.parts y
    | _, _ => false
  if pathsMeet a.path b.path && !apartBelow a.below a.path b.below b.path && !parted then [] else
  let behind := loanContents c f (uniq (a.base ++ b.base))
  let storage := (a.base.filter b.base.contains).filter fun x =>
    (c.locals.getD x default).kind != .frame && !behind.contains x
  if storage.isEmpty then [] else
  storage ++ storage.filterMap (c.variants.lookup ·) ++
    ((a.through.filter b.through.contains).filter (!behind.contains ·))

/-- Of `both`, what a value holding `os` and no `&mut` reaches and other code writes (an `&mut` of
place `at?`, if one), the storage it does not reach where that is written (`held_apart`): it gets
there by its loans alone, each lending a part apart from that place, or, of a received `&mut`'s
referent, none; and nothing writes what a received `&` points to. -/
def heldApart (p : Program) (c : Ctx) (f : Flow) (at? : Option LoanPlace) (both os : List Nat) :
    List Nat :=
  let held := handedLoans c f [os]
  let through (l : Nat) : Bool :=
    held.any fun o => ((c.loans.lookup o).map (·.via.contains l)).getD false
  let lent := held.filterMap fun l => (c.loans.lookup l).filter fun ln => !(ln.excl && through l)
  let bases := (at?.map (·.base)).getD []
  let behind := loanContents c f bases
  let apart (x : Nat) : Bool :=
    let l := c.locals.getD x default
    match l.kind, l.ty with
    | .referent, .ref t => !hasMutBorrow p (.ref t)
    | k, t =>
      let below (ln : Loan) : Bool := c.selfStands.contains x &&
        (c.selfDeps.map ln.base.contains).getD false
      let there := lent.filter fun ln => ln.base.contains x || ln.behind.contains x || below ln
      if there.isEmpty then
        k == .referent && (match t with | .refMut _ => true | _ => false) &&
          !(f.reach (f.orig x)).contains x
      else !behind.contains x && there.all fun ln =>
        !ln.behind.contains x && !below ln &&
          (at?.map fun a => a.base.contains x && !pathsMeet a.path ln.path).getD false
  let storage := (uniq (both ++ bases)).filter apart
  if storage.isEmpty then [] else
  storage ++ storage.filterMap (c.variants.lookup ·) ++
    ((at?.map (·.through)).getD []).filter fun l => held.contains l && !behind.contains l

/-- Whether what one value reaches meets what another writes (`atoms_meet`): a shared node other
than a frame. -/
def atomsMeet (c : Ctx) (a b : List Nat) : Bool :=
  a.any fun x => b.contains x && (c.locals.getD x default).kind != .frame

/-- A place an operand leads to (`operands.rs`'s `Place`): its storage and path, the route it was
reached by, if one is known, and whether the operand may write it. -/
structure LentPlace where
  base : List Nat
  path : List String
  route : Option Route
  written : Bool

/-- What an operand reaches, where every way there is known (`operands.rs`'s `Lent`): the places the
loans it holds lend, the storage `rest` it reaches behind those, and whether it may write that. -/
structure Lent where
  places : List LentPlace
  rest : List Nat
  writesRest : Bool

/-- What an operand of type `t` holding `os` reaches (`lent`, R-Loan clause 17); `none` where some way
there is not known, and it counts for all its origins lead to: in handler code, where it holds an
ended loan, and where its type lets code run or write what no place says (an `&mut` past a shared
borrow, an owner, a type parameter). A borrow leads to its own loan's place, any other value to those
of each loan it holds, if nothing else it holds leads elsewhere. The fragment has no closure. -/
def lentOf (p : Program) (c : Ctx) (f : Flow) (t : CTy) (os : List Nat) : Option Lent :=
  let hidden (u : CTy) : Bool := hasMutBorrow p (.ref u) || mayCarry p u
  if c.clause.isSome || c.selfState.isSome || (f.reach os).any (c.endedLoan · |>.isSome) then none
  else
    let to (u : CTy) (excl : Bool) : Option Lent :=
      (handedPlace c f t os).bind fun lp =>
        if hidden u || lp.base.isEmpty then none else
        some { places := [⟨lp.base, lp.path, lp.route, excl⟩]
               rest := lp.behind ++ if carriesBorrow p u then loanContents c f lp.base else []
               writesRest := excl }
    match t with
    | .ref u => to u false
    | .refMut u => to u true
    | t =>
      let own := (ownLoans c f os).filterMap fun l => (c.loans.lookup l).map (l, ·)
      if hidden t || own.any (·.2.base.isEmpty) then none else
      let bases := own.flatMap (·.2.base)
      if os.all fun x => c.loanMarker x || bases.contains x then
        some { places := own.map fun (l, ln) => ⟨ln.base, ln.path, f.routes.lookup l, ln.excl⟩
               rest := own.flatMap fun (_, ln) => ln.behind ++ loanContents c f ln.base
               writesRest := own.any (·.2.excl) }
      else none

/-- Whether what the operand `w` writes meets what `g` reaches (`Lent::meets`): two places meet where
they share storage on paths one of which covers the other, unless their routes part. -/
def Lent.meets (c : Ctx) (w g : Lent) : Bool :=
  let storage (xs : List Nat) := xs.filter (!c.loanMarker ·)
  let meet (a b : LentPlace) : Bool :=
    !((a.route.bind fun r => b.route.map r.parts).getD false) &&
      atomsMeet c a.base b.base && pathsMeet a.path b.path
  (w.places.filter (·.written)).any (fun a =>
      atomsMeet c a.base g.rest || g.places.any (meet a ·)) ||
    w.writesRest &&
      (atomsMeet c (storage w.rest) (storage g.rest) || g.places.any (atomsMeet c ·.base w.rest))

/-- The `&mut` local an argument writes through, when what it points to holds no borrow
(`own_writer`): a variable of that type, or the root of a place reborrowed through it; with the
holders `writerKeep` names beside it, as `placeWriter`. -/
def ownWriter (a : Expr) : M (List Nat) := do
  match a with
  | .read _ (.var x) =>
    let some id ← lookupLocal x | return []
    match (← local_ id).ty with
    | .refMut t =>
      if carriesBorrow (← prog) t then return []
      return [id] ++ writerKeep (← getCtx) (← getFlow) [id]
    | _ => return []
  | .borrowMut _ (.var _) => return []
  | .borrowMut _ q => placeWriter q
  | _ => return []

/-- R-Loan *Handing* and R-ShapeStable where a call or perform hands its operands (`handed`), with
the instance nodes `held` of the capabilities it runs: what each operand lets the code write
(`value_writes`) may change a shape, unless the callee keeps the shapes behind that `&mut`
parameter (`keeps`); a capability's instance writes what it was given an `&mut` to, changing the
shapes there; and no writer may be handed beside a borrow of what it writes, but where two
handed borrows lend places whose paths are apart, or the loans a value holds are apart from it
(`heldApart`), or each loan the one holds is apart from each of the other's (`lentOf`, decision
17345). -/
def handingCheck (args : List Expr) (tys : List CTy) (oss : List (List Nat)) (held : List Nat)
    (foots : List Footprint) (keeps : List Bool) (line : Nat) : M Unit := do
  let p ← prog
  let mut given : List (List Nat × List Nat) := []
  for (t, o) in tys.zip oss do
    given := given ++ [(valueWrites p (← getCtx) (← getFlow) t o, [])]
  -- A value holding an `&mut` or glue handed on by value writes what its `&mut`s point to,
  -- through the callee or its glue: every loan of that ends but those the other operands hold and
  -- those it writes through (`handed`'s `writer_ends_loans`, R-Loan clause 15). A borrow is no
  -- writer here: an `&mut` operand is `activateOperands`'s, and a shared borrow freezes what it
  -- reaches, an `&mut` held past a handle there included (W-Type clause 15).
  for ((t, (w, _)), i) in (tys.zip given).zipIdx do
    let writer := match t with
      | .refMut _ | .ref _ => false
      | _ => !(glueRowC p t).isEmpty || hasMutBorrow p t
    if !writer then continue
    let others := (oss.zipIdx.filter (·.2 != i)).map (·.1)
    writerEndsLoans (oss.getD i []) w (operandLoans (← getCtx) (← getFlow) others) line
  -- A capability's instance runs here and writes what it was given (`code_runs`). A Δ_inst
  -- instance (in handler-local code, whose node is `*self`) reaches nothing the code received, as
  -- it writes none (`heldWrites`, R-Loan clause 27).
  let mut heldGiven : List (List Nat × List Nat) := []
  for h in held do
    let c ← getCtx
    let f ← getFlow
    let atoms := heldWrites p c f h
    if !atoms.isEmpty then retireVariants atoms
    let c ← getCtx
    let f ← getFlow
    heldGiven := heldGiven ++ [(heldWrites p c f h,
      if c.clause.isSome && c.selfDeps == some h then [] else f.reach [h])]
  if !held.isEmpty || given.any (!·.1.isEmpty) then
    let f ← getFlow
    given := (given.zip oss).map fun ((w, _), o) => (w, f.reach o)
  for ((t, (w, _)), i) in (tys.zip given).zipIdx do
    let kept := (match t with | .refMut _ => true | _ => false) && keeps.getD i false
    if writesVariant p t && !kept then
      -- An `&mut` operand writes below the place it lends, at its footprint's paths.
      let a := args.getD i (.unit 0)
      let lent ← match t with
        | .refMut _ => operandTarget a t (oss.getD i [])
        | _ => pure none
      let paths := match foots[i]? with
        | some (.paths ps) => ps
        | _ => [[]]
      retireVariantsBut w ((← ownWriter a) ++ calleeKeeps p (← getCtx) t)
        (lent.toList.flatMap fun lp => paths.map fun q => (lp.base, lp.path ++ q))
  let all := given ++ heldGiven
  if !all.any (!·.1.isEmpty) then return
  let c ← getCtx
  let f ← getFlow
  let places := (tys.zip oss).map fun (t, o) => handedPlace c f t o
  let meet (i j : Nat) (w g : List Nat × List Nat) : Bool :=
    let apart := match places[i]?, places[j]? with
      | some (some a), some (some b) => placesApart c f a b
      | _, _ => []
    let meets (apart : List Nat) : Bool :=
      atomsMeet c (g.2.filter (!apart.contains ·)) (w.1.filter (!apart.contains ·))
    meets apart && match tys[j]?, oss[j]? with
      | some t, some os => hasMutBorrow p t ||
        let lent := match tys[i]? with
          | some (.refMut _) => (places[i]?).join
          | _ => none
        meets (apart ++ heldApart p c f lent (g.2.filter w.1.contains) os)
      | _, _ => true
  let lent := (tys.zip oss).map fun (t, o) => lentOf p c f t o
  let apart (i j : Nat) : Bool := match lent[i]?, lent[j]? with
    | some (some a), some (some b) => !a.meets c b
    | _, _ => false
  let borrowed := all.zipIdx.any fun (w, i) =>
    !w.1.isEmpty && all.zipIdx.any fun (g, j) => i != j && meet i j w g && !apart i j
  if borrowed then err "R-Loan" line

/-- A call's or perform's operands that may write (`check_args_footed`, `cross_args`): an argument
held in a local holding an `&mut` writes through it (`run_writes`); the `&mut` operands are
activated by the footprints `foots` (none: everything); the handing check, with the instance nodes
`held` of the capabilities the code runs; and where the code may store one argument through
another (`cross`), the write-back of what it is handed. Returns, per argument, the storage it
may be written into (`holders`: the place an `&mut` lends, or what the argument holds, and an
`&mut` variable whose pointee holds borrows; at a call none for a parameter type `pts` reaching no
`&mut`) and the place it lends (`lent`), and what it hands the code (`handedBy`, with its
`keptLoan`). An `&mut` operand for a parameter `exps` types `&T` is activated as the shared
reborrow `&*a` (R-Loan clause 14), which writes nothing. -/
def mutOperands (args : List Expr) (tys : List CTy) (pts : Option (List CTy)) (exps : List CTy)
    (oss : List (List Nat)) (held : List Nat) (foots : List Footprint) (keeps : List Bool)
    (cross : Bool) (line : Nat) (gains : List (Nat × List Nat) := []) :
    M (List Landed × List (Option (List Nat)) × List (List Nat)) := do
  let p ← prog
  -- A program without `&mut` has no operand or instance that may write (`usesMut`).
  if !usesMut p then return ([], [], oss)
  let c0 ← getCtx
  let f0 ← getFlow
  -- A capability's instance writes what its origins reach through an `&mut` (`held_writes`),
  -- whether or not it was given one directly; so does an operand of a type with no `&mut` that
  -- reaches a local holding one (`value_writes`, as `handed` takes every operand's writes).
  let heldW := held.any fun h => !(heldWrites p c0 f0 h).isEmpty
  let argWrites := (tys.zip oss).any fun (t, o) => !(valueWrites p c0 f0 t o).isEmpty
  if !tys.any (hasMutBorrow p) && !heldW && !argWrites then return ([], [], oss)
  for ((a, t), i) in (args.zip tys).zipIdx do
    if !hasMutBorrow p t then continue
    let .read _ q := a | continue
    let some x := placeRoot q | continue
    let some r ← lookupLocal x | continue
    -- The code runs once every operand is evaluated: what it changes through an `&mut` operand is
    -- `handingCheck`'s, by where it writes (R-ShapeStable clause 14).
    if t matches .refMut _ then continue
    let c ← getCtx
    let f ← getFlow
    let lt := (c.locals.getD r default).ty
    let atoms := valueWrites p c f lt (f.orig r)
    if !atoms.isEmpty && writesVariant p lt then
      retireVariantsBut atoms (← ownWriter a)
      -- Each operand must still have what it depends on before the call ends what it ends
      -- (`check_args_footed`): a copy of a holder that keeps itself (R-Escape clause 4) reaches the
      -- shape its own `&mut` writes, which a moved one's end reports already.
      if isCopy p t then regionDeps t (oss.getD i []) none line
  let atys := tys.zipIdx.map fun (t, i) => match exps[i]? with
    | some e@(.ref _) => e
    | _ => t
  activateOperands args atys foots oss line
  handingCheck args tys oss held foots keeps line
  let mut holders := []
  let mut lents := []
  for ((a, t), (o, i)) in (args.zip tys).zip oss.zipIdx do
    let lent ← match t with
      | .ref _ | .refMut _ => lentAt a t o
      | _ => pure none
    let c ← getCtx
    let f ← getFlow
    let mut h : Landed := match t, lent with
      | .refMut u, some lp => landing p c f lp u
      | _, _ => uniq ((writtenPast p c f t o).flatMap fun (x, u) => match u with
        | some u => landing p c f { base := [x] } u
        | none => [(x, none)])
    -- A parameter the callee sees only at a type parameter of its own no capability names (all
    -- of them, in the fragment) is written as a `copy` one (`opaque_bounds`).
    if let some ps := pts then
      let writes := match ps.getD i .err with
        | .param _ => false
        | t => hasMutBorrow p t
      if !writes then h := []
    holders := holders ++ [h]
    lents := lents ++ [lent.map (·.base)]
  let mut handed := []
  for ((o, os), i) in ((← handedBy oss).zip oss).zipIdx do
    let some ln := keptLoan p (← getCtx) (← getFlow) tys held i (tys.getD i .err) os
      | handed := handed ++ [o]
    let l ← newLocal ⟨"loan", .loan, .unit, (← getCtx).level, line⟩ false []
    modifyCtx fun c => { c with loans := c.loans ++ [(l, ln)] }
    handed := handed ++ [o ++ [l]]
  if cross then writeBack tys holders oss lents handed [] line gains
  return (holders, lents, handed)

/-- R-Store and R-Loan where a function or clause leaves through `exits` (`stored_through`), each
with why it is taken: `&mut` parameter `id` points into storage outliving the unit (its referent
and every stand-in below it, `own`), so what that storage reaches, whatever `id` points to now,
may borrow only storage that outlives it (`outerStorage`, or the perform site's frame), and no
pair a block end reported (`escaped`, held by `id` or one of `own`); hold no loan a write here
ended; and no loan of `own` itself. The first store found, in node order, is reported at its
site, blamed on why its exit is taken; the rest at `line`. Returns what it reaches. -/
def storedThrough (id : Nat) (own : List Nat) (exits : List (Flow × Fact)) (line : Nat) :
    M (List Nat) := do
  let c ← getCtx
  let mut stored : Option (Nat × Fact) := none
  let mut ended : Option Nat := none
  let mut looped := false
  let mut reached := []
  for (st, why) in exits do
    let r := (st.reach own).mergeSort (· ≤ ·)
    if stored.isNone then
      if let some o := r.find? fun o => !outerStorage c st o &&
          (c.locals.getD o default).kind != .frame && !c.clauseRefs.contains o &&
          !c.escaped.any fun (h, n) => n == o && (h == id || own.contains h) then
        stored := some ((own.findSome? (st.storeSite · o)).getD line, why)
    if ended.isNone then
      ended := r.find? fun o => (c.endedLoan o).isSome
    if own.any fun n => (st.orig n).any fun o =>
        (c.loans.lookup o).any fun ln => ln.base.any own.contains then
      looped := true
    reached := uniq (reached ++ r)
  if let some o := ended then errLoan line (c.loanKey o)
  if looped then err "R-Loan" line
  shapeExit (c.locals.getD id default).ty reached line
  if let some (site, why) := stored then errBlamed "R-Store" site "store through `&mut` parameter" [why]
  return reached

/-- R-Store clause 6 and R-Loan at a function's or clause's exits for the state of each
capability it was handed with a holder position (`leave_caps`; `seamPosition`, `opHandouts`):
storage outside the unit keeping what was stored there to every exit, so it may hold no loan a
write here ended, no loan of itself and no borrow into an enum payload (R-ShapeStable). Each is
reported where the borrow was stored there, else (a generation a later write renamed) at the
store into it of the least origin. What it may borrow is judged where a store lands
(`gainBad`). Its exits are the normal one and each abort leaving the unit. A program using no
`&mut` has no holder position (`lendsPosition`), so it does nothing there. -/
def capsThrough (p : Program) : M Unit := do
  if !usesMut p then return
  let exits := ((← getFlow), [Cause.fixed]) ::
    ((← get).aborted.lookup OUTER).toList.map (·, held (← getCtx).exitWhy)
  let c ← getCtx
  let caps := c.scopes.flatMap fun sc => sc.filterMap fun (_, b) => match b with
    | .cap ci => some ci
    | _ => none
  for ci in caps do
    let some s := ci.state | continue
    if !seamPosition c s then continue
    let some (_, handed) := (opHandouts p ci).head? | continue
    let site := fun (o : Nat) => exits.findSome? fun (st, _) =>
      (st.storeSite s o).orElse fun _ =>
        ((st.stores.filter (·.1 == s)).mergeSort (fun a b => a.2.1 ≤ b.2.1)).head?.map (·.2.2)
    let mut ended : Option Nat := none
    let mut looped := false
    let mut reached : List Nat := []
    for (st, _) in exits do
      let r := (st.reach [s]).mergeSort (· ≤ ·)
      if ended.isNone then
        ended := r.find? fun o => (c.endedLoan o).isSome
      if (st.orig s).any fun o => (c.loans.lookup o).any fun ln => ln.base.contains s then
        looped := true
      reached := uniq (reached ++ r)
    reached := reached.mergeSort (· ≤ ·)
    if let some o := ended then
      if let some l := site o then errLoan l (c.loanKey o)
    if looped then
      let ofItself := reached.filter fun o => (c.loans.lookup o).any fun ln => ln.base.contains s
      if let some l := ofItself.findSome? site then err "R-Loan" l
    let mut shape : Option Nat := none
    for x in reached do
      if shape.isNone then
        if ← shapeNode x then shape := some x
    if let some x := shape then
      if let some l := site x then shapeExit handed reached l

theorem capsThrough_free {p : Program} (h : usesMut p = false) : capsThrough p = pure () := by
  simp [capsThrough, h]

/-- Whether a unit stores in `own`, the storage value `id` it received brings, a borrow of more of
it, by the stores of its `exits` (`stores_within`, R-Store clause 18): one stand-in may be both, and
one the body only reads gains nothing. -/
def storesWithin (c : Ctx) (id : Nat) (own : List Nat) (exits : List Flow) : Bool :=
  let mine (n : Nat) : Bool := n == id || own.contains n
  exits.any fun st => st.stores.any fun (h, o, _) => own.contains h &&
    ((st.reach [o]).any mine || (c.loans.lookup o).any (·.base.any mine))

/-- Where a clause of op `op` with parameters `params`, or `finally` (none), leaves: which of them,
and whether what its handler's fields bring, it may store within (`InstSummary::within`, R-Store
clause 18), for the handler's summary (`takeWithin`). A program without `&mut` stores no borrow
(`noteWithin_free`). -/
def noteWithin (p : Program) (op : String) (params : List Nat) : M Unit := do
  if !usesMut p then return
  let c ← getCtx
  let exits := (← getFlow) :: ((← get).aborted.lookup OUTER).toList
  let mine := params.zipIdx.filterMap fun (id, i) => match c.muts.lookup id with
    | some own => if storesWithin c id own exits then some (some (op, i)) else none
    | none => none
  let self := match c.selfState, c.selfDeps with
    | some s, some d => storesWithin c s (d :: c.selfStands) exits
    | _, _ => false
  modify fun s => { s with within := uniq (s.within ++ mine ++ if self then [none] else []) }

theorem noteWithin_free {p : Program} (h : usesMut p = false) (op params) :
    noteWithin p op params = pure () := by
  simp [noteWithin, h]

/-- What the clauses and `finally` of the handler checked may store within (`noteWithin`). -/
def takeWithin (p : Program) : M (List (Option (String × Nat))) := do
  if !usesMut p then return []
  let within := (← get).within
  modify fun s => { s with within := [] }
  return within

theorem takeWithin_free {p : Program} (h : usesMut p = false) : takeWithin p = pure [] := by
  simp [takeWithin, h]

/-- Instance `uid` of a `with` here stores within what `within`, its handler's summary, says
(`Ctx.instWithin`). -/
def noteInstance (p : Program) (uid : Nat) (within : List (Option (String × Nat))) : M Unit := do
  if !usesMut p then return
  modifyCtx fun c => { c with instWithin := c.instWithin ++ [(uid, within)] }

theorem noteInstance_free {p : Program} (h : usesMut p = false) (uid within) :
    noteInstance p uid within = pure () := by
  simp [noteInstance, h]

/-- R-ShapeStable at a call argument `i` (`check_args`): the callee takes its borrow
parameters' storage for unique, so none may reach the `shared` node. -/
def argShape (i : Info) (line : Nat) : M Unit := do
  if let some s := (← getCtx).shared then
    if (← reach i.origins).contains s then shapeExit i.ty [s] line

/-- What each argument of types `ts` and origins `os` depends on once the later ones ran
(`check_args`): a held one (not `plain`), its pending local's origins in `f`, which a write
that changed a variant renamed; `pend` are the pending locals, oldest first. One whose type
carries no borrow has no origins, before or after. -/
def heldOrigins (p : Program) (f : Flow) : List CTy → List (List Nat) → List Nat → List (List Nat)
  | t :: ts, o :: os, pend =>
    if t.plain then o :: heldOrigins p f ts os pend else
    match pend with
    | id :: rest => (if carriesBorrow p t then f.orig id else o) :: heldOrigins p f ts os rest
    | [] => o :: heldOrigins p f ts os []
  | _, os, _ => os

/-- Every storage node that may hold an enum gets its variant node and that node's
generation, and the code unit its `shared` node, so that code checked before the payload
borrows it may end (an `on_abort` block before its guarded expression) names the nodes those
borrows will depend on (`shape_nodes`). -/
def shapeNodes : M Unit := do
  for s in List.range (← getCtx).locals.size do
    if ← variantStorage s then
      let v ← variantNode s
      discard <| replacedNode v
  discard sharedNode

/-- `shapeNodes` before a guarded expression `x` that takes a payload borrow (`takesPayload`). -/
def shapeNodesFor (x : Expr) : M Unit := do
  if takesPayload x then shapeNodes

/-- R-Escape (Owners): `resume`, `cancel` and `push` take a value this code owns: its own
continuation, or one taken from its state or a fresh queue. Code outside a clause or `finally`
(a function, drop glue) owns none. -/
def ownCheck (o : Owner) (line : Nat) : M Unit := do
  if !((← getCtx).resumeSite && o != .foreign) then err "R-ContCapture" line

/-- R-Escape (Hand-out): a value that becomes the `with`'s outlives the state that owns this
code's continuations. -/
def ownedOut (t : CTy) (o : Owner) (line : Nat) : M Unit := do
  if (o == .own || o == .ownCont) && ownsCont (← prog) t then err "R-ContCapture" line

/-- Consumes continuation `k`, which this code must own (R-Escape). -/
def consumeCont (k : String) (line : Nat) : M (Option (CTy × Kind)) := do
  let some (id, t) ← ownedValue k line | return none
  setOwned id false
  match t with
  | .cont u kk =>
    ownCheck ((← getFlow).owner id) line
    return some (u, kk)
  | .err => return none
  | _ =>
    err "W-Type" line
    return none

/-- R-HandOut for a value a clause or `finally` hands out (the clause's value, a `resume` or
`abort` value), judged by every node it reaches, owned or not: it may borrow what the fields
borrow, Δ_inst's state and the answer, and the handler's state and the perform site's frame only
where `allow` says, never this code's storage. What the fields borrow is all `*self` reaches
(`left_behind`), the stand-ins below it among them (`receiveSelf`); a program without `&mut` has
none of those, and there `*self` itself stands for it (`usesMut`). -/
def handedValue (t : CTy) (os : List Nat) (allow : OpRes) (line : Nat) : M OpRes := do
  let c ← getCtx
  let r ← reach os
  shapeExit t r line
  let p ← prog
  let f ← getFlow
  let behind := if usesMut p then f.reach c.selfDeps.toList else []
  let has (n : Option Nat) : Bool := n.any r.contains
  let got : OpRes := ⟨has c.selfState, has c.selfDeps, has c.frame, r.any c.instStates.contains, false⟩
  for x in r do
    if c.loanMarker x then continue
    if ← shapeNode x then continue
    if some x == c.selfDeps || some x == c.answer || c.instStates.contains x then continue
    if allow.state && some x == c.selfState then continue
    -- A borrow parameter's referent is in the perform site's frame (`is_frame`).
    if allow.frame && (some x == c.frame || c.clauseRefs.contains x) then continue
    if behind.contains x then continue
    err "R-HandOut" line
    break
  return got

def addHanded (f : Handed → Handed) : M Unit :=
  modify fun s => { s with handed := match s.handed with | h :: r => f h :: r | [] => [] }

/-- The state nodes, in scope, of the instances `uids` (`states_of`). -/
def statesOf (uids : List Nat) : M (List Nat) := do
  return (← scopeCaps).filterMap fun (_, c) => if uids.contains c.uid then c.state else none

/-- What an op result of capability `ci` may borrow of its instance: its state, what its fields
borrow, or the state of a Δ_inst capability (the capability's own state stands for those not in
scope here). -/
def opDeps (ci : CapInfo) (op : String) : M (List Nat) := do
  let r : OpRes := match ci.results with
    | none => { state := true }
    | some m => (m.lookup op).getD {}
  let mut out := []
  if r.state then out := out ++ (ci.state.orElse fun _ => ci.node).toList
  if r.deps then
    if let some nd := ci.node then out := out ++ (← origins nd)
  if r.inst then
    let found ← statesOf (ci.reach.map (·.1))
    if found.length < ci.reach.length then out := out ++ (ci.state.orElse fun _ => ci.node).toList
    out := out ++ found
  return uniq out

/-- What `op`'s result, and a store its clause makes through a writable parameter, may borrow of
an instance of any handler of its effect (`declared_result` at `OpProvider::Any`; the fragment has no declared
result origins): a borrow-carrying result the state, what the fields borrow, the perform site's
frame (given a borrow parameter) and a Δ_inst state; a store what the fields borrow, the frame and
a Δ_inst state, and another argument only where one is declared `keep`. -/
def declaredOpResult (p : Program) (op : OpDecl) : OpRes :=
  let ret := carriesBorrow p (CTy.of op.ret)
  let stores := usesMut p && op.params.any fun q => writesThrough p (CTy.of q.ty)
  ⟨ret, ret || stores, (ret || stores) && op.params.any (fun q => carriesBorrow p (CTy.of q.ty)),
    ret || stores, stores && !op.keeps.isEmpty⟩

/-- What an op result of capability `ci`, or a store its clause makes through an `&mut` argument,
may borrow (`declared_result`): its handler's, where the instance is known here, else any handler's
of the op's declaration `od`. -/
def opResFor (p : Program) (ci : CapInfo) (od : OpDecl) : OpRes :=
  match ci.results with
  | some m => (m.lookup od.name).getD {}
  | none => declaredOpResult p od

/-- `opDeps` for result components `r` (`op_deps`): the state, what the fields borrow, a Δ_inst
capability's state (the capability's own where its Δ_inst is not in scope here). -/
def opDepsOf (ci : CapInfo) (r : OpRes) : M (List Nat) := do
  let mut out := []
  if r.state then out := out ++ (ci.state.orElse fun _ => ci.node).toList
  if r.deps then
    if let some nd := ci.node then out := out ++ (← origins nd)
  if r.inst then
    let found ← statesOf (ci.reach.map (·.1))
    if ci.results.isNone || found.length < ci.reach.length then
      out := out ++ (ci.state.orElse fun _ => ci.node).toList
    out := out ++ found
  return uniq out

/-- What an op result of capability `ci` that code handed it answers with may borrow of the instance
(`instance_lends`, R-HandOut clause 3, decision 17136): over all its ops, by its clauses where they are
known here; else its state and those of its Δ_inst (decision 122). -/
def instanceLends (p : Program) (ci : CapInfo) : M (List Nat) := do
  match ci.results, effectDecl p ci.sig.effect with
  | some m, some e =>
    let mut out := []
    for od in e.ops do out := out ++ (← opDepsOf ci ((m.lookup od.name).getD {}))
    return uniq out
  | _, _ => return (ci.state.orElse fun _ => ci.node).toList ++ (← statesOf (ci.reach.map (·.1)))

/-- Whether an op of `c`'s effect may hand out a borrow of its handler's instance (`effect_lends`, read at `OpProvider::Handler`). -/
def capLends (p : Program) (c : CapInfo) : Bool :=
  (effectDecl p c.sig.effect).any fun e => e.ops.any fun o =>
    let r := declaredOpResult p o
    r.state || r.deps || r.inst

/-- The types capability `ci`'s ops hand out that may borrow its instance (`lent_referents`,
R-HandOut clause 3's summary): per op whose result may borrow it, its result and its `&mut`
parameters' pointees. No fragment effect has type parameters. -/
def lentReferents (p : Program) (ci : CapInfo) : List CTy :=
  ((effectDecl p ci.sig.effect).map (·.ops)).getD [] |>.flatMap fun od =>
    let r := declaredOpResult p od
    if !(r.state || r.deps || r.inst) then [] else
    let outs := od.params.filterMap fun q => match CTy.of q.ty with
      | .refMut t => some t
      | _ => none
    CTy.of od.ret :: outs

/-- A field or payload borrow whose referent a position of type `into` can hold a borrow of. -/
def fitsBorrow (p : Program) (into : CTy) : Ty → Bool
  | .ref u | .refMut u => borrowsInto p into (CTy.of u)
  | _ => false

/-- Whether a position of type `into` can hold a borrow of the referent of a borrow a value of `t`
holds, through fields, variants, boxes and handles but not past a borrow (`borrow_referents`). -/
def fitsLent (p : Program) (into : CTy) : CTy → Bool
  | .ref u | .refMut u => borrowsInto p into u
  | .box t | .rbox _ t | .rref _ t | .gen _ t => fitsLent p into t
  | .struct n | .hstruct n _ => heldAny p (fitsBorrow p into) (.struct n)
  | .enum n => enumAny p (fitsBorrow p into) n
  | _ => false

/-- R-Store clause 4 for capabilities (`write_back_owned`'s capability stage, decision 15320): code supplied the
capabilities `caps` may store what it is handed at their holder positions (`opHandouts`), as
through an `&mut` argument. Per type an op hands out, the storage it borrows here
(`op_lent_storage`: the frontier, by that type, of `opDepsOf`, no loan marker) gains what the
operands of types `tys` and origins `oss` reach, the owners of the regions they live in, and what
every such storage reaches, but an instance or state this code installed (what its ops lend is
among the nodes its lent storage reaches) and what that storage reaches already (decision 724);
typed by the result's pointee, or the result itself past a value that is no borrow. -/
def storeIntoLent (caps : List CapInfo) (tys : List CTy) (oss : List (List Nat)) (line : Nat) :
    M Unit := do
  let p ← prog
  let mut lent : List (Nat × CTy × List Nat) := []
  for (ci, k) in caps.zipIdx do
    for (od, ret) in opHandouts p ci do
      let deps ← opDepsOf ci (opResFor p ci od)
      let c ← getCtx
      let nodes := (frontierBy p (some ret) c (← getFlow) deps).filter
        (!c.loanMarker ·)
      if nodes.isEmpty then continue
      let into := match ret with
        | .refMut u => u
        | u => u
      lent := lent ++ [(k, into, nodes)]
  if lent.isEmpty then return
  let c ← getCtx
  let f ← getFlow
  let owners := tys.flatMap fun t => t.heldRegions.filterMap (binderIn c)
  let reached := (oss ++ lent.map (·.2.2)).flatMap f.reach
  -- What a lending capability's fields borrow lies past any borrow of its state it lends:
  -- handed to every lent position, typed there by `storeGains` (decision 15465).
  let mut deps : List Nat := []
  for ci in caps do
    if capLends p ci then
      if let some nd := ci.node then deps := deps ++ (← origins nd)
  let handed := uniq (owners ++ reached ++ deps)
  -- A supplied capability whose op lends its state hands its instance and that state to the
  -- others' lent storage, never to its own (R-HandOut clause 3).
  let own : List (List Nat × List CTy) := caps.map fun ci =>
    if capLends p ci then (ci.node.toList ++ ci.state.toList, lentReferents p ci) else ([], [])
  for (k, into, nodes) in lent do
    let c ← getCtx
    let f ← getFlow
    let has := f.reach nodes
    let mine := (own.getD k ([], [])).1
    -- Only where the lent position's type can hold a borrow of what the other lends.
    let others := (own.zipIdx.filter fun ((_, refs), j) =>
      j != k && refs.any (fitsLent p into ·)).flatMap (·.1.1)
    -- A supplied capability's instance or state reached otherwise is handed only as above.
    let supplied := own.flatMap (·.1)
    let kept := uniq (handed.filter (!supplied.contains ·) ++ others) |>.filter fun o =>
      !has.contains o && !mine.contains o
    if kept.isEmpty then continue
    gainAll p (storeGains p c f (storeReach p c f (nodes.map (·, none))) kept) [] line

/-- A call's arguments are checked footed (`check_args_footed`): each that is a variable, a place
read or an `&mut` is judged by its parameter (`CallArg::footed`), so its read ends no reborrow
(`useEndsReborrows`) and its `&mut`'s loan is the call's to activate; a place read is reserved
(`reservedArg`). A program without `&mut` has no argument it changes anything for (`usesMut`). -/
def callFooting (p : Program) (args : List Expr) : M Unit := do
  if !usesMut p || args.isEmpty then return
  modifyCtx fun c => { c with footing := true, argLists := false :: c.argLists }

/-- A perform's or `with`'s operands are checked reserved (`check_args`'s `reserve_operands`): the
copy of an `&mut` a place operand reads is the reborrow the perform or `with` activates
(`reservedArg`, R-Loan clause 14), two-phase until its operands are checked. No operand is footed.
A program without `&mut` has none (`usesMut`). -/
def opsFooting (p : Program) (args : List Expr) : M Unit := do
  if !usesMut p || args.isEmpty then return
  modifyCtx fun c => { c with footing := true, argLists := true :: c.argLists }

/-- The call, perform or `with` has checked its operands: its `argLists` entry goes
(`unreserve`). -/
def endArgs (args : List Expr) : M Unit := do
  if args.isEmpty then return
  modifyCtx fun c => { c with argLists := c.argLists.drop 1, reservedArg := false }

/-- A perform's or `with`'s operands are checked: the loans of their reserved copies are two-phase
no longer (`unreserve` drops the `call_args` entries it made, decision 7962). -/
def opsChecked (args : List Expr) (oss : List (List Nat)) : M Unit := do
  endArgs args
  let own := oss.flatten
  modifyCtx fun c => { c with twoPhase := c.twoPhase.filter (!own.contains ·) }

/-- Whether callee `fd` may hand back what it is given for its parameter `i` (`hands_back`,
R-Footprint clause 10): a parameter not declared as a shared borrow, which hands on no `&mut`,
whose declared type names a type parameter and, its type parameters read as `Unit`, holds nothing
to write through (`opaque`; no code other than its own sees a type parameter inside the fragment,
which has no effect arguments, `canon` bounds or code-holding parameters), when the result's
declared type names one of those type parameters or holds code (`holdsCode`: a continuation or a
queue may hold the value), or another parameter's declared type names one where the callee may
store a value of it (`hasMutBorrow`). One declared as a borrow or handle is read with parameter
`i`'s type parameters holding borrows and the others `copy`; one passed by value, a box included,
with every type parameter `copy`, so it counts only through an `&mut` it holds of its own (a
handle it holds stores no value that may hold a borrow: R-Store clauses 2 and 3). Whatever `&mut`
the caller instantiates it with then leaves the call in a value the caller holds, so the call
writes everything through it (R-Footprint clause 2). -/
def handsBack (p : Program) (fd : FnDecl) (i : Nat) : Bool :=
  match fd.params[i]? with
  | none | some ⟨_, .ref _⟩ => false
  | some q =>
    let own := tyParamNames q.ty
    let names := fun (t : Ty) => (tyParamNames t).any own.contains
    let bounds := fun (held : Bool) => fd.tparams.map fun tp =>
      (tp.name, CTy.param { tp with copy := tp.copy || !held || !own.contains tp.name })
    let stores := fun (t : Ty) => match t with
      | .ref _ | .refMut _ | .rref .. | .gen .. => hasMutBorrow p ((CTy.of t).subst (bounds true))
      | _ => hasMutBorrow p ((CTy.of t).subst (bounds false))
    !own.isEmpty && !mayWriteThrough p (CTy.of q.ty).eraseParams &&
      (names fd.ret || holdsCode p (CTy.of fd.ret) ||
        fd.params.zipIdx.any fun (r, j) => j != i && names r.ty && stores r.ty)

/-- `Summary.gains` of a function not checked yet, the top of its summary's order (`optimistic`):
no plain parameter comes to hold another's storage, and none stores within itself. -/
def noGains (p : Program) (fd : FnDecl) : List (Nat × List Nat) :=
  fd.params.zipIdx.map fun (r, i) => (i,
    if plainThroughShared p (CTy.of r.ty) then []
    else (List.range fd.params.length).filter (· != i))

/-- What the storage behind the arguments of a call of `fd`, of origins `oss`, may come to hold of
them (`stores_values_only`): none of the borrows they are, but what those point to held, where
what the parameters point to borrows inside type parameters' values alone, as the callee then only
moves such values; one handed as a type parameter's value moves whole. No op of the fragment is
declared at a type parameter, so none the callee runs puts a borrow in one. -/
def valueOperands (p : Program) (fd : Option FnDecl) (oss : List (List Nat)) : M (List (List Nat)) := do
  let some fd := fd | return oss
  if fd.params.any fun r => borrowsConcretely p (stripBorrows (CTy.of r.ty)) then return oss
  let c ← getCtx
  let f ← getFlow
  return oss.zipIdx.map fun (o, i) =>
    if (fd.params[i]?).any fun r => lends p (CTy.of r.ty) then pastBorrow p c f o else o

/-- A call's arguments as its callee took them: their types, where each one's stores land, their origins
and the place each lends (`mutOperands`), for what the callee stores besides (`callStores`). -/
structure CallLands where
  tys : List CTy := []
  holders : List Landed := []
  oss : List (List Nat) := []
  lents : List (Option (List Nat)) := []
  deriving Inhabited

/-- A call's `&mut` operands (`mutOperands`) with what the callee `fname` writes through each
argument, whether it keeps the shapes behind it (R-Footprint, its last published summary: a
parameter it leaves out writes nothing, unless the callee may hand it back, `handsBack`, which
writes everything) and what it stores there (`gains`), and, under a footprint, what each argument
hands over
(`note_handed`). The call has then taken its operands: the loans its footed `&mut` operands
reserved are two-phase no longer (`call_args`'s entries go, `two_phase_loans`, decision 7344),
an outer call's in progress staying (decision 7386). A program without `&mut` has none
(`usesMut`). -/
def callOperands (p : Program) (fname : String) (args : List Expr) (tys pts exps : List CTy)
    (oss : List (List Nat)) (got : List CapInfo) (l : Nat) : M CallLands := do
  if !usesMut p then return {}
  endArgs args
  let oss ← valueOperands p (fnDecl p fname) oss
  let published := (← get).known.lookup (.body fname)
  let known := published.getD {}
  let gains := match published, fnDecl p fname with
    | none, some fd => noGains p fd
    | _, _ => known.gains
  let back := fun i => match fnDecl p fname with
    | some fd => handsBack p fd i
    | none => false
  let foots := (List.range pts.length).map fun i =>
    (known.writes.lookup i).getD (if back i then .all else .none)
  let keeps := (List.range pts.length).map fun i => !known.moves.contains i
  let (holders, lents, handed) ←
    mutOperands args tys (some pts) exps oss (got.filterMap (·.node)) foots keeps true l gains
  storeIntoLent got tys handed l
  if !(← getCtx).foots.isEmpty then
    for ((a, t), (o, i)) in (args.zip tys).zip oss.zipIdx do
      -- A parameter declared as a shared borrow is only read, but where its type lets the callee
      -- write unsaid (`writesFrozen`).
      let foot := match ((fnDecl p fname).bind (·.params[i]?)).map (CTy.of ·.ty) with
        | some (.ref u) =>
          (known.writes.lookup i).getD (if writesFrozen p false u then .all else .none)
        | _ => foots.getD i .all
      noteHanded a t o foot
  let own := oss.flatten
  modifyCtx fun c => { c with twoPhase := c.twoPhase.filter (!own.contains ·) }
  return { tys, holders, oss, lents }

/-- What the callee may store through an `&mut` operand of what its capabilities' ops answered
(`write_back` of `borrowed`, R-Escape clause 1): what the instances lend (`instanceLends`), where the
callee's summary says an answer may leave (`Summary.borrowsCaps`). A program without `&mut` has no
such operand (`usesMut`). -/
def callStores (p : Program) (at_ : CallLands) (borrowed : List Nat) (l : Nat) : M Unit := do
  if !usesMut p || borrowed.isEmpty then return
  writeBack at_.tys at_.holders at_.oss at_.lents [] borrowed l

theorem callStores_free {p : Program} (h : usesMut p = false) (r borrowed l) :
    callStores p r borrowed l = pure () := by
  simp [callStores, h]

/-- A perform's `&mut` operands, handed beside the capability's instance (`check_args_footed`);
the clause stores one through another only where the op declares it `keep` (`OpResult::args`). -/
def performOperands (p : Program) (args : List Expr) (tys pts : List CTy) (oss : List (List Nat))
    (ci : CapInfo) (res : OpRes) (l : Nat) : M (List Landed × List (Option (List Nat))) := do
  if !usesMut p then return ([], [])
  opsChecked args oss
  let (holders, lents, _) ← mutOperands args tys none pts oss ci.node.toList [] [] res.args l
  return (holders, lents)

/-- A `with`'s constructor arguments, checked as a call's (`check_args`): their `&mut` operands
(`mutOperands`) under no footprint, handed beside Δ_inst's instances, and the write-back of what
the fields are handed (`cross_args`). A program without `&mut` has none (`usesMut`). -/
def withOperands (p : Program) (args : List Expr) (tys fts : List CTy) (oss : List (List Nat))
    (inst : List CapInfo) (within : List (Option (String × Nat))) (l : Nat) : M Unit := do
  if !usesMut p then return
  opsChecked args oss
  -- One argument is stored in one part of what it brings where a clause or `finally` stores so.
  let gains := (List.range args.length).map fun i =>
    (i, (List.range args.length).filter fun j => j != i || within.contains none)
  let (_, _, handed) ←
    mutOperands args tys (some fts) fts oss (inst.filterMap (·.node)) [] [] true l gains
  storeIntoLent inst tys handed l

/-- What a perform's result depends on (`opDeps`), and, for an op with an `&mut` parameter, what
the clause may return or store through an `&mut` argument out of the instance (`op_deps`,
`write_back`), or in one part of an argument out of another (`unseenStore`). -/
def performDeps (p : Program) (ci : CapInfo) (op : String) (od : OpDecl) (res : OpRes)
    (tys : List CTy) (holders : List Landed) (oss : List (List Nat))
    (lents : List (Option (List Nat))) (l : Nat) : M (List Nat) := do
  if !usesMut p then return ← opDeps ci op
  let writable := od.params.any fun q => hasMutBorrow p (CTy.of q.ty)
  let deps ← if writable then opDepsOf ci res else opDeps ci op
  if tys.any (hasMutBorrow p) then
    -- The clause a `with` in view installed says what it stores so (`noteInstance`).
    let known := (← getCtx).instWithin.lookup ci.uid
    unseenStore tys holders oss lents (fun i => known.all (·.contains (some (op, i)))) l
    writeBack tys holders oss lents [] deps l
  return deps

/-- The result of a call or perform, of type `t`, that may carry a borrow (`carries`) lends below
its own loans (`resultLoan`). -/
def loanResult (carries : Bool) (t : CTy) (os : List Nat) (l : Nat) : M (List Nat) :=
  if carries then resultLoan t os l else pure os

/-- R-Loan clause 16 (`kept_operands`, decision 16735): an `&mut` operand of `args` whose loan the
result, of type `t` holding `os`, holds is taken past the call at `line` as a borrow of its place
would be: shared where the result lends shared (`sharedEndsExclusive`), else exclusive, ending all
but what the result holds itself. An operand's own loan is the one taken where it stands, the last made
of what it holds (`oss`): one its place holds (`t.w`'s of `&mut t`) is not. A program without `&mut` has none (`usesMut`). -/
def keptOperands (p : Program) (args : List Expr) (tys : List CTy) (oss : List (List Nat))
    (t : CTy) (os : List Nat) (line : Nat) : M Unit := do
  if !usesMut p || !carriesBorrow p t then return
  let c ← getCtx
  let excl (l : Nat) : Bool := ((c.loans.lookup l).map (·.excl)).getD false
  let own := (args.zip (tys.zip oss)).flatMap fun (a, (u, o)) =>
    let taken := match a, u with
      | .borrowMut .., _ => true
      | .read .., .refMut _ => true
      | .read .., u => isCopy p u && hasMutBorrow p u
      | _, _ => false
    let last := (o.filter fun l => (c.loans.lookup l).isSome).max?
    if taken then last.toList.filter fun l =>
      excl l && os.contains l && (c.locals.getD l default).decl == a.line
    else []
  let held := handedLoans c (← getFlow) [os]
  for l in uniq own do
    let some ln := (← getCtx).loans.lookup l | continue
    let lp : LoanPlace :=
      { base := ln.base, behind := ln.behind, path := ln.path, through := ln.via, below := ln.below,
        route := (← getFlow).routes.lookup l }
    if lendsShared p t then sharedEndsExclusive lp l line
    else endLoans lp (uniq (goneThrough c lp.through ++ held)) line

theorem keptOperands_free {p : Program} (h : usesMut p = false) (args tys oss t os line) :
    keptOperands p args tys oss t os line = pure () := by
  simp [keptOperands, h]

theorem callFooting_free {p : Program} (h : usesMut p = false) (args : List Expr) :
    callFooting p args = pure () := by
  simp [callFooting, h]

theorem opsFooting_free {p : Program} (h : usesMut p = false) (args : List Expr) :
    opsFooting p args = pure () := by
  simp [opsFooting, h]

theorem callOperands_free {p : Program} (h : usesMut p = false) (f args tys pts exps oss got l) :
    callOperands p f args tys pts exps oss got l = pure {} := by
  simp [callOperands, h]

theorem withOperands_free {p : Program} (h : usesMut p = false) (args tys fts oss inst w l) :
    withOperands p args tys fts oss inst w l = pure () := by
  simp [withOperands, h]

theorem performOperands_free {p : Program} (h : usesMut p = false) (args tys pts oss ci res l) :
    performOperands p args tys pts oss ci res l = pure ([], []) := by
  simp [performOperands, h]

theorem performDeps_free {p : Program} (h : usesMut p = false) (ci op od res tys holders oss lents l) :
    performDeps p ci op od res tys holders oss lents l = opDeps ci op := by
  simp [performDeps, h]

/-- The end of the innermost scope: what it still owns is leaked (R-Linear, W-ExplicitDrop). -/
def endScope : M Unit := do
  let sc ← popScope
  let p ← prog
  for (_, b) in sc.reverse do
    let .loc id := b | continue
    let l ← local_ id
    if !(← getFlow).dead && (← owned id) then
      if isLinear p l.ty then err "R-Linear" l.decl
      else if mustDestroy p l.ty then err "W-ExplicitDrop" l.decl
    setOwned id false

def resolveCaps (names : List String) (line : Nat) : M (Option (List CapInfo)) := do
  let mut out := []
  for x in names do
    match ← lookup x with
    | some (.cap c) => out := out ++ [c]
    | some _ =>
      err "W-Cap" line
      return none
    | none =>
      err "W-Name" line
      return none
  return some out

def matchCapParams (ps : List CapParam) (got : List CapInfo) (line : Nat) : M Bool := do
  if ps.length != got.length then
    err "W-Arity" line
    return false
  for (cp, c) in ps.zip got do
    if cp.effect != c.sig.effect then
      err "W-Cap" line
      return false
  return true

/-- The ops of argument `i`, supplied as `c`, that a call takes an S edge through: those at a
suspending kind that the callee's summary says it pauses through (R-Call clause 2, decision
17005), or every one of them without a summary. -/
def callPauses (c : CapInfo) (callee : Option Summary) (i : Nat) : List String :=
  (c.sig.kinds.filter fun (op, k) =>
    (kindEdges k).s && callee.all (·.pauses.contains (i, op))).map (·.1)

/-- R-Call: a call takes the edges of the capabilities it is given, each caused by the kinds of
that capability's ops that take it (an S edge is fixed); its edges through argument `i` only
from the ops the callee's summary says it aborts through (`Summary.abortOps`, decision
341; without a summary, every op) or pauses through (`callPauses`); `diverge` by each one's row
(`terminates`), and by the callee itself (fixed); a scheduling point by each one's entry
(`CapInfo.entrySched`). -/
def callEff (got : List CapInfo) (callee : Option Summary) (diverges : Bool) : Eff :=
  got.zipIdx.foldl (fun e (c, i) =>
    let ps := callPauses c callee i
    let s := !ps.isEmpty
    let ops := callee.bind (·.abortOps i)
    let aWhy := c.kindsCause ONLY_A ops
    let a := !aWhy.isEmpty
    let dv := c.sig.diverge
    let e := e.join
      { aborts := if a then [(c.level, none)] else []
        whyA := if a then [(c.level, aWhy)] else []
        susp := if s then [(c.level, none)] else []
        whyS := if s then [(c.level, [.fixed])] else []
        diverge := dv
        whyDiv := if dv then c.cause (.attr .terminates) else []
        sched := s || c.sig.sched
        -- Beside the pause: a round that learns the callee pauses takes back no cause.
        whySched := uniq (c.entrySched s ++ c.entrySched false)
        enters := c.entered
        suspOn := if s then c.entered else []
        pauses := ps.map (c.uid, ·)
        cleanupOn := if (callee.map (·.cleanupOn.contains i)).getD false then c.entered else [] }
    -- The ops the callee may abort through run their clauses there, escapes and all.
    if a then c.escapeInto ops e else e)
    { diverge := diverges, whyDiv := if diverges then [.fixed] else [] }

/-- R-Loan for a callee's loans between capability parameters, against what is supplied: a loan
of `ga`'s state is of an instance its op results may lend, in that instance's mode (`handedLent`,
decisions 122, 294). What involves this code's own parameters goes on by instance. -/
def summaryLoans (loans : List (Nat × Nat × Bool)) (got : List CapInfo) (line : Nat) :
    M (List (Nat × Nat × Bool)) := do
  let mut out := []
  for (a, b, excl) in loans do
    match got[a]?, got[b]? with
    | some ga, some gb =>
      let lent := ga.handedLent
      let hit := hits lent gb.entered
      if !hit.isEmpty then reportLoan hit excl s!"loan between parameters {a} and {b}" line
      for u in conflicting lent excl do
        out := out ++ (gb.entered.filter (· != u)).map fun v => (u, v, excl)
    | _, _ => pure ()
  return out

/-- R-Loan for the loans a handler's clauses or `finally` hold on its Δ_inst and its own instance
(`WithFacts`, by index; the own instance last in `got`), against what a `with` supplies, as
`summaryLoans` at a call (`site_loans`): the own instance's clauses are known, so a borrow of its
state is a loan of it alone. -/
def siteLoans (loans : List (Nat × Nat × Bool)) (got : List CapInfo) (line : Nat) :
    M (List (Nat × Nat × Bool)) := do
  let own := got.length - 1
  let mut out := []
  for (a, b, excl) in loans do
    match got[a]?, got[b]? with
    | some ga, some gb =>
      let lent := if a == own then [(ga.uid, ga.excl)] else ga.handedLent
      let hit := hits lent gb.entered
      if !hit.isEmpty then reportLoan hit excl s!"clause loan between parameters {a} and {b}" line
      for u in conflicting lent excl do
        out := out ++ (gb.entered.filter (· != u)).map fun v => (u, v, excl)
    | _, _ => pure ()
  return out

/-- The summary of an instance as known from the last round; reaching it schedules its check. -/
def instSummary (u : Inst) : M Summary := do
  let s ← get
  if s.mute == 0 && !s.reached.contains u then set { s with reached := s.reached ++ [u] }
  return ((← get).known.lookup u).getD {}

/-- `callee_summary`: a call of `fd` reaches its body instance, whose summary it takes, with
the declared bounds until it is checked. -/
def calleeSummary (fd : FnDecl) : M Summary := do
  let body ← instSummary (.body fd.name)
  let p ← prog
  let bounds := if ((← get).known.lookup (.body fd.name)).isSome then body.bounds
    else declaredBounds p fd
  return { body with bounds }

/-- `supply_check`: R-Bound for each supplied capability that does not satisfy its parameter's
bound, one diagnostic per unmet component (reported at the capability argument, which the
model knows by the line of the call, `with` or `destroy`), blamed on the supplied capability's
cause for that component at the bound's value. -/
def supplyCheck (what : String) (ps : List CapParam) (got : List CapInfo) (bounds : List Bound)
    (line : Nat) : M Unit := do
  for ((p, c), b) in (ps.zip got).zip bounds do
    for need in b.violations c.sig true do
      errBlamed "R-Bound" line
        s!"the `{c.sig.effect}` capability supplied for `{p.name}` does not satisfy {what}'s bound: {reprStr need}"
        [c.cause need]

def diverges (unit : String) : M Bool := return (← get).diverging.contains unit

/-- R-FrameAlloc clause 5: a call with an S edge to `f`, on a call-graph cycle with the unit
being checked, allocates `f`'s frame from an `Alloc` parameter of `f`'s. -/
def frameAllocCall (fd : FnDecl) (f : String) (here : Eff) (l : Nat) : M Unit := do
  if !here.susp.isEmpty && !(fd.caps.any (·.effect == "Alloc")) then
    let st ← get
    let reaches (u : String) : List String := (st.reach.lookup u).getD []
    let g := "fn:" ++ f
    if (reaches st.checking).contains g && (reaches g).contains st.checking then
      errBlamed "R-FrameAlloc" l s!"`{f}` takes an `Alloc` for its frame"
        [here.suspWhy fun _ => true]

/-- What a `with` of `h` must supply (R-Bound): its body instance's summary as known now, the
top of every bound until it is checked. -/
def handlerSummary (h : HandlerDecl) : M Summary := do
  let s ← instSummary (.handler h.name)
  if ((← get).known.lookup (.handler h.name)).isSome then return s
  return { bounds := startBounds (← prog) h.caps,
           handler := some ⟨.open_ ANSWER_TOP, ResumeEnv.top, {}⟩ }

/-- What a `destroy` that runs `sd`'s glue must supply: its body instance's bounds as known now,
the starting ones until it is checked. -/
def glueSummary (sd : StructDecl) : M Summary := do
  let s ← instSummary (.drop sd.name)
  if ((← get).known.lookup (.drop sd.name)).isSome then return s
  return { bounds := startBounds (← prog) sd.dropCaps }

/-- `glue_instance`: `sd`'s glue given `got`, which must satisfy the glue's bound (R-Bound);
its body instance's summary (the loans it holds between its capability parameters). -/
def glueInstance (sd : StructDecl) (got : List CapInfo) (line : Nat) : M Summary := do
  let body ← glueSummary sd
  supplyCheck s!"the drop glue of `{sd.name}`" sd.dropCaps got body.bounds line
  return body

/-! ## Regions (S6 R5)

Arena owners, their activation, region capabilities, `Ref`s and boxes in an owner's region
(src/check: `places.rs`'s region identities, `builtins.rs`'s `check_owner_new`, `alloc_ref` and
`enter_backings`, `calls.rs`'s `region_cap` and `fix_call_slots`, `block.rs`'s `release_value`,
`edges.rs`'s `lost_dep`, `backings` and `recheck_caps`). A region is named by its identity: an
owner binder's brand (its name, or `name#n` once that name was a binder's in the code unit,
decisions 27, 109), `heap`, or the unit's ambient `_`. A `CTy.box` is in the ambient region of the
unit whose code holds the type, `CTy.rbox r` in another region `r`. Only a program with an owner,
a `Ref` or a box reaches these checks (`usesMut`). -/

/-- The region names weir reserves (`RESERVED_REGIONS`): a binder so spelled gets `name#n`. -/
def RESERVED_REGIONS : List String := ["_", "home", "heap", "caller", "ct", "foreign"]

/-- A box in region `r` where the ambient region is `amb`. -/
def mkBox (amb r : String) (t : CTy) : CTy := if r == amb then .box t else .rbox r t

/-- The identity the written region name `r` denotes here (`region_id`): the innermost binding
of that name that names a region, an owner local or a borrow of one; a binding naming none does
not shadow one. -/
def regionId (r : String) : M (Option String) := do
  let c ← getCtx
  return c.scopes.findSome? fun s => s.reverse.findSome? fun (n, b) =>
    if n != r then none else match b with
      | .loc id => (c.locals.getD id default).ty.ownerBrand
      | .cap _ => none

/-- The regions a written type names (`Ty::regions`): its `Ref`s', its region boxes', its `Gen`
handles' and its owner's brand, and what a release list names but its own `home`. -/
def tyRegionNames : Ty → List String
  | .rref r t | .rbox r t | .gen r t => r :: tyRegionNames t
  | .hstruct _ r | .henum _ r => [r]
  | .owner b => b.toList
  | .tracked b ts | .pool b ts => b.toList ++ (tyRegionNames ts).filter (· != "home")
  | .cons t ts => tyRegionNames t ++ tyRegionNames ts
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t => tyRegionNames t
  | _ => []

/-- A written type with each region it names resolved by `res` (`map_regions`); a release
list's `home` stays its owner's own region. -/
def resolveTy (amb : String) (res : String → String) : Ty → CTy
  | .rref r t => .rref (res r) (resolveTy amb res t)
  | .rbox r t => mkBox amb (res r) (resolveTy amb res t)
  | .hstruct n r => .hstruct n (res r)
  | .henum n r => .henum n (res r)
  | .box t => .box (resolveTy amb res t)
  | .owner b => .owner (b.map res)
  | .tracked b ts => .tracked (b.map res) (resolveTy amb (fun r => if r == "home" then r else res r) ts)
  | .pool b ts => .pool (b.map res) (resolveTy amb (fun r => if r == "home" then r else res r) ts)
  | .cons t ts => .cons (resolveTy amb res t) (resolveTy amb res ts)
  | .gen r t => .gen (res r) (resolveTy amb res t)
  | .ref t => .ref (resolveTy amb res t)
  | .refMut t => .refMut (resolveTy amb res t)
  | .cont t k => .cont (resolveTy amb res t) k
  | .queue t k => .queue (resolveTy amb res t) k
  | t => CTy.of t

/-- A branded owner type. -/
def tyBranded : Ty → Bool
  | .owner (some _) | .tracked (some _) _ | .pool (some _) _ => true
  | _ => false

/-- W-Type clause 2 (`check_ty_wf_in`, S6 R6): a brand is written only on the owner a binder
holds or one behind a borrow; a by-value part of a type (a release list's entry, a `Gen`'s,
`Ref`'s or box's payload, a continuation's value) names no binder. -/
def tyStray : Ty → Bool
  | .tracked _ ts | .pool _ ts => strayEntries ts || tyStray ts
  | .cons t ts => tyStray t || tyStray ts
  | .gen _ t | .box t | .rref _ t | .rbox _ t | .cont t _ | .queue t _ => tyBranded t || tyStray t
  | .ref t | .refMut t => tyStray t
  | _ => false
where
  strayEntries : Ty → Bool
  | .cons t ts => tyBranded t || strayEntries ts
  | _ => false

/-- A type written in code (`written_ty`): W-Name at each region it names that nothing binds
here (`region_bound`), and then the error type; else each region resolved where it is written,
all at once (`resolve_regions`): `_` the unit's own, a reserved one itself, any other its
innermost binder's identity. -/
def writtenTy (t : Ty) (line : Nat) : M CTy := do
  let amb ← ambientId
  let names := uniq (tyRegionNames t)
  let mut ok := true
  let params ← unitRegions
  -- `home` is bound in a homed struct's drop glue, where `self` lives in it (`Site::code`).
  let pr ← prog
  let glue := match (← getCtx).selfTy with
    | some (.struct n) => homedStruct pr n
    | _ => false
  for r in names do
    if !(["_", "heap", "caller", "ct"].contains r) && !(glue && r == "home") && !params.contains r && (← regionId r).isNone then
      errMsg "W-Name" line s!"`{r}` is not a region in scope"
      ok := false
  if !ok then return .err
  let mut m : List (String × String) := []
  for r in names do
    let bound ← regionId r
    let id := if r == "_" || r == "caller" then amb
      else if RESERVED_REGIONS.contains r || params.contains r then r
      else bound.getD r
    m := m ++ [(r, id)]
  return resolveTy amb (fun r => (m.lookup r).getD r) t

/-- Whether a parameter of written type `t` binds a region (`binds_region`, R-Home clause 12):
an owner, which owns its argument's region, or a borrow of one, which names it. -/
def bindsRegionTy : Ty → Bool
  | .owner _ | .ref (.owner _) | .refMut (.owner _) => true
  | _ => false

/-- The identity a signature's region binder `x` has in its body (`fresh_region` with nothing
bound yet): its name, or `x#1` for a reserved one. -/
def sigRegionId (x : String) : String :=
  if RESERVED_REGIONS.contains x then s!"{x}#1" else x

/-- The region binders of `f`'s signature, by name, with their identities: each parameter that is
or borrows an owner binds its region before any of the signature's types is resolved (R-Home
clause 12, S6 R6c). -/
def sigBinders (f : FnDecl) : List (String × String) :=
  (f.params.filter (bindsRegionTy ·.ty)).map fun q => (q.name, sigRegionId q.name)

/-- An owner type, or a borrow of one, branded with region `r` (`Ty::branded`). -/
def CTy.branded (r : String) : CTy → CTy
  | .owner _ => .owner (some r)
  | .tracked _ ts => .tracked (some r) ts
  | .pool _ ts => .pool (some r) ts
  | .ref t => .ref (t.branded r)
  | .refMut t => .refMut (t.branded r)
  | t => t

/-- A type of `f`'s signature as its body reads it (`written_regions`): each region a parameter
binds resolved to that parameter's identity (`sigBinders`). Without a region (`usesMut`) the type
as written. -/
def sigTy (p : Program) (f : FnDecl) (t : Ty) : CTy :=
  if !usesMut p then CTy.of t else
  let bs := sigBinders f
  resolveTy "_" (fun r => (bs.lookup r).getD r) t

theorem sigTy_free {p : Program} (h : usesMut p = false) (f t) : sigTy p f t = CTy.of t := by
  simp [sigTy, h]

/-- A parameter's type in its function's body (`declare_param`): one that is or borrows an owner
is branded with the region it binds (R-Home clause 6). -/
def paramTy (p : Program) (f : FnDecl) (q : Param) : CTy :=
  if usesMut p && bindsRegionTy q.ty then (sigTy p f q.ty).branded (sigRegionId q.name)
  else sigTy p f q.ty

theorem paramTy_free {p : Program} (h : usesMut p = false) (f q) : paramTy p f q = CTy.of q.ty := by
  simp [paramTy, sigTy, h]

/-- W-Name at each region a function's signature names but `_`, the reserved ones and those its
parameters bind (`check_ty_wf` of its header, `region_bound`): a capability parameter serves a
region but names none (decision 99). Without a region (`usesMut`) there is none. -/
def fnRegionDiags (p : Program) (f : FnDecl) : List Diag :=
  if !usesMut p then [] else
  ((f.params.map (·.ty) ++ [f.ret]).flatMap tyRegionNames).filterMap fun r =>
    if ["_", "heap", "caller", "ct"].contains r || f.regions.any (·.1 == r) ||
        (sigBinders f).any (·.1 == r) then none
    else some { rule := "W-Name", line := f.line }

mutual
/-- Whether every value `e` evaluates to is a `gen_new`'s that receives the expected type of the
`let` whose initialiser `e` is: `e` itself, the tail of a block, each branch of an `if` and each
arm of a `match`, a `with`'s body (`check_expr_kind`'s `exp`, passed on only there). -/
def genNewValue : Expr → Bool
  | .genNew .. => true
  | .let_ _ _ _ _ b | .seq _ _ b | .with_ _ _ _ _ _ b => genNewValue b
  | .if_ _ _ t e => genNewValue t && genNewValue e
  | .match_ _ _ _ _ bs => genNewValueList bs
  | _ => false
def genNewValueList : List Expr → Bool
  | [] => false
  | [e] => genNewValue e
  | e :: es => genNewValue e && genNewValueList es
end

/-- A `let`'s annotation (`check_block`'s `want_ty`): written in code (`writtenTy`), the value of
its type, an unbranded owner annotation keeping the value's brand (R-Owner). Without a region
(`usesMut`) the annotation is its type as written. -/
def letAnn (p : Program) (want : Ty) (got : CTy) (init : Expr) (line : Nat) : M CTy := do
  if !usesMut p then
    expectTy (CTy.of want) got init.line
    return CTy.of want
  if tyStray want then err "W-Type" line
  let w ← writtenTy want line
  if w == .err then return .err
  -- A `Gen` handle is invariant, so `gen_new`'s slot takes its type from the annotation
  -- (`check_gen_op`'s expected element), as weir's expected type gives it, to a `gen_new` the
  -- initialiser's value is (`genNewValue`), not to one its operands or statements check.
  let got := match w, got with
    | .gen r t, .gen q u =>
      if genNewValue init && r == q && t.same u then CTy.gen r t else got
    | _, _ => got
  expectTy w got init.line
  return match w, got.ownerBrand with
    | .owner none, some r => .owner (some r)
    | .tracked none ts, some r => .tracked (some r) ts
    | .pool none ts, some r => .pool (some r) ts
    | _, _ => w

theorem letAnn_free {p : Program} (h : usesMut p = false) (want got init l) :
    letAnn p want got init l = (do expectTy (CTy.of want) got init.line; pure (CTy.of want)) := by
  simp [letAnn, h]

/-- A new region binder's identity (`fresh_region`): its name, or `name#n` once a binder of this
code unit had an identity of that name (`fresh_region_id`, decision 109), or for a reserved
name. -/
def freshRegion (x : String) : M String := do
  let c ← getCtx
  let ids := uniq ((List.range c.locals.size).filterMap c.bindsAt)
  let k := (ids.filter fun i => (i.splitOn "#").headD i == x).length
  return if k == 0 && !RESERVED_REGIONS.contains x then x else s!"{x}#{k + 1}"

/-- An owner binder `x` owns the region its type is branded with, which a move hands on; an
unbranded one, just made, gets a fresh region as its brand (`declare`, R-Owner clause 1). -/
def brandOwner (p : Program) (x : String) (t : CTy) : M CTy := do
  if !usesMut p then return t
  match t with
  | .owner none => return .owner (some (← freshRegion x))
  | .tracked none ts => return .tracked (some (← freshRegion x)) ts
  | .pool none ts => return .pool (some (← freshRegion x)) ts
  | _ => return t

theorem brandOwner_free {p : Program} (h : usesMut p = false) (x t) : brandOwner p x t = pure t := by
  simp [brandOwner, h]

/-- R-Owner, live region use (`live_owner`): the region owner local `o` binds, while `o` itself
is owned and so is that region's binder, which a move may have handed it to; else R-Owner. -/
def liveOwner (o : String) (line : Nat) : M (Option String) := do
  let some id ← lookupLocal o | return none
  let some r := (← local_ id).binds | return none
  let f ← getFlow
  if !f.get id || !((binderIn (← getCtx) r).any f.get) then
    errMsg "R-Owner" line s!"`{o}` no longer owns its region: it was destroyed or moved"
    return none
  return some r

/-- The backings in view of the owners a value holding `os` is, holds or borrows (`backings`):
the `Alloc` capabilities in scope whose instance node it reaches. -/
def backingsOf (os : List Nat) : M (List CapInfo) := do
  let r ← reach os
  return ((← scopeCaps).map (·.2)).filter fun c => c.sig.effect == "Alloc" && c.node.any r.contains

/-- `enter_backings`: an allocation through, or a release of, the owners a value holding `os`
is, holds or borrows runs their backings' clauses at `at_` (a `backing` visit): each backing in
view is entered there, with its Δ_inst (R-Loan, `entryCheck`). -/
def enterBackings (os : List Nat) (at_ line : Nat) : M Eff := do
  visit "backing" at_
  let enters := uniq ((← backingsOf os).flatMap (·.entered))
  if enters.isEmpty then return {}
  let e : Eff := { enters }
  let loans ← entryCheck e [] line
  return { e with loans }

/-- The one implicit release (`release_value`, R-Owner clause 5): a value of type `t` holding
`os`, dropped without a `destroy` on a live path, releases an owner when `releases t`: a
`release` visit at `at_`; what it depends on must still be there (R-Escape at `line`), but where
an abort unwinds it (`unwound`), whose `unwind` judged that; then its backings are entered. -/
def releaseValue (t : CTy) (os : List Nat) (who : Option Nat) (unwound : Bool) (at_ line : Nat) :
    M Eff := do
  if (← getFlow).dead || !releases (← prog) t then return {}
  visit "release" at_
  if !unwound then regionDeps t os who line
  enterBackings os at_ line

/-- Where the scope of `let` local `id` ends (`leave_block`'s region checks, then `end_scope`'s
`release_owners`): a region it binds ends with it, so the block's value, produced at `line`, may
not name it (R-Escape; the value is then an error) and no local outside the block `blk` still
owned and live may (`outlives_region`, at the block's close `end_`); an owner it holds is
released, visited at its declaration, its dependencies judged at `end_`. Returns the value's
type. Without a region (`usesMut`) nothing happens. -/
def letRegionEnd (p : Program) (id : Nat) (blk : List Nat) (ty : CTy) (line end_ : Nat) : M CTy := do
  if !usesMut p then return ty
  let l ← local_ id
  let mut ty := ty
  if let some r := l.binds then
    if !(← getFlow).dead then
      if ty.heldRegions.contains r then
        errMsg "R-Escape" line s!"the block's value mentions region `{r}`, which ends with it"
        ty := .err
      for h in ← inScope do
        if blk.contains h || h == id then continue
        let lh ← local_ h
        if (← owned h) && ((← owes lh) || (← liveLater lh)) && lh.ty.regions.contains r then
          errMsg "R-Escape" end_ s!"`{lh.name}` outlives region `{r}`, which ends here"
  if ← releasedOwner id then
    discard <| releaseValue l.ty (← origins id) (some id) false l.decl end_
  return ty

theorem letRegionEnd_free {p : Program} (h : usesMut p = false) (id blk ty line end_) :
    letRegionEnd p id blk ty line end_ = pure ty := by
  simp [letRegionEnd, h]

/-- R-Escape where a function's scope ends with its result leaving it (`result_escape`'s
`owner_region_escape`, S6 R6c): its types `tys`, the declared one where it is written and the
actual one at the tail, may not name a region an owner parameter among `params` owns, which ends
with the call; reported at the first that does. Without a region (`usesMut`) nothing happens. -/
def ownerRegionEscape (p : Program) (params : List Nat) (tys : List (CTy × Nat)) : M Unit := do
  if !usesMut p then return
  if (← getFlow).dead then return
  for id in params do
    let some r := (← local_ id).binds | continue
    if let some (_, at_) := tys.find? fun (t, _) => t.heldRegions.contains r then
      errMsg "R-Escape" at_ s!"the result names region `{r}`, which a parameter owns and releases when its scope ends"

theorem ownerRegionEscape_free {p : Program} (h : usesMut p = false) (params tys) :
    ownerRegionEscape p params tys = pure () := by
  simp [ownerRegionEscape, h]

/-- R-Loan where a function's result leaves it (`result_loans`, decision 6580): what the result
reaches, `reached`, may hold no loan a write ended after it was made (a `with`'s exit code that
wrote what it lends), which the caller would read after that write; reported at its tail `line`.
Without an `&mut` (`usesMut`) nothing ends a loan a result reaches. -/
def resultLoans (p : Program) (reached : List Nat) (line : Nat) : M Unit := do
  if !usesMut p then return
  let c ← getCtx
  if reached.any fun x => (c.endedLoan x).isSome then err "R-Loan" line

theorem resultLoans_free {p : Program} (h : usesMut p = false) (reached line) :
    resultLoans p reached line = pure () := by
  simp [resultLoans, h]

/-- Where a function's or clause's scope ends (`end_scope`'s `release_owners` over its
parameters, S6 R6c): an owner parameter is released, the last declared first and each gone for
those before it (R-Owner clause 13), visited at its declaration (the unit's line), its
dependencies judged at `line`. Without a region (`usesMut`) nothing happens. -/
def paramRelease (p : Program) (params : List Nat) (line : Nat) : M Unit := do
  if !usesMut p then return
  let mut gone : List (Nat × Bool) := []
  for id in params.reverse do
    if ← releasedOwner id then
      let l ← local_ id
      discard <| releaseValue l.ty (← origins id) (some id) false l.decl line
      gone := (id, ← owned id) :: gone
      setOwned id false
  for (id, was) in gone do setOwned id was

theorem paramRelease_free {p : Program} (h : usesMut p = false) (params line) :
    paramRelease p params line = pure () := by
  simp [paramRelease, h]

/-- Where a clause's scope ends with its value of type `t` leaving it at `line` (S6 R6c): the
value may not name a region one of its owner parameters `params` owns, which ends first
(`handed_value`'s region binders, R-HandOut clause 2), and each owner parameter is released
there (`paramRelease`). Without a region (`usesMut`) nothing happens. -/
def clauseExit (p : Program) (params : List Nat) (t : CTy) (line : Nat) : M Unit := do
  if !usesMut p then return
  if !(← getFlow).dead then
    for id in params do
      let some r := (← local_ id).binds | continue
      if t.heldRegions.contains r then
        errMsg "R-HandOut" line s!"the clause's value names region `{r}`, which a parameter owns, which ends first"
        break
  paramRelease p params line

theorem clauseExit_free {p : Program} (h : usesMut p = false) (params t line) :
    clauseExit p params t line = pure () := by
  simp [clauseExit, h]

/-- R-HandOut where a `fallible` clause's `abort` (`fal`) hands out a value of type `t` that
leaves the scopes of `owners`, at `line` (`handed_value`'s region binders, decision 3660): it
may not name a region one of them binds, which ends there. Returns whether one does. Without a
region (`usesMut`) none does. Inside the fragment only an `abort` value reaches it: a
function's or clause's owners are its parameters, and an owner parameter is outside the
fragment (a borrowed one binds none). -/
def handedRegions (p : Program) (fal : Bool) (owners : List Nat) (t : CTy) (line : Nat) :
    M Bool := do
  if !usesMut p || !fal then return false
  let mut escaped := false
  for id in owners do
    let some r := (← local_ id).binds | continue
    if t.heldRegions.contains r then
      errMsg "R-HandOut" line s!"the `abort` value names region `{r}`, which a scope it leaves owns"
      escaped := true
  return escaped

theorem handedRegions_free {p : Program} (h : usesMut p = false) (fal owners t line) :
    handedRegions p fal owners t line = pure false := by
  simp [handedRegions, h]

/-- Where a live path reaches a value of type `!` and dies (`path_dies`), no later use or scope
end checks what is still owed on it: a region whose binder ended earlier on the path was released
with each of those values live, so a local in scope still owned and owed may not name it
(R-Escape, core.md §8.1 (b); decision 3569). Run before the path is marked dead; on a dead path
nothing. Without a region (`usesMut`) nothing happens. -/
def pathDiesOwed (p : Program) (line : Nat) : M Unit := do
  if !usesMut p then return
  if (← getFlow).dead then return
  let c ← getCtx
  for id in ← inScope do
    let l ← local_ id
    if !(← owned id) || !(← owes l) then continue
    for r in l.ty.regions do
      let some b := binderIn c r | continue
      if ← isDead b then
        errMsg "R-Escape" line
          s!"`{l.name}` is still owed where this path ends, after the owner of region `{r}` ended on it"
        break

theorem pathDiesOwed_free {p : Program} (h : usesMut p = false) (line) :
    pathDiesOwed p line = pure () := by
  simp [pathDiesOwed, h]

/-- A statement's value (`dropped_value`), neither linear nor to be destroyed, is released where
the statement drops it. -/
def stmtRelease (p : Program) (t : CTy) (os : List Nat) (line : Nat) : M Unit := do
  if !usesMut p || isLinear p t || mustDestroy p t then return
  discard <| releaseValue t os none false line line

theorem stmtRelease_free {p : Program} (h : usesMut p = false) (t os line) :
    stmtRelease p t os line = pure () := by
  simp [stmtRelease, h]

/-- A region capability's uid: one instance per owner local and capability, apart from every
uid `freshUid` hands out. -/
def REGION_UID : Nat := 2000000000

def regionCapUid (owner : Nat) (alloc : Bool) : Nat := REGION_UID + 2 * owner + (if alloc then 1 else 0)

/-- Whether an op signature names the ambient region (`ambient_ops`): a `Box[_]` or `Ref[_]`. -/
def tyNamesAmbient : Ty → Bool
  | .box _ => true
  | .rref r t | .rbox r t => r == "_" || tyNamesAmbient t
  | .ref t | .refMut t | .cont t _ | .queue t _ => tyNamesAmbient t
  | _ => false

/-- An effect whose instances serve a region (`carries_region`): an allocator's, or one whose op
signatures name `_`, the region its instance fixes. -/
def carriesRegion (p : Program) (e : String) : Bool :=
  e == "Alloc" || e == "Free" ||
    (effectDecl p e).any fun ed => ed.ops.any fun od => (od.ret :: od.params.map (·.ty)).any tyNamesAmbient

/-- An enum whose payloads name its home (R-Home clause 1). -/
def homedEnum (p : Program) (n : String) : Bool :=
  (enumDecl p n).any fun e => e.variants.any (·.payload.any tyNamesHome)

/-- Whether a written type gives a region to a declared struct or enum that has no home-relative
fields (`check_ty_wf`'s "takes no region", W-Type). -/
def tyHomeOnPlain (p : Program) : Ty → Bool
  | .hstruct n _ => (structDecl p n).isSome && !homedStruct p n
  | .henum n _ => (enumDecl p n).isSome && !homedEnum p n
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => tyHomeOnPlain p t
  | _ => false

/-- A type written in a declaration at `line` (`check_ty_wf`, `resolve_written`): W-Type where it
gives a plain struct a region, W-Name at each region it names that `ok` does not admit there. -/
def declTyDiags (p : Program) (ok : List String) (t : Ty) (line : Nat) : List Diag :=
  (if tyHomeOnPlain p t then [{ rule := "W-Type", line }] else []) ++
  (tyRegionNames t).filterMap fun r =>
    if ok.contains r then none else some { rule := "W-Name", line }

/-- W-Type and W-Name over capability parameters' regions (`check_cap_params_wf`,
`cap_regions_named`): a `[region]` on an effect that serves none is W-Type; one it serves must be
a region parameter in `binders` or a reserved one. Gated on `usesMut` or an indexed capability. -/
def capRegionDiags (p : Program) (binders : List String) (cps : List CapParam) : List Diag :=
  if !usesMut p && cps.all (·.region.isNone) then [] else
  cps.flatMap fun cp => match cp.region with
    | none => []
    | some r =>
      if (effectDecl p cp.effect).isNone then []
      else if !carriesRegion p cp.effect then [{ rule := "W-Type", line := cp.line }]
      else if ["_", "home", "heap", "caller", "ct"].contains r || binders.contains r then []
      else [{ rule := "W-Name", line := cp.line }]

/-- A struct's fields name only `home` or `heap`, and give no plain struct a region; its glue's
capabilities serve declared regions (S6 R6). Without a region (`usesMut`) there is none. -/
def structRegionDiags (p : Program) (s : StructDecl) : List Diag :=
  (if !usesMut p then [] else s.fields.flatMap fun f => declTyDiags p ["home", "heap"] f.ty f.line) ++
  (if s.drop.isSome then capRegionDiags p [] s.dropCaps else [])

/-- An enum's payloads, as a struct's fields (`structRegionDiags`). -/
def enumRegionDiags (p : Program) (e : EnumDecl) : List Diag :=
  if !usesMut p then [] else
  e.variants.flatMap fun v => v.payload.flatMap fun t => declTyDiags p ["home", "heap"] t v.line

/-- An op's signature names only `_` or `heap` (`Site::Effect`). -/
def opRegionDiags (p : Program) (o : OpDecl) : List Diag :=
  if !usesMut p then [] else
  (o.ret :: o.params.map (·.ty)).flatMap fun t => declTyDiags p ["_", "heap"] t o.line

/-- A function's signature gives no plain struct a region; its capabilities serve declared
regions (`fnRegionDiags` has the names its types write). -/
def fnHomeDiags (p : Program) (f : FnDecl) : List Diag :=
  (if !usesMut p then [] else
    (f.ret :: f.params.map (·.ty)).flatMap fun t =>
      if tyHomeOnPlain p t then [{ rule := "W-Type", line := f.line }] else []) ++
  capRegionDiags p (f.regions.map (·.1)) f.caps

/-- A handler's capabilities serve declared regions, and its fields' and clauses' parameter types,
written in its body instance before any binder, name only `_`, `heap`, `caller` or `ct`
(`written_regions` there). -/
def handlerRegionDiags (p : Program) (h : HandlerDecl) : List Diag :=
  capRegionDiags p [] h.caps ++
  if !usesMut p || (effectDecl p h.effect).isNone then [] else
  let ok := ["_", "heap", "caller", "ct"]
  h.fields.flatMap (fun fp => (declTyDiags p ok fp.ty h.line).filter (·.rule == "W-Name")) ++
  h.clauses.flatMap fun c => match opDecl p h.effect c.op with
    | none => []
    | some od => (c.params.zip od.params).flatMap fun (q, _) =>
      (declTyDiags p ok q.ty c.line).filter (·.rule == "W-Name")

/-- The region capability `c` serves (`sig.region`), where its effect carries one: a region
capability its owner's, a `with` instance the region its `_` was fixed to there, any other (a
parameter, the root's) the unit's ambient region `amb`. -/
def capRegionIn (p : Program) (c : Ctx) (amb : String) (ci : CapInfo) : Option String :=
  if !carriesRegion p ci.sig.effect then none
  else if ci.uid ≥ REGION_UID then ci.node.bind fun id => (c.locals.getD id default).binds
  else ci.region.orElse fun _ => (c.instRegions.lookup ci.uid).orElse fun _ => some amb

def capRegion (ci : CapInfo) : M (Option String) := do
  return capRegionIn (← prog) (← getCtx) (← ambientId) ci

/-- The region capability `o.alloc` or `o.free` (`region_cap`, `owner_cap`): `o` an owner local in
scope (W-Name), owning its region (R-Owner clause 2), for `alloc` inside its activation (R-Owner
clause 3); what the owner depends on must be there (R-Escape). Owners are local handlers with
tail ops and an empty clause row on a `shared` receiver: the capability's node is the owner, and
entering it enters the owner's backings in view. Resolving `o.alloc` is a point that may run
them (a `backing` visit). -/
def regionCap (o : String) (alloc : Bool) (line : Nat) : M (Option CapInfo) := do
  let some id ← lookupLocal o | do
    errMsg "W-Name" line s!"`{o}` is not a region owner in scope"
    return none
  if !(← local_ id).ty.isOwner then
    errMsg "W-Name" line s!"`{o}` is not a region owner in scope"
    return none
  let some r ← liveOwner o line | return none
  if alloc && !(← getCtx).active.contains r then
    errMsg "R-Owner" line s!"`{o}.alloc` is ambient only inside `with {o}`"
    return none
  localDeps id line
  let backs ← backingsOf (← origins id)
  if alloc then visit "backing" line
  let kinds : List (String × Kind) :=
    if alloc then [("free", .tail), ("alloc", .tail), ("resize", .tail)] else [("free", .tail)]
  return some { sig := { effect := if alloc then "Alloc" else "Free", kinds, shared := true,
                         portable := true, row := [], forget := true, fixed := false },
                level := OUTER, uid := regionCapUid id alloc, node := some id, state := none,
                results := some [], reach := uniq (backs.flatMap (·.lent)) }

/-- `resolve_caps` with region capabilities (`o.alloc`, `o.free`, `regionCap`). -/
def resolveCapsR (names : List String) (line : Nat) : M (Option (List CapInfo)) := do
  let mut out := []
  for x in names do
    match regionCap? x with
    | some (o, alloc) =>
      match ← regionCap o alloc line with
      | some c => out := out ++ [c]
      | none => return none
    | none =>
      match ← lookup x with
      | some (.cap c) => out := out ++ [c]
      | some _ =>
        err "W-Cap" line
        return none
      | none =>
        err "W-Name" line
        return none
  return some out

/-- A capability list: with an owner in the program, its region capabilities resolve
(`resolveCapsR`); without one, a string `o.alloc` names no binder (W-Name). -/
def resolveCapsG (p : Program) (names : List String) (line : Nat) : M (Option (List CapInfo)) :=
  if usesMut p then resolveCapsR names line else resolveCaps names line

theorem resolveCapsG_free {p : Program} (h : usesMut p = false) (names line) :
    resolveCapsG p names line = resolveCaps names line := by
  simp [resolveCapsG, h]

/-- `recheck_caps` after the operands, which may have ended what a capability argument depends
on: a region capability's owner must still own its region (R-Owner), and what the owner depends
on be there (R-Escape); any other is a use of its instance (`capUse`). Whether every owner is. -/
def recheckCaps (names : List String) (got : List CapInfo) (line : Nat) : M Bool := do
  let mut ok := true
  for (x, c) in names.zip got do
    match regionCap? x with
    | some (o, _) =>
      match ← liveOwner o line with
      | some _ => if let some n := c.node then localDeps n line
      | none => ok := false
    | none => capUse c line
  return ok

def recheckCapsG (p : Program) (names : List String) (got : List CapInfo) (line : Nat) : M Unit := do
  if usesMut p then discard <| recheckCaps names got line
  else for ci in got do capUse ci line

theorem recheckCapsG_free {p : Program} (h : usesMut p = false) (names got line) :
    recheckCapsG p names got line = (do for ci in got do capUse ci line) := by
  simp [recheckCapsG, h]

/-- The region pairs of a callee's parameter type and an argument's (`region_pairs`, R-Home clause
4): (callee region, caller region) at each region position; the callee's `Box[_]` is in its `_`,
the caller's in its own ambient `amb`, and a homed type's home is a position. -/
def regionPairs (amb : String) : CTy → CTy → List (String × String)
  | .box p, .box a => ("_", amb) :: regionPairs amb p a
  | .box p, .rbox r a => ("_", r) :: regionPairs amb p a
  | .rbox s p, .box a => (s, amb) :: regionPairs amb p a
  | .rbox s p, .rbox r a | .rref s p, .rref r a | .gen s p, .gen r a =>
    (s, r) :: regionPairs amb p a
  | .hstruct n s, .hstruct m r | .henum n s, .henum m r => if n == m then [(s, r)] else []
  | .ref p, .ref a | .ref p, .refMut a | .refMut p, .ref a | .refMut p, .refMut a
  | .cont p _, .cont a _ | .queue p _, .queue a _ => regionPairs amb p a
  | _, _ => []

/-- A callee's region `r` instantiated (`inst_region`): its slot (`caller` is `_`) as `sub` fixed
it, else the caller's ambient region `amb` for `_`, else `r` itself. -/
def instRegion (amb : String) (sub : List (String × String)) (r : String) : String :=
  let s := if r == "caller" then "_" else r
  (sub.lookup s).getD (if s == "_" then amb else r)

/-- A callee's type with its region slots instantiated (`map_regions` by `inst_region`). -/
def instTy (amb : String) (sub : List (String × String)) : CTy → CTy
  | .box t => mkBox amb (instRegion amb sub "_") (instTy amb sub t)
  | .rbox s t => mkBox amb (instRegion amb sub s) (instTy amb sub t)
  | .rref s t => .rref (instRegion amb sub s) (instTy amb sub t)
  | .gen s t => .gen (instRegion amb sub s) (instTy amb sub t)
  | .hstruct n s => .hstruct n (instRegion amb sub s)
  | .henum n s => .henum n (instRegion amb sub s)
  | .ref t => .ref (instTy amb sub t)
  | .refMut t => .refMut (instTy amb sub t)
  | .cont t k => .cont (instTy amb sub t) k
  | .queue t k => .queue (instTy amb sub t) k
  | t => t

/-- Whether a callee's type names one of the region slots `ss` (`RegionInst::unfailed`). -/
def CTy.namesSlot (ss : List String) : CTy → Bool
  | .box t => ss.contains "_" || t.namesSlot ss
  | .rref s t | .rbox s t | .gen s t => ss.contains s || t.namesSlot ss
  | .hstruct _ s | .henum _ s => ss.contains s
  | .owner (some s) | .tracked (some s) _ | .pool (some s) _ => ss.contains s
  | .ref t | .refMut t | .cont t _ | .queue t _ => t.namesSlot ss
  | _ => false

/-- The regions a value of type `t` lives in or points into, its box in the ambient region `amb`
counted (`Ty::regions` of weir's type, where `Box[_]` names `_`). -/
def CTy.regionsAt (amb : String) : CTy → List String
  | .box t => amb :: t.regionsAt amb
  | .rref r t | .rbox r t => r :: t.regionsAt amb
  | .hstruct _ r => [r]
  | .owner b => b.toList
  | .ref t | .refMut t | .cont t _ | .queue t _ => t.regionsAt amb
  | _ => []

/-- A perform's result type (`check_perform`): `!` for a `raise` or `terminal` op, else the op's
declared result with its `_` the region the capability's instance serves (`inst_region`, R-Home):
`e: Mk[heap]` makes `e.mk()`'s `Box[_] R` a `Box[heap] R`. Without a region (`usesMut`) the
result is as declared. -/
def performTy (p : Program) (ci : CapInfo) (kind : Kind) (od : OpDecl) : M CTy := do
  if kind == .raise || kind == .terminal then return CTy.never
  if !usesMut p then return CTy.of od.ret
  let amb ← ambientId
  let r := (← capRegion ci).getD amb
  return instTy amb [("_", r)] (CTy.of od.ret)

theorem performTy_free {p : Program} (h : usesMut p = false) (ci kind od) :
    performTy p ci kind od =
      pure (if (kind == .raise || kind == .terminal) = true then CTy.never else CTy.of od.ret) := by
  unfold performTy
  by_cases hk : (kind == .raise || kind == .terminal) = true <;> simp [hk, h]

/-- A handler's field types at a `with` (`check_with`'s constructor): its `_` the installer's
ambient region, as a call's unfixed `_` (`inst_region`). Without a region (`usesMut`) they are as
declared. -/
def withFieldTys (p : Program) (h : HandlerDecl) : M (List CTy) := do
  if !usesMut p then return h.fields.map fun fp => CTy.of fp.ty
  let amb ← ambientId
  return h.fields.map fun fp => instTy amb [] (CTy.of fp.ty)

theorem withFieldTys_free {p : Program} (h : usesMut p = false) (hd) :
    withFieldTys p hd = pure (hd.fields.map fun fp => CTy.of fp.ty) := by
  simp [withFieldTys, h]

/-- The region a `with`'s owner field owns (R-Home clause 15, `check_with`'s `state_region`): the
first field whose declared type is an owner, unless the handler is a user allocator, owns the
instance's `_`, and its argument brings that region: an owner place its brand (`owner_named`),
anything else (a new owner) a fresh one named after the capability (`fresh_region`). While the
operands are checked it is the moving home (`moving_home`, `movingHome`), popped by
`withHomeExit`. Without a region (`usesMut`) there is none. -/
def withHomeEnter (p : Program) (h : HandlerDecl) (args : List Expr) (c : String) :
    M (Option String) := do
  if !usesMut p then return none
  let arg? := ((h.fields.zip args).find? fun (fp, _) =>
    fp.ty matches .owner _ | .tracked .. | .pool ..).map (·.2)
  let sr ← match arg? with
    | some a =>
      if h.effect == "Alloc" || h.effect == "Free" then pure none
      else do
        let named ← match a with
          | .read _ q => pure ((← placeDeclTy q).bind CTy.ownerBrand)
          | _ => pure none
        match named with
        | some r => pure (some r)
        | none => pure (some (← freshRegion c))
    | none => pure none
  modifyCtx fun cx => { cx with movingHome := sr :: cx.movingHome }
  return sr

theorem withHomeEnter_free {p : Program} (h : usesMut p = false) (hd args c) :
    withHomeEnter p hd args c = pure none := by
  simp [withHomeEnter, h]

/-- The end of `withHomeEnter`'s moving home, once the operands are checked. -/
def withHomeExit (p : Program) : M Unit := do
  if !usesMut p then return
  modifyCtx fun cx => { cx with movingHome := cx.movingHome.drop 1 }

theorem withHomeExit_free {p : Program} (h : usesMut p = false) : withHomeExit p = pure () := by
  simp [withHomeExit, h]

/-- The types a `with`'s arguments are compared with (`check_with`, R-Home clause 4; Finding
7361): the instance's `_` is fixed as a call's unfixed slot (`fix_call_slots`), first by the
capabilities of Δ_inst that serve a region (a second other region is `withRegion`'s R-Home), then
by the region its owner field owns (`sr`, `withHomeEnter`; R-Home where a capability fixed it,
clause 15), then by each argument's region at its field's region positions, a second other region
R-Home. A field whose type names a slot so failed, its brand among them (`unfailed`), is not
compared (`.err`); each other is instantiated as a call's parameter, `_` the region fixed or else
the installer's own, an owner field's brand too (`map_regions`), where an unbranded owner
argument, a new one, takes that brand (`opened`) and so agrees with it. Without a region
(`usesMut`) they are `fts`, `withFieldTys`'s. -/
def withFieldFix (p : Program) (h : HandlerDecl) (inst : List CapInfo) (sr : Option String)
    (fts tys : List CTy) (line : Nat) : M (List CTy) := do
  if !usesMut p then return fts
  let amb ← ambientId
  let mut sub : List (String × String) := []
  let mut failed : List String := []
  for c in inst do
    if let some r ← capRegion c then
      match sub.lookup "_" with
      | none => sub := [("_", r)]
      | some a => if a != r then failed := ["_"]
  if let some r := sr then
    match sub.lookup "_" with
    | none => sub := [("_", r)]
    | some a =>
      errMsg "R-Home" line s!"`{h.name}`'s region owner field owns the instance's region `_`, but a capability fixes it to `{a}`"
      if a != r then failed := ["_"]
  let decl := h.fields.map fun fp => CTy.of fp.ty
  for ((ft, t), i) in (decl.zip tys).zipIdx do
    for (s, r) in regionPairs amb ft t do
      let s := if s == "caller" then "_" else s
      if s == "_" then
        match sub.lookup s with
        | none => sub := sub ++ [(s, r)]
        | some a =>
          if a != r then
            errMsg "R-Home" line s!"argument {i + 1} is in region `{r}`, but the instance's region `_` is `{a}`"
            failed := failed ++ [s]
  return decl.mapIdx fun i ft => match ft with
    | .owner (some s) =>
      if failed.contains s then CTy.err
      else if tys[i]? == some (.owner none) then .owner none
      else .owner (some (instRegion amb sub s))
    | _ => if ft.namesSlot failed then CTy.err else instTy amb sub ft

theorem withFieldFix_free {p : Program} (h : usesMut p = false) (hd inst sr fts tys line) :
    withFieldFix p hd inst sr fts tys line = pure fts := by
  simp [withFieldFix, h]

/-- The type check of a store `b.f = v` (`check_assign`, `home_store`): where `f` is a
home-relative field of a homed struct (not its owner field), `v` must live in `b`'s home: its
first region another is R-Home, and the types are then not compared; else W-Type as any store.
Without a region (`usesMut`) it is the type comparison. -/
def storeTy (p : Program) (b : Place) (f : String) (pt t : CTy) (line : Nat) : M Unit := do
  if !usesMut p then return ← expectTy pt t line
  let amb ← ambientId
  let home? : Option String := match ← placeDeclTy b with
    | some bt => match derefStruct p bt, derefHome bt with
      | some s, some h =>
        match (structDecl p s).bind fun sd => sd.fields.find? (·.name == f) with
        | some fd => match fd.ty with
          | .owner _ => none
          | ty => if tyNamesHome ty then some h else none
        | none => none
      | _, _ => none
    | none => none
  match home?, (t.regionsAt amb).head? with
  | some h, some r =>
    if r != h then errMsg "R-Home" line s!"field `{f}` is in region `{r}`, but the value's home is `{h}`"
    else expectTy pt t line
  | _, _ => expectTy pt t line

theorem storeTy_free {p : Program} (h : usesMut p = false) (b f pt t line) :
    storeTy p b f pt t line = expectTy pt t line := by
  simp [storeTy, h]

/-- A callee's type with each region its owner parameters bind renamed to the region the call's
argument for it brings (`inst_region` over `owner_regions`, S6 R6c). -/
def renameRegions (m : List (String × String)) : CTy → CTy
  | .rref s t => .rref ((m.lookup s).getD s) (renameRegions m t)
  | .rbox s t => .rbox ((m.lookup s).getD s) (renameRegions m t)
  | .box t => .box (renameRegions m t)
  | .owner b => .owner (b.map fun s => (m.lookup s).getD s)
  | .hstruct n s => .hstruct n ((m.lookup s).getD s)
  | .ref t => .ref (renameRegions m t)
  | .refMut t => .refMut (renameRegions m t)
  | .cont t k => .cont (renameRegions m t) k
  | .queue t k => .queue (renameRegions m t) k
  | t => t

/-- R-Home at a call of `fd` (`fix_call_slots`, `cap_serves`, `home_fix`): the callee's slots —
its `_` and its region parameters — are fixed by the region each capability that serves one
serves (an indexed `Alloc[r]` fixes `r`; one declared `[heap]` must serve the heap), then by each
argument's region at its parameter type's region positions, an owner parameter's written brand
among them, paired with the owner passed (its brand, else a fresh region; R-Home clause 6); a slot
fixed again to another region is R-Home, and a parameter whose type names it is then not checked.
Each other parameter is
checked against its argument at its instantiated type; the result is instantiated, `_` the fixed
region or else the caller's own. Without a region (`usesMut`) the parameter types are checked as
written. -/
def callTypes (p : Program) (fd : FnDecl) (got : List CapInfo) (pts tys : List CTy)
    (args : List Expr) (ret : CTy) (line : Nat) : M CTy := do
  if !usesMut p then
    for ((pt, t), a) in (pts.zip tys).zip args do expectTy pt t a.line
    return ret
  let amb ← ambientId
  let admits := fun (s : String) => s == "_" || fd.regions.any (·.1 == s)
  let mut sub : List (String × String) := []
  let mut failed : List String := []
  let mut fixes : List (String × String × String) := []
  for (cp, c) in fd.caps.zip got do
    if let some r ← capRegion c then
      let s := cp.region.getD "_"
      if s == "heap" && r != "heap" then
        errMsg "R-Home" line s!"capability `{cp.name}` serves region `{r}`, but `{fd.name}` declares `{cp.name}: {cp.effect}[heap]`"
      else fixes := fixes ++ [(s!"capability `{cp.name}`", s, r)]
  for ((pt, t), i) in (pts.zip tys).zipIdx do
    -- An owner parameter's written brand is a region position, paired with the region of the
    -- owner passed: its brand, else a fresh one (`owner_regions`, R-Home clause 6).
    if let some s := pt.ownerBrand then
      let s := if s == "caller" then "_" else s
      -- A borrowed owner argument naming no region (an unbranded struct field), lent where the
      -- callee names its brand beyond this parameter, is W-Name (`owner_operand_region`).
      let borrowed := match pt with
        | .ref _ | .refMut _ => true
        | _ => false
      let beyond := ret.regions.contains s
        || (pts.zipIdx.any fun (q, j) => j != i && q.regions.contains s)
        || fd.caps.any (·.region == some s)
      if borrowed && t.ownerBrand.isNone && (s == "_" || fd.regions.any (·.1 == s)) && beyond then
        errMsg "W-Name" ((args[i]?).map (·.line) |>.getD line) "the owner operand names no region"
      let r := t.ownerBrand.getD s!"{((fd.params[i]?).map (·.name)).getD "_"}#{line}"
      fixes := fixes ++ [(s!"argument {i + 1}", s, r)]
    for (s, r) in regionPairs amb pt t do
      fixes := fixes ++ [(s!"argument {i + 1}", if s == "caller" then "_" else s, r)]
  for (what, s, r) in fixes do
    match sub.lookup s with
    | none => if admits s then sub := sub ++ [(s, r)]
    | some a =>
      if a != r then
        errMsg "R-Home" line s!"{what} is in region `{r}`, but region `{s}` of this call to `{fd.name}` is `{a}`"
        failed := failed ++ [s]
  -- Each parameter that is or borrows an owner binds the region its argument's type is branded
  -- with, else a fresh one (`owner_regions`, R-Owner; S6 R6c).
  let mut named : List (String × String) := []
  let mut brands : List (Option String) := []
  for (prm, (pt, t)) in fd.params.zip (pts.zip tys) do
    if bindsRegionTy prm.ty then
      let r := t.ownerBrand.getD s!"{prm.name}#{line}"
      if !RESERVED_REGIONS.contains prm.name then named := named ++ [(prm.name, r)]
      brands := brands ++ [some r]
    else if pt.ownerBrand.isSome then
      brands := brands ++ [some (t.ownerBrand.getD s!"{prm.name}#{line}")]
    else brands := brands ++ [none]
  for (((pt, t), a), b) in ((pts.zip tys).zip args).zip brands do
    if !pt.namesSlot failed then
      let ipt := instTy amb sub (renameRegions named pt)
      match b with
      | some r => expectTy (ipt.branded r) (t.branded r) a.line
      | none => expectTy ipt t a.line
  return instTy amb sub (renameRegions named ret)

theorem callTypes_free {p : Program} (h : usesMut p = false) (fd got pts tys args ret line) :
    callTypes p fd got pts tys args ret line =
      (do for ((pt, t), a) in (pts.zip tys).zip args do expectTy pt t a.line
          pure ret) := by
  simp [callTypes, h]

/-- After a call's operands (`check_fn_call`): each argument's dependencies, by its origins and
its type's regions, must still be there (R-Escape, `value_deps`), then each capability argument
(`recheckCaps`). Without a region, only the latter, as uses of their instances. -/
def callAfterArgs (p : Program) (names : List String) (got : List CapInfo) (tys : List CTy)
    (oss : List (List Nat)) (line : Nat) : M Unit := do
  if usesMut p then
    for (t, os) in tys.zip oss do regionDeps t os none line
  recheckCapsG p names got line

theorem callAfterArgs_free {p : Program} (h : usesMut p = false) (names got tys oss line) :
    callAfterArgs p names got tys oss line = (do for ci in got do capUse ci line) := by
  simp [callAfterArgs, recheckCapsG, h]

/-- R-Home at a `with` (`fix_call_slots` over Δ_inst): each capability serving a region fixes the
instance's `_`, a second other region R-Home. An instance of an effect whose ops name `_` serves
the region fixed, else the installer's own (`sig.region`); a user allocator (S6 R7) serves the
region its `region c` capability serves, and without `region` one of its own, which nothing else
names (`own_region`). An instance with an owner field serves the region that field owns (`sr`,
`withHomeEnter`; R-Home clause 15), which its node binds as an owner local binds its brand
(`instance_cap`'s `set_region`, R-Escape clause 5), so a value naming it depends on the instance
and not on the owner moved into the field, which the node no longer depends on either. -/
def withRegion (p : Program) (h : HandlerDecl) (inst : List CapInfo) (sr : Option String)
    (node uid line : Nat) : M Unit := do
  if !usesMut p then return
  let mut slot : Option String := none
  for (cp, c) in h.caps.zip inst do
    if let some r ← capRegion c then
      match slot with
      | none => slot := some r
      | some a =>
        if a != r then
          errMsg "R-Home" line s!"capability `{cp.name}` is in region `{r}`, but the instance's region `_` is `{a}`"
  if h.effect == "Alloc" || h.effect == "Free" then
    let r ← match h.regionFrom with
      | some rc => match (h.caps.zip inst).find? (·.1.name == rc) with
        | some (_, ci) => capRegion ci
        | none => pure none
      | none => pure (some s!"{h.name}#own{uid}")
    if let some r := r then
      modifyCtx fun c => { c with instRegions := c.instRegions ++ [(uid, r)] }
  else if let some r := sr then
    let gone := binderIn (← getCtx) r
    modifyFlow fun f => f.setOrig node ((f.orig node).filter (some · != gone))
    modifyCtx fun c => { c with instRegions := c.instRegions ++ [(uid, r)],
                                regionNodes := c.regionNodes ++ [(node, r)] }
  else if carriesRegion p h.effect then
    let r ← match slot with
      | some r => pure r
      | none => ambientId
    modifyCtx fun c => { c with instRegions := c.instRegions ++ [(uid, r)] }

theorem withRegion_free {p : Program} (h : usesMut p = false) (hd inst sr node uid line) :
    withRegion p hd inst sr node uid line = pure () := by
  simp [withRegion, h]

/-- R-Escape where a `with` whose owner field owns its `_` ends (`with_exit`'s
`scope_end_escape` over the instance node, which binds that region `sr`, R-Escape clause 5): the
`with`'s value of type `t` may not name it, and no local in scope still owned and live after it
(`outlives_region`) may either. Without a region (`usesMut`), or without an owner field, nothing
happens. -/
def withRegionEnd (p : Program) (sr : Option String) (t : CTy) (line : Nat) : M Unit := do
  if !usesMut p then return
  let some r := sr | return
  if t.heldRegions.contains r then
    errMsg "R-Escape" line s!"the `with`'s value mentions region `{r}`, which ends with it"
  if (← getFlow).dead then return
  for h in ← inScope do
    let lh ← local_ h
    if (← owned h) && ((← owes lh) || (← liveLater lh)) && lh.ty.regions.contains r then
      errMsg "R-Escape" line s!"`{lh.name}` outlives region `{r}`, which ends here"

theorem withRegionEnd_free {p : Program} (h : usesMut p = false) (sr t line) :
    withRegionEnd p sr t line = pure () := by
  simp [withRegionEnd, h]

/-- `destroy o`'s release of the owner `o` is or holds (`destroy_here`): an owner gives its
storage back through its backings here (`release` and `backing` visits). What `o` depends on, by
its type's regions too, is `releaseCheck`'s, before (`release_deps`, decision 7203). -/
def ownerDestroy (p : Program) (id : Nat) (t : CTy) (line : Nat) : M Unit := do
  if !usesMut p then return
  match t with
  | .owner _ | .answer _ =>
    if releases p t then visit "release" line
    discard <| enterBackings (← origins id) line line
  -- A tracked arena or pool is released only by its `destroy` (S6 R6), and so is one a
  -- destroyed struct or enum holds (its glue's field items).
  | .tracked .. | .pool .. =>
    visit "release" line
    discard <| enterBackings (← origins id) line line
  | .struct _ | .enum _ =>
    if holdsOwner p t then
      visit "release" line
      discard <| enterBackings (← origins id) line line
  | _ => pure ()

theorem ownerDestroy_free {p : Program} (h : usesMut p = false) (id t line) :
    ownerDestroy p id t line = pure () := by
  simp [ownerDestroy, h]

/-- `op_eff`: what entering capability `ci` for op `op` (its kind, else `dflt`) takes here, each
edge and flag with the component of the capability that causes it (R-Bound). -/
def opEff (ci : CapInfo) (op : String) (dflt : Kind) : Eff :=
  let ed := kindEdges ((ci.sig.kinds.lookup op).getD dflt)
  let dv := ci.sig.diverge
  let here : Eff := { aborts := if ed.a then [(ci.level, none)] else [],
                      whyA := if ed.a then [(ci.level, ci.kindCause op ONLY_A)] else [],
                      susp := if ed.s then [(ci.level, none)] else [],
                      whyS := if ed.s then [(ci.level, [.fixed])] else [],
                      diverge := dv, whyDiv := if dv then ci.cause (.attr .terminates) else [],
                      sched := ed.s || ci.sig.sched, whySched := ci.entrySched ed.s,
                      enters := uniq ci.entered,
                      suspOn := if ed.s then uniq ci.entered else [],
                      pauses := if ed.s then [(ci.uid, op)] else [] }
  if ed.a then ci.escapeInto (some [op]) here else here

/-- `arena[c]()`, `tracked_arena[c]()`, `pool[c]()` (`check_owner_new`): a new, unbranded owner of
type `ty` backed by the `Alloc` capability `c` (W-Cap otherwise), whose `alloc` is `tail` (R-Owner
clause 6, blamed on it, clause 11). Creation is charged the backing's `free` and enters it
(R-Loan); the owner depends on the backing's instance, which is how its uses find their backing
(`backings`). The backing may be a region capability `x.alloc` (S6 R6c), an owner's own
region -/
def chkOwnerNew (ty : CTy) (l : Nat) (c : String) : M Info := do
  let some got ← resolveCapsR [c] l | return .of ty
  let some ci := got.head? | return .of ty
  if ci.sig.effect != "Alloc" then
    err "W-Cap" l
    return .of ty
  capUse ci l
  if let some k := ci.sig.kinds.lookup "alloc" then
    if k != .tail then
      errBlamed "R-Owner" l s!"an owner draws its storage from `{c}`, whose `alloc` is not `tail`"
        [ci.cause (.kind "alloc" .tail)]
  let here := opEff ci "free" .tail
  let loans ← entryCheck here [] l
  return { ty, eff := { here with loans }, origins := ci.node.toList }

/-- The innermost capability of `effect` in scope, or of one including it (`includesEffect`):
how glue whose capabilities are not written out gets them. -/
def capForEffect (effect : String) : M (Option CapInfo) := do
  return (← getCtx).scopes.findSome? fun s => s.reverse.findSome? fun (_, b) =>
    match b with
    | .cap c => if includesEffect c.sig.effect effect then some c else none
    | _ => none

/-- R-TypeBound clauses 6, 7 and 11 at a call (`check_targ_drops`, `destroyable_unseen`):
destroying `arg`, for callee parameter `tp`, needs only the capabilities supplied for `tp`'s
`drops` bound, its pool; an undeclared bound is checked only where the callee destroys `tp`
(`destroys`, clause 9). A type parameter of this code in `arg` brings its own `drops`
capabilities, which must be in the pool; each effect the glue of what `arg` holds by value
performs through is a pool capability's, and each glue takes its capabilities from the pool and
admits them (R-Bound, `glueInstance`). A glue so instantiated that may reach a scheduling point
by itself (`Summary.ownSched`) needs a pool capability that may (`Unseen::Glue`'s view, R-Unseen:
its clauses may, `sched`, or it has an S edge). Failures are R-DropRow, or R-TypeBound when the
bound names none, at `line`. -/
def targDrops (tp : TParam) (arg : CTy) (supplied : List (String × CapInfo))
    (destroys : List String) (line : Nat) : M Unit := do
  if tp.drops.isNone && !destroys.contains tp.name then return
  let p ← prog
  let allowed := tp.drops.getD []
  let rule := if allowed.isEmpty then "R-TypeBound" else "R-DropRow"
  let pool := (supplied.filter fun (n, _) => allowed.contains n).map (·.2)
  let unitCaps := ((← getCtx).scopes.getLast?.getD []).filterMap fun (n, b) =>
    match b with | .cap ci => some (n, ci) | _ => none
  let mut atoms : List String := []
  if let .param ptp := arg then
    for cn in ptp.drops.getD [] do
      let found ← match ← lookup cn with
        | some (.cap b) => pure (pool.any (·.uid == b.uid))
        | _ => pure false
      if !found then errMsg rule line s!"destroying `{ptp.name}` uses `{cn}`, which `{tp.name}`'s pool does not supply"
      if let some (_, ci) := unitCaps.find? (·.1 == cn) then atoms := atoms ++ [ci.sig.effect]
  let glue := match arg with
    | .struct s | .box (.struct s) => glueRow p (.struct s)
    | .enum e | .box (.enum e) => glueRow p (.enum e)
    | _ => []
  -- A box's reclaim performs `free⟨heap⟩` (`drop_row`'s frees, S6 R4).
  let frees := match arg with | .box _ => ["Free"] | _ => []
  atoms := atoms ++ frees ++ glue.flatMap (·.dropCaps.map (·.effect))
  for a in uniq atoms do
    if !pool.any fun c => c.sig.effect == a || (a == "Free" && includesEffect c.sig.effect "Free") then
      errMsg rule line s!"destroying it uses `{a}`, which `{tp.name}`'s pool does not supply"
  for g in glue do
    let got := g.dropCaps.filterMap fun cp => pool.find? fun c => includesEffect c.sig.effect cp.effect
    if got.length == g.dropCaps.length then
      let sum ← glueInstance g got line
      if sum.ownSched && !pool.any fun c => c.sig.sched || c.sig.edges.s then
        errMsg rule line s!"destroying it runs the drop glue of `{g.name}`, which may reach a scheduling point no capability of `{tp.name}`'s pool may reach"
      -- Its loans between its capability parameters, met with what the pool gives them, as at a
      -- `destroy` (`pool_glue_met`, decision 9930).
      let _ ← summaryLoans sum.loans got line

/-- What a call instantiates its callee with: the type arguments by parameter name (`sub`), and
whether the glue of those the callee destroys may diverge (`glue_reach`). -/
structure CallInst where
  sub : List (String × CTy) := []
  div : Bool := false

/-- A call's type arguments (`check_type_args`, `destroyed_instances`): each satisfies its
parameter's bounds, at its own line (R-TypeBound clauses 4, 5 and 8): not `!`, no stricter
destruction kind, `copy` and no `&mut` reached under a `copy` bound, `portable` under a
`portable` one; its pool covers its destruction (`targDrops`). The type parameters of this code
in an argument the callee destroys are destroyed here (clause 9), and its glue is charged. A
program with no type parameter has no type argument (`usesMut`). -/
def callInst (p : Program) (fd : FnDecl) (targs : List (Ty × Nat)) (got : List CapInfo) :
    M CallInst := do
  if !usesMut p || fd.tparams.isEmpty then return {}
  let sum ← calleeSummary fd
  let supplied := (fd.caps.map (·.name)).zip got
  let mut sub := []
  for (tp, (ty, at_)) in fd.tparams.zip targs do
    let arg := CTy.of ty
    if arg.hasErr then
      sub := sub ++ [(tp.name, arg)]
      continue
    if arg == .never then
      errMsg "R-TypeBound" at_ s!"`!` cannot instantiate `{tp.name}` of `{fd.name}`"
      sub := sub ++ [(tp.name, .err)]
      continue
    if destrRank (destr p arg) > destrRank tp.destrOf then
      errMsg "R-TypeBound" at_ s!"the argument for `{tp.name}` of `{fd.name}` is too strict a kind"
    if tp.copy && !isCopy p arg then
      errMsg "R-TypeBound" at_ s!"the argument for `{tp.name}: copy` of `{fd.name}` is not `copy`"
    else if tp.copy && hasMutBorrow p arg then
      errMsg "R-TypeBound" at_ s!"the argument for `{tp.name}: copy` of `{fd.name}` reaches an `&mut`"
    if tp.portable && !portable arg then
      errMsg "R-TypeBound" at_ s!"the argument for `{tp.name}: portable` of `{fd.name}` is not portable"
    targDrops tp arg supplied sum.destroys at_
    sub := sub ++ [(tp.name, arg)]
  let mut div := false
  for (tp, (ty, _)) in fd.tparams.zip targs do
    if sum.destroys.contains tp.name then
      modifyCtx fun c => { c with destroyed := c.destroyed ++ tyParamNames ty }
      for g in glueRow p ty do div := div || (← diverges ("drop:" ++ g.name))
  return { sub, div }

theorem callInst_free {p : Program} (h : usesMut p = false) (fd targs got) :
    callInst p fd targs got = pure {} := by
  simp [callInst, h]

/-- `own` and what it reaches through the borrows it holds (`storage_reach`, R-ShapeStable clause
7), never a clause's frame, which every borrow parameter's referent depends on. -/
def storageReach (own : List Nat) : M (List Nat) := do
  let c ← getCtx
  return (← reach own).filter fun s => own.contains s || (c.locals.getD s default).kind != .frame

/-- What a call's result may hold (`check_fn_call`'s origins): a result whose type holds borrows
only through the callee's type parameters is a value it was given or read out of what it was
given, so it reaches what the storage of each argument that `lends` holds and each other
argument's origins; any other, what every argument reaches now (R-Escape clause 1), and, declaring no
origins, the shape of what each borrow argument `args` of type `pts` reaches through its borrows,
which this code changing ends (R-ShapeStable clause 7), where the result's instantiated type
`ret` may borrow into it (`mayBorrowIntoShape`, decision 9860). -/
def callResultOrigins (p : Program) (fd : FnDecl) (args : List Expr) (pts : List CTy)
    (oss : List (List Nat)) (ret : CTy) : M (List Nat) := do
  let dret := CTy.of fd.ret
  if usesMut p && carriesBorrow p dret && !borrowsConcretely p dret then
    let c ← getCtx
    let f ← getFlow
    let returned := (← calleeSummary fd).returned
    let held := (fd.params.zip oss).zipIdx.flatMap fun ((prm, o), j) =>
      if lends p (CTy.of prm.ty) && !returned.contains j then loanContents c f o else o
    reach (uniq held)
  else
    let mut out ← reach (uniq oss.flatten)
    if usesMut p && carriesBorrow p dret then
      for ((a, t), o) in (args.zip pts).zip oss do
        let pointee := match t with
          | .ref u | .refMut u => some u
          | _ => none
        let some u := pointee | continue
        if !(holdsVariant p u || carriesBorrow p u) || !mayBorrowIntoShape p ret u then continue
        let own := ((← lentAt a t o).map (·.base)).getD o
        out := uniq (out ++ (← shapeOf (← storageReach own) false))
    return out

theorem callResultOrigins_free {p : Program} (h : usesMut p = false) (fd args pts oss ret) :
    callResultOrigins p fd args pts oss ret = reach (uniq oss.flatten) := by
  simp [callResultOrigins, h]

/-- The owners of the regions a call's arguments of types `tys` live in (`region_owners` in
`cross_args`), which its result gains where it can hold a borrow (`check_fn_call`'s `hides`; a
fragment `fn` declares no result origins). No program without an owner has any. -/
def callOwners (p : Program) (ret : CTy) (tys : List CTy) : M (List Nat) := do
  if !usesMut p || !carriesBorrow p ret then return []
  let c ← getCtx
  return uniq (tys.flatMap fun t => t.heldRegions.filterMap (binderIn c))

theorem callOwners_free {p : Program} (h : usesMut p = false) (ret tys) :
    callOwners p ret tys = pure [] := by
  simp [callOwners, h]

/-- A value of type `t` is destroyed here (`note_destroyed` of its drop row): a type parameter of
the unit is destroyed (R-TypeBound clause 9). No program without one has any (`usesMut`). -/
def noteParam (p : Program) (t : CTy) : M Unit := do
  if !usesMut p then return
  if let .param tp := t then modifyCtx fun c => { c with destroyed := c.destroyed ++ [tp.name] }

theorem noteParam_free {p : Program} (h : usesMut p = false) (t) : noteParam p t = pure () := by
  simp [noteParam, h]

/-- The capabilities a `drops` bound names where a value of type parameter `tp` is destroyed
(R-DropRow clauses 14 and 17, `check_destroy_value`): each capability `c` the bound names is the
written one named `c` (`written`), else the one `c` names in scope, else R-DropRow. One of `c`'s
effect that the bound does not name, before `c` in the order the destruction resolves from (the
written capabilities, then the scope innermost first), would serve in its place: R-DropRow
(decision 1490). The glue it serves cannot unwind, so one whose bound admits an A edge is
R-DropRow, blamed on it. -/
def dropsCaps (tp : TParam) (written : List (String × CapInfo)) (line : Nat) :
    M (List CapInfo) := do
  let some ds := tp.drops | return []
  let c ← getCtx
  let scope := c.scopes.flatMap fun s => s.reverse.filterMap fun (n, b) =>
    match b with | .cap ci => some (n, ci) | _ => none
  let order := written ++ scope
  let mut bound : List CapInfo := []
  for cn in ds do
    let found ← match written.find? (·.1 == cn) with
      | some (_, ci) => pure (some ci)
      | none => do
        match ← lookup cn with
        | some (.cap ci) => pure (some ci)
        | _ => pure none
    match found with
    | some ci => bound := bound ++ [ci]
    | none => errMsg "R-DropRow" line s!"`{tp.name}`'s `drops` capability `{cn}` is not supplied"
  for ci in bound do
    let some at_ := order.findIdx? (·.2.uid == ci.uid) | continue
    let before := (order.take at_).find? fun (_, b) =>
      !bound.any (·.uid == b.uid) && b.sig.effect == ci.sig.effect
    if let some (bn, _) := before then
      errMsg "R-DropRow" line s!"`{bn}` would serve `{tp.name}`'s destruction in place of `{ci.sig.effect}`"
  for ci in bound do
    if ci.sig.edges.a then
      errBlamed "R-DropRow" line s!"`{tp.name}`'s `drops` capability of `{ci.sig.effect}` may abort"
        [ci.kindsCause ONLY_A]
  return bound

/-- `destroy x` of a value of type parameter `T`: `T` is destroyed (`note_destroyed`), and the
destruction's glue, unseen, performs through what `T`'s `drops` bound names (`dropsCaps`). A
program with no type parameter has none (`usesMut`). -/
def destroyParam (p : Program) (t : CTy) (caps? : Option (List String))
    (supplied : Option (List CapInfo)) (line : Nat) : M (List CapInfo) := do
  if !usesMut p then return []
  let .param tp := t | return []
  modifyCtx fun c => { c with destroyed := c.destroyed ++ [tp.name] }
  dropsCaps tp ((caps?.getD []).zip (supplied.getD [])) line

theorem destroyParam_free {p : Program} (h : usesMut p = false) (t caps? supplied line) :
    destroyParam p t caps? supplied line = pure [] := by
  simp [destroyParam, h]

/-- The type whose glue destroying a value of `t` runs: a box's contents (S6 R4). A program with
no box has none (`usesMut`). -/
def boxContent (p : Program) (t : CTy) : CTy :=
  if !usesMut p then t else
  match t with
  | .box u | .rbox _ u => u
  | _ => t

theorem boxContent_free {p : Program} (h : usesMut p = false) (t) : boxContent p t = t := by
  simp [boxContent, h]

/-- `ci` seen as a capability of `effect` (src/check/mod.rs `view_as`): it keeps the kinds of
`effect`'s ops only, so an `Alloc` reclaiming a box performs its `free` alone, whatever its
`alloc` is (S6 R7: a user allocator's `fallible alloc`). -/
def viewAs (p : Program) (ci : CapInfo) (effect : String) : CapInfo :=
  if ci.sig.effect == effect then ci
  else match p.effects.find? (·.name == effect) with
    | some e => { ci with sig := { ci.sig with
        kinds := ci.sig.kinds.filter fun (op, _) => e.ops.any (·.name == op) } }
    | none => ci

/-- The regions whose storage destroying a value of type `t` reclaims (`drop_row`'s `frees`): a
box's own and its contents', and those of the boxes the structs it holds by value hold in their
fields, a homed struct's `home` its home (`rehome`), in a unit whose ambient region is `amb`; `k`
bounds the walk (a struct may hold itself through a box). -/
def boxRegions (p : Program) (amb : String) : Nat → CTy → List String
  | 0, _ => []
  | k + 1, .box u => amb :: boxRegions p amb k u
  | k + 1, .rbox r u => r :: boxRegions p amb k u
  | k + 1, .struct s => ((structDecl p s).map fun sd => sd.fields.flatMap fun d =>
      boxRegions p amb k ((CTy.of d.ty).atHome amb "home")).getD []
  | k + 1, .hstruct s h => ((structDecl p s).map fun sd => sd.fields.flatMap fun d =>
      boxRegions p amb k ((CTy.of d.ty).atHome amb h)).getD []
  | _, _ => []

/-- A box's storage reclaim (`drop_row`'s `free⟨r⟩`, `supply_frees`, R-DropRow clause 15), per
region of the boxes destroying a value of type `t` reclaims (`boxRegions`, in order): a box in a
region an owner holds is freed by its release (`unowned`, R-Owner); any other takes the first of
the written capabilities that frees and serves its region, else the innermost such in scope (an
`Alloc` frees too, `includesEffect`), seen as a `Free` (`viewAs`); none is R-DropRow. A program
with no box has none (`usesMut`). -/
def boxFrees (p : Program) (t : CTy) (supplied : Option (List CapInfo)) (l : Nat) :
    M (List CapInfo) := do
  if !usesMut p then return []
  let c ← getCtx
  let amb ← ambientId
  let rs := sortStrings (uniq (boxRegions p amb (2 * p.structs.length + 8) t))
  let mut out : List CapInfo := []
  for r in rs do
    if (binderIn c r).isSome then continue
    let serves (ci : CapInfo) : Bool :=
      includesEffect ci.sig.effect "Free" && capRegionIn p c amb ci == some r
    let c? : Option CapInfo := match (supplied.getD []).find? serves with
      | some ci => some ci
      | none => c.scopes.findSome? fun (s : List (String × Binding)) =>
        s.reverse.findSome? fun (_, b) =>
          match b with
          | .cap ci => if serves ci then some ci else none
          | _ => none
    match c? with
    | some ci => out := out ++ [viewAs p ci "Free"]
    | none => errMsg "R-DropRow" l s!"a box's storage needs `free⟨{r}⟩`, which is not in Δ"
  return out

theorem boxFrees_free {p : Program} (h : usesMut p = false) (t supplied l) :
    boxFrees p t supplied l = pure [] := by
  simp [boxFrees, h]

/-- What the reclaim of `frees` adds to a destruction's effect: the `free` it performs, which
keeps its A edge (`call_eff` of `supply_frees`'s capabilities). -/
def withFrees (e : Eff) : List CapInfo → Eff
  | [] => e
  | fs => e.join (callEff fs none false)

/-- In `finally`, a reclaim of `frees` through the own capability runs its `free` clause beside
the glue (`glue_point`'s `beside`, which `entry_check`'s `own_entered` sees): it reads `self`
(`reentryCheck`) and writes the fields the handler declares `mut`, as a point entering the own
capability does in `pointCheck` (decisions 768, 9740). -/
def freesEnter : List CapInfo → Nat → M Unit
  | [], _ => pure ()
  | fs, l => do
    let c ← getCtx
    if c.ownCap.any (callEff fs none false).enters.contains then
      reentryCheck l
      if c.ownWrites then retireVariants c.selfStorage

/-- The one destruction of a value of type `t` (`destroy_here`, `check_destroy_value`), named `x`,
whose origins `os` reads where the destroyed value is handed to its glue: a non-linear value;
each glue it runs takes, per capability parameter, the first of `caps` of its effect, else the
one resolved lexically (R-DropRow clause 9), which must satisfy the glue's bound (R-Bound); a
box's storage is reclaimed through a `Free` (`boxFrees`). The glue performs through them (R-Call
without A edges, which the bound excludes) with the destroyed value handed to it (R-Loan). -/
def destroyValue (blk : Expr → M Info) (l : Nat) (caps? : Option (List String)) (x : String)
    (t : CTy) (os : M (List Nat)) : M Info := do
  let p ← prog
  -- A clause does not know the `with`'s body type, so its glue may perform anything unless
  -- the answer bound makes it quiet; a linear `R` reports both.
  if let .answer k := t then
    if !k.quiet then
      errBlamed "R-DropRow" l s!"destroying `{x}: R` runs the drop glue of the `with`'s body type"
        [answerCause t .answerQuiet]
  if isLinear p t then
    errBlamed "R-Linear" l s!"destroying linear `{x}`" [answerCause t .answerDestruct]
    return .of .unit
  -- The glue writes through the `&mut`s the value holds what they point to (R-Loan clause 15).
  destroyEnds p t os l
  let tc := boxContent p t
  let glue : Option StructDecl := match tc with
    | .struct s | .hstruct s _ => (structDecl p s).filter (·.drop.isSome)
    | _ => none
  let mut supplied : Option (List CapInfo) := none
  if let some cs := caps? then
    match ← resolveCapsG p cs l with
    | none => return .of .unit
    | some g => supplied := some g
  let frees ← boxFrees p t supplied l
  let mut div ← match glue with
    | some sd => diverges ("drop:" ++ sd.name)
    | none => pure false
  let mut used : List CapInfo := []
  -- What each glue does through what it is supplied, by its summary (`GlueUse::runs`).
  let mut runs : Eff := {}
  let mut glueLoans : List (Nat × Nat × Bool) := []
  -- Why the glue run may reach a scheduling point, as its summaries say with what is supplied
  -- (`GlueUse::sched`).
  let mut glueSched : Fact := []
  match supplied, glue with
  | some ps, some sd =>
    let mut got := []
    for cp in sd.dropCaps do
      let c? ← match ps.find? fun c => includesEffect c.sig.effect cp.effect with
        | some c => pure (some c)
        | none => capForEffect cp.effect
      match c? with
      | some c => got := got ++ [c]
      | none => err "R-DropRow" l
    if got.length == sd.dropCaps.length then
      let s ← glueInstance sd got l
      glueLoans := s.loans
      glueSched := uniq (glueSched ++ suppliedFact s.sched got)
      used := got
      runs := callEff got (some s) false
  | some _, none => pure ()
  | none, some sd =>
    let mut got := []
    for cp in sd.dropCaps do
      match ← capForEffect cp.effect with
      | some c => got := got ++ [c]
      | none => err "R-DropRow" l
    if got.length == sd.dropCaps.length then
      let s ← glueInstance sd got l
      glueLoans := s.loans
      glueSched := uniq (glueSched ++ suppliedFact s.sched got)
      used := got
      runs := callEff got (some s) false
  | none, none => pure ()
  let tpool ← destroyParam p tc caps? supplied l
  used := used ++ tpool
  -- The glue at a type parameter is unseen: this point does what its pool may, each scheduling
  -- point with its pool capability's `quiet` cause (`Unseen::Glue::run`).
  glueSched := uniq (glueSched ++ tpool.flatMap fun c => if c.sig.sched then c.cause (.attr .quiet) else [])
  let mut loans2 ← summaryLoans glueLoans used l
  -- The glue of what the value holds takes `caps` first, then what is in scope (`check_glue`).
  let pool := supplied
  let held := match tc with
    | .struct s | .hstruct s _ => glueRow p (.struct s)
    | .enum e | .henum e _ => glueRow p (.enum e)
    | .tracked .. | .pool .. => (glueRowC p tc).eraseDups
    | _ => []
  for g in held.filter fun g => !glue.any (·.name == g.name) do
    let mut got := []
    for cp in g.dropCaps do
      let c? ← match pool with
        | some ps => match ps.find? fun c => includesEffect c.sig.effect cp.effect with
          | some c => pure (some c)
          | none => capForEffect cp.effect
        | none => capForEffect cp.effect
      match c? with
      | some c => got := got ++ [c]
      | none => err "R-DropRow" l
    if got.length == g.dropCaps.length then
      let s ← glueInstance g got l
      used := used ++ got
      runs := runs.join (callEff got (some s) false)
      glueSched := uniq (glueSched ++ suppliedFact s.sched got)
      loans2 := loans2 ++ (← summaryLoans s.loans got l)
    div := div || (← diverges ("drop:" ++ g.name))
  -- The reclaim's `Free` is only R-Migrate's (`stale_use`), not a use of its instance's node.
  for c in used do capUse c l
  let here := { runs.join (callEff tpool none div) with aborts := [] }
  let here := here.addSched glueSched
  -- The reclaim is entered beside the glue (`glue_point`'s `beside`), not run at the point; in
  -- `finally` its `free` may run the own capability's clauses there (`freesEnter`).
  entryEnds p (withFrees here frees) (do return [← os]) l
  let loans1 ← entryCheck (withFrees here frees) [← os] l
  freesEnter frees l
  pointCheck blk here s!"destroy `{x}`" l
  handedConflict here [(true, ← os)] s!"destroy `{x}`" l
  return { ty := .unit, eff := { withFrees here frees with loans := loans1 ++ loans2 } }

/-- `destroy x` / `destroy[caps] x` (`check_destroy`): `x`'s value, which a copy value leaves
owned (decisions 124, 276), destroyed (`destroyValue`). -/
def chkDestroy (blk : Expr → M Info) (l : Nat) (caps? : Option (List String)) (x : String) :
    M Info := do
  let p ← prog
  let some (id, t) ← ownedLocal x l | return .of .unit
  releaseCheck p id t l
  ownerDestroy p id t l
  if !isCopy p t then setOwned id false
  destroyValue blk l caps? x t (origins id)

/-- Whether destroying a value of type `t` does what a quiet answer bound excludes (`answer_lacks`'s
quiet, R-Clause clause 9): its glue performs effects, or some glue it runs may reach a scheduling
point by itself, as that glue's summary says (`Acts::own` beyond `Unseen::Glue(&[])`'s view,
R-Unseen): a clause destroying `R` runs it unseen, handed no capability. -/
def answerLoud (t : CTy) : M Bool := do
  let p ← prog
  let (caps, glue) := match t with
    | .struct s => ((structDecl p s).any (fun (sd : StructDecl) => sd.drop.isSome && !sd.dropCaps.isEmpty),
        glueRow p (.struct s))
    | .enum e => (false, glueRow p (.enum e))
    | _ => (false, [])
  if caps then return true
  let mut own := false
  for g in glue do
    own := own || (← glueSummary g).ownSched
  return own

/-- The answer-bound components type `t` lacks, each with the fact that it does
(`answer_lacks`); what a cause of the answer bound in a handler's facts stands for at a `with` of
that type. -/
def answerLacks (t : CTy) : M (List (IfaceStep × Fact)) := do
  if t.hasErr then return []
  let p ← prog
  let d := destr p t
  let loud ← answerLoud t
  let steps : List (IfaceStep × Bool) :=
    [(.answerDestruct, d == .linear), (.answerForget, d != .forget || mustDestroy p t),
     (.answerCopy, !isCopy p t), (.answerPortable, !portable t), (.answerQuiet, loud)]
  return (steps.filter (·.2)).map fun (s, _) => (s, answerCause t s)

/-- The type of a `with` of `h` whose body has type `bty`: the body must have the answer type a
clause fixes (W-Type, `fixed_answer`), or satisfy the answer bound the clauses assume (R-Bound,
the answer half of `view_check`, which reports it with `resumeCheck`'s at the `with` as one
failure; the (rule, line) pair is the same). -/
def answerCheck (hi : HandlerIface) (h : String) (bty : CTy) (line : Nat) : M CTy := do
  let p ← prog
  let unfixed := bty == .never || bty == .fresh
  match hi.answer with
  | .fixed t =>
    -- `!` and `queue()` take the answer type, if it admits them.
    if unfixed && (bty.join t).isSome then return (bty.join t).getD bty
    if !t.hasErr && !bty.hasErr && !t.same bty then err "W-Type" line
    return bty
  | .open_ k =>
    -- A fresh `queue()` is some `Queue`, which the bound must admit.
    if bty == .never || bty.hasErr then return bty
    -- Each component the body lacks, with the step its own type would need if it is an
    -- enclosing clause's abstract answer.
    let mut lacks : List (String × IfaceStep) := []
    let destrStep : IfaceStep := if k.destr == .forget then .answerForget else .answerDestruct
    if k.destr != .linear && isLinear p bty then lacks := lacks ++ [("it is linear", destrStep)]
    else if k.destr == .forget && mustDestroy p bty then
      lacks := lacks ++ [("it needs destruction", .answerForget)]
    if k.copy && !isCopy p bty then lacks := lacks ++ [("it is not copy", .answerCopy)]
    if k.portable && !portable bty then lacks := lacks ++ [("it is not portable", .answerPortable)]
    let loud ← answerLoud bty
    if k.quiet && loud then
      lacks := lacks ++ [("destroying it performs effects, or runs glue that may reach a scheduling point by itself", .answerQuiet)]
    if !lacks.isEmpty then
      errBlamed "R-Bound" line
        s!"the body of this `with` has type `{reprStr bty}`, which does not satisfy `{h}`'s answer bound: {"; ".intercalate (lacks.map (·.1))}"
        [uniq (lacks.flatMap fun (_, s) => answerCause bty s)]
    return bty

/-- The resume-envelope half of `view_check`: what the body does past the `with` at `level`
(`handled`) is what a `resume` of its continuations does, which the clauses' resume envelope
bounds (R-Bound). The failure needs every edge the envelope lacks. -/
def resumeCheck (hi : HandlerIface) (h : String) (handled : Eff) (level : Int) (line : Nat) :
    M Unit := do
  let r := hi.resume.edges
  let outer (l : Int) : Bool := l < level
  let mut lacks : List String := []
  let mut fact : Fact := []
  if !r.a && handled.aborts.any (outer ·.1) then
    lacks := lacks ++ ["it may abort past the `with`"]
    fact := fact ++ handled.abortsWhy outer
  if !r.s && handled.susp.any (outer ·.1) then
    lacks := lacks ++ ["it may suspend past the `with`"]
    fact := fact ++ handled.suspWhy outer
  if !hi.resume.diverges && handled.diverge then
    lacks := lacks ++ ["it may diverge"]
    fact := fact ++ handled.divWhy
  if !lacks.isEmpty then
    errBlamed "R-Bound" line
      s!"the body of this `with` does not satisfy `{h}`'s resume envelope: {"; ".intercalate lacks}"
      [uniq fact]

/-- What a `with` whose handler may cancel its body asks of it: R-FrameAlloc clause 8
(`frameAllocCancelBad`), and the answer type R-Clause clause 13 gives it (`cancelledAnswerBad`). -/
def cancelCheck (h : HandlerDecl) (e : Eff) (uid : Nat) (lv : Int) (ans : CTy) (line : Nat) : M Unit := do
  if frameAllocCancelBad h e uid lv then err "R-FrameAlloc" line
  if cancelledAnswerBad h e uid lv ans then err "W-Type" line

/-- What code given the capability of a `with` of `h` sees (`handler_sig`): the clauses' kinds
(R-Conform), the clause row (Δ_inst's effects and their rows, and `Diverge` when the clauses
may diverge), and portability. Fragment handlers are `forget`, not `fix`, and their fields are
portable. -/
def handlerSig (h : HandlerDecl) (ed : EffectDecl) (inst : List CapInfo) : M CapSig := do
  let mut kinds := []
  for o in ed.ops do
    match h.clauses.find? (·.op == o.name) with
    | none => err "R-Conform" h.line
    | some cl =>
      if !kindConforms o.kind cl.kind then err "R-Conform" cl.line
      kinds := kinds ++ [(o.name, cl.kind)]
  let hDiv ← diverges ("h:" ++ h.name)
  let row := sortStrings ((inst.flatMap fun c => c.sig.effect :: c.sig.row)
    ++ (if hDiv then [DIVERGE] else []))
  let portable := inst.all (·.sig.portableToken)
  return { effect := h.effect, kinds, shared := h.shared, portable, row, forget := true, fixed := false }

/-- Why an instance of `h` with Δ_inst `inst` has a non-portable token or may diverge
(`sig_why`): an exclusive receiver or its own divergence is `fixed`, Δ_inst's are its causes. -/
def sigWhy (h : HandlerDecl) (inst : List CapInfo) : M SigWhy := do
  let hDiv ← diverges ("h:" ++ h.name)
  return { portable := uniq ((if h.shared then [] else [Cause.fixed])
             ++ (inst.filter (!·.sig.portableToken)).flatMap (·.cause (.attr .shared)))
           diverge := uniq ((inst.filter (·.sig.diverge)).flatMap (·.cause (.attr .terminates))
             ++ (if hDiv then [Cause.fixed] else [])) }

def queuePlace (q : Place) (line : Nat) : M (Option (CTy × Kind)) := do
  let (t, _) ← placeTy q line
  -- `push` and `pop` write the queue (`shared_write`), a place of type `Queue[T, k]` or
  -- `&mut Queue[T, k]` (`queue_place`).
  sharedWrite q line
  match t with
  | .queue u k | .refMut (.queue u k) => return some (u, k)
  | .err | .fresh => return none
  | _ =>
    err "W-Type" line
    return none

/-- `q` if it is storage this code owns outright (a local or `self`, then owned fields, never
through a borrow): its type, and whose continuations it holds, the local's or, for `self`, those
of the handler state this clause or `finally` runs on (drop glue's `self` holds foreign ones). -/
def ownedPlace (q : Place) : M (Option (CTy × Owner)) := do
  let c ← getCtx
  let keep (t : CTy) (o : Owner) : Option (CTy × Owner) := match t with
    | .ref _ | .refMut _ => none
    | t => some (t, o)
  match q with
  | .var x =>
    if x == "self" then
      return match c.selfTy, c.clause with
        | some t, _ => some (t, .foreign)
        | none, some _ => some (.struct "self", .own)
        | _, _ => none
    match ← lookupLocal x with
    | some id => return keep (← local_ id).ty ((← getFlow).owner id)
    | none => return none
  | .selfField f =>
    match c.selfTy, c.clause with
    | none, some cl => return (cl.fields.find? (·.name == f)).bind fun fp => keep (CTy.of fp.ty) .own
    | some t, _ =>
      let p ← prog
      return (fieldIn p (← ambientId) t f).bind fun ft => keep ft .foreign
    | _, _ => return none
  -- A box's contents are its holder's storage (`pure_place`, S6 R4); no program without a box
  -- has one (`usesMut`).
  | .deref r => do
    if !usesMut (← prog) then return none
    match ← ownedPlace r with
    | some (.box t, o) => return keep t o
    | _ => return none
  | .field r f => do
    match ← ownedPlace r with
    | some (t, o) =>
      match t with
      | .struct _ | .hstruct .. | .box (.struct _) | .box (.hstruct ..) =>
        return (fieldIn (← prog) (← ambientId) t f).bind fun t => keep t o
      | _ => return none
    | _ => return none
  | .gen .. => return none

/-- Whose continuations `q` holds: foreign unless it is owned storage. -/
def placeOwner (q : Place) : M Owner := do
  return ((← ownedPlace q).map (·.2)).getD .foreign

def instReach (inst : List CapInfo) : List (Nat × Fact) := uniq (inst.flatMap (·.lent))

structure Saved where
  ctx : Ctx
  flow : Flow
  aborted : List (Int × Flow)

def saveUnit : M Saved := do
  let s ← get
  return ⟨s.ctx, s.flow, s.aborted⟩

def restoreUnit (v : Saved) : M Unit :=
  modify fun s => { s with ctx := v.ctx, flow := v.flow, aborted := v.aborted }

/-- Handler-local code (a clause or `finally`): a fresh code unit with `self` (the state),
`*self` (what the fields borrow), each Δ_inst instance's state (depending on `*self`) and the
own capability of `finally[c]`, whose op results borrow `self` or, as its clauses' results say,
a Δ_inst instance's state (decision 294). -/
def enterHandlerLocal (level : Int) (cl : ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (resumeEff : Eff) : M Unit := do
  modify fun s => { s with
    ctx := { level := level, clause := some cl, resumeEff := resumeEff, resumeSite := true }
    flow := {}, aborted := [] }
  let st ← newLocal ⟨"self", .selfState, .struct "self", OUTER, 0⟩ true []
  let d ← newLocal ⟨"self", .referent, .unit, OUTER, 0⟩ true []
  modifyCtx fun c => { c with selfState := some st, selfDeps := some d }
  let mut states : List (Nat × Nat) := []
  let mut scope : List (String × Binding) := []
  for (n, ci) in inst do
    let s ← match states.lookup ci.uid with
      | some s => pure s
      | none => newLocal ⟨n, .state, .unit, OUTER, 0⟩ true [d]
    if (states.lookup ci.uid).isNone then states := states ++ [(ci.uid, s)]
    scope := scope ++
      [(n, .cap { ci with node := some d, state := some s, results := none, withHeld := false })]
  modifyCtx fun c => { c with instStates := states.map (·.2) }
  if let some (n, ci) := own then
    let o ← newLocal ⟨n, .inst, .unit, OUTER, 0⟩ true [d]
    scope := scope ++ [(n, .cap { ci with node := some o, state := some st, withHeld := false })]
  pushScope scope
  -- What a `resume`'s value borrows: storage outside the `with`, typed by the answer type.
  let a ← newLocal ⟨"resume", .referent, cl.withTy, OUTER, 0⟩ true []
  modifyCtx fun c => { c with answer := some a }

/-- What one clause check yields: its effect, what its value borrows, what it hands out, its
type and the type of its first `abort` value. -/
structure ClauseRes where
  eff : Eff := {}
  result : OpRes := {}
  /-- What it stores through its `&mut` parameters may borrow (`ClauseOut::stores`). -/
  stores : OpRes := {}
  handed : Handed := {}
  ty : CTy := .err
  abortTy : Option CTy := none
  deriving Inhabited

def isTailLike (k : Kind) : Bool := k == .tail || k == .fallible || k == .terminal

/-- Per op whose clause runs on its perform site, what that clause escapes with at a `with` of
level `level` given `inst` (`instance_cap`'s `escapes`): its effect's A edges outer to the `with`,
each with its causes; the clause check's effect unless it resumes a body, else `precheck`'s. -/
def instEscapes (h : HandlerDecl) (facts : WithFacts) (inst : List CapInfo) (level : Int) :
    List (String × List (Int × Fact)) :=
  h.clauses.zipIdx.filterMap fun (cl, k) =>
    if !isTailLike cl.kind then none
    else match (if writesResume cl.body then facts.own[k]? else facts.clauses[k]?).join with
      | none => none
      | some e =>
        let e := preSiteEff inst level e
        let v := (e.aborts.filter (·.1 < level)).map fun (l, _) => (l, e.abortsWhy (· == l))
        if v.isEmpty then none else some (cl.op, v)

/-! ## Places through handles (S6 R5) -/

/-- A field step's auto-dereference from this type passes a `Ref`. -/
def CTy.derefsRef : CTy → Bool
  | .rref .. => true
  | .ref t | .refMut t | .box t | .rbox _ t => t.derefsRef
  | _ => false

/-- `placeTy` where the path may also dereference a `Ref` or a box in an owner's region
(`place_walk`, `deref_ty`): returns its type, whether it is rooted at a clause's `self`, and
whether it passes a `Ref` (`gets`), which makes it non-unique (R-ShapeStable clause 1). -/
def placeTyR (q : Place) (line : Nat) : M (CTy × Bool × Bool) := do
  match q with
  | .deref r =>
    let (t, _, h) ← placeTyR r line
    match t with
    | .ref u | .refMut u | .box u | .rbox _ u => return (u, false, h)
    | .rref _ u => return (u, false, true)
    | .never => return (.never, false, h)
    -- `*g` of a `Gen` handle names no `Panic` capability (`gen_node_site`, R-GenCheck).
    | .gen _ u =>
      errMsg "R-GenCheck" line "`*g` on a `Gen` handle names a `Panic` capability"
      return (u, false, h)
    | .err => return (.err, false, h)
    | _ =>
      err "W-Type" line
      return (.err, false, h)
  | .field r f =>
    let (t, fromSelf, h) ← placeTyR r line
    if t == .never || t == .err then return (t, fromSelf, h)
    let p ← prog
    match derefStruct p t with
    | none =>
      err "W-Type" line
      return (.err, fromSelf, h)
    | some s =>
      match fieldTy p s f with
      | some ft => return (ft.atHome (← ambientId) ((derefHome t).getD "home"), fromSelf, h || t.derefsRef)
      | none =>
        err "W-Name" line
        return (.err, fromSelf, h)
  | q =>
    let (t, s) ← placeTy q line
    return (t, s, false)

/-- Whether `q` lies in a `Ref` target (`in_handle_target`): its path dereferences one, by `*r`
or a field's auto-dereference. That is region storage, which every copy of the handle reaches:
no local's origins follow what is stored there (R-Store clause 2). -/
def inHandleTarget : Place → M Bool
  | .field b _ => do
    if ((← placeDeclTy b).map CTy.autoHandle).getD false then return true
    inHandleTarget b
  | .deref b => do
    if let some (.rref ..) := ← placeDeclTy b then return true
    inHandleTarget b
  | _ => return false

/-- W-Type clause 15 at `&mut q` and `match &mut q`, `t` its type (`mut_lend`): `q` shared-reached
and not read-only (whose write is `sharedWrite`'s) with a type reaching an `&mut` on no
shared-reached path of its own (`exclusiveMut`) lends that `&mut`, a shared borrow there, as if
unique (K1′); else `q` in a `Ref` target, which every copy of the handle reaches, is not borrowed
exclusively (K2); else `q` shared-reached (`placeK`'s crossed flag: past an `&T`, a `Gen`, or a
`shared` receiver's state in a clause) whose type owns storage (`ownsStorage`) is not written in
place, which would move out an owner a borrow through another alias may point into (W-Type
clause 21, `owned_cell_write`, decision 7750). A built-in's `&mut p` operand, which K2 exempts
and clause 21 judges, is not in the fragment: its owner operands are places. Only the `Ref` paths
of `borrowR` and `scrutR` (`usesMut`) reach it. -/
def mutLend (t : CTy) (q : Place) (line : Nat) : M Unit := do
  let p ← prog
  let k ← placeK q
  let crossedMut := exclusiveMut p t && k == some (false, true)
  if crossedMut || (← inHandleTarget q) then err "W-Type" line
  else if (k.map (·.2)).getD false && ownsStorage p t then err "W-Type" line

/-- `*q` where the path may pass a `Ref` (`check_expr`'s `Deref`): a non-copy value is W-Move,
and a copy reaching an `&mut` out of frozen storage W-Type (`frozen_copy`). -/
def readDerefR (l : Nat) (q : Place) : M Info := do
  let p ← prog
  let (t, _, _) ← placeTyR (.deref q) l
  if !isCopy p t then err "W-Move" l
  frozenCopy (.deref q) t l
  noteMutRead p (.read l (.deref q)) { ty := t, origins := ← readOrigins (.deref q) }

/-- `&q` and `&mut q` (`excl`) where the path may pass a `Ref`: through one, a borrow of an enum is
non-unique (R-ShapeStable), and the place is lent by no loan (`loanPlace`); an `&mut` of a `Ref`
target that can hold a borrow would let a store put one there (R-Store, `handle_target_lend`). -/
def borrowR (l : Nat) (q : Place) (excl : Bool) : M Info := do
  let p ← prog
  -- Nothing borrows into a `Gen` node, which `gen_free` may end under the borrow (W-Type); the
  -- borrow is judged on, its loan taken (`no_node_borrow`, then `check_expr`'s `Borrow`). A
  -- shared one past an `&` a field holds lies outside the node.
  let inNode ← if excl then pure (placeHasGen q) else borrowsNode q
  if inNode then
    errMsg "W-Type" l "nothing borrows into a `Gen` node"
  let (t, fromSelf, viaRef) ← placeTyR q l
  let t ← if t == .struct "self" then do err "W-Type" l; pure CTy.err else pure t
  let mut footed := false
  let mut twoPhase := false
  if excl then
    sharedWrite q l
    if carriesBorrow p t && (← inHandleTarget q) then err "R-Store" l
    mutLend t q l
    footed ← takeFooted
    twoPhase := footed || (← takeReservedArg)
    if !footed then noteLent q .all
  let mut os ← placeOrigins q
  if holdsVariant p t then
    if viaRef || (← nonUnique q fromSelf) then os := uniq (os ++ [← sharedNode])
  -- R-Loan clause 14: an `&mut` no call, perform or `with` reserves, or any `&`, of a place whose
  -- type holds an `&mut` lends what that points to too (`place_loan`'s `behind`).
  let past := passedMuts p (← getCtx) (← getFlow) q
  let own ← takeLoan q excl l footed (!twoPhase && hasMutBorrow p t) past
  if let some ln := own then
    os := uniq (os ++ [ln])
    -- The `&mut` operand of a call, perform or `with` still checking its operands is two-phase:
    -- no shared borrow ends it (`two_phase_loans`, clause 16); only a call's footed one is
    -- reserved against the loans it would end (`take_loan`'s `reserved`).
    if twoPhase then modifyCtx fun c => { c with twoPhase := c.twoPhase ++ [ln] }
  -- A shared borrow also takes what the `&mut`s held in handle storage or state there point to.
  if !excl then
    if let some lb ← behindLoan q own l then os := uniq (os ++ [lb])
  return { ty := if excl then .refMut t else .ref t, origins := os }

/-- `match &q` / `match &mut q` (`m`) where the path may pass a `Ref` (`matchScrut`): through one
the scrutinee is non-unique, so no payload is bound by borrow (R-ShapeStable). -/
def scrutR (m : Bool) (q : Place) (line : Nat) : M (CTy × Eff × List Nat × Owner × Bool) := do
  let p ← prog
  let (t, fromSelf, viaRef) ← placeTyR q line
  if m then
    sharedWrite q line
    if carriesBorrow p t && (← inHandleTarget q) then err "R-Store" line
    mutLend t q line
  let mut os ← placeOrigins q
  let past := passedMuts p (← getCtx) (← getFlow) q
  let own ← takeLoan q m line false (hasMutBorrow p t) past
  if let some ln := own then os := uniq (os ++ [ln])
  if !m then
    if let some lb ← behindLoan q own line then os := uniq (os ++ [lb])
  let nu := viaRef || (← nonUnique q fromSelf)
  os := uniq (os ++ (← shapeOf (← placeStorage q) nu))
  return (t, ({} : Eff), os, Owner.foreign, nu)

/-- The old value of an assignment to `q` (`check_assign`, R-Owner clause 10; S6 R6c): where
the path still holds one (`own`), or a path joined into it does (`Flow.maybe`), it is dropped here,
so an owner it is or holds is released through its backings (`releaseValue`), what it depends on
judged as the local's (`who`) or as the place's value. Without a region (`usesMut`) nothing
happens. -/
def asgRelease (p : Program) (own : Bool) (t : CTy) (q : Place) (who : Option Nat) (line : Nat) :
    M Unit := do
  if !usesMut p then return
  let f ← getFlow
  if !(own || who.any f.maybe.contains) || !releases p t then return
  modifyFlow fun f => { f with maybe := f.maybe.filter fun id => who != some id }
  let os ← match who with
    | some id => origins id
    | none => placeOrigins q
  discard <| releaseValue t os who false line line

theorem asgRelease_free {p : Program} (h : usesMut p = false) (own t q who line) :
    asgRelease p own t q who line = pure () := by
  simp [asgRelease, h]

/-- A region owner operand (`OwnerAt`): its region, its owner type (borrows stripped), the owner
local it is (`local`), and the local its place is rooted at. -/
structure OwnerAt where
  region : String
  ty : CTy
  local? : Option Nat := none
  root : Option Nat := none

/-- The region owner place `q` names as an operand (`owner_place`): its type, borrows stripped, is
an owner (else W-Name for a variable, W-Type otherwise), whose brand, through borrows, is its
region (`owner_operand_region`, R-Home clause 6; W-Name otherwise). Types only. -/
def ownerPlace (l : Nat) (q : Place) : M (Option OwnerAt) := do
  let loc? ← match q with
    | .var x => do
      match ← lookupLocal x with
      | some id => pure (if (← local_ id).ty.isOwner then some id else none)
      | none => pure none
    | _ => pure none
  let ty? ← placeDeclTy q
  let some t := ty? | do
    errMsg (if q matches .var _ then "W-Name" else "W-Type") l "not a region owner"
    return none
  if !t.stripPtrs.isOwner then
    errMsg (if q matches .var _ then "W-Name" else "W-Type") l "not a region owner"
    return none
  let some r := t.ownerBrand | do
    errMsg "W-Name" l "the owner operand names no region"
    return none
  let root ← match placeRoot q with
    | some x => lookupLocal x
    | none => pure none
  return some { region := r, ty := t.stripPtrs, local? := loc?, root }

/-- R-Owner: the owner `at_` is still there after the operands evaluated after it (`owner_live`):
an owner local owning its region, else its place readable. -/
def ownerLive (at_ : OwnerAt) (q : Place) (l : Nat) : M Bool := do
  match at_.local?, q with
  | some _, .var o => return (← liveOwner o l).isSome
  | _, _ =>
    let n0 := (← get).diags.length
    discard <| placeTy q l
    return (← get).diags.length == n0

/-- An allocation or release through owner `at_` (`through_backing`): what the owner local
depends on must be there (R-Escape), and its backings are entered (a `backing` visit). -/
def throughBacking (at_ : OwnerAt) (l : Nat) : M Eff := do
  if let some id := at_.local? then checkDeps id l
  let os ← match at_.root with
    | some r => origins r
    | none => pure []
  enterBackings os l l

/-- Sets local `id`'s type: a tracked or pool owner's release list grows with what is stored
into its region (`check_released_payload`). -/
def setLocalTy (id : Nat) (t : CTy) : M Unit :=
  modifyCtx fun c => { c with locals := c.locals.modify id fun x => { x with ty := t } }

/-- The regions whose storage a value of the declared type `t` reaches through the `Ref` and
`Gen` handles it holds (`storage_regions`, `Raw::All`): through boxes, borrows, fields and
payloads, not an owner's brand. In a field of a struct homed at `h` its own `home` is `h`; an
unhomed struct's fields keep `home`. -/
def tyRefRegions (p : Program) : Nat → Option String → Ty → List String
  | 0, _, _ => []
  | k + 1, h, t =>
    let sub := fun (r : String) => if r == "home" then h.getD r else r
    match t with
    | .rref r t | .gen r t => sub r :: tyRefRegions p k h t
    | .box t | .rbox _ t | .ref t | .refMut t => tyRefRegions p k h t
    | .struct n => ((structDecl p n).map fun s => s.fields.flatMap (tyRefRegions p k none ·.ty)).getD []
    | .hstruct n r =>
      ((structDecl p n).map fun s => s.fields.flatMap (tyRefRegions p k (some (sub r)) ·.ty)).getD []
    | .enum n | .henum n _ =>
      ((enumDecl p n).map fun e => e.variants.flatMap (·.payload.flatMap (tyRefRegions p k none))).getD []
    | _ => []

/-- `tyRefRegions` of a checked type. -/
def CTy.refRegions (p : Program) : CTy → List String
  | .rref r t | .gen r t => r :: t.refRegions p
  | .box t | .rbox _ t | .ref t | .refMut t => t.refRegions p
  | .struct n => tyRefRegions p (p.structs.length + p.enums.length) none (.struct n)
  | .hstruct n r => tyRefRegions p (p.structs.length + p.enums.length) none (.hstruct n r)
  | .enum n | .henum n _ => tyRefRegions p (p.structs.length + p.enums.length) none (.enum n)
  | _ => []

/-- R-RegionRef clause 3 (`own_storage`): whether a value borrowing `os` holds a borrow of the
storage of the tracked region local `binder` binds: some node it reaches holds a `Ref` or `Gen`
handle of that region (`origin_regions`; a borrow names no region). What `*self` reaches in a
clause or glue (`self_regions`) and a clause's handed place are not walked. -/
def ownStorage (p : Program) (c : Ctx) (f : Flow) (binder : Nat) (os : List Nat) : Bool :=
  (match (c.locals.getD binder default).ty with | .tracked .. => true | _ => false) &&
    (f.reach os).any fun x =>
      ((c.locals.getD x default).ty.refRegions p).any fun r => binderIn c r == some binder

/-- The `Ref` targets a field step's auto-dereference passes, outermost first, as `autoCells` its
cells: a target's type, none for a borrow's referent. -/
def CTy.autoTargets : CTy → List (Option CTy)
  | .rref _ t => some t :: t.autoTargets
  | .ref t | .refMut t => none :: t.autoTargets
  | .box t | .rbox _ t => t.autoTargets
  | _ => []

/-- `storageCells`' first cell's `Ref` target type (`CTy.autoTargets`). -/
def cellTarget : Place → M (Option CTy)
  | .field b _ => do
    match (((← placeDeclTy b).map CTy.autoTargets).getD []).reverse with
    | t :: _ => return t
    | [] => cellTarget b
  | .deref b => do
    match ← placeDeclTy b with
    | some (.rref _ t) => return some t
    | some (.ref _) | some (.refMut _) => return none
    | _ => cellTarget b
  | _ => return none

/-- R-RegionRef clause 3 at a store into a value already in region `r`'s storage (`region_store`'s
`Overwrite`): a value of `t` borrowing `os` that holds a borrow of a tracked region's own storage
(`ownStorage`), stored where the glue of the value it lands in (`into`, `drop glue` when unknown)
can see it (`releaseSees`), is read by that glue at the release, whichever value is older. -/
def regionOwnStore (r : String) (into : Option CTy) (t : CTy) (os : List Nat) (l : Nat) : M Unit := do
  let p ← prog
  if os.isEmpty || !(needsDrop p t || holdsOwner p t || carriesBorrow p t) then return
  let c ← getCtx
  let some id := binderIn c r | return
  if ownStorage p c (← getFlow) id os && into.all (releaseSees p) then
    errMsg "R-RegionRef" l s!"this stores into a value in tracked region `{r}` a borrow of `{r}`'s own storage, which drop glue can see"

/-- R-Store clause 3, the one judgement of a store into region `r`'s storage (`region_store`):
its binder depends on what a value of `t` borrowing `os` borrows where its release may read it,
and, where the store overwrites a node or target other copies of the handle reach (not `fresh`),
wherever it borrows; a region this code binds no owner of refuses that. -/
def regionStore (r : String) (t : CTy) (os : List Nat) (fresh : Bool) (l : Nat) : M Unit := do
  let p ← prog
  if os.isEmpty || !(needsDrop p t || holdsOwner p t || (!fresh && carriesBorrow p t)) then return
  match binderIn (← getCtx) r with
  | some id => gainOrigins p id [] os l
  | none => errMsg "R-Store" l "a value that borrows is stored in a region whose owner is not bound here"

/-- R-RegionRef's (tracked, `rule`) or R-GenCheck's (pool) clauses for a payload of type `t`
holding `os` stored in region `r` (`check_released_payload`): it is not linear; its glue reaches
no type parameter's (a peer release may already have destroyed); one that must be destroyed is
listed in `declared`, the list an owner reached through a place has (W-Type), or joins the
release list of the region's binder (in its type, its own region written `home`); the store is
a fresh one (`regionStore`). -/
def releasedPayload (rule r : String) (declared : Option CTy) (t : CTy) (os : List Nat)
    (l : Nat) : M Unit := do
  let p ← prog
  if isLinear p t then errMsg rule l "a linear value cannot be destroyed by a release"
  if t.dropsParam then errMsg rule l "the drop glue can reach peers the release destroyed"
  else if let some id := binderIn (← getCtx) r then
    -- R-RegionRef clause 3: the release destroys the region's values one by one, whichever is
    -- older, so glue that sees a borrow of the region's own storage may read a destroyed peer.
    if ownStorage p (← getCtx) (← getFlow) id os && releaseSees p t then
      errMsg rule l s!"`alloc_ref` stores into tracked region `{r}` a value holding a borrow of `{r}`'s own storage, which its drop glue can see"
  let stored := (t.storedBrands false).mapRegions fun x => if x == r then "home" else x
  let home := fun (d : CTy) => d.mapRegions fun x => if x == r then "home" else x
  if let some ts := declared then
    if mustDestroy p t && !ts.entries.any (fun d => d == stored || home d == stored) then
      errMsg "W-Type" l "the owner's release list does not destroy the stored value"
  if let some id := binderIn (← getCtx) r then
    if mustDestroy p t then
      match (← local_ id).ty with
      | .tracked b ts =>
        if !ts.entries.contains stored then setLocalTy id (.tracked b (CTy.ofEntries (ts.entries ++ [stored])))
      | .pool b ts =>
        if !ts.entries.contains stored then setLocalTy id (.pool b (CTy.ofEntries (ts.entries ++ [stored])))
      | _ => pure ()
  regionStore r t os true l

/-- R-SharedState clause 8 (`cell_borrow`): in a clause of a `shared` handler (not `finally`, not
drop glue) a `mut` field is a cell, which every clause of the instance may write in place, so no
borrow is taken of storage in it (`cellField`): it is read by copy and written by assignment. -/
def cellBorrow (q : Place) (line : Nat) : M Unit := do
  let c ← getCtx
  let some cl := c.clause | return
  if !cl.shared || cl.base == BELOW_OUTER || c.selfTy.isSome then return
  if let some f := cellField (← prog) c q then
    errMsg "R-SharedState" line s!"this borrows `self.{f}`, a `mut` field of a `shared` receiver's state"

/-- A built-in's borrow operands among `ops` (`mark_builtin`), judged after it by its result
(`check_builtin`): a result that may hold a borrow lends each, judged as any other borrow of a
`shared` receiver's `mut` field (R-SharedState clause 8, `cellBorrow`); one that holds none
lends nothing. -/
def cellOperands (ops : List Expr) (k : M Info) : M Info := do
  let i ← k
  if carriesBorrow (← prog) i.ty then
    for a in ops do
      match a with
      | .borrow l q | .borrowMut l q => cellBorrow q l
      | _ => pure ()
  return i

/-- `alloc_ref(o, v)` / `leak_ref(o, v)` (`check_builtin`'s `AllocRef`, `LeakRef`): `o` is an owner
place (`ownerPlace`) whose brand is the region; `v` is checked by `chk`, after which the owner must
still be there (`ownerLive`: R-Owner), and the allocation runs its backings (`throughBacking`).
`leak_ref` needs a `forget` value (R-Forget); an arena runs no destructor and frees no box, so
`alloc_ref` into one needs a value no destruction must reach (R-RegionRef); a tracked arena
releases what it stores (`releasedPayload`); a pool takes `gen_new` from both (R-RegionRef). Its value is
a `Ref` to it holding `v`'s origins. -/
def chkAllocRef (chk : Expr → M Info) (l : Nat) (leak : Bool) (q : Place) (e : Expr) : M Info := do
  let p ← prog
  let some at_ ← ownerPlace l q | return .of .err
  let r := at_.region
  -- A struct literal takes the owner's region as its home (`check_expr_in`, R-Home).
  if let .fieldLit .. := e then modifyCtx fun c => { c with placed := some r }
  let i ← chk e
  if !(← ownerLive at_ q l) then return { ty := .err, eff := i.eff }
  let be ← throughBacking at_ l
  -- An owner moved into storage no binder names forgets its brand (`stored_brands`, R-Owner).
  let ty := (CTy.rref r i.ty).storedBrands true
  if let .pool .. := at_.ty then
    errMsg "R-RegionRef" l "an arena or tracked owner is needed, not a pool"
    return { ty, eff := i.eff.join be, origins := i.origins }
  if leak then
    if destr p i.ty != .forget then
      errMsg "R-Forget" l s!"`leak_ref` skips the destructor, so it requires a `forget` type"
    return { ty, eff := i.eff.join be, origins := i.origins }
  match at_.ty with
  | .owner _ =>
    if mustDestroy p i.ty then
      errMsg "R-RegionRef" l s!"arena `{r}` runs no destructors and frees no boxes"
  | .tracked _ ts =>
    releasedPayload "R-RegionRef" r (if at_.local?.isSome then none else some ts) i.ty i.origins l
  | _ => pure ()
  return { ty, eff := i.eff.join be, origins := i.origins }

/-- The `Panic` capability `pa` of a trapping built-in (`check_panic_cap`): none written (`""`)
is `rule`; one of another effect is W-Cap. -/
def panicCap (rule pa : String) (l : Nat) : M (Option CapInfo) := do
  if pa == "" then
    errMsg rule l "a pool access may find its node freed, so it names a `Panic` capability"
    return none
  let some got ← resolveCaps [pa] l | return none
  let some ci := got.head? | return none
  if ci.sig.effect != "Panic" then
    errMsg "W-Cap" l s!"a panic site takes a `Panic` capability"
    return none
  return some ci

/-- A trapping built-in's panic site (`finish_panic_site`): `pa.panic` performed after its
operands, with what it hands (`handed`) and the operand it owns (`owned`), which is destroyed
where the panic aborts (R-Edge clause 11) or held pending if linear (`owning_point`). -/
def panicSite (blk : Expr → M Info) (pa : String) (ci : CapInfo) (owned : Option Info)
    (handed : List (List Nat)) (l : Nat) : M Eff := do
  let p ← prog
  -- What the `Panic` instance may write when it runs (`panic_writes`, R-ShapeStable).
  discard <| mutOperands [] [] none [] [] ci.node.toList [] [] false l
  discard <| recheckCaps [pa] [ci] l
  let here := opEff ci "panic" .terminal
  let mark := (← getCtx).pending.length
  let mut destroy : Eff := {}
  if let some v := owned then
    if isLinear p v.ty then hold v.ty v.origins l
    else if !here.aborts.isEmpty && mustDestroy p v.ty then
      let d ← withUnder (here.abortsWhy fun _ => true)
        (destroyValue blk l none "gen_set" v.ty (pure v.origins))
      destroy := d.eff
  let now := (← getCtx).pending.length
  let handed := match owned with
    | some v => if now == mark then handed ++ [v.origins] else handed
    | none => handed
  entryEnds p here (pure handed) l
  let loans ← entryCheck here handed l
  pointCheck blk here "a panic site" l
  handedConflict here (handed.map ((true, ·))) "a panic site" l
  release mark
  return (here.join { loans }).join destroy

/-- R-GenCheck at `*[pa] g` (`gen_node_site`): the node's check may find it freed, so it names a
`Panic` capability and is a panic site. -/
def genNodeSite (blk : Expr → M Info) (pa : String) (l : Nat) : M Eff := do
  let some ci ← panicCap "R-GenCheck" pa l | return {}
  panicSite blk pa ci none [] l

/-- The panic sites of the `*[pa] g` steps of a place, innermost first. -/
def placeGenSites (blk : Expr → M Info) (l : Nat) : Place → M Eff
  | .gen pa q => do
    let e ← placeGenSites blk l q
    return e.join (← genNodeSite blk pa l)
  | .deref q | .field q _ => placeGenSites blk l q
  | _ => return {}

/-- The element of a `Gen[r] T` handle of type `t` operand `g` gives (`gen_handle`): its region
and type; else the value's type: an already-reported operand's, or the error type after W-Type. -/
def genHandle (t : CTy) (l : Nat) : M (Option String × CTy) := do
  match t with
  | .gen r u => return (some r, u)
  | .err | .never => return (none, t)
  | _ =>
    errMsg "W-Type" l "a pool operation takes a `Gen[r] T` handle"
    return (none, .err)

/-- `gen_new(o, v)` (`check_gen_op`'s `New`): `o` a pool owner place (R-GenCheck otherwise), `v`
checked by `chk`, after which the owner must still be there; the node runs the backing and is
released with the pool (`releasedPayload`). A `let` annotation gives the slot its type
(`letAnn`). -/
def chkGenNew (chk : Expr → M Info) (l : Nat) (o : Place) (x : Expr) : M Info := do
  let some at_ ← ownerPlace l o | return .of .err
  let r := at_.region
  let v ← chk x
  if !(← ownerLive at_ o l) then return { ty := .err, eff := v.eff }
  let eff := v.eff.join (← throughBacking at_ l)
  let ty := (CTy.gen r v.ty).storedBrands true
  match at_.ty with
  | .pool _ ts =>
    releasedPayload "R-GenCheck" r (if at_.local?.isSome then none else some ts) v.ty v.origins l
  | _ => errMsg "R-GenCheck" l "`gen_new` requires a `Pool` region owner"
  return { ty, eff, origins := v.origins }

/-- `gen_get[pa](g)`: a copy of the node (W-Move otherwise), not one reaching an `&mut` out of the
node, which every copy of `g` reaches (`node_copy`, W-Type clause 15), a panic site handed the
handle. -/
def chkGenGet (chk blk : Expr → M Info) (l : Nat) (pa : String) (g : Expr) : M Info := do
  let p ← prog
  let ci? ← panicCap "R-GenCheck" pa l
  let gi ← chk g
  let (r?, elem) ← genHandle gi.ty g.line
  if r?.isSome && !isCopy p elem then errMsg "W-Move" l "`gen_get` copies the node"
  if r?.isSome then nodeCopy elem l
  let stored ← match r? with
    | some r => storedIn r elem
    | none => pure []
  let mut eff := gi.eff
  if let some ci := ci? then eff := eff.join (← panicSite blk pa ci none [gi.origins] l)
  return { ty := elem, eff, origins := uniq (gi.origins ++ stored) }

/-- `gen_set[pa](g, v)`: the node replaced by `v` (W-Type against the element), the old value the
result, carrying what the pool gained (`storedIn`); both operands are pending until the check,
whose panic site owns `v`. The store overwrites a node other copies of `g` reach (`regionStore`). -/
def chkGenSet (chk blk : Expr → M Info) (l : Nat) (pa : String) (g x : Expr) : M Info := do
  let ci? ← panicCap "R-GenCheck" pa l
  let gi ← chk g
  let mark := (← getCtx).pending.length
  hold gi.ty gi.origins g.line
  let (r?, elem) ← genHandle gi.ty g.line
  let v ← chk x
  let held := (← getCtx).pending.length
  hold v.ty v.origins x.line
  let mut eff := gi.eff.join v.eff
  let mut old := []
  if let some r := r? then
    old ← storedIn r elem
    expectTy elem v.ty x.line
    regionStore r elem v.origins false l
  release held
  if let some ci := ci? then eff := eff.join (← panicSite blk pa ci (some v) [gi.origins] l)
  release mark
  return { ty := elem, eff, origins := uniq (gi.origins ++ old) }

/-- `gen_free[pa](o, g)` and `gen_live(o, g)` (`free`: `pa` given): `o` a pool owner place still
there (R-GenCheck otherwise), `g` a handle of its region (W-Type); `gen_free` gives the node back
through the backing and is a panic site, its value the node's, `gen_live` a `Bool`. -/
def chkGenFreeLive (chk blk : Expr → M Info) (l : Nat) (free : Bool) (pa : String) (o : Place)
    (g : Expr) : M Info := do
  let ci? ← if free then panicCap "R-GenCheck" pa l else pure none
  let some at_ ← ownerPlace l o | return .of .err
  let gi ← chk g
  let mut eff := gi.eff
  if !(← ownerLive at_ o l) then return { ty := .err, eff }
  if free then eff := eff.join (← throughBacking at_ l)
  if !(at_.ty matches .pool ..) then errMsg "R-GenCheck" l "a pool operation requires a `Pool` owner"
  let (r?, elem) ← genHandle gi.ty g.line
  if let some gr := r? then
    if gr != at_.region then errMsg "W-Type" g.line "a handle of another pool"
  if !free then return { ty := .bool, eff }
  let stored ← storedIn at_.region elem
  if let some ci := ci? then eff := eff.join (← panicSite blk pa ci none [gi.origins] l)
  return { ty := elem, eff, origins := uniq (gi.origins ++ stored) }

/-- A read of a place through a pool node (`*[pa] g`, `(*[pa] g).f`): each node's panic site
(`placeGenSites`), then a copy of the place's value (W-Move otherwise), not one reaching an `&mut`
(`frozen_copy`: the node is shared-reached, K1). -/
def readGenPlace (blk : Expr → M Info) (l : Nat) (q : Place) : M Info := do
  let p ← prog
  let ge ← placeGenSites blk l q
  let (t, _) ← placeTy q l
  if !isCopy p t then err "W-Move" l
  frozenCopy q t l
  return { ty := t, eff := ge, origins := ← readOrigins q }

/-- A store of `i` (from `rhs`) into a place through a pool node: each node's panic site, then the
place's type (W-Type), a value to destroy there (W-ExplicitDrop), no write through an `&mut` held
in the node (`shared_write`, K1). It lands in the innermost region storage its path passes, which
other copies of the handle reach (`regionStore`). -/
def assignGenPlace (blk : Expr → M Info) (l : Nat) (q : Place) (i : Info) (rhs : Expr) :
    M Info := do
  let p ← prog
  let ge ← placeGenSites blk l q
  let (pt, _) ← placeTy q l
  expectTy pt i.ty rhs.line
  if mustDestroy p pt then err "W-ExplicitDrop" l
  sharedWrite q l
  if let some r :: _ ← storageCells q then
    regionOwnStore r (← cellTarget q) pt i.origins l
    regionStore r pt i.origins false l
  return { ty := .unit, eff := i.eff.join ge }

/-- `with o { body }` (`check_expr`'s `Activate`): `o` is an owner in scope (W-Name otherwise)
still owning its region (R-Owner), whose `alloc` is ambient in `body`, checked by `blk`
(`ctx.active`). -/
def chkActivate (blk : Expr → M Info) (l : Nat) (o : String) (body : Expr) : M Info := do
  let r? ← match ← lookupLocal o with
    | some id => do pure (← local_ id).binds
    | none => pure none
  match r? with
  | some _ => discard <| liveOwner o l
  | none => errMsg "W-Name" l s!"`{o}` is not a region owner in scope"
  modifyCtx fun c => { c with active := r?.getD o :: c.active }
  let i ← blk body
  modifyCtx fun c => { c with active := c.active.drop 1 }
  return i

/-- `finally`'s value is dropped where it ends (`run_finally`, R-Owner clause 10): released when
it is or holds an owner, at its tail. -/
def finRelease (p : Program) (t : CTy) (os : List Nat) (line : Nat) : M Unit :=
  stmtRelease p t os line

theorem finRelease_free {p : Program} (h : usesMut p = false) (t os line) :
    finRelease p t os line = pure () := by
  simp [finRelease, stmtRelease, h]

/-! ## The checker proper

`fuel` bounds the depth of expressions within a code unit; at 0 the checker reports the
model-only rule `W-Fuel` (never reached on the corpus). -/

/-- A variant literal `v(args)` (`check_variant_lit`), its operands checked by `chk`: each is
pending while later ones run. -/
def chkVariant (chk : Expr → M Info) (l : Nat) (v : String) (bare : Bool) (args : List Expr) :
    M Info := do
  let p ← prog
  let some (en, vd) := variantDecl p v | do
    err "W-Name" l
    return .of .err
  if bare && !vd.payload.isEmpty then
    err "W-Arity" l
    return .of (.enum en.name)
  if !(vd.payload.isEmpty && args.isEmpty) && args.length != vd.payload.length then
    err "W-Arity" l
  let mark := (← getCtx).pending.length
  let mut eff : Eff := {}
  let mut os : List Nat := []
  let mut rest := args
  let mut j := 0
  for a in args do
    rest := rest.drop 1
    let ai ← withLater (exprNamesList rest) (chk a)
    hold ai.ty ai.origins a.line
    eff := eff.join ai.eff
    os := os ++ ai.origins
    if let some t := vd.payload[j]? then expectTy (CTy.of t) ai.ty a.line
    j := j + 1
  -- What the held operands borrow once the later ones ran (`held_origins`).
  let c ← getCtx
  for id in c.pending.take (c.pending.length - mark) do os := os ++ (← origins id)
  release mark
  return { ty := .enum en.name, eff, origins := uniq os, owner := .fresh }

/-- A struct literal `S { f: e, … }` (`check_struct_lit`): a missing field is W-Arity, a repeated
or unknown one W-Name; the operands are pending while later ones run, and the literal holds
what they borrow and, for a field owning continuations, their owner (`check_payload`). A homed
struct's literal (R-Home clauses 9–11) has the home it is placed in (`Ctx.placed`, by `new[c]`
or `alloc_ref`), else that of its first home-relative field's value; each home-relative field's
value must be in that home (R-Home), and is checked against its type there. -/
def chkFieldLit (chk : Expr → M Info) (l : Nat) (s : String) (fs : List (String × Nat))
    (args : List Expr) : M Info := do
  let place := (← getCtx).placed
  modifyCtx fun c => { c with placed := none }
  let p ← prog
  let some sd := structDecl p s | do
    err "W-Name" l
    return .of .err
  if sd.fields.any fun d => !fs.any (·.1 == d.name) then err "W-Arity" l
  for ((f, fl), i) in fs.zipIdx do
    if (fs.take i).any (·.1 == f) then err "W-Name" fl
  let amb ← ambientId
  let mark := (← getCtx).pending.length
  let mut eff : Eff := {}
  let mut os : List Nat := []
  let mut owner : Owner := .fresh
  let mut home := place
  let mut rest := args
  for ((f, fl), a) in fs.zip args do
    rest := rest.drop 1
    let ai ← withLater (exprNamesList rest) (chk a)
    hold ai.ty ai.origins a.line
    eff := eff.join ai.eff
    os := os ++ ai.origins
    if ownsCont p ai.ty then owner := owner.join ai.owner
    match sd.fields.find? (·.name == f) with
    | some d =>
      if tyNamesHome d.ty then
        if let some r := (ai.ty.regionsAt amb).head? then
          match home with
          | some h =>
            if h != r then
              errMsg "R-Home" a.line s!"field `{f}` is in region `{r}`, but the literal's home is `{h}`"
              continue
          | none => home := some r
      expectTy ((CTy.of d.ty).atHome amb (home.getD "home")) ai.ty a.line
    | none => err "W-Name" fl
  let c ← getCtx
  for id in c.pending.take (c.pending.length - mark) do os := os ++ (← origins id)
  release mark
  let ty := if homedStruct p s then .hstruct s (home.getD amb) else .struct s
  return { ty, eff, origins := uniq os, owner }

/-- The place whose value a `match` on `x` takes apart, for its arms (`noteParts`). A program without
`&mut` asks none (`noteScrut_free`). -/
def noteScrut (p : Program) (x : Expr) : M Unit := do
  if !usesMut p then return
  modifyFlow fun f => { f with scrut := match x with
    | .read _ q => some q
    | _ => none }

theorem noteScrut_free {p : Program} (h : usesMut p = false) (x) : noteScrut p x = pure () := by
  simp [noteScrut, h]

/-- Each value a pattern moved out into a binder of `ids` (each with its payload's index) is what lay
at its payload (`check_match`, R-Loan clause 30): of the place the `match` takes apart
(`Flow.scrut`), or, of a value no name has, of one that stands under the first of them. Asked where
one holds an `&mut`. -/
def noteParts (p : Program) (vd? : Option VariantDecl) (ids : List (Nat × Nat)) : M Unit := do
  if !usesMut p then return
  let c ← getCtx
  let some vd := vd? | return
  let some (first, _) := ids.head? | return
  if !ids.any fun (id, _) => hasMutBorrow p (c.locals.getD id default).ty then return
  let f ← getFlow
  let whole := (f.scrut.bind (routeOf p c f)).getD { of_ := first }
  let parts := ids.map fun (id, i) => (id, { whole with at_ := whole.at_ ++ [s!"{vd.name}.{i}"] })
  modifyFlow fun f => { f with routes := f.routes ++ parts }

theorem noteParts_free {p : Program} (h : usesMut p = false) (vd? ids) :
    noteParts p vd? ids = pure () := by
  simp [noteParts, h]

/-- The scrutinee of a `match` (`check_match`), checked by `chk` when it is a value: its type,
effect, origins and owner, and whether a borrowed place is reached through a non-unique path.
A payload borrow depends on the variant of the storage it points into (R-ShapeStable). -/
def matchScrut (chk : Expr → M Info) (borrow : Option Bool) (x : Expr) :
    M (CTy × Eff × List Nat × Owner × Bool) := do
  match borrow, x with
  | some m, .read _ q => do
    if usesMut (← prog) then return ← scrutR m q x.line
    let (t, fromSelf) ← placeTy q x.line
    -- `match &mut` writes through the last pointer the place dereferences (`shared_write`).
    if m then sharedWrite q x.line
    let mut os ← placeOrigins q
    -- R-Loan: the payload borrows take the scrutinee's loan; `match &mut q` is an `&mut` of `q`,
    -- ending every other loan of it.
    if let some ln ← takeLoan q m x.line then os := uniq (os ++ [ln])
    let nu ← nonUnique q fromSelf
    os := uniq (os ++ (← shapeOf (← placeStorage q) nu))
    pure (t, ({} : Eff), os, Owner.foreign, nu)
  | b, _ => do
    if b.isSome then err "W-Type" x.line
    let si ← chk x
    noteScrut (← prog) x
    pure (si.ty, si.eff, si.origins, si.owner, false)

/-- The scrutinee's enum (W-Type when it is none), and W-Match: no variant twice, every variant
once. A scrutinee of type `!` ends the path (`path_dies`, for a borrowed place). -/
def matchCover (l : Nat) (x : Expr) (sty : CTy) (pats : List Pat) : M (Option EnumDecl) := do
  let p ← prog
  if sty == .never then
    pathDiesOwed p x.line
    modifyFlow fun f => { f with dead := true }
  let en? := match sty with
    | .enum e => enumDecl p e
    | _ => none
  if en?.isNone && !(sty == .never || sty == .err) then err "W-Type" x.line
  let mut seen : List String := []
  for pat in pats do
    if seen.contains pat.variant then err "W-Match" pat.line
    seen := seen ++ [pat.variant]
  if let some en := en? then
    for vd in en.variants do
      if !seen.contains vd.name then err "W-Match" l
  return en?

/-- The variant arm `pat` names (W-Name: of the scrutinee's enum, or of any enum when the
scrutinee `sty` is `!`), its arity (W-Arity), a payload borrow through a non-unique path
(R-ShapeStable), and a payload `_` drops by value (R-Linear, W-ExplicitDrop). -/
def matchArmPat (sty : CTy) (en? : Option EnumDecl) (borrow : Option Bool) (nu : Bool) (pat : Pat) :
    M (Option VariantDecl) := do
  let p ← prog
  let vd? : Option VariantDecl := match en? with
    | some en => en.variants.find? fun (v : VariantDecl) => v.name == pat.variant
    | none => (variantDecl p pat.variant).map fun (x : EnumDecl × VariantDecl) => x.2
  if (en?.isSome || sty == .never) && vd?.isNone then err "W-Name" pat.line
  if let some vd := vd? then
    if pat.binders.length != vd.payload.length then err "W-Arity" pat.line
    if borrow.isSome && nu && pat.binders.any (·.1 != "_") then err "R-ShapeStable" pat.line
    if borrow.isNone then
      for ((b, bl), t) in pat.binders.zip vd.payload do
        if b == "_" then
          if isLinear p (CTy.of t) then err "R-Linear" bl
          else if mustDestroy p (CTy.of t) then err "W-ExplicitDrop" bl
  return vd?

/-- The arm's scope and its binders: by value each takes its payload, else a borrow of it; one
whose type can borrow borrows what the scrutinee does (`sOs`). -/
def matchBinders (borrow : Option Bool) (vd? : Option VariantDecl) (sOs : List Nat)
    (sOwner : Owner) (binders : List (String × Nat)) : M (List Nat) := do
  let p ← prog
  pushScope []
  let mut ids : List Nat := []
  let mut names : List String := []
  let mut j := 0
  for (b, bl) in binders do
    if b != "_" then
      if names.contains b then err "W-Name" bl
      names := names ++ [b]
      let raw := ((vd?.bind (·.payload[j]?)).map CTy.of).getD .err
      let bty := match borrow with
        | some true => CTy.refMut raw
        | some false => CTy.ref raw
        | none => raw
      let id ← declare b bty bl
      let mut bos := if carriesBorrow p bty then sOs else []
      -- R-Loan: a payload binder of `match &mut` borrows the payload's field of the scrutinee's
      -- place, a loan refining the scrutinee's, taken with it (`binder_loan`). A shared
      -- scrutinee's binders lend nothing a write could keep apart: they are left whole.
      if borrow == some true then
        let c ← getCtx
        if let (some src, some vd) := ((sOs.filter fun x => (c.loans.lookup x).isSome).max?, vd?) then
          let ln := (c.loans.lookup src).getD default
          let l ← newLocal ⟨"loan", .loan, .unit, c.level, bl⟩ false []
          let path := ln.path ++ [s!"{vd.name}.{j}"]
          modifyCtx fun c => { c with
            loans := c.loans ++
              [(l, ⟨ln.excl, ln.base, path, uniq (ln.via ++ [src]), ln.behind, ln.under src,
                []⟩)] }
          bos := uniq (bos ++ [l])
      modifyFlow fun f => ((f.recordStores id bos bl true).setOrig id bos).setOwner id sOwner
      ids := ids ++ [id]
    j := j + 1
  if borrow.isNone then
    let at_ := (binders.zipIdx.filter (·.1.1 != "_")).map (·.2)
    noteParts p vd? (ids.zip at_)
  return ids

/-- The arm's scope ends with its binders `ids` (`leave_block`): neither its value `bi` nor a
local that survives it may borrow one (R-Escape). Returns what the value borrows. -/
def matchArmEnd (ids : List Nat) (bi : Info) (line : Nat) : M (List Nat) := do
  let mut os := bi.origins
  if os.any ids.contains then
    err "R-Escape" line
    os := []
  for h in ← inScope do
    if !ids.contains h then
      let ho ← origins h
      if let some b := (ids.filter ho.contains).min? then
        err "R-Escape" (((← getFlow).storeSite h b).getD line)
  -- The `&mut` parameters' referents outlive it (`referentEnd`), recorded as reported.
  let rs ← referentEnd (← getCtx).muts (← getFlow) ids ids line
  modifyCtx fun c => { c with escaped := c.escaped ++ rs }
  endScope
  return os

/-- The `let`s of block `e`'s own scope, by binder and line: those its statement chain binds,
not those of a block nested in it (a `seq` from `()`, `tailBlock`). -/
def blockLets : Expr → List (String × Nat)
  | .let_ l x _ _ b => (x, l) :: blockLets b
  | .seq _ a b => match a with
    | .unit _ => []
    | _ => blockLets b
  | _ => []

/-- R-Escape where the scope of a `let`'s local `id` ends: no local of an enclosing block may borrow
it (`scope_end_escape`). A block end names, per holder, the first node of the block it reaches:
for an `&mut` parameter (`muts`), the earliest `let` of this block it holds, recorded as reported
(`escaped`), and so for their referents (`referentEnd`, R-Store); the function body's block
(`inBody`) leaves those to the exit check (`out_params`). -/
def scopeEndEscape (muts : List (Nat × List Nat)) (inBody : Bool) (blk : List Nat) (id line : Nat) :
    M Unit := do
  for h in ← inScope do
    let isMut := muts.any (·.1 == h)
    if !blk.contains h && !(inBody && isMut) && (← origins h).contains id then
      if isMut && (blk.dropLast.any (← origins h).contains) then continue
      err "R-Escape" (((← getFlow).storeSite h id).getD line)
      if isMut then modifyCtx fun c => { c with escaped := c.escaped ++ [(h, id)] }
  if !inBody then
    let rs ← referentEnd muts (← getFlow) blk [id] line
    modifyCtx fun c => { c with escaped := c.escaped ++ rs }

/-- The block the rest `b` of a `;` chain `a; b` continues: the current one, except after the
marker `()` of a block's tail (`weir kernel`'s `(); e`), where `b` is an expression, so a block it
is starts a scope of its own, whose `let`s end before the enclosing block's and whose holders
include them (`leave_block`; decision 2380). -/
def tailBlock (a : Expr) (blk : List Nat) : List Nat :=
  match a with
  | .unit _ => []
  | _ => blk


/-- A store at `line` of a value borrowing `os` into place `q`, under `r`, of type `into`
(`store_origins`): where the walk of the place ends (`landing`) gains `os` (`storeGains`,
`gainOrigins`), but beside the `&mut` it replaces; where its root is no local whose type can hold one
through a field, a borrow or a box (`self`, a name no local has, another type), the store lands
outside local storage (R-Store). -/
def storeOrigins (q r : Place) (into : CTy) (os : List Nat) (line : Nat) : M Unit := do
  let some x := placeRoot r | err "R-Store" line
  let some id ← lookupLocal x | err "R-Store" line
  let rt := (← local_ id).ty
  match rt with
  | .ref _ | .refMut _ | .struct _ | .enum _ | .hstruct .. | .henum .. | .box _ | .rbox .. =>
    let p ← prog
    let c ← getCtx
    let f ← getFlow
    let lp? := loanPlace p c f q
    let hs := (lp?.map (landing p c f · into)).getD []
    gainAll p (storeGains p c f hs os) (lp?.toList.map fun lp => (lp.base, lp.path)) line
  | _ => err "R-Store" line

/-- A store of a value borrowing `os` into place `q`, under `r` (`check_assign`): into the
innermost storage its path passes, region storage (`regionStore`, R-Store clause 3) or else the
local's (`storeOrigins`). -/
def storePlace (q r : Place) (into : CTy) (os : List Nat) (line : Nat) : M Unit := do
  match ← storageCells q with
  | some rg :: _ =>
    regionOwnStore rg (← cellTarget q) into os line
    regionStore rg into os false line
  | _ => storeOrigins q r into os line

/-- A place's root name and the fields below it, when it is a path of fields from a name. -/
def fieldPath : Place → Option (String × List String)
  | .var x => some (x, [])
  | .field r f => (fieldPath r).map fun (x, fs) => (x, fs ++ [f])
  | _ => none

/-- Whether the path of fields `fs` from a value of `t` covers every part of it able to hold an
origin: each field beside the path holds no borrow and needs no destruction (`sole_slot_holder`). -/
def slotCovers (p : Program) (t : CTy) : List String → Bool
  | [] => true
  | f :: fs =>
    match t with
    | .struct n | .hstruct n _ =>
      match structDecl p n, fieldTy p n f with
      | some s, some u =>
        s.fields.all (fun g => g.name == f || (!carriesBorrow p (CTy.of g.ty) && !mustDestroy p (CTy.of g.ty)))
          && slotCovers p u fs
      | _, _ => false
    | _ => false

/-- The local a store into `q` replaces whole, for what it holds (`sole_slot_holder`). -/
def soleSlotHolder (p : Program) (q : Place) : M (Option Nat) := do
  let some (x, fs) := fieldPath q | return none
  let some id ← lookupLocal x | return none
  let loc ← local_ id
  return if !fs.isEmpty && loc.kind == .var && slotCovers p loc.ty fs then some id else none

/-- The local a store into field `q`, through `&mut`s, replaces all it holds of (`slot_pointed_at`): the
one storage `q` lies in, at a known path beside which no field holds a borrow (`r.m`,
`r = &mut h`). -/
def slotPointedAt (p : Program) (q : Place) : M (Option Nat) := do
  let c ← getCtx
  let some lp := loanPlace p c (← getFlow) q | return none
  let [id] := lp.base | return none
  let loc := c.locals.getD id default
  return if loc.kind == .var && slotCovers p loc.ty lp.path then some id else none

/-- A store over all a local (`sole`) holds a borrow in uses none it held: an ended one is
replaced, not read (`check_assign`, R-Loan clause 28). -/
def dropEnded (sole : Option Nat) : M Unit := do
  let some id := sole | return
  let c ← getCtx
  modifyFlow fun f =>
    if (f.orig id).any fun o => (c.endedLoan o).isSome then
      f.setOrig id ((f.orig id).filter fun o => (c.endedLoan o).isNone)
    else f

/-- The arms' joined type and owner after arm `bi` (W-Type when they have no join). An arm whose
path is dead at its end has no value: its type is `!` (`leave_block`), whatever its expression's
(a `with` whose body diverges, typed by its clauses). -/
def matchJoin (l : Nat) (joined : Option (CTy × Owner)) (bi : Info) : M (Option (CTy × Owner)) := do
  let bt := if (← getFlow).dead then CTy.never else bi.ty
  match joined with
  | none => return some (bt, bi.owner)
  | some (pt, po) =>
    let owner := if pt == .never then bi.owner else if bt == .never then po
      else po.join bi.owner
    match pt.join bt with
    | some t => return some (t, owner)
    | none =>
      answerMeets pt bt
      err "W-Type" l
      return some (pt, owner)

/-- The arms' joined flow after one ending in `af`. -/
def matchFlow (l : Nat) (jflow : Option Flow) (af : Flow) : M (Option Flow) := do
  match jflow with
  | none => return some af
  | some prev => return some (← mergePaths prev af l)

/-- `match x { pats => bodies }` (`check_match`), the scrutinee checked by `chk` and each arm by
`blk`: the scrutinee is a value, or a place whose payloads the binders borrow. Each arm starts
from the flow after the scrutinee; the arms join. -/
def chkMatch (chk blk : Expr → M Info) (l : Nat) (borrow : Option Bool) (x : Expr) (pats : List Pat)
    (bodies : List Expr) : M Info := do
  let (sty, seff, sOs, sOwner, nu) ← matchScrut chk borrow x
  let en? ← matchCover l x sty pats
  if pats.isEmpty then
    modifyFlow fun f => { f with dead := true }
    return { ty := .never, eff := seff }
  let f0 ← getFlow
  let mut eff := seff
  let mut joined : Option (CTy × Owner) := none
  let mut jflow : Option Flow := none
  let mut jos : List Nat := []
  for (pat, body) in pats.zip bodies do
    let vd? ← matchArmPat sty en? borrow nu pat
    modifyFlow fun _ => f0
    let ids ← matchBinders borrow vd? sOs sOwner pat.binders
    let bi ← blk body
    let os ← matchArmEnd ids bi body.line
    jflow ← matchFlow l jflow (← getFlow)
    joined ← matchJoin l joined bi
    jos := jos ++ os
    eff := eff.join bi.eff
  if let some jf := jflow then modifyFlow fun _ => jf
  let (ty, owner) := joined.getD (.never, .foreign)
  let dead := (← getFlow).dead
  return { ty := if dead then .never else ty, eff, origins := uniq jos, owner }

mutual

def chkExpr : Nat → Expr → M Info
  | 0, e => do
    err "W-Fuel" e.line
    return .of .err
  | n + 1, e => do
    -- Every operand is a block of its own, except a `let`'s scope and the rest of a `;` chain.
    let c ← getCtx
    let blk := c.block
    modifyCtx fun c => { c with block := if c.keepBlock then c.block else [], keepBlock := false }
    let i ← chkKind n e
    modifyCtx fun c => { c with block := blk }
    -- A path dies where a value of type `!` is produced, before anything it is an operand of
    -- stores, binds or passes it (decision 693; `path_dies`).
    let p ← prog
    if i.ty == .never then
      pathDiesOwed p e.line
      modifyFlow fun f => { f with dead := true }
    let i := { i with eff := i.eff.mark e.line }
    return if carriesBorrow p i.ty then i else { i with origins := [] }

/-- The rest of a block after a `let` or a statement: same block, so `block` carries over. -/
def chkChain : Nat → List Nat → Expr → M Info
  | 0, _, e => do
    err "W-Fuel" e.line
    return .of .err
  | n + 1, blk, e => do
    modifyCtx fun c => { c with block := blk, keepBlock := true }
    chkExpr n e

/-- A Core W block in a position the grammar requires one (a body, a branch, a guard): a value
of type `!` leaves its flow dead. -/
def chkBlock : Nat → Expr → M Info
  | 0, e => do
    err "W-Fuel" e.line
    return .of .err
  | n + 1, e => do
    let i ← chkExpr n e
    if i.ty == .never then modifyFlow fun f => { f with dead := true }
    return i

/-- Operands in order: each is pending while later ones run (R-Edge), and must still have its
dependencies once all are evaluated (R-Escape). `extra`: names the parent uses after them.
Returns their effect, types, origins and owners. -/
def chkArgs : Nat → List CTy → List Expr → List String → Nat →
    M (Eff × List CTy × List (List Nat) × List Owner)
  | 0, _, _, _, _ => return ({}, [], [], [])
  | n + 1, pts, args, extra, line => do
    if pts.length != args.length then err "W-Arity" line
    let footing ← takeFooting
    let mark := (← getCtx).pending.length
    let mut eff : Eff := {}
    let mut tys := []
    let mut oss := []
    let mut ows := []
    let mut rest := args
    for a in args do
      rest := rest.drop 1
      markFooted footing a
      let i ← withLater (exprNamesList rest ++ extra) (chkExpr n a)
      argShape i a.line
      hold i.ty i.origins a.line
      eff := eff.join i.eff
      tys := tys ++ [i.ty]
      oss := oss ++ [i.origins]
      ows := ows ++ [i.owner]
    -- A later argument may have changed a variant an earlier one borrows into.
    let c ← getCtx
    let held := heldOrigins (← prog) (← getFlow) tys oss (c.pending.take (c.pending.length - mark)).reverse
    release mark
    for o in held do valueDeps o none line
    return (eff, tys, held, ows)

def chkKind : Nat → Expr → M Info
  | 0, _ => return .of .err
  | n + 1, e => do
    let p ← prog
    match e with
    | .unit _ => return .of .unit
    | .int .. => return .of .int
    | .bool .. => return .of .bool
    | .str .. => return .of .str
    | .coin _ => return .of .bool
    | .queue _ => return { ty := .fresh, owner := .fresh }
    | .read l (.var x) =>
      let i ← checkVar x l
      -- An `&mut` used other than as a call's argument may write anything it reaches.
      let footed ← takeFooted
      if !footed then
        if let .refMut _ := i.ty then noteHanded (.read l (.var x)) i.ty i.origins .all
        -- A value holding an `&mut` used other than as a footed operand ends its reborrows.
        useEndsReborrows p i.ty (some (.var x)) i.origins l
      -- The copy of an `&mut` it holds is a reborrow through it.
      copyReborrow p (.var x) footed i l
    | .read l (.selfField f) =>
      let (t, _) ← placeTy (.selfField f) l
      if !isCopy p t then takeSelfField f t l
      -- A `shared` receiver's state is shared-reached (`frozen_copy`, K1).
      if usesMut p then frozenCopy (.selfField f) t l
      noteMutRead p e { ty := t, origins := ← readOrigins (.selfField f), owner := ← placeOwner (.selfField f) }
    | .read l (.deref q) =>
      -- Through a `Ref` or a box in an owner's region (S6 R5).
      if usesMut p then return ← readDerefR l q
      let (t, _) ← placeTy (.deref q) l
      if !isCopy p t then err "W-Move" l
      frozenCopy (.deref q) t l
      noteMutRead p e { ty := t, origins := ← readOrigins (.deref q) }
    | .read l (.field q f) =>
      -- Through a pool node (S6 R6): its panic sites first.
      if usesMut p && placeHasGen q then
        let _ ← takeFooted
        let _ ← takeReservedArg
        return ← readGenPlace (chkBlock n) l (.field q f)
      -- Only `finally` and drop glue move a field out, of `self` (`self.f`); a field path is
      -- read in place (W-Move).
      let (t, _) ← placeTy (.field q f) l
      if !isCopy p t then err "W-Move" l
      frozenCopy (.field q f) t l
      noteMutRead p e { ty := t, origins := ← readOrigins (.field q f), owner := ← placeOwner (.field q f) }
    | .read l (.gen pa q) => readGenPlace (chkBlock n) l (.gen pa q)
    | .project l x f =>
      -- `x.f` of a temporary (`place_walk` on a non-place base, `project_temporary`): the rest
      -- of `x` is dropped where no `destroy` reaches it, and the field is read as from a place.
      -- The projection auto-dereferences every box on the way, each the temporary's own.
      let i ← chkExpr n x
      if i.ty == .never || i.ty == .err then return { ty := i.ty, eff := i.eff, origins := i.origins }
      let u := unboxTy i.ty
      match u with
      | .struct s | .hstruct s _ =>
        let boxed := u != i.ty
        if let some sd := structDecl p s then
          let rest := (sd.fields.filter (·.name != f)).map fun d => CTy.of d.ty
          if sd.destr == .linear || rest.any (isLinear p) then err "R-Linear" l
          else if boxed || sd.drop.isSome || rest.any (mustDestroy p) then err "W-ExplicitDrop" l
      | .ref _ | .refMut _ | .rref _ _ | .gen _ _ => err "W-Type" l
      | _ => pure ()
      let t ← match derefStruct p i.ty with
        | none => do err "W-Type" l; pure CTy.err
        | some s =>
          match fieldTy p s f with
          | some t => pure (t.atHome (← ambientId) ((derefHome i.ty).getD "home"))
          | none => do err "W-Name" l; pure CTy.err
      if !isCopy p t then err "W-Move" l
      return { ty := t, eff := i.eff, origins := i.origins }
    | .borrow l q =>
      if usesMut p then return ← borrowR l q false
      let (t, fromSelf) ← placeTy q l
      -- A clause's `self` is the handler's state, reached only field by field (W-Type).
      let t ← if t == .struct "self" then do err "W-Type" l; pure CTy.err else pure t
      let mut os ← placeOrigins q
      -- An enum borrowed through a non-unique path (R-ShapeStable, decision 252).
      if holdsVariant p t then
        if ← nonUnique q fromSelf then os := uniq (os ++ [← sharedNode])
      -- R-Loan: the borrow takes its place's loan.
      if let some ln ← takeLoan q false l then os := uniq (os ++ [ln])
      return { ty := .ref t, origins := os }
    | .borrowMut l q =>
      if usesMut p then return ← borrowR l q true
      let (t, fromSelf) ← placeTy q l
      let t ← if t == .struct "self" then do err "W-Type" l; pure CTy.err else pure t
      -- An `&mut` is a write of its place: not through an `&T` (`write_access`, W-Type clause 15).
      sharedWrite q l
      -- A call records what it writes through its argument (R-Footprint).
      let footed ← takeFooted
      if !footed then noteWrite q .all
      let mut os ← placeOrigins q
      if holdsVariant p t then
        if ← nonUnique q fromSelf then os := uniq (os ++ [← sharedNode])
      -- R-Loan: the exclusive loan ends every overlapping one, a call's operand when the call
      -- activates it.
      if let some ln ← takeLoan q true l footed then os := uniq (os ++ [ln])
      return { ty := .refMut t, origins := os }
    | .let_ l x ann init body =>
      let i ← withLater (letLater init body) (chkExpr n init)
      let t ← match ann with
        | some want =>
          if !tyWf p want then do
            err "W-Name" l
            pure CTy.err
          else letAnn p want i.ty init l
        | none => do
          if i.ty == .fresh then err "W-Type" l
          pure i.ty
      -- An owner binder owns the region its type is branded with (R-Owner clause 1).
      let t ← brandOwner p x t
      if t == .never then modifyFlow fun f => { f with dead := true }
      pushScope []
      let id ← declare x t l
      modifyFlow fun f => ((f.recordStores id i.origins l true).setOrig id i.origins).setOwner id i.owner
      let c ← getCtx
      let blk := c.block ++ [id]
      let bi ← chkChain n blk body
      if bi.ty == .never then modifyFlow fun f => { f with dead := true }
      -- The scope of `x` ends: neither the value nor a local of an enclosing block may borrow it.
      let mut os := bi.origins
      if os.contains id then
        err "R-Escape" (tailLine body)
        os := []
      scopeEndEscape c.muts (c.bodyLets.contains (x, l)) blk id (closeLine body)
      -- A region `x` binds ends here, and an owner it holds is released (S6 R5).
      let ty ← letRegionEnd p id blk bi.ty (tailLine body) (closeLine body)
      endScope
      let dead := (← getFlow).dead
      return { ty := if dead then .never else ty, eff := i.eff.join bi.eff, origins := os,
               owner := bi.owner }
    | .seq _ a b =>
      let ia ← withLater (exprNames b) (chkExpr n a)
      if ia.ty == .never then modifyFlow fun f => { f with dead := true }
      else
        droppedValue ia.ty a.line
        -- An owner it is or holds is released here (S6 R5).
        stmtRelease p ia.ty ia.origins a.line
      let ib ← chkChain n (tailBlock a (← getCtx).block) b
      if ib.ty == .never then modifyFlow fun f => { f with dead := true }
      let dead := (← getFlow).dead
      return { ty := if dead then .never else ib.ty, eff := ia.eff.join ib.eff, origins := ib.origins,
               owner := ib.owner }
    | .if_ l c t f =>
      let ic ← withLater (exprNames t ++ exprNames f) (chkExpr n c)
      expectTy .bool ic.ty c.line
      let f0 ← getFlow
      let ti ← chkBlock n t
      let ft ← getFlow
      modifyFlow fun _ => f0
      let fi ← chkBlock n f
      let ff ← getFlow
      let j ← mergePaths ft ff l
      modifyFlow fun _ => j
      let ty ← match ti.ty.join fi.ty with
        | some t => pure t
        | none => do
          answerMeets ti.ty fi.ty
          err "W-Type" l
          pure ti.ty
      let owner := if ti.ty == .never then fi.owner else if fi.ty == .never then ti.owner
        else ti.owner.join fi.owner
      return { ty := ty, eff := (ic.eff.join ti.eff).join fi.eff, origins := uniq (ti.origins ++ fi.origins),
               owner }
    | .bin _ op a b =>
      let ia ← withLater (exprNames b) (chkExpr n a)
      let ib ← chkExpr n b
      expectTy .int ia.ty a.line
      expectTy .int ib.ty b.line
      return { ty := if op == .add || op == .sub then .int else .bool, eff := ia.eff.join ib.eff }
    | .structLit l s =>
      if (structDecl p s).isNone then
        err "W-Name" l
        return .of .err
      return { ty := .struct s, owner := .fresh }
    | .destroy l x => chkDestroy (chkBlock n) l none x
    | .destroyCaps l cs x => chkDestroy (chkBlock n) l (some cs) x
    | .discard l x =>
      let some (id, t) ← ownedValue x l | return .of .unit
      if ownsCont p t then err "R-Linear" l
      -- What the `with` body's value holds is unknown to the clauses (`discard_abandons`).
      else if isLinear p t && t.isAnswer then err "R-Linear" l
      else if isLinear p t && glueBelow p t then err "R-Linear" l
      else if destr p t == Destr.destruct then err "R-Forget" l
      else if !isLinear p t && !t.hasErr then err "R-Forget" l
      if !isCopy p t then setOwned id false
      return .of .unit
    | .forget l x =>
      if let some (.cap c) := (← lookup x) then
        -- Forgetting an instance skips its join unless it is `forget` (only a bound is not).
        if !c.sig.forget then errBlamed "R-Forget" l s!"forget `{x}`" [c.cause (.attr .forget)]
        return .of .unit
      let some (id, t) ← ownedValue x l | return .of .unit
      if destr p t != .forget then err "R-Forget" l
      if !isCopy p t then setOwned id false
      return .of .unit
    | .assign l q rhs =>
      let i ← withLater (placeNames q) (chkExpr n rhs)
      -- R-Loan: the write ends every loan of an overlapping place but those it is made through,
      -- the stored value's among them (`storeEndsLoans`).
      let os ← storeEndsLoans q i l
      let i := { i with origins := os }
      -- Through a pool node (S6 R6): its panic sites first.
      if usesMut p && placeHasGen q then
        return ← assignGenPlace (chkBlock n) l q i rhs
      match q with
      | .var x =>
        match ← lookupLocal x with
        | none => err "W-Name" l
        | some id =>
          let loc ← local_ id
          expectTy loc.ty i.ty rhs.line
          let own ← owned id
          if own && mustDestroy p loc.ty then err "W-ExplicitDrop" l
          -- The old value, where this path still owns it, is dropped here (S6 R6c).
          asgRelease p own loc.ty q (some id) l
          -- A moved-from local gets a new value: borrows of the old one stay dead.
          if !own && loc.kind == .var && !isCopy p loc.ty then
            let g ← newLocal ⟨loc.name, .generation, .unit, loc.level, loc.decl⟩ false []
            modifyFlow (renameOrigin id g)
          -- A write of a whole enum may change its variant (R-ShapeStable).
          if holdsVariant p loc.ty then retireVariants [id]
          setOwned id true
          modifyFlow fun f => ((f.recordStores id i.origins l true).setOrig id i.origins).setOwner id i.owner
      | .selfField f =>
        let c ← getCtx
        let refill := (c.selfFields.getD []).lookup f
        let wasOwned ← match refill with
          | some id => pure ((← owned id) || (← getFlow).maybe.contains id)
          | none => pure true
        if let some id := refill then
          setOwned id true
          modifyFlow fun f => { f with maybe := f.maybe.filter (· != id) }
        let (pt, _) ← placeTy q l
        expectTy pt i.ty rhs.line
        if wasOwned && mustDestroy p pt then err "W-ExplicitDrop" l
        asgRelease p wasOwned pt q none l
        -- Handler state outlives what origins can follow.
        if !i.origins.isEmpty then err "R-Store" l
        -- A store into the handler's state must be its own (R-Escape).
        if ownsCont p i.ty && c.clause.isSome then ownCheck i.owner rhs.line
        if holdsVariant p pt then retireVariantsBy (← placeStorage q) [] pt q
      | .deref r =>
        noteWrite q .all
        let (pt, _) ← placeTy q l
        expectTy pt i.ty rhs.line
        if mustDestroy p pt then err "W-ExplicitDrop" l
        asgRelease p true pt q none l
        if !i.origins.isEmpty then storePlace q r pt i.origins l
        -- A store through `w` lands inside `*w` (R-ShapeStable clause 9).
        if holdsVariant p pt then retireVariantsBy (← placeStorage q) (← placeWriter r) pt q
        let (bt, _) ← placeTy r l
        -- `*r = v` writes through an `&mut`, or a box's or a `Ref`'s payload whole (W-Type clause
        -- 18), and not through an `&T` before it nor past a crossing (`shared_write`,
        -- `check_assign`, W-Type clause 15, K1).
        match bt with
        | .err => pure ()
        | .refMut _ => if ← derefFrozen r then err "W-Type" l
        | .box _ | .rbox .. | .rref .. => sharedWrite q l
        -- `*g = v` through a `Gen` handle is R-GenCheck's (`placeTy`), a node write.
        | .gen .. => pure ()
        | _ => err "W-Type" l
        -- One through a local adds to what the local holds (R-Escape).
        if ownsCont p i.ty then
          if placeSelfRooted r && (← getCtx).clause.isSome then ownCheck i.owner rhs.line
          else if let some x := placeRoot r then
            if let some id ← lookupLocal x then
              modifyFlow fun f => f.setOwner id ((f.owner id).join i.owner)
      | .field r fld =>
        noteWrite q .all
        -- A write through an `&T` on the path is read-only storage (`write_access`).
        sharedWrite q l
        let sole ← soleSlotHolder p q
        dropEnded (sole.or (← slotPointedAt p q))
        let (pt, _) ← placeTy q l
        storeTy p r fld pt i.ty rhs.line
        if mustDestroy p pt then err "W-ExplicitDrop" l
        asgRelease p true pt q none l
        -- Where the place's walk ends gains the stored origins (`storeOrigins`); a path of
        -- fields covering every part of a `var` local able to hold one replaces what it holds,
        -- the local itself dropped unless a loan the value holds lends its own storage
        -- (`sole_slot_holder`, R-Store clause 1).
        match sole with
        | some id =>
          let c ← getCtx
          let lendsOwn := i.origins.any fun o =>
            ((c.loans.lookup o).map (·.base.contains id)).getD false
          let held := if lendsOwn then i.origins else i.origins.filter (· != id)
          modifyFlow fun f => (f.recordStores id held l true).setOrig id held
        | none => if !i.origins.isEmpty then storePlace q r pt i.origins l
        -- A write that may change a variant (R-ShapeStable), inside `*w` through `w`.
        if holdsVariant p pt then retireVariantsBy (← placeStorage q) (← placeWriter q) pt q
        -- A store into the handler's state must be its own; one into a local's field adds to
        -- what the local holds (R-Escape).
        if ownsCont p i.ty then
          if placeSelfRooted r && (← getCtx).clause.isSome then ownCheck i.owner rhs.line
          else if let some x := placeRoot r then
            if let some id ← lookupLocal x then
              modifyFlow fun f => f.setOwner id ((f.owner id).join i.owner)
      | .gen .. => pure ()
      return { ty := .unit, eff := i.eff }
    | .call l f targs caps args =>
      if (← lookupLocal f).isSome then
        err "W-Type" l
        return .of .err
      let some fd := fnDecl p f | do
        err "W-Name" l
        return .of .err
      let ret := CTy.of fd.ret
      -- weir types a call whose capabilities do not resolve `{error}` (a borrow of the result
      -- then has no join with `&Int`, W-Type); without owners the declared result stands in, as
      -- before R5 (decision 3566).
      let some got ← resolveCapsG p caps l
        | return .of (if usesMut p then .err else ret)
      let ok ← matchCapParams fd.caps got l
      -- A generic callee is checked once, abstract; this call instantiates it (R-TypeBound).
      let gi ← callInst p fd targs got
      let ret := ret.subst gi.sub
      let pts := fd.params.map fun prm => (CTy.of prm.ty).subst gi.sub
      callFooting p args
      let (aeff, tys, oss, _) ← chkArgs n pts args (f :: caps) l
      -- The callee writes through no value it sees only at a type parameter of its own.
      let lands ← callOperands p fd.name args tys (fd.params.map fun prm => CTy.of prm.ty) pts oss got l
      -- The arguments, and the activation of the `&mut` ones, may have ended what an argument or
      -- a capability argument depends on (`check_args_footed`'s `value_deps` after
      -- `activate_operands`, then `recheck_caps`).
      callAfterArgs p caps got tys oss l
      -- The callee reads through the borrows it is given as they are here: the result may hold
      -- anything they reach now (R-Escape clause 1; `check_fn_call`).
      let allOs ← callResultOrigins p fd args pts oss ret
      if !ok then return { ty := ret, eff := aeff, origins := allOs }
      -- R-Home fixes the callee's ambient region; the parameters are checked at its instance.
      let ret ← callTypes p fd got pts tys args ret l
      let sum ← calleeSummary fd
      let here := callEff got (some sum) ((← diverges ("fn:" ++ f)) || gi.div)
      -- The callee's own scheduling points, as far as what is supplied keeps their causes.
      let here := here.addSched (suppliedFact sum.sched got)
      frameAllocCall fd f here l
      supplyCheck s!"`{f}`" fd.caps got sum.bounds l
      entryEnds p here (pure oss) l
      let loans1 ← entryCheck here oss l
      let loans2 ← summaryLoans sum.loans got l
      -- An op result of a capability argument depends on what its instance lends.
      let mut borrowed := []
      for j in sum.borrowsCaps do
        if let some c := got[j]? then borrowed := borrowed ++ (← instanceLends p c)
      callStores p lands borrowed l
      pointCheck (chkBlock n) here s!"call `{f}`" l
      handedConflict here (tys.zip oss |>.map fun (t, o) => (hasMutBorrow p t, o)) s!"call `{f}`" l
      -- What the arguments hand besides their origins (`cross_args`): the owners of the regions
      -- they live in, which a result that can hold a borrow may hold (`check_fn_call`'s `hides`).
      let owners ← callOwners p ret tys
      -- R-Loan: a borrow the call returns lends a place below its argument's (`result_loan`).
      let os ← loanResult (carriesBorrow p ret) ret (uniq (allOs ++ borrowed ++ owners)) l
      keptOperands p args tys oss ret os l
      return { ty := ret, eff := (aeff.join here).join { loans := loans1 ++ loans2 }, origins := os }
    | .perform l c op args =>
      let some b ← lookup c | do
        err "W-Name" l
        return .of .err
      let .cap ci := b | do
        err "W-Cap" l
        return .of .err
      let some od := opDecl p ci.sig.effect op | do
        err "W-Name" l
        return .of .err
      let pts := od.params.map fun prm => CTy.of prm.ty
      opsFooting p args
      let (aeff, tys, oss, _) ← chkArgs n pts args [c] l
      -- `&mut` operands, handed beside the capability's instance (`check_args_footed`); the
      -- clause stores one through another only where the op declares it `keep`
      -- (`OpResult::args`).
      let res := opResFor p ci od
      let (holders, lents) ← performOperands p args tys pts oss ci res l
      -- The clause reads through the borrows it is given as they are here (R-Escape clause 1).
      let argOs ← reach (uniq oss.flatten)
      for ((pt, t), a) in (pts.zip tys).zip args do expectTy pt t a.line
      capUse ci l
      let kind := (ci.sig.kinds.lookup op).getD od.kind
      let ed := kindEdges kind
      -- Each edge and flag with the component of the capability that causes it (R-Bound).
      let dv := ci.sig.diverge
      let here : Eff := { aborts := if ed.a then [(ci.level, none)] else [],
                          whyA := if ed.a then [(ci.level, ci.kindCause op ONLY_A)] else [],
                          susp := if ed.s then [(ci.level, none)] else [],
                          whyS := if ed.s then [(ci.level, [.fixed])] else [],
                          diverge := dv, whyDiv := if dv then ci.cause (.attr .terminates) else [],
                          sched := ed.s || ci.sig.sched, whySched := ci.entrySched ed.s,
                          enters := uniq ci.entered,
                          suspOn := if ed.s then uniq ci.entered else [],
                          pauses := if ed.s then [(ci.uid, op)] else [] }
      -- The op's clause, run inline, aborts through what its instance was given from here.
      let here := if ed.a then ci.escapeInto (some [op]) here else here
      entryEnds p here (pure oss) l
      let loans ← entryCheck here oss l
      -- What the clause may return or store through an `&mut` argument out of the instance
      -- (`op_deps`, `write_back`).
      let deps ← performDeps p ci op od res tys holders oss lents l
      pointCheck (chkBlock n) here s!"perform `{c}.{op}`" l
      handedConflict here (tys.zip oss |>.map fun (t, o) => (hasMutBorrow p t, o))
        s!"perform `{c}.{op}`" l
      let ty ← performTy p ci kind od
      -- R-Loan: a borrow the op returns lends a place below its argument's (`result_loan`).
      let os ← loanResult (carriesBorrow p (CTy.of od.ret)) ty (uniq (argOs ++ deps)) l
      keptOperands p args tys oss ty os l
      return { ty := ty, eff := (aeff.join here).join { loans := loans }, origins := os }
    | .new l c x =>
      -- `new[c] lit` (`check_allocation`, S6 R4): `c` is an `Alloc` (`alloc_cap`, W-Cap), the
      -- literal is checked, then the allocation performs `c`'s `alloc` (`enter_op`) with the
      -- value as its own operand (`own_operand`, R-Edge clause 11): a linear one is held pending
      -- across it, and one that must be destroyed is destroyed where it aborts, each failure
      -- needing that A edge (R-Bound). Every box is the heap's (Syntax.lean `Ty.box`).
      let some got ← resolveCapsR [c] l | return .of .err
      let some ci := got.head? | return .of .err
      if ci.sig.effect != "Alloc" then
        err "W-Cap" l
        return .of .err
      -- The box is in the region its capability serves (`alloc_region`), a struct literal's home.
      let amb ← ambientId
      let region := (← capRegion ci).getD amb
      if let .fieldLit .. := x then modifyCtx fun c => { c with placed := some region }
      let i ← chkExpr n x
      -- A field initialiser may have ended the region's owner (R-Owner).
      if !(← recheckCaps [c] [ci] l) then return { ty := .err, eff := i.eff }
      let kind := (ci.sig.kinds.lookup "alloc").getD .tail
      let ed := kindEdges kind
      let dv := ci.sig.diverge
      let here : Eff := { aborts := if ed.a then [(ci.level, none)] else [],
                          whyA := if ed.a then [(ci.level, ci.kindCause "alloc" ONLY_A)] else [],
                          susp := if ed.s then [(ci.level, none)] else [],
                          whyS := if ed.s then [(ci.level, [.fixed])] else [],
                          diverge := dv, whyDiv := if dv then ci.cause (.attr .terminates) else [],
                          sched := ed.s || ci.sig.sched, whySched := ci.entrySched ed.s,
                          enters := uniq ci.entered,
                          suspOn := if ed.s then uniq ci.entered else [] }
      let here := if ed.a then ci.escapeInto (some ["alloc"]) here else here
      let mark := (← getCtx).pending.length
      let mut destroy : Eff := {}
      if isLinear p i.ty then hold i.ty i.origins l
      else if ed.a && mustDestroy p i.ty then
        let d ← withUnder (here.abortsWhy fun _ => true)
          (destroyValue (chkBlock n) l none "new" i.ty (pure i.origins))
        destroy := d.eff
      -- A value held pending is no operand: the op takes it from the pending set.
      let handed := if (← getCtx).pending.length == mark then [i.origins] else []
      entryEnds p here (pure handed) l
      let loans ← entryCheck here handed l
      pointCheck (chkBlock n) here s!"`new[{c}]`" l
      handedConflict here (handed.map ((true, ·))) s!"`new[{c}]`" l
      release mark
      return { ty := mkBox amb region i.ty,
               eff := (i.eff.join (here.join { loans := loans })).join destroy,
               origins := i.origins, owner := i.owner }
    | .with_ l c h caps args body => chkWith n l c h caps args body
    | .arena l c => chkOwnerNew (.owner none) l c
    | .tracked l c => chkOwnerNew (.tracked none .nil) l c
    | .pool l c => chkOwnerNew (.pool none .nil) l c
    | .activate l o body => chkActivate (chkBlock n) l o body
    | .allocRef l leak o x => cellOperands [x] (chkAllocRef (chkExpr n) l leak o x)
    | .genNew l o x => cellOperands [x] (chkGenNew (chkExpr n) l o x)
    | .genGet l pa g => cellOperands [g] (chkGenGet (chkExpr n) (chkBlock n) l pa g)
    | .genSet l pa g v => cellOperands [g, v] (chkGenSet (chkExpr n) (chkBlock n) l pa g v)
    | .genFree l pa o g => cellOperands [g] (chkGenFreeLive (chkExpr n) (chkBlock n) l true pa o g)
    | .genLive l o g => cellOperands [g] (chkGenFreeLive (chkExpr n) (chkBlock n) l false "" o g)
    | .onAbort l x g =>
      -- The guard runs at each abort point of `x` that crosses it, checked there on the state
      -- the abort reaches it in (`unwind`). Checked here, on a copy of the state before `x`, it
      -- gives what does not depend on where it runs: what it names and what it consumes. Weir
      -- counts this check's diagnostics only if no abort point runs the guard (`check_on_abort`);
      -- the model too where `x` names a local the guard names (`heldStart`), and always where it
      -- names none, as `check₂`'s single check of the guard does: what the guard finds is then as it
      -- was here. The variants of payload borrows `x` takes are named first
      -- (`shapeNodes`; their nodes, fresh, are reached by nothing else, so where `x` takes none
      -- they change nothing).
      shapeNodesFor x
      let before ← getFlow
      let shares := sharesLocal x g
      heldStart shares (← getCtx).guards.length (do
        let savedAb := (← get).aborted
        let inGuard := (← getCtx).inGuard
        modifyCtx fun c => { c with inGuard := true }
        let gi ← chkBlock n g
        modifyCtx fun c => { c with inGuard := inGuard }
        let after ← getFlow
        modifyFlow fun _ => before
        modify fun s => { s with aborted := savedAb }
        guardBlockCheck gi g
        return (gi, after)) fun r => do
      let gi := r.1
      let after := r.2
      let consumed := (List.range before.owned.size).filter fun id => before.get id && !after.get id
      let mut touched := consumed
      -- The locals it uses are those it takes from outside it (`free_names`); a copy local
      -- the guard only assigns before reading it is no use of its old value.
      let assigned := assignedFirst g
      for x in freeNames [] g do
        if let some id := (← lookupLocal x) then
          let copy := isCopy (← prog) (← local_ id).ty
          if !(assigned.contains x && !consumed.contains id && copy) then
            touched := uniq (touched ++ [id])
      -- In `finally` a `self.f` path names field `f`'s pseudo-local, and `self` whole names
      -- every field: the guard uses them as it uses the locals it names (`self_named`).
      let whole := (exprNames g).contains "self"
      for (f, id) in (← getCtx).selfFields.getD [] do
        if whole || (selfFieldsOf g).contains f then touched := uniq (touched ++ [id])
      let c ← getCtx
      let frame : GuardFrame :=
        { level := c.level, consumed, touched, depth := c.scopes.length, body := g,
          withs := c.withs.length, pending := c.pending.length, later := c.later, block := c.block,
          keepBlock := c.keepBlock, shares }
      modifyCtx fun c => { c with guards := frame :: c.guards }
      let i ← withLater (exprNames g) (chkExpr n x)
      modifyCtx fun c => { c with guards := c.guards.drop 1 }
      for id in consumed do
        if !(← owned id) && !(← getFlow).dead then err "W-GuardMoved" l
      -- The guard runs on `x`'s abort paths: its effect, aborts cleared, is `x`'s there. A
      -- `cancel` unwinding `x` runs the guard: what it suspends on, it re-enters.
      let e := i.eff.join { gi.eff with aborts := [], whyA := [] }
      return { i with eff := { e with cleanupOn := uniq (e.cleanupOn ++ gi.eff.suspOn) } }
    | .abort l v =>
      let c ← getCtx
      let some cl := c.clause | do
        err "W-Abort" l
        return .of .err
      if cl.kind != .fallible then err "W-Abort" l
      let mut i ← chkExpr n v
      -- The value is the `with`'s, which outlives the regions the abort's scopes own (R-HandOut).
      if ← handedRegions (← prog) (cl.kind == .fallible) (← inScope) i.ty v.line then
        i := { i with ty := .err }
      expectTy cl.withTy i.ty v.line
      let mut eff := i.eff
      if cl.kind == .fallible then
        modify fun s => { s with abortTys := s.abortTys ++ [i.ty] }
        let got ← handedValue i.ty i.origins {} v.line
        ownedOut i.ty i.owner v.line
        addHanded fun h => { h with abort := h.abort.join got }
        -- An A edge to the clause's own `with`: everything the clause holds unwinds.
        let here : Eff := { aborts := [(cl.base - 1, none)] }
        pointCheck (chkBlock n) here "abort" l
        eff := eff.join here
      return { ty := .never, eff := eff }
    | .resume l k v =>
      let i ← withLater [k] (chkExpr n v)
      -- Nor may the value hold a loan a write ended after it was made (R-Loan, `result_loans`).
      resultLoans p (← reach i.origins) v.line
      let c ← getCtx
      if c.resumeSite then
        let fl ← getFlow
        let own := (← lookupLocal k).any (fl.owner · == .ownCont)
        -- R-HandOut clause 8, as for a clause's value; with no clause the value may not borrow
        -- the state (weir's `is_none_or`, true on none).
        let written := match c.clause with
          | none => true
          | some cl => stateLendsWritten p cl.fields cl.mutFields i.ty &&
              !lendsUnwrittenOnly p c fl cl.fields cl.mutFields i.origins
        let got ← handedValue i.ty i.origins ⟨!written, true, own, true, false⟩ v.line
        addHanded fun h => if own then { h with own := h.own.join got } else { h with other := h.other.join got }
      let cont ← consumeCont k l
      -- When `resume` returns, the body has finished: its frames are gone.
      if let some f := c.frame then setOwned f false
      if let some (t, _) := cont then expectTy t i.ty v.line
      let ty := match c.clause, c.resumeTy with
        | some cl, none => cl.withTy
        | _, rt => rt.getD .unit
      let loans ← lendCheck s!"resume `{k}`" l
      let re := c.resumeEff
      -- In `finally` the body may enter the own instance (R-Loan clause 6). The body is code this
      -- point runs and cannot see, so its entry is a scheduling point (`Unseen::Opaque`).
      pointCheck (chkBlock n)
        ({ re with susp := [], enters := re.enters ++ c.ownCap.toList }.addSched [.fixed])
        s!"resume `{k}`" l
      let taken : Eff :=
        ({ re.edgesTo fun _ => true with diverge := re.diverge, whyDiv := re.divWhy }).mark l
      -- The value is the answer, not the argument: it borrows storage outside the `with`.
      return { ty := ty, eff := (i.eff.join (driveEff c loans)).join taken, origins := c.answer.toList }
    | .cancel l k =>
      let c ← getCtx
      let cont ← consumeCont k l
      if let some f := c.frame then setOwned f false
      if let some (_, .linear) := cont then err "R-Conform" l
      let loans ← lendCheck s!"cancel `{k}`" l
      -- The cancelled body's cleanup runs here and cannot abort: `resume`'s edges without A.
      let re := c.resumeEff
      pointCheck (chkBlock n)
        ({ re with susp := [], aborts := [], enters := re.enters ++ c.ownCap.toList }.addSched [.fixed])
        s!"cancel `{k}`" l
      let taken : Eff :=
        ({ re.edgesTo (fun _ => true) with aborts := [], whyA := [], diverge := re.diverge,
                                           whyDiv := re.divWhy }).mark l
      return { ty := .unit, eff := (driveEff c loans).join taken }
    | .event _ x =>
      let i ← chkExpr n x
      expectTy .str i.ty x.line
      return { ty := .unit, eff := i.eff }
    | .push l q k =>
      let elem ← queuePlace q l
      let i ← checkVar k l
      match elem with
      | some (t, kk) => expectTy (.cont t kk) i.ty l
      | none =>
        match i.ty with
        | .cont .. | .err | .never => pure ()
        | _ => err "W-Type" l
      if let .cont .. := i.ty then ownCheck i.owner l
      let qo := match ← ownedPlace q with
        | some (.queue .., o) | some (.fresh, o) => o
        | _ => .foreign
      ownCheck qo l
      if let .var x := q then
        if let some id ← lookupLocal x then modifyFlow fun f => f.setOwner id (qo.join i.owner)
      return .of .unit
    | .pop l q =>
      match ← queuePlace q l with
      | some (t, k) => return { ty := .cont t k, owner := ← placeOwner q }
      | none => return .of .err
    | .dropEmpty l q =>
      let t ← match q with
        | .var x => do
          let some (id, t) ← ownedValue x l | return .of .unit
          setOwned id false
          pure t
        | .selfField f => do
          let (t, fromSelf) ← placeTy q l
          if fromSelf || (← getCtx).selfTy.isSome then takeSelfField f t l
          pure t
        | .deref _ | .field .. | .gen .. => do
          err "W-Type" l
          return .of .unit
      match t with
      | .queue .. | .fresh | .err => pure ()
      | _ => err "W-Type" l
      return .of .unit
    | .variant l v bare args => literalApart p (← chkVariant (chkExpr n) l v bare args) l
    | .fieldLit l s fs args => literalApart p (← chkFieldLit (chkExpr n) l s fs args) l
    | .match_ l borrow x pats bodies => chkMatch (chkExpr n) (chkBlock n) l borrow x pats bodies

/-- `with c = H[caps](args) { body }` (R-With): Δ_inst against the bounds of `H`'s body
instance (R-Bound), the constructor, the body, which must satisfy the answer bound and resume
envelope the clauses assume (R-Bound), and what the clauses and `finally` do here: the facts
their body instance published (`WithFacts`, decision 334), instantiated with what
this `with` supplies and its handled body (`siteEff`, `siteLoans`): `finally` with the body's
result pending, the edges escaping the clauses, and the `with`'s exit, where the instance and
its state end (R-Escape). -/
def chkWith : Nat → Nat → String → String → List String → List Expr → Expr → M Info
  | 0, _, _, _, _, _, _ => return .of .err
  | n + 1, line, c, hn, caps, args, body => do
    let p ← prog
    let some h := handlerDecl p hn | do
      err "W-Name" line
      return .of .err
    let some ed := effectDecl p h.effect | return .of .err
    if caps.contains c && (← lookup c).isNone then
      err "R-NoReentry" line
      return .of .err
    let some inst ← resolveCapsG p caps line | return .of .err
    if !(← matchCapParams h.caps inst line) then return .of .err
    let iface ← handlerSummary h
    let hi := iface.handler.getD ⟨.open_ ANSWER_TOP, ResumeEnv.top, {}⟩
    let facts := hi.facts
    supplyCheck s!"handler `{hn}`" h.caps inst iface.bounds line
    let fts ← withFieldTys p h
    -- An owner field's region, the instance's `_` (R-Home clause 15).
    let sr ← withHomeEnter p h args c
    opsFooting p args
    let (aeff, tys, oss, ows) ← chkArgs n fts args (caps ++ exprNames body) line
    -- Handed beside Δ_inst's instances, as a call's (`check_args`).
    withOperands p args tys fts oss inst iface.within line
    withHomeExit p
    for ((ft, t), a) in ((← withFieldFix p h inst sr fts tys line).zip tys).zip args do
      expectTy ft t a.line
    recheckCapsG p caps inst line
    -- The handler's state does not exist yet, so nothing in it is its own (R-Escape).
    for ((ft, a), o) in (fts.zip args).zip ows do
      if ownsCont p ft && o != .fresh then err "R-ContCapture" a.line
    -- The signature its capability has here; the body instance reports its clauses' kinds.
    let sig ← withMute (handlerSig h ed inst)
    let myLevel := (← getCtx).level
    -- An instance given an `&mut` may write through it whenever it is entered (R-Spawn): its
    -- node is typed `&mut ()`, which describes nothing it writes (`value_writes`).
    let nodeTy := if usesMut p && tys.any (hasMutBorrow p) then CTy.refMut .unit else .unit
    let node ← newLocal ⟨c, .inst, nodeTy, myLevel, line⟩ true (uniq (oss.flatten ++ inst.filterMap (·.node)))
    let state ← newLocal ⟨c, .state, .unit, myLevel, line⟩ true [node]
    let uid ← freshUid
    -- R-Home: Δ_inst fixes the instance's region (S6 R5).
    withRegion p h inst sr node uid line
    noteInstance p uid iface.within
    -- Whether its clauses may reach a scheduling point here: their own effects at the site
    -- before its body is known (`site_precheck` at `before`, `instance_sig`, `sig_why`).
    let pre := facts.own.filterMap id |>.map (preSiteEff inst myLevel)
    let info : CapInfo :=
      { sig := { sig with sched := pre.any (·.sched) }, level := myLevel, uid := uid,
        node := some node, state := some state, results := some facts.results,
        reach := instReach inst,
        why := some { (← sigWhy h inst) with sched := uniq (pre.flatMap (·.schedWhy)) },
        -- What a clause run on its perform site aborts with through what the instance was given
        -- starts wherever its op runs (R-Conform clause 3).
        escapes := instEscapes h facts inst myLevel, withHeld := true }
    pushScope [(c, .cap info)]
    modifyCtx fun cx => { cx with level := cx.level + 1, withs := myLevel :: cx.withs }
    -- The abort paths stopped at `with`s before this one do not cross it (`earlier_unwinding`).
    let earlier := (← get).crossing
    modify fun s => { s with crossing := [] }
    let bi ← chkBlock n body
    modifyCtx fun cx => { cx with level := cx.level - 1, withs := cx.withs.drop 1 }
    -- The `with` is left normally or by an abort to it: past it, either path may have run.
    let ab := (← get).aborted
    if let some fa := ab.lookup myLevel then
      modify fun s => { s with aborted := ab.filter (·.1 != myLevel) }
      let j ← mergePaths (← getFlow) fa line
      modifyFlow fun _ => j
    let handled := bi.eff.withoutLevel myLevel
    -- The `with`'s value: the body's, which must be the answer type the clauses fix, or satisfy
    -- the answer bound they assume; their resume envelope bounds what the body does past it.
    let withTy ← answerCheck hi hn bi.ty line
    resumeCheck hi hn handled myLevel line
    cancelCheck h bi.eff uid myLevel withTy line
    -- What the clauses and `finally` do here: their facts, with the handled body for what
    -- `resume` runs and this `with`'s type for the answer.
    let hty := match hi.answer with
      | .fixed t => t
      | .open_ _ => withTy
    let site : WithSite := { inst, own := info, level := myLevel, body := handled,
                             answer := ← answerLacks hty }
    let got := inst ++ [info]
    let esc := { siteEff site facts.esc with loans := ← siteLoans facts.esc.loans got line }
    let mut fin? : Option (Eff × Nat) := none
    if let (some fe, some _) := (facts.fin, h.finBody) then
      fin? := some ({ siteEff site fe with loans := ← siteLoans fe.loans got line }, h.finLine)
    if h.finBody.isSome || runsAtExit h then
      -- `finally` reads the handler's fields, and so does a clause's code after a `resume` or
      -- `cancel` that is not its tail: what they borrow must still be owned.
      capUse info line
    discard popScope
    let (fin, finLine) := fin?.getD ({}, line)
    -- `finally` runs at the `with` site with the `with`'s value held: the body's, or a clause's
    -- at the answer type when the body is `!` (decision 129).
    let mark := (← getCtx).pending.length
    hold withTy bi.origins line
    -- Code of the instance runs at the exit when it has any (`finally`, a clause's code after its
    -- `resume`, its fields' glue), writing through the `&mut`s its state holds; what the value
    -- holds is read back once it ran (`run_finally`, R-Loan clause 15).
    exitEnds p (h.finBody.isSome || runsAtExit h || fts.any fun t => !(glueRowC p t).isEmpty) node line
    entryEnds p fin (pure []) line
    let loans ← entryCheck fin [] line
    pointCheck (chkBlock n) fin "finally" line
    let heldOs ← heldAfter p mark bi.origins
    release mark
    -- ω_esc: clause edges through outer capabilities propagate past the `with`.
    let escA := { esc with aborts := esc.aborts.filter (·.1 < myLevel) }
    pointCheck (chkBlock n) escA "clause edges" line
    let esc' := { escA with susp := escA.susp.filter (·.1 < myLevel) }
    -- An abort crossing the `with` runs `finally` as cleanup, which cannot unwind (R-OnAbort).
    if h.finBody.isSome && !fin.aborts.isEmpty then
      if !handled.aborts.isEmpty || !esc'.aborts.isEmpty then
        let crossing := uniq (handled.abortsWhy (fun _ => true) ++ esc'.abortsWhy fun _ => true)
        errBlamed "R-OnAbort" ((fin.edgeSite ONLY_A).getD finLine) s!"`finally` of `{hn}` aborts"
          [fin.abortsWhy fun _ => true, crossing]
    -- Each abort crossing the `with` runs `finally` on its own path (`leave_with`).
    let used := if runsAtUnwind h then some info else none
    crossFinally (chkBlock n) fin used myLevel earlier line
    -- `finally` runs as cleanup on a crossing abort: what it suspends on, a `cancel` re-enters.
    let eff := (((handled.join aeff).joinHere fin).join { loans := loans, cleanupOn := if !handled.aborts.isEmpty || !esc'.aborts.isEmpty then fin.suspOn else [] }).joinHere esc'
    -- Under a quiet answer bound a clause may destroy the body's value at `R`, where the body
    -- enters the instance: the glue that runs, with no capability, is this `with`'s, and its
    -- divergence this code's (decision 2581, `glue_reach`).
    let quiet := match hi.answer with
      | .open_ k => k.quiet
      | .fixed _ => false
    let held := match bi.ty with
      | .struct s => glueRow p (.struct s)
      | .enum e => glueRow p (.enum e)
      | _ => []
    let mut glueDiv := false
    if quiet && bi.eff.enters.contains uid then
      for g in held do glueDiv := glueDiv || (← diverges ("drop:" ++ g.name))
      -- This unit's type parameter the body's type is is destroyed there (R-TypeBound clause 9).
      noteParam p bi.ty
    let eff := if glueDiv then eff.join { diverge := true, whyDiv := [.fixed] } else eff
    let mut os := heldOs
    if facts.returned.deps then os := uniq (os ++ (← origins node))
    -- Or an op result of a Δ_inst capability: a borrow of its state, or of one it reaches.
    if facts.returned.inst then os := uniq (os ++ (← statesOf (inst.flatMap (·.entered))))
    setOwned node false
    setOwned state false
    -- The `with`'s scope end (`scope_end_escape`): its value, and each local that outlives it,
    -- reported at the store that made it borrow the instance or its state, and so each `&mut`
    -- parameter's referent (`referentEnd`).
    if os.contains node || os.contains state then err "R-Escape" line
    for id in ← inScope do
      let ho ← origins id
      if let some x := ([node, state].filter ho.contains).head? then
        err "R-Escape" (((← getFlow).storeSite id x).getD line)
    withRegionEnd p sr withTy line
    let _ ← referentEnd (← getCtx).muts (← getFlow) [node, state] [node, state] line
    return { ty := withTy, eff := eff, origins := os }

/-- The clauses in their handler's body instance (`check_clauses`): their joined effect (ω_esc
before it is cut to outer capabilities; a non-tail clause that resumes a body takes its own effect
from `precheck`), and whether a value of one that reaches the `with` may borrow what the fields
borrow or Δ_inst's state. -/
def chkClauses : Nat → HandlerDecl → EffectDecl → List (String × CapInfo) → CTy → Eff →
    List (Option Eff) → M (Eff × Eff × List (Option Eff) × Bool × Bool)
  | 0, _, _, _, _, _, _ => return ({}, {}, [], false, false)
  | n + 1, h, ed, instCaps, withTy, resumeEff, effs => do
    let mut esc : Eff := {}
    let mut atWith : Eff := {}
    let mut clauses : List (Option Eff) := []
    let mut returnedDeps := false
    let mut returnedInst := false
    let mut i := 0
    for cl in h.clauses do
      let own := (effs[i]?).join
      i := i + 1
      let some op := ed.ops.find? (·.name == cl.op) | do
        clauses := clauses ++ [none]
        continue
      let r ← chkClause n h cl op instCaps withTy resumeEff own
      if !isTailLike cl.kind then
        returnedDeps := returnedDeps || r.result.deps
        returnedInst := returnedInst || r.result.inst
      returnedDeps := returnedDeps || r.handed.abort.deps
      returnedInst := returnedInst || r.handed.abort.inst
      esc := esc.join r.eff
      -- One that runs on its perform site and resumes no body aborts where its op runs.
      atWith := atWith.join
        (if isTailLike cl.kind && !writesResume cl.body then { r.eff with aborts := [] } else r.eff)
      clauses := clauses ++ [some r.eff]
    return (esc, atWith, clauses, returnedDeps, returnedInst)

/-- Clause `cl` of a handler whose own level is the current one (R-Clause, R-Conform). -/
def chkClause : Nat → HandlerDecl → Clause → OpDecl → List (String × CapInfo) → CTy → Eff →
    Option Eff → M ClauseRes
  | 0, _, _, _, _, _, _, _ => return {}
  | n + 1, h, cl, op, inst, withTy, resumeEff, own => do
    let saved ← saveUnit
    let base := saved.ctx.level + 1
    let st0 ← get
    let aborts0 := st0.abortTys.length
    let p := st0.prog
    enterHandlerLocal base ⟨h.shared, base, cl.kind, withTy, h.fields, h.mutFields⟩ inst none
      resumeEff
    -- Borrow parameters point into the perform site's frame, gone before a `raise` clause runs.
    let frame ← newLocal ⟨cl.op, .frame, .unit, OUTER, 0⟩ (cl.kind != .raise) []
    modifyCtx fun c => { c with frame := some frame }
    pushScope []
    -- `self`'s fields, received in `*self` (`receive_self`).
    receiveSelf p (h.fields.map fun f => CTy.of f.ty)
    if cl.params.length != op.params.length then err "W-Arity" cl.line
    -- Where an op parameter may write, each borrow parameter points at a referent of its own
    -- in the frame (`declare_param`, `clause_param_refs`), so what a store reaches tells the
    -- parameters apart (R-HandOut clause 4).
    let mutOp := usesMut p && op.params.any fun d => hasMutBorrow p (CTy.of d.ty)
    let mut params : List (Nat × Option Nat) := []
    for (prm, d) in cl.params.zip op.params do
      let t := CTy.of prm.ty
      expectTy t (CTy.of d.ty) cl.line
      -- An owner parameter owns the region its argument brings (`declare`, S6 R6c).
      let id ← declare prm.name (← brandOwner p prm.name t) cl.line
      let mut ref := none
      if carriesBorrow p t then
        if mutOp then
          let r ← newLocal ⟨prm.name, .referent, t, OUTER, 0⟩ (cl.kind != .raise) [frame]
          modifyFlow (·.setOrig id [r])
          clauseReceive p prm.name t frame (cl.kind != .raise) r
          ref := some r
        else modifyFlow (·.setOrig id [frame])
      params := params ++ [(id, ref)]
    if mutOp then
      let c ← getCtx
      let fl ← getFlow
      -- As a function's (`paramMuts`): the referent and every stand-in below it, storage the
      -- clause's exit judges (`out_referents`, decision 7148).
      let received (r : Nat) : List Nat :=
        r :: (fl.reach (fl.orig r)).filter fun x => (c.locals.getD x default).kind == .referent
      let muts := params.filterMap fun (id, r) =>
        if hasMutBorrow p (c.locals.getD id default).ty then some (id, r.toList.flatMap received)
        else none
      modifyCtx fun c' => { c' with clauseRefs := params.filterMap (·.2), muts := muts }
    if let some k := cl.cont then
      let t := if suspends cl.kind then CTy.cont (CTy.of op.ret) cl.kind else .err
      let id ← declare k t cl.line
      modifyFlow (·.setOwner id .ownCont)
    modify fun s => { s with handed := {} :: s.handed }
    let body ← chkBlock n cl.body
    let handed := ((← get).handed.head?).getD {}
    modify fun s => { s with handed := s.handed.drop 1 }
    let c ← getCtx
    let r ← reach body.origins
    let toWith := !isTailLike cl.kind
    -- R-HandOut clause 2: the value leaves for the perform site (a tail-like clause's, which may
    -- borrow the state and the frame) or the `with` (any other's), judged by every node it may
    -- reach, owned or not (`handed_value`).
    let fl ← getFlow
    if !fl.dead then
      resultLoans p r (tailLine cl.body)
      -- R-HandOut clause 8: no borrow of state some code may write leaves the clause, judged by
      -- type first and then by the places the value's loans name.
      let allow : OpRes := if toWith then {} else
        { state := !stateLendsWritten p h.fields h.mutFields (CTy.of op.ret) ||
            lendsUnwrittenOnly p c fl h.fields h.mutFields body.origins,
          frame := true }
      discard <| handedValue body.ty body.origins allow (tailLine cl.body)
    let flags : OpRes := ⟨c.selfState.any r.contains, c.selfDeps.any r.contains, r.contains frame,
      r.any c.instStates.contains, false⟩
    -- R-Store and R-HandOut where the clause leaves (`clause_escape`): what it stores through an
    -- `&mut` parameter lands in the perform site's storage, on its return and on each abort
    -- leaving it (`stored_through`); it may borrow another parameter only where the op declares
    -- that one `keep`, reported once per pair at the store.
    let mut stores : OpRes := {}
    if mutOp then
      let exits := ((← getFlow), [Cause.fixed]) ::
        ((← get).aborted.lookup OUTER).toList.map (·, held (← getCtx).exitWhy)
      let mut unkept : List (Nat × Nat) := []
      for (id, mine) in (← getCtx).muts do
        let _ ← storedThrough id mine exits cl.line
        for (st, _) in exits do
          let rr := st.reach mine
          let c ← getCtx
          stores := { stores with deps := stores.deps || c.selfDeps.any rr.contains,
                                  inst := stores.inst || rr.any c.instStates.contains }
          for ((q, x?), d) in params.zip op.params do
            let some x := x? | continue
            if q == id || !rr.contains x then continue
            if op.keeps.contains d.name then stores := { stores with args := true }
            else if !unkept.contains (id, q) then
              unkept := unkept ++ [(id, q)]
              err "R-HandOut" ((mine.findSome? (st.storeSite · x)).getD cl.line)
    capsThrough p
    noteWithin p cl.op (params.map (·.1))
    -- A clause at the `with`'s delimiter that resumes a body takes that body's edges, which are
    -- already the `with`'s: R-Conform reads its own, `precheck`'s. Its escapes (the result's
    -- `eff`) keep every A and S edge through Δ_inst its check takes besides.
    let eff := match own with
      | some o => if toWith && writesResume cl.body then o else body.eff
      | none => body.eff
    clauseExit p (params.map (·.1)) body.ty (tailLine cl.body)
    endScope
    if toWith then ownedOut body.ty body.owner cl.line
    match cl.kind with
    | .tail | .fallible => expectTy (CTy.of op.ret) body.ty cl.line
    | .terminal =>
      if !eff.aborts.isEmpty then
        errBlamed "R-Conform" ((eff.edgeSite ONLY_A).getD cl.line) "terminal: A edge"
          [eff.abortsWhy fun _ => true]
      else if !(body.ty == .never || body.ty == .err) then errMsg "R-Conform" cl.line "terminal: returns"
      if eff.diverge then
        errBlamed "R-Conform" (eff.divSite.getD cl.line) "terminal: diverges" [eff.divWhy]
    | _ => expectTy withTy body.ty cl.line
    let es := eff.edges
    let es : Edges := { es with a := es.a && cl.kind != .terminal }
    let allowed := kindEdges cl.kind
    if !es.subset allowed then
      let extra : Edges := ⟨es.a && !allowed.a, es.s && !allowed.s⟩
      errBlamed "R-Conform" ((eff.edgeSite extra).getD cl.line) "edges escape" [eff.edgesWhy extra]
    -- none mentioning the error type, which `clauseWithTy` would take as concrete (decision 3750)
    let abortTy := ((← get).abortTys.drop aborts0).find? fun t => !(t == .never || t.hasErr)
    modify fun s => { s with abortTys := s.abortTys.take aborts0 }
    restoreUnit saved
    return { eff := if toWith && writesResume cl.body && own.isSome then
               eff.join (body.eff.edgesTo fun l => decide (0 ≤ l)) else eff,
             result := flags, stores, handed := handed, ty := body.ty, abortTy := abortTy }

/-- `finally`, a `tail` context under Δ_inst and its own capability, owning `self`'s fields.
Returns its effect past its own capability and what its `resume` values of other
continuations borrow. -/
def chkFinally : Nat → HandlerDecl → Expr → CapInfo → List (String × CapInfo) → CTy → Eff →
    M (Eff × OpRes)
  | 0, _, _, _, _, _, _ => return ({}, {})
  | n + 1, h, fb, info, inst, withTy, resumeEff => do
    let p ← prog
    let saved ← saveUnit
    let lvl := saved.ctx.level + 1
    enterHandlerLocal lvl ⟨h.shared, BELOW_OUTER, .tail, withTy, h.fields, h.mutFields⟩ inst
      (h.finallyCap.map (·, info)) resumeEff
    modifyCtx fun c => { c with ownCap := some info.uid, resumeTy := some withTy,
                                reentry := h.clauses.flatMap fun cl => selfFieldsOf cl.body,
                                ownWrites := h.fields.any fun f => h.mutFields.contains f.name }
    let mut fs := []
    for fp in h.fields do
      let t := CTy.of fp.ty
      if !isCopy p t then
        let id ← newLocal ⟨fp.name, .selfField, t, lvl, h.line⟩ true []
        fs := fs ++ [(fp.name, id)]
    modifyCtx fun c => { c with selfFields := some fs }
    -- `self`'s fields, received in `*self`, the fields it owns holding it (`receive_self`).
    receiveSelf p (h.fields.map fun f => CTy.of f.ty)
    modify fun s => { s with handed := {} :: s.handed }
    let body ← chkBlock n fb
    let handed := ((← get).handed.head?).getD {}
    modify fun s => { s with handed := s.handed.drop 1 }
    -- Nothing receives the value of `finally`, and nothing runs after it.
    let dropped := [answerCause body.ty .answerForget]
    if isLinear p body.ty then errBlamed "R-Linear" h.finLine "`finally` value" dropped
    else if mustDestroy p body.ty then errBlamed "W-ExplicitDrop" h.finLine "`finally` value" dropped
    -- An owner it is or holds is released where `finally` ends (S6 R5).
    finRelease p body.ty body.origins (tailLine fb)
    noteWithin p "" []
    if !(← getFlow).dead then
      for (_, id) in fs do
        let l ← local_ id
        if (← owned id) && (← owes l) then
          err (if isLinear p l.ty then "R-Linear" else "W-ExplicitDrop") h.finLine
    -- The delimiter is gone: an A or S edge to the own capability has no target.
    let my := info.level
    if body.eff.aborts.any (·.1 == my) || body.eff.susp.any (·.1 == my) then
      err "R-Conform" ((body.eff.levelSite my).getD h.finLine)
    restoreUnit saved
    return (body.eff.withoutLevel my, handed.other)

/-- The types of the places a value of `t` holds as its own storage, `t` included, through
fields, payloads and owning pointers, through a `Ref`'s or a `Gen`'s target, and through `&mut`s,
whose reborrows borrow the state holding them (K4), never behind a shared borrow
(`state_places`); `none` when one may be of any type (a type parameter, an answer, an error). -/
def statePlaces (p : Program) (t : CTy) : Option (List CTy) :=
  go (p.structs.length + p.enums.length) t
where
  go : Nat → CTy → Option (List CTy)
  | k, .box u => (go k u).map (.box u :: ·)
  | k, .rbox r u => (go k u).map (.rbox r u :: ·)
  | k, .refMut u => (go k u).map (.refMut u :: ·)
  | k, .rref r u => (go k u).map (.rref r u :: ·)
  | k, .gen r u => (go k u).map (.gen r u :: ·)
  | _, .err | _, .answer _ | _, .param _ => none
  | k + 1, .enum n =>
    let ts := ((enumDecl p n).map fun e => e.variants.flatMap (·.payload)).getD []
    (ts.mapM fun t => go k (CTy.of t)).map (.enum n :: ·.flatten)
  | k + 1, .struct n | k + 1, .hstruct n _ =>
    let ts := ((structDecl p n).map fun s => s.fields.map (·.ty)).getD []
    (ts.mapM fun t => go k (CTy.of t)).map (.struct n :: ·.flatten)
  | _, t => some [t]

/-- The type constructor `same_shape` compares (`std::mem::discriminant` of weir's `Ty`): a
struct and an enum are both `Named`, `&` and `&mut` both `Borrow`. -/
def shapeTag : CTy → Nat
  | .unit => 0 | .int => 1 | .bool => 2 | .str => 3 | .never => 4 | .err => 5 | .fresh => 6
  | .struct _ | .enum _ => 7 | .ref _ | .refMut _ => 8 | .cont .. => 9 | .queue .. => 10
  | .answer _ => 11 | .param _ => 12 | .box _ | .rbox .. => 13 | .owner _ | .tracked .. | .pool .. => 14
  | .rref .. => 15 | .gen .. => 16 | .nil | .cons .. => 17 | .hstruct .. | .henum .. => 7
  | .mem _ => 18 | .layout => 7

/-- Whether a borrow of type `&t` may point at a place of type `q` (`same_shape`): the same
type constructor, a struct or enum by name, any type for an answer type. -/
def sameShape (t q : CTy) : Bool :=
  match t, q with
  | .err, _ | .answer _, _ | _, .err | _, .answer _ => true
  | .struct a, .struct b | .enum a, .enum b | .struct a, .enum b | .enum a, .struct b => a == b
  | _, _ => shapeTag t == shapeTag q

/-- `stateLends` over the fields `fields` (`fields_lend`): some borrow a value of `ret` may hold
points at a type one of `fields` holds as a place of the state. -/
def fieldsLend (p : Program) (fields : List Param) (ret : CTy) : Bool :=
  match borrowTargets p ret with
  | none => !fields.isEmpty
  | some targets =>
    match fields.mapM fun f => statePlaces p (CTy.of f.ty) with
    | none => !targets.isEmpty
    | some places => targets.any fun t => places.flatten.any (sameShape t)

/-- Whether a value of `ret` may borrow `h`'s state (`state_lends`): some borrow it may hold
points at a type some field holds as a place of the state. -/
def stateLends (p : Program) (h : HandlerDecl) (ret : CTy) : Bool :=
  fieldsLend p h.fields ret

/-- Whether handler field `f` is unwritten (R-HandOut clause 8): not declared `mut` (in
`mutFields`) and plain without `&mut` (`plainWithoutMut`: no handle's target, raw storage or `&mut`
part; `Mutex`, `Atomic` and `Arc` types leave Kernel W at the export). No clause or `finally`
writes what it reaches while the `with` body runs. -/
def unwrittenField (p : Program) (mutFields : List String) (f : Param) : Bool :=
  !mutFields.contains f.name && plainWithoutMut p (CTy.of f.ty)

/-- Whether a value of `ret` may borrow state some code may write while it lives
(`state_lends_written`, R-HandOut clause 8): a place of a field not unwritten (`unwrittenField`). -/
def stateLendsWritten (p : Program) (fields : List Param) (mutFields : List String) (ret : CTy) :
    Bool :=
  fieldsLend p (fields.filter fun f => !unwrittenField p mutFields f) ret

/-- R-HandOut clause 8 by place (`lends_unwritten_only`): a value holding `os` leaves its clause
borrowing the state only if every loan of the state it reaches, and every loan such a loan refines
(`Loan.via`, a dead generation read as its loan), names as its first step an unwritten field
(`unwrittenField`), and it reaches one. A state reached through no loan, or through a loan whose place
starts elsewhere (a box's `*`, a payload's `V.j`, an unknown `..`, none of which names a field),
keeps it. Weir pops a stack; the answer does not depend on the order. Each pop is of `f.reach os`
or of the `via` of a distinct loan visited, so the fuel never runs out; were it to, the value is
refused. -/
def lendsUnwrittenOnly (p : Program) (c : Ctx) (f : Flow) (fields : List Param)
    (mutFields : List String) (os : List Nat) : Bool :=
  match c.selfState with
  | none => true
  | some s =>
    let todo := f.reach os
    go s (todo.length + (c.loans.map (·.2.via.length)).sum + 1) todo [] false
where
  exempt (fld : String) : Bool :=
    fields.any fun prm => prm.name == fld && unwrittenField p mutFields prm
  go (s : Nat) : Nat → List Nat → List Nat → Bool → Bool
  | _, [], _, named => named
  | 0, _ :: _, _, _ => false
  | k + 1, o :: todo, seen, named =>
    let o := (c.endedLoan o).getD o
    if seen.contains o then go s k todo seen named
    else match c.loans.lookup o with
      | none => go s k todo (o :: seen) named
      | some l =>
        let todo := l.via ++ todo
        if !l.base.contains s then go s k todo (o :: seen) named
        else match l.path.head? with
          | some fld => if exempt fld then go s k todo (o :: seen) true else false
          | none => false

/-- What `op`'s result may borrow of an instance of `h` with Δ_inst `inst`, read from
declarations alone (`declared_result`, R-Escape clause 15, decision 647). No fragment type holds
an instance (`Carry::owned`), so what the instance depends on is lent only by Δ_inst or held
by a field. -/
def declaredResult (p : Program) (h : HandlerDecl) (op : OpDecl) (inst : List (String × CapInfo)) :
    OpRes :=
  let r := declaredOpResult p op
  let lends := inst.any fun (_, c) => capLends p c
  -- An owner backed by a Δ_inst `Alloc` is a value the clause builds (R-Owner clause 5).
  let builds := usesMut p && !inst.isEmpty && holdsInstance p (CTy.of op.ret)
  { r with state := r.state && stateLends p h (CTy.of op.ret),
           deps := r.deps && (lends || builds || h.fields.any fun f => carriesBorrow p (CTy.of f.ty)),
           inst := r.inst && lends }

/-- The clauses checked silently in the body instance before the rest (`clause_precheck`): what
each op's result may borrow of the instance, read from its declaration (`declaredResult`), each
clause's own effect, and the lines of the clauses that hand out more than that (R-Escape
clause 15). -/
def precheck : Nat → HandlerDecl → List (String × CapInfo) → CapSig →
    M (List (String × OpRes) × List (Option Eff) × List Nat)
  | 0, _, _, _ => return ([], [], [])
  | n + 1, h, inst, sig => do
    let p ← prog
    let mut muted : List (Option ClauseRes) := []
    let mut other : OpRes := {}
    for cl in h.clauses do
      match opDecl p h.effect cl.op with
      | none => muted := muted ++ [none]
      | some op =>
        let c ← withMute (chkClause n h cl op inst .err {} none)
        other := other.join c.handed.other
        muted := muted ++ [some c]
    let resumesBorrow := h.clauses.any fun cl =>
      suspends cl.kind && (opDecl p h.effect cl.op).any fun o => carriesBorrow p (CTy.of o.ret)
    if let some fb := h.finBody then
      if resumesBorrow && writesResume fb then
        let info : CapInfo := { sig := sig, level := (← getCtx).level, uid := noUid, node := none,
                                state := none, results := none, reach := [] }
        let (_, r) ← withMute (chkFinally n h fb info inst .err {})
        other := other.join r
    let mut results : List (String × OpRes) := []
    let mut excess : List Nat := []
    for (cl, c?) in h.clauses.zip muted do
      let some c := c? | continue
      let some op := opDecl p h.effect cl.op | continue
      let retBorrows := carriesBorrow p (CTy.of op.ret)
      if !retBorrows && !(usesMut p && op.params.any fun q => hasMutBorrow p (CTy.of q.ty)) then
        continue
      let declared := declaredResult p h op inst
      let v : OpRes := match cl.kind with
        | .tail | .fallible => c.stores.join c.result
        | .linear | .once => if retBorrows then (c.stores.join c.handed.own).join other else c.stores
        | _ => c.stores
      -- A borrow of the state reaches what the fields borrow through it.
      let v := if v.state then { v with deps := false } else v
      if !v.within declared then excess := excess ++ [cl.line]
      if (results.lookup cl.op).isNone then results := results ++ [(cl.op, declared)]
    return (results, muted.map (·.map (·.eff)), excess)

/-- The answer type the clauses fix (`clause_with_ty`), checked silently with an abstract `R`:
the first clause value that reaches the `with` (a non-tail clause's result, a `fallible`
clause's `abort` value) or place `R` meets a concrete type, in clause order, then `finally`'s;
`none` when `R` stays abstract. A type mentioning a reported mistake, which matches every body,
or `R` itself is none it could be (`fixes_answer`). -/
def clauseWithTy : Nat → HandlerDecl → List (String × CapInfo) → CapInfo → M (Option CTy)
  | 0, _, _, _ => return none
  | n + 1, h, inst, info => do
    let p ← prog
    let r := CTy.answer ANSWER_TOP
    let saved := (← get).answerHint
    modify fun s => { s with mute := s.mute + 1, answerHint := some none }
    let concrete (t : CTy) : Bool :=
      !(t == .never || t == .err || t.isAnswer || t.hasErr || t.hasAnswer)
    let mut fixed : Option CTy := none
    for cl in h.clauses do
      let some op := opDecl p h.effect cl.op | continue
      let c ← chkClause n h cl op inst r {} none
      let ty := match cl.kind with
        | .tail | .terminal => none
        | .fallible => c.abortTy
        | _ => some c.ty
      let hint := (← get).answerHint.join
      fixed := (ty.filter concrete).orElse fun _ => hint
      if fixed.isSome then break
    if fixed.isNone then
      if let some fb := h.finBody then
        discard (chkFinally n h fb info inst r {})
        fixed := (← get).answerHint.join
    modify fun s => { s with mute := s.mute - 1, answerHint := saved }
    return fixed

end

/-! ## Instances -/

/-- Capability parameters (of a function, drop glue, or a handler's Δ_inst in its body
instance) are instances with a state, at `OUTER`: the scope binding them, and each one's uid and
state node. In a body instance their uids are the unit's (`St.unit`). One declared
`Alloc[r]`/`Free[r]` serves `r` (`CapInfo.region`, R-Owner clause 4). -/
def bindCaps (cps : List CapParam) (sigs : List CapSig) :
    M (List (String × Binding) × List (Nat × Nat)) := do
  let mut scope0 := []
  let mut capNodes : List (Nat × Nat) := []
  for (cp, sig) in cps.zip sigs do
    let uid ← freshUid
    let nd ← newLocal ⟨cp.name, .inst, .unit, OUTER, 0⟩ true []
    let st ← newLocal ⟨cp.name, .state, .unit, OUTER, 0⟩ true [nd]
    let ci : CapInfo :=
      { sig := sig, level := OUTER, uid := uid, node := some nd, state := some st,
        results := none, reach := [], region := cp.region }
    scope0 := scope0 ++ [(cp.name, Binding.cap ci)]
    capNodes := capNodes ++ [(uid, st)]
  modify fun s => { s with unit := s.unit.map fun (_, iface) => (capNodes.map (·.1), iface) }
  return (scope0, capNodes)

/-- Loans between capability parameters (`export_loans`), by parameter index. -/
def exportLoans (eff : Eff) (capNodes : List (Nat × Nat)) : List (Nat × Nat × Bool) :=
  let uids := capNodes.map (·.1)
  uniq <| eff.loans.filterMap fun (a, b, excl) =>
    match uids.idxOf? a, uids.idxOf? b with
    | some i, some j => some (i, j, excl)
    | _, _ => none

/-- What the pointee of borrow parameter `x` (type `t`, referent `r`) holds has a referent of its
own when it carries a borrow other than through a type parameter (`declare_param`,
`borrows_concretely`). -/
def pointeeReferent (x : String) (t : CTy) (line r : Nat) : M Unit := do
  let p ← prog
  let some u := (match t with
    | .ref u | .refMut u => some u
    | _ => none) | return
  if !borrowsConcretely p u then return
  let b ← newLocal ⟨"*" ++ x, .referent, heldBorrow p u, (← getCtx).level, line⟩ true []
  modifyFlow (·.setOrig r [b])

/-- What borrow-carrying parameter `x` (of type `t`, referent `r`, declared at `line`) receives
below its referent (`receive` with `Home::Caller`): a stand-in per borrow position at every depth
(`receiveBelow`). A program without `&mut` binds the referent's pointee alone
(`pointeeReferent`), the setup the proofs over the `&mut`-free fragments read. -/
def receiveParam (p : Program) (x : String) (t : CTy) (line r : Nat) : M Unit := do
  if !usesMut p then pointeeReferent x t line r else
  discard <| receiveBelow (.caller line) x r [t]

theorem receiveParam_free {p : Program} (h : usesMut p = false) (x t line r) :
    receiveParam p x t line r = pointeeReferent x t line r := by
  simp [receiveParam, h]

/-- The type parameters the unit destroys, sorted (`InstSummary::destroys`); none in a program
with no type parameter (`usesMut`). -/
def unitDestroys (p : Program) : M (List String) := do
  if !usesMut p then return []
  return sortStrings (← getCtx).destroyed

theorem unitDestroys_free {p : Program} (h : usesMut p = false) : unitDestroys p = pure [] := by
  simp [unitDestroys, h]

/-- Whether a parameter of type `t` records every store through it in its own stand-ins
(`checked_fn`'s `seen`): storage past a handle is not the parameter's own to record. A type
parameter's value is handed on whole, to code that stores nothing in it unseen: none of the
fragment's sees one (`handsBack`). The walk is `holder_positions`'; the fragment has no `Mutex`.
Running out of fuel answers no. -/
def recordsStores (p : Program) (t : CTy) : Bool :=
  go (t.size + ((declParts p).map tySize).sum + 1) [t] []
where
  go : Nat → List CTy → List String → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | k + 1, t :: rest, seen =>
    match t with
    | .rref .. | .gen .. => false
    | .ref u | .refMut u | .box u | .rbox _ u => go k (rest ++ [u]) seen
    | .struct n | .enum n | .hstruct n _ | .henum n _ =>
      if seen.contains n then go k rest seen
      else go k (rest ++ ((namedParts p n).getD []).map CTy.of) (n :: seen)
    | _ => go k rest seen



/-- The `&mut` parameters among `params` (local, declaration), each with its referents: every
stand-in of what it received (`out_referents`). -/
def paramMuts (p : Program) (fl : Flow) (params : List (Nat × Param)) : List (Nat × List Nat) :=
  params.filterMap fun (id, prm) =>
    let t := CTy.of prm.ty
    if carriesBorrow p t && hasMutBorrow p t then
      some (id, fl.reach (fl.orig id))
    else none

/-- The `Ty::Borrow(Mut)` parameters among `params` (local, declaration), by index, with what
each may be written behind it at entry (`param_foot`). -/
def paramFoots (p : Program) (c : Ctx) (fl : Flow) (params : List (Nat × Param)) : List ParamFoot :=
  params.zipIdx.filterMap fun ((id, prm), i) =>
    match CTy.of prm.ty with
    | .refMut _ =>
      let written := mutReach p c fl (fl.orig id)
      some { index := i, local_ := id, referents := written, written }
    | _ => none

/-- Of a function whose result a type parameter types, the parameters that `lend` (its locals
`params`), by index, each with a node for the borrow it is (`LKind.lent`), which its origins now
have: the result holds such a borrow where it reaches the node (`Summary.returned`). A program
without `&mut` stores no borrow. -/
def markLent (p : Program) (f : FnDecl) (params : List Nat) : M (List (Nat × Nat)) := do
  if !usesMut p then return []
  let ret := CTy.of f.ret
  if !carriesBorrow p ret || borrowsConcretely p ret then return []
  let mut lent := []
  for ((prm, id), j) in (f.params.zip params).zipIdx do
    if lends p (CTy.of prm.ty) then
      let n ← newLocal ⟨prm.name, .lent, .unit, (← getCtx).level, f.line⟩ true []
      addOrigin id n
      lent := lent ++ [(j, n)]
  return lent

theorem markLent_free {p : Program} (h : usesMut p = false) (f params) :
    markLent p f params = pure [] := by
  simp [markLent, h]

/-- A function instance: capability parameters are instances with a state; a parameter that
can hold a borrow has a referent node standing for the caller's storage. -/
def chkFnInst (fuel : Nat) (f : FnDecl) (sigs : List CapSig) : M Summary := do
  modify fun s => { s with ctx := {}, flow := {}, aborted := [], handed := [] }
  let p ← prog
  let (scope0, capNodes) ← bindCaps f.caps sigs
  pushScope scope0
  pushScope []
  let mut params := []
  for prm in f.params do
    let t := paramTy p f prm
    let id ← declare prm.name t f.line
    if carriesBorrow p t then
      let r ← newLocal ⟨prm.name, .referent, t, 0, f.line⟩ true []
      modifyFlow (·.setOrig id [r])
      receiveParam p prm.name t f.line r
    params := params ++ [id]
  let fl ← getFlow
  modifyCtx fun c => { c with referents := fl.reach (params.flatMap fl.orig) }
  -- The body block's end leaves what the `&mut` parameters hold to the exit check, which sees
  -- the paths aborting out of the function too (`out_params`, `abort_why`).
  let muts := paramMuts p fl (params.zip f.params)
  if !muts.isEmpty then
    modifyCtx fun c => { c with muts := muts, bodyLets := blockLets f.body }
  -- What the body writes through each `&mut` parameter (R-Footprint, `param_foots`).
  let foots := paramFoots p (← getCtx) fl (params.zip f.params)
  if !foots.isEmpty then modifyCtx fun c => { c with foots := foots }
  let lent ← markLent p f params
  let body ← chkBlock fuel f.body
  let res ← reach body.origins
  -- Nor may the result hold a loan a write ended after it was made (R-Loan, `result_loans`).
  resultLoans p res (tailLine f.body)
  -- A store through an `&mut` parameter lands in the caller's storage (R-Store, R-Loan), on the
  -- normal exit and on each abort path leaving the function.
  let exits := ((← getFlow), [Cause.fixed]) ::
    ((← get).aborted.lookup OUTER).toList.map (·, held (← getCtx).exitWhy)
  let returned := (lent.filter (res.contains ·.2)).map (·.1)
  let mut handed := res
  let mut gains := []
  for (id, own) in muts do
    let reached ← storedThrough id own exits f.line
    handed := handed ++ reached
    if let some i := params.idxOf? id then
      let t := ((f.params[i]?).map fun prm => CTy.of prm.ty).getD .err
      let plain := plainThroughShared p t
      let within := !(plain || recordsStores p t) ||
        storesWithin (← getCtx) id own (exits.map (·.1))
      let from_ := (List.range params.length).filter fun j =>
        let x := params.getD j 0
        if j == i then within else !plain || (x :: fl.reach (fl.orig x)).any reached.contains
      gains := gains ++ [(i, from_)]
  capsThrough p
  let borrows := (List.range capNodes.length).filter fun i =>
    (capNodes[i]?.map (·.2)).any handed.contains
  expectTy (sigTy p f f.ret) body.ty f.line
  -- R-ShapeStable at the result (`result_escape`), but for the shapes of what a borrow parameter
  -- reaches through its borrows, which each caller ties to its own (decision 5340).
  let c ← getCtx
  let fl ← getFlow
  let tied := (params.filter fun id => match (c.locals.getD id default).ty with
      | .ref _ | .refMut _ => true
      | _ => false).flatMap fun id => (fl.reach (fl.orig id)).filterMap (c.variants.lookup ·)
  shapeExit (sigTy p f f.ret) (res.filter (!tied.contains ·)) (tailLine f.body)
  if body.origins.any params.contains then err "R-Escape" (tailLine f.body)
  -- Nor may it name a region an owner parameter owns (S6 R6c), which is released here.
  ownerRegionEscape p params
    [(sigTy p f f.ret, if f.retLine == 0 then f.line else f.retLine), (body.ty, tailLine f.body)]
  paramRelease p params (tailLine f.body)
  endScope
  -- A shape change is a write: a footprint that records none says everything.
  let pf := (← getCtx).foots
  let writes := (pf.filter fun x => x.moves || x.foot != .none).map fun x =>
    (x.index, if x.foot == .none then Footprint.all else x.foot)
  let moves := (pf.filter (·.moves)).map (·.index)
  -- The type parameters it destroys bound its callers' type arguments (R-TypeBound clause 9).
  let destroys ← unitDestroys p
  return { borrowsCaps := borrows, loans := exportLoans body.eff capNodes, writes, moves, gains, returned,
           bounds := sigs.map Bound.exact, aborts := abortFacts body.eff (capNodes.map (·.1)),
           pauses := pauseOps body.eff (capNodes.map (·.1)),
           cleanupOn := body.eff.cleanupOn.filterMap (capNodes.map (·.1)).idxOf?, destroys,
           sched := paramFact body.eff.schedWhy (capNodes.map (·.1)) }

/-- Drop glue owns `self` (`own_self_fields`, `declare_self_state`, `declare_self_deps`): each
non-copy field is a pseudo-local, moved like a local (W-Move, R-Linear), and a borrow of a path of
`self` depends on its state and on what its fields borrow, received in `*self` (`receiveSelf`). A
fieldless struct's glue has no field paths, so it binds none of these nodes; nothing could reach
them but `&self`. A field's glue runs after the body, so only a linear one is owed there (`owes`,
R-With clause 12): the pseudo-local of another that holds no borrow says whether it is there and
no more, at a type that is neither copied nor owed (its reads are typed by the struct,
`placeTy`). -/
def ownGlueFields (s : StructDecl) : M Unit := do
  if s.fields.isEmpty then return
  let p ← prog
  let lvl := (← getCtx).level
  let mut fs := []
  for fd in s.fields do
    let t := CTy.of fd.ty
    if !isCopy p t then
      let slot := if isLinear p t || carriesBorrow p t then t else .nil
      fs := fs ++ [(fd.name, ← newLocal ⟨fd.name, .selfField, slot, lvl, fd.line⟩ true [])]
  let st ← newLocal ⟨"self", .selfState, .struct "self", OUTER, 0⟩ true []
  let d ← newLocal ⟨"self", .referent, .unit, OUTER, 0⟩ true []
  modifyCtx fun c => { c with selfFields := some fs, selfState := some st, selfDeps := some d }
  receiveSelf p (s.fields.map fun fd => CTy.of fd.ty)

/-- Linear fields of `self` still owned where drop glue ends normally (`unconsumed_fields`,
R-Linear), reported at the glue's block. -/
def glueUnconsumed (s : StructDecl) : M Unit := do
  if (← getFlow).dead then return
  let p ← prog
  for (_, id) in (← getCtx).selfFields.getD [] do
    if (← owned id) && isLinear p (← local_ id).ty then err "R-Linear" s.dropLine

/-- Drop glue under capability signatures `sigs` (`check_drop_body`): a `Unit` body that cannot
abort (R-DropRow) and consumes every linear field it owns (R-Linear); its summary holds the loans
between its capability parameters (R-Loan). -/
def chkDropInst (fuel : Nat) (s : StructDecl) (body : Expr) (sigs : List CapSig) : M Summary := do
  modify fun st => { st with ctx := {}, flow := {}, aborted := [], handed := [] }
  let (scope0, capNodes) ← bindCaps s.dropCaps sigs
  modifyCtx fun c => { c with selfTy := some (.struct s.name), selfFields := some [] }
  ownGlueFields s
  pushScope scope0
  pushScope []
  let b ← chkBlock fuel body
  expectTy .unit b.ty s.line
  if !b.eff.aborts.isEmpty then
    errBlamed "R-DropRow" ((b.eff.edgeSite ONLY_A).getD s.line) "glue aborts" [b.eff.abortsWhy fun _ => true]
  glueUnconsumed s
  endScope
  return { loans := exportLoans b.eff capNodes, pauses := pauseOps b.eff (capNodes.map (·.1)),
           sched := paramFact b.eff.schedWhy (capNodes.map (·.1)) }

/-- A handler's body instance (`check_handler_body`): its clauses and `finally` checked once,
under `hb`: Δ_inst as capability parameters, each at the level of its index as if installed by
its own `with` around this one, so every edge names the parameter it goes to; the instance's
own capability at the next level; the answer type a clause fixes or else `R` of `hb`'s kinds;
and `resume` taking `hb`'s envelope through `OUTER` besides the clauses' own outer edges. What a
`with` learns of them is the facts it publishes (`WithFacts`, decision 334). -/
def chkHandlerBody (fuel : Nat) (h : HandlerDecl) (hb : UnitBounds) : M Summary := do
  modify fun s => { s with ctx := {}, flow := {}, aborted := [], handed := [] }
  let p ← prog
  let mut hi : HandlerIface := ⟨.open_ hb.answer, hb.resume, {}⟩
  let some ed := effectDecl p h.effect | return { bounds := hb.caps, handler := some hi }
  let (scope0, _) ← bindCaps h.caps (hb.caps.map (·.sig))
  let scope0 := scope0.zipIdx.map fun ((n, b), i) => match b with
    | .cap c => (n, Binding.cap { c with level := i })
    | b => (n, b)
  pushScope scope0
  modifyCtx fun c => { c with level := h.caps.length }
  let instCaps : List (String × CapInfo) := scope0.filterMap fun (n, b) =>
    match b with
    | .cap c => some (n, c)
    | _ => none
  let inst := instCaps.map (·.2)
  let myLevel := (← getCtx).level
  let sig ← handlerSig h ed inst
  let (results, effs, excess) ← precheck fuel h instCaps sig
  let node ← newLocal ⟨"self", .inst, .unit, myLevel, h.line⟩ true (inst.filterMap (·.node))
  let state ← newLocal ⟨"self", .state, .unit, myLevel, h.line⟩ true [node]
  let uid ← freshUid
  -- Its clauses may run Δ_inst's, whose op results it may hand out (R-Loan clause 3). Whether
  -- they may reach a scheduling point is what their precheck says (`instance_sig`, `sig_why`).
  let own := effs.filterMap id
  let info : CapInfo :=
    { sig := { sig with sched := own.any (·.sched) }, level := myLevel, uid := uid,
      node := some node, state := some state, results := some results, reach := instReach inst,
      why := some { (← sigWhy h inst) with sched := uniq (own.flatMap (·.schedWhy)) } }
  -- A `resume` takes the envelope's edges through capabilities outside the `with`: each is a
  -- fact of the envelope, which inference narrows (R-Bound).
  let env := hb.resume.edges
  let only (a s : Bool) : Fact := [.iface (.resumeWithout ⟨a, s⟩)]
  let mut resumeEff : Eff := { aborts := if env.a then [(OUTER, none)] else [],
                               whyA := if env.a then [(OUTER, only true false)] else [],
                               susp := if env.s then [(OUTER, none)] else [],
                               whyS := if env.s then [(OUTER, only false true)] else [],
                               diverge := hb.resume.diverges,
                               whyDiv := if hb.resume.diverges then [.iface .resumeTerminates] else [],
                               sched := env.s, whySched := if env.s then only false true else [] }
  for e in effs.filterMap id do
    resumeEff := resumeEff.join (e.edgesTo (· < myLevel))
  if let some t ← clauseWithTy fuel h instCaps info then hi := { hi with answer := .fixed t }
  let withTy := hi.answer.ty
  let mut fin? : Option (Eff × Nat) := none
  match h.finBody with
  | some fb =>
    let (fe, _) ← chkFinally fuel h fb info instCaps withTy resumeEff
    fin? := some (fe, h.finLine)
  | none =>
    if h.fields.any (fun fp => isLinear p (CTy.of fp.ty)) then err "R-Linear" h.line
    if h.fields.any (fun fp => let t := CTy.of fp.ty; !isLinear p t && mustDestroy p t) then
      err "W-ExplicitDrop" h.line
  let (esc, atWith, clauseEffs, returnedDeps, returnedInst) ←
    chkClauses fuel h ed instCaps withTy resumeEff effs
  let facts : WithFacts := { own := effs, results, esc := atWith, clauses := clauseEffs,
                             fin := fin?.map (·.1),
                             returned := { deps := returnedDeps, inst := returnedInst } }
  hi := { hi with facts := exportFacts facts (inst.map (·.uid)) uid }
  -- An abort a clause takes across the `with` runs `finally` as cleanup (R-OnAbort); one the
  -- body takes is each `with`'s to check.
  if let some (fe, finLine) := fin? then
    if !fe.aborts.isEmpty && esc.aborts.any (·.1 < myLevel) then
      errBlamed "R-OnAbort" ((fe.edgeSite ONLY_A).getD finLine) s!"`finally` of `{h.name}` aborts"
        [fe.abortsWhy fun _ => true, esc.abortsWhy (· < myLevel)]
  return { bounds := hb.caps, handler := some hi, excess, within := ← takeWithin p }

/-- R-SharedState: a plain write in `h`'s clauses or `finally` to a field `h` does not declare
`mut` (`undeclared_writes`). `self` written whole is W-Type, an unknown field W-Name, where the
place is checked. -/
def undeclaredWrites (h : HandlerDecl) : M Unit := do
  for (line, f) in (h.clauses.map (·.body) ++ h.finBody.toList).flatMap plainWrites do
    let some f := f | continue
    if h.fields.any (·.name == f) && !h.mutFields.contains f then err "R-SharedState" line

/-- R-SharedState clause 8 at the borrows `h`'s clauses take (`cellSites`; weir's `cell_borrow`
at `&p`, `&mut p`, `match &p` and `match &mut p`): in a `shared` handler, a borrow of storage in a
`mut` field (`cellField`). Weir judges each where it checks the clause, from the clause's fields
alone, so the model reads them off each clause `chkClauses` checks (one for an op of the effect),
as `undeclaredWrites` does; `finally` is no clause. A built-in's borrow operand is judged in its
arm by the built-in's result (`cellOperands`). -/
def cellBorrows (h : HandlerDecl) : M Unit := do
  if !h.shared then return
  let p ← prog
  let some ed := effectDecl p h.effect | return
  -- The context `cellField` reads in a clause of `h`: its fields, no drop glue's `self`.
  let c : Ctx := { clause := some { shared := true, base := 0, kind := .tail, withTy := .unit,
                                    fields := h.fields, mutFields := h.mutFields } }
  for cl in h.clauses do
    if !ed.ops.any (·.name == cl.op) then continue
    for (line, q) in cellSites cl.body do
      if let some f := cellField p c q then
        errMsg "R-SharedState" line s!"this borrows `self.{f}`, a `mut` field of a `shared` receiver's state"

/-- The handlers the root supplies to `main`, by effect (src/prelude.rs `ROOT`, `root_sig`):
a `shared` receiver with portable state, with the root's clause rows. -/
def rootSig : String → Option CapSig
  | "Panic" => some (root "Panic" [("panic", .terminal)] ["Alloc", "Fatal", "Stderr"])
  | "Fatal" => some (root "Fatal" [("fatal", .terminal)] ["Alloc", "Stderr"])
  | "Process" => some (root "Process" [("abort", .terminal)] [])
  | "Throw" => some (root "Throw" [("throw", .raise)] [])
  | "Signal" => some (root "Signal" [("store", .tail)] [])
  | "Stderr" => some (root "Stderr" [("write", .tail)] ["Block"])
  | "Stdout" => some (root "Stdout" [("write", .tail)] ["Block"])
  | "Alloc" => some (root "Alloc" [("free", .tail), ("alloc", .tail), ("resize", .tail)] ["Block"])
  | "Free" => some (root "Free" [("free", .tail)] ["Block"])
  | _ => none
where
  root (effect : String) (kinds : List (String × Kind)) (row : List String) : CapSig :=
    { effect, kinds, shared := true, portable := true, row, forget := true, fixed := false }

/-- How many times one round may narrow a unit's bounds: each narrowing strictly lowers a
component of a finite chain, so far above any unit's height. -/
def maxNarrowings : Nat := 1000

/-- The constraints the current unit's diagnostics emit (`constraints`, core.md R-Bound
clauses 9, 10, 13). Each failure emits a component for every cause of its first fact whose causes are
all the unit's own components; a failure with no such fact is a body diagnostic and emits
nothing, whatever else is reported at its line. A diagnostic whose components `b` already meets
emits nothing (reported: a misattributed cause or a non-monotone analysis). A function of the
diagnostics alone: no rule consults whether a narrowing would remove its failure. -/
def constraints (b : UnitBounds) : M (List Need) := do
  let s ← get
  let some (uids, iface) := s.unit | return []
  let need : Cause → Option Need
    | .cap u n => (uids.idxOf? u).map (.cap · n)
    | .iface st => if iface then some (.iface st) else none
    | .fixed => none
  let mut out : List Need := []
  for d in s.diags do
    let firsts := d.blame.filterMap fun bl => bl.findSome? fun f =>
      (f.mapM need).filter (!·.isEmpty)
    let needs := uniq firsts.flatten
    if needs.isEmpty || needs.all b.satisfies then continue
    out := out ++ needs
  return out

/-- `infer`: R-Bound inference for the body instance being checked (core.md §3.7, *Solution*):
B₀ = `b`, then Bᵢ₊₁ = Bᵢ ⊓ ⋀C(Bᵢ), each Bᵢ checked from scratch (`body`) against the summaries
`known`, until the constraints narrow nothing. That check's bounds, summary and diagnostics
stand; the instances the earlier checks reached stay reached. `iface`: the unit has an answer
bound and a resume envelope. -/
def infer (iface : Bool) (body : UnitBounds → M Summary) : Nat → UnitBounds → M (UnitBounds × Summary)
  | fuel, b => do
    modify fun s => { s with unit := some ([], iface) }
    let sm ← body b
    let cs ← constraints b
    modify fun s => { s with unit := none }
    match fuel with
    | 0 => return (b, sm)
    | n + 1 =>
      if cs.all b.satisfies then return (b, sm)
      modify fun s => { s with diags := [] }
      infer iface body n (b.meet cs)

def chkInst (fuel : Nat) (u : Inst) (floor : List Need := []) : M Summary := do
  let p ← prog
  match u with
  | .body f =>
    -- `check_fn_unit`: `main` under the root's signatures; any other function under its
    -- bounds, which start from the declared ones; a `pub` one must declare what they narrow.
    match fnDecl p f with
    | none => return {}
    | some fd =>
      if f == "main" then chkFnInst fuel fd (fd.caps.filterMap (rootSig ·.effect))
      else if fd.caps.isEmpty then chkFnInst fuel fd []
      else
        let start := declaredBounds p fd
        let (b, s) ← infer false (fun b => chkFnInst fuel fd (b.caps.map (·.sig))) maxNarrowings
          (.start start floor)
        if fd.isPub then
          for ((cp, got), declared) in (fd.caps.zip b.caps).zip start do
            if got != declared && !haltInferred cp got declared then
              errMsg "R-Bound" cp.line s!"`{f}` is `pub`, and its body needs a narrower bound on `{cp.name}`"
        return { s with bounds := b.caps }
  | .handler hn =>
    -- `check_handler_unit`: the clauses and `finally` once, under bounds on Δ_inst, an answer
    -- bound and a resume envelope, which start admitting everything.
    match handlerDecl p hn with
    | none => return {}
    | some h =>
      let (b, s) ← infer true (chkHandlerBody fuel h) maxNarrowings (.start (startBounds p h.caps) floor)
      -- The handler's errors whatever the bounds: weir reports the excess in the body
      -- instance's last check, the same lines.
      for line in s.excess do err "R-HandOut" line
      undeclaredWrites h
      cellBorrows h
      let handler := s.handler.map fun hi =>
        { hi with answer := (match hi.answer with | .open_ _ => .open_ b.answer | a => a),
                  resume := b.resume }
      return { s with bounds := b.caps, handler, excess := [] }
  | .drop s =>
    -- `check_drop_unit`: glue with capabilities under bounds that start with no A edge; glue
    -- without, once.
    match structDecl p s with
    | none => return {}
    | some sd =>
      match sd.drop with
      | none => return {}
      | some body =>
        if sd.dropCaps.isEmpty then chkDropInst fuel sd body []
        else
          let (b, s) ← infer false (fun b => chkDropInst fuel sd body (b.caps.map (·.sig)))
            maxNarrowings (.start (startBounds p sd.dropCaps) floor)
          return { s with bounds := b.caps }


/-! ## Divergence (R-Conform's termination restriction) -/

mutual
/-- The code units an expression may run directly: functions it calls and handlers it installs
(what its `destroy`s run is the unit's, `glueRuns`). -/
def exprCalls (p : Program) : Expr → List String
  | .call _ f _ _ as => (if (fnDecl p f).isSome then ["fn:" ++ f] else []) ++ exprCallsList p as
  | .with_ _ _ h _ as b =>
    (if (handlerDecl p h).isSome then ["h:" ++ h] else []) ++ exprCallsList p as ++ exprCalls p b
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => exprCalls p e ++ exprCalls p b
  | .if_ _ c t e => exprCalls p c ++ exprCalls p t ++ exprCalls p e
  | .assign _ _ e | .abort _ e | .event _ e | .resume _ _ e => exprCalls p e
  | .perform _ _ _ as => exprCallsList p as
  | .variant _ _ _ as => exprCallsList p as
  | .fieldLit _ _ _ as => exprCallsList p as
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => exprCalls p x
  | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x => exprCalls p x
  | .genSet _ _ g v => exprCalls p g ++ exprCalls p v
  | .match_ _ _ x _ bs => exprCalls p x ++ exprCallsList p bs
  | _ => []
def exprCallsList (p : Program) : List Expr → List String
  | [] => []
  | e :: es => exprCalls p e ++ exprCallsList p es
end

/-- The struct and enum names in `t` (`ty_names`), through borrows, continuations and queues
(`Ty::args`). -/
def tyNames : Ty → List String
  | .struct n | .enum n => [n]
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t => tyNames t
  | _ => []

mutual
/-- The names an expression mentions, at any depth (`block_names`): callees, handlers, struct
literals, variants and patterns, `let` types, and the locals places start from (a name that is
no item's names none, `itemEdges`). Its `destroy`s are `exprDestroys`'. -/
def itemRefs : Expr → List String
  | .read _ q | .borrow _ q | .borrowMut _ q | .pop _ q | .dropEmpty _ q => (placeRoot q).toList
  | .assign _ q e => (placeRoot q).toList ++ itemRefs e
  | .push _ q k => (placeRoot q).toList ++ [k]
  | .let_ _ _ t e b => (t.map tyNames).getD [] ++ itemRefs e ++ itemRefs b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => itemRefs a ++ itemRefs b
  | .if_ _ c t e => itemRefs c ++ itemRefs t ++ itemRefs e
  | .structLit _ n => [n]
  | .fieldLit _ n _ as => n :: itemRefsList as
  | .abort _ e | .event _ e | .resume _ _ e => itemRefs e
  | .call _ f ts _ as => f :: (ts.flatMap (tyNames ·.1) ++ itemRefsList as)
  | .perform _ _ _ as => itemRefsList as
  | .with_ _ _ h _ as b => h :: (itemRefsList as ++ itemRefs b)
  | .variant _ v _ as => v :: itemRefsList as
  | .match_ _ _ x pats bs => pats.map (·.variant) ++ itemRefs x ++ itemRefsList bs
  | .project _ x _ | .new _ _ x => itemRefs x
  | .activate _ o x => o :: itemRefs x
  | .allocRef _ _ o x | .genNew _ o x | .genLive _ o x | .genFree _ _ o x => placeVar o ++ itemRefs x
  | .genGet _ _ x => itemRefs x
  | .genSet _ _ g v => itemRefs g ++ itemRefs v
  | _ => []
def itemRefsList : List Expr → List String
  | [] => []
  | e :: es => itemRefs e ++ itemRefsList es
end

mutual
/-- Whether `f` holds of an expression or of one inside it. -/
def exprHas (f : Expr → Bool) (e : Expr) : Bool :=
  f e || match e with
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprHas f a || exprHas f b
  | .if_ _ c t x => exprHas f c || exprHas f t || exprHas f x
  | .assign _ _ x | .abort _ x | .event _ x | .resume _ _ x | .project _ x _ | .new _ _ x
  | .activate _ _ x | .allocRef _ _ _ x | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x
  | .genLive _ _ x =>
    exprHas f x
  | .genSet _ _ g v => exprHas f g || exprHas f v
  | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as | .fieldLit _ _ _ as => exprHasList f as
  | .with_ _ _ _ _ as b => exprHasList f as || exprHas f b
  | .match_ _ _ x _ bs => exprHas f x || exprHasList f bs
  | _ => false
def exprHasList (f : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es => exprHas f e || exprHasList f es
end

/-- The item a name denotes (`ConstGraph`'s `named`): items share one namespace, and a variant
denotes its enum. -/
def itemOf (p : Program) (n : String) : Option String :=
  match variantDecl p n with
  | some (e, _) => some e.name
  | none =>
    if p.effects.any (·.name == n) || p.structs.any (·.name == n) || p.enums.any (·.name == n)
      || p.fns.any (·.name == n) || p.handlers.any (·.name == n) then some n else none

/-- The items item `i`'s declaration and bodies name (`ConstGraph::edges`, `item_names`). -/
def itemEdges (p : Program) (i : String) : List String :=
  let caps (cs : List CapParam) := cs.map (·.effect)
  let names : List String :=
    (p.effects.filter (·.name == i)).flatMap (fun e =>
      e.ops.flatMap fun o => o.params.flatMap (tyNames ·.ty) ++ tyNames o.ret)
    ++ (p.structs.filter (·.name == i)).flatMap (fun s =>
      s.fields.flatMap (tyNames ·.ty) ++
        (s.drop.map fun b => caps s.dropCaps ++ itemRefs b).getD [])
    ++ (p.enums.filter (·.name == i)).flatMap (fun e =>
      e.variants.flatMap fun v => v.payload.flatMap tyNames)
    ++ (p.fns.filter (·.name == i)).flatMap (fun f =>
      caps f.caps ++ f.params.flatMap (tyNames ·.ty) ++ tyNames f.ret ++ itemRefs f.body)
    ++ (p.handlers.filter (·.name == i)).flatMap (fun h =>
      h.effect :: caps h.caps ++ h.fields.flatMap (tyNames ·.ty) ++
        h.clauses.flatMap (fun c => c.params.flatMap (tyNames ·.ty) ++ itemRefs c.body) ++
        (h.finBody.map itemRefs).getD [])
  uniq (names.filterMap (itemOf p))

/-- The items `i` names, transitively (`ConstGraph::names`, `itself`), or the items what `i`
names names, so `i` only when that names it back (`names_within`). The number of items bounds
the walk. -/
def itemsNamed (p : Program) (i : String) (itself : Bool) : List String :=
  let n := p.effects.length + p.structs.length + p.enums.length + p.fns.length + p.handlers.length
  let step (acc : List String) := uniq (acc ++ acc.flatMap (itemEdges p))
  let within := (List.range n).foldl (fun acc _ => step acc) (itemEdges p i)
  if itself then uniq (i :: within) else within

/-- The units of the divergence call graph (`unit_bodies`): each node with its item, whether it
is drop glue, and its bodies. -/
def graphUnits (p : Program) : List (String × String × Bool × List Expr) :=
  p.fns.map (fun f => ("fn:" ++ f.name, f.name, false, [f.body]))
  ++ p.handlers.map (fun h => ("h:" ++ h.name, h.name, false, h.clauses.map (·.body) ++ h.finBody.toList))
  ++ p.structs.filterMap (fun s => s.drop.map fun b => ("drop:" ++ s.name, s.name, true, [b]))

/-- The units that destroy by type (`call_graph`'s `destroys`): those that `destroy` or allocate
(`new`, whose abort destroys its operand), and those
calling or installing one that destroys and is generic: a function with type parameters, or a
handler whose clauses or `finally` resume, which may destroy a value of its answer type `R`, a
type parameter each `with` instantiates (R-Clause clause 7), so with what the caller names. -/
def destroyingUnits (p : Program) : List String :=
  let us := graphUnits p
  let isDestroy : Expr → Bool := fun | .destroy .. | .destroyCaps .. | .new .. => true | _ => false
  let isResume : Expr → Bool := fun | .resume .. => true | _ => false
  let generic := us.filterMap fun (u, i, _, bs) =>
    if u.startsWith "h:" && exprHasList isResume bs then some u
    else if u.startsWith "fn:" && ((fnDecl p i).any (!·.tparams.isEmpty)) then some u
    else none
  let start := us.filterMap fun (u, _, _, bs) => if exprHasList isDestroy bs then some u else none
  let step (acc : List String) := uniq (acc ++ us.filterMap fun (u, _, _, bs) =>
    if (exprCallsList p bs).any (fun n => generic.contains n && acc.contains n) then some u else none)
  (List.range us.length).foldl (fun acc _ => step acc) start

/-- The divergence call graph (`call_graph`): each unit with the functions it calls, the handlers
it installs, and, when it destroys by type, the drop glue of every struct its item names,
transitively (`ConstGraph::names`); drop glue, which runs for `self`, its own struct's only
through what that names (`names_within`). -/
def callGraph (p : Program) : List (String × List String) :=
  let destroying := destroyingUnits p
  (graphUnits p).map fun (u, i, glue, bs) =>
    let runs := if destroying.contains u then
        (itemsNamed p i !glue).filterMap fun n =>
          (structDecl p n).bind fun s => s.drop.map fun _ => "drop:" ++ s.name
      else []
    (u, exprCallsList p bs ++ runs)

/-- `plus u`: what `u` reaches in one or more steps of the call graph; `g.length` rounds
saturate it. -/
def reachMap (p : Program) : List (String × List String) :=
  let g := callGraph p
  let succ (u : String) : List String := (g.lookup u).getD []
  let step (plus : List (String × List String)) : List (String × List String) :=
    plus.map fun (u, r) => (u, uniq (r ++ r.flatMap succ))
  (List.range (g.length + 1)).foldl (fun acc _ => step acc) (g.map fun (u, s) => (u, uniq s))

/-- Units that may perform `diverge`: on a call-graph cycle, or reaching one. -/
def diverging (p : Program) : List String :=
  let plus := reachMap p
  let reaches (u : String) : List String := (plus.lookup u).getD []
  let cyclic (u : String) : Bool := (reaches u).contains u
  (callGraph p).filterMap fun (u, _) => if cyclic u || (reaches u).any cyclic then some u else none

/-! ## Declarations -/

def repeats (xs : List String) : List String :=
  (xs.zipIdx.filter fun (x, i) => (xs.take i).contains x).map (·.1)

/-- `check_declared_bounds`: each op a declared bound names, at its declared kind or a stricter
one (a bound on any capability parameter is inference's start, or a `pub` function's bound),
and no opt-in beside the attribute it opts out of. -/
def declaredBoundDiags (p : Program) (cps : List CapParam) : List Diag := Id.run do
  let mut ds : List Diag := []
  for cp in cps do
    if let some ln := cp.bound.line then
      let declared := ((effectDecl p cp.effect).map (·.ops)).getD []
      for (op, k) in cp.bound.kinds do
        match declared.find? (·.name == op) with
        | none => ds := ds ++ [{ rule := "W-Name", line := ln }]
        | some o => if !kindConforms o.kind k then ds := ds ++ [{ rule := "W-Type", line := ln }]
      for o in cp.bound.optIn.getD [] do
        let off : BoundAttr := match o with | .migrates => .any | .cross => .local_
        if cp.bound.attrs.contains off then ds := ds ++ [{ rule := "W-Type", line := ln }]
  return ds

mutual
/-- The binders an expression declares, in `walk_nodes`' order, with their lines and whether
each binds a capability (`with`) or a value (`let`). -/
def exprBinders : Expr → List (String × Nat × Bool)
  | .let_ l x _ e b => exprBinders e ++ (x, l, false) :: exprBinders b
  | .with_ l c _ _ as b => (c, l, true) :: (exprBindersList as ++ exprBinders b)
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprBinders a ++ exprBinders b
  | .if_ _ c t e => exprBinders c ++ exprBinders t ++ exprBinders e
  | .assign _ _ e | .abort _ e | .event _ e | .resume _ _ e => exprBinders e
  | .call _ _ _ _ as | .perform _ _ _ as => exprBindersList as
  | .variant _ _ _ as => exprBindersList as
  | .fieldLit _ _ _ as => exprBindersList as
  | .project _ x _ | .new _ _ x | .activate _ _ x | .allocRef _ _ _ x => exprBinders x
  | .genNew _ _ x | .genGet _ _ x | .genFree _ _ _ x | .genLive _ _ x => exprBinders x
  | .genSet _ _ g v => exprBinders g ++ exprBinders v
  | .match_ _ _ x pats bs =>
    pats.flatMap (fun pt => pt.binders.map fun (b, bl) => (b, bl, false)) ++ exprBinders x ++
      exprBindersList bs
  | _ => []
def exprBindersList : List Expr → List (String × Nat × Bool)
  | [] => []
  | e :: es => exprBinders e ++ exprBindersList es
end

/-- W-Name over one code unit's binders (`check_binders`): none is spelled `self`, no value or
region binder is spelled like a reserved region (`home`, `heap`, `caller`, `ct`, `foreign`), which a written
type reads before any binder, and no name binds both a value and a capability. -/
def binderDiags (bs : List (String × Nat × Bool)) : List Diag := Id.run do
  let mut ds : List Diag := []
  let mut first : List (String × Bool) := []
  for (x, line, cap) in bs do
    if x == "self" || (!cap && ["home", "heap", "caller", "ct", "foreign"].contains x) then
      ds := ds ++ [{ rule := "W-Name", line }]
    else match first.lookup x with
      | some c => if c != cap then ds := ds ++ [{ rule := "W-Name", line }]
      | none => first := first ++ [(x, cap)]
  return ds

/-- A struct's fields (`check_unique_names`, `check_ty_wf`, `check_kinds`): spelled apart,
declared, none of a stricter kind than the struct's unless its glue consumes a linear one, and
bitcopy ones in a bitcopy struct. -/
def fieldDiags (p : Program) (s : StructDecl) : List Diag :=
  (s.fields.zipIdx.flatMap fun (f, i) =>
    let fd := destr p (CTy.of f.ty)
    let byGlue := fd == .linear && s.destr == .destruct && s.drop.isSome
    (if (s.fields.take i).any (·.name == f.name) then [{ rule := "W-Name", line := f.line }] else []) ++
    (if !tyWf p f.ty then [{ rule := "W-Name", line := f.line }] else []) ++
    (if destrRank fd > destrRank s.destr && !byGlue then [{ rule := "R-Kinds", line := f.line }]
      else [])) ++
  (if s.copy && s.fields.any (fun f => !isCopy p (CTy.of f.ty)) then
    [{ rule := "R-Kinds", line := s.line }] else [])

/-- Checks every declaration, reachable or not (W-Name, W-Cont, R-Kinds). -/
def checkDecls (p : Program) : List Diag := Id.run do
  let d (rule : String) (line : Nat) : Diag := { rule, line }
  let mut ds : List Diag := []
  -- Items share one namespace: a repeat is W-Name at the later one, in `check_program`'s order.
  let items := p.effects.map (fun e => (e.name, e.line)) ++ p.structs.map (fun s => (s.name, s.line))
    ++ p.enums.map (fun e => (e.name, e.line))
    ++ p.enums.flatMap (fun e => e.variants.map fun v => (v.name, v.line))
    ++ p.fns.map (fun f => (f.name, f.line)) ++ p.handlers.map (fun h => (h.name, h.line))
  for ((n, line), i) in items.zipIdx do
    if (items.take i).any (·.1 == n) then ds := ds ++ [d "W-Name" line]
  for e in p.effects do
    for o in e.ops do
      for _ in repeats (o.params.map (·.name)) do ds := ds ++ [d "W-Name" o.line]
    for _ in repeats (e.ops.map (·.name)) do ds := ds ++ [d "W-Name" e.line]
  for f in p.fns do
    for _ in repeats (f.caps.map (·.name) ++ f.params.map (·.name)) do ds := ds ++ [d "W-Name" f.line]
  for h in p.handlers do
    for _ in repeats (h.caps.map (·.name) ++ h.fields.map (·.name)) do ds := ds ++ [d "W-Name" h.line]
    let mut seen : List String := []
    for c in h.clauses do
      if seen.contains c.op then ds := ds ++ [d "W-Name" c.line]
      seen := seen ++ [c.op]
    for c in h.clauses do
      for _ in repeats (c.params.map (·.name) ++ c.cont.toList) do ds := ds ++ [d "W-Name" c.line]
  -- Each unit's binders (`check_binders`), in its order: functions, handlers, drop glue.
  let caps (cs : List CapParam) := cs.map fun c => (c.name, c.line, true)
  let vals (ps : List Param) (line : Nat) := ps.map fun q => (q.name, line, false)
  for f in p.fns do
    ds := ds ++ binderDiags (caps f.caps ++ vals f.params f.line ++ exprBinders f.body)
  for h in p.handlers do
    let cls := h.clauses.flatMap fun c =>
      vals c.params c.line ++ (c.cont.toList.map fun k => (k, c.line, false)) ++ exprBinders c.body
    let fin := (h.finBody.map fun b =>
      (h.finallyCap.toList.map fun c => (c, h.finLine, true)) ++ exprBinders b).getD []
    ds := ds ++ binderDiags (caps h.caps ++ cls ++ fin)
  for s in p.structs do
    ds := ds ++ binderDiags (caps s.dropCaps ++ (s.drop.map exprBinders).getD [])
  for e in p.effects do
    for o in e.ops do
      for prm in o.params do
        if !tyWf p prm.ty then ds := ds ++ [d "W-Name" o.line]
      if !tyWf p o.ret then ds := ds ++ [d "W-Name" o.line]
      ds := ds ++ opRegionDiags p o
  for s in p.structs do
    if s.destr == .linear && s.drop.isSome then ds := ds ++ [d "R-Kinds" s.line]
    if s.copy && (s.destr != .forget || s.drop.isSome) then ds := ds ++ [d "R-Kinds" s.line]
    if s.drop.isSome then ds := ds ++ declaredBoundDiags p s.dropCaps
    ds := ds ++ fieldDiags p s
  -- A struct or enum holding itself by value has no finite size (`check_finite_types`).
  for s in p.structs do
    if holdsItself p s.name then ds := ds ++ [d "W-Type" s.line]
    ds := ds ++ structRegionDiags p s
  for e in p.enums do
    if holdsItself p e.name then ds := ds ++ [d "W-Type" e.line]
    ds := ds ++ enumRegionDiags p e
  -- An enum's payloads (`check_ty_wf`, `check_enum_kinds`): declared types, none of a stricter
  -- destruction kind than the enum's, and bitcopy ones in a bitcopy enum, which is `forget`.
  for e in p.enums do
    for v in e.variants do
      for t in v.payload do
        if !tyWf p t then ds := ds ++ [d "W-Name" v.line]
        if destrRank (destr p (CTy.of t)) > destrRank e.destr then ds := ds ++ [d "R-Kinds" v.line]
    if e.copy then
      if e.destr != .forget then ds := ds ++ [d "R-Kinds" e.line]
      if e.variants.any (·.payload.any fun t => !isCopy p (CTy.of t)) then ds := ds ++ [d "R-Kinds" e.line]
  for f in p.fns do
    for prm in f.params do
      if !tyWf p prm.ty then ds := ds ++ [d "W-Name" f.line]
    if !tyWf p f.ret then ds := ds ++ [d "W-Name" f.line]
    ds := ds ++ fnRegionDiags p f ++ fnHomeDiags p f
    for cp in f.caps do
      if (effectDecl p cp.effect).isNone then ds := ds ++ [d "W-Name" f.line]
    ds := ds ++ declaredBoundDiags p f.caps
    -- A bitcopy type parameter is `forget` and has no glue (`check_tparams_wf`).
    for tp in f.tparams do
      if tp.copy && tp.destr.any (· != .forget) then ds := ds ++ [d "R-Kinds" tp.line]
      if tp.copy && tp.drops.any (!·.isEmpty) then ds := ds ++ [d "R-Kinds" tp.line]
  for h in p.handlers do
    ds := ds ++ declaredBoundDiags p h.caps
    if (effectDecl p h.effect).isNone then
      ds := ds ++ [d "W-Name" h.line]
      continue
    for fp in h.fields do
      if !tyWf p fp.ty then ds := ds ++ [d "W-Name" h.line]
    for c in h.clauses do
      for prm in c.params do
        if !tyWf p prm.ty then ds := ds ++ [d "W-Name" c.line]
      if (opDecl p h.effect c.op).isNone then ds := ds ++ [d "W-Name" c.line]
      if suspends c.kind != c.cont.isSome then ds := ds ++ [d "W-Cont" c.line]
  -- R-FrameAlloc clauses 6–7 (`check_frame_alloc_clauses`): a clause frame kept across a
  -- non-tail `resume` comes from Δ_inst's `Alloc`.
  for h in p.handlers do
    ds := ds ++ handlerRegionDiags p h
    if !(h.caps.any (·.effect == "Alloc")) then
      for c in h.clauses do
        for ln in nonTailResumes true c.body do ds := ds ++ [d "R-FrameAlloc" ln]
    -- `region c` names one of the handler's capability parameters (S6 R7, `check_handler`).
    if h.regionFrom.any fun c => !h.caps.any (·.name == c) then ds := ds ++ [d "W-Name" h.line]
  return ds

/-! ## The program -/

/-- Expression depth within a code unit; far above any corpus program. -/
def fuel : Nat := 10000
def maxInsts : Nat := 1000
def maxRounds : Nat := 50

/-- What one round says of an instance: its summary and its diagnostics. -/
abbrev Res := Inst × Summary × List Diag

/-- What the rounds settled units at, by unit: what `settle` starts their inference from. -/
abbrev Floors := List (Inst × List Need)

/-- One round: every instance reached from `roots`, checked against the summaries `known`, with
its summary and its diagnostics. -/
def runRound (p : Program) (div : List String) (known : List (Inst × Summary)) (roots : List Inst)
    (floors : Floors := []) : List Res :=
  let act : M (List Res) := do
    let mut out := []
    for i in List.range maxInsts do
      let some u := (← get).reached[i]? | break
      modify fun s => { s with diags := [], checking := u.key }
      let sm ← chkInst fuel u ((floors.lookup u).getD [])
      out := out ++ [(u, sm, (← get).diags)]
    return out
  act.run' { prog := p, diverging := div, reach := reachMap p, known := known, reached := roots }

def stable (a b : List (Inst × Summary)) : Bool :=
  a.length == b.length && a.all fun (u, s) => b.lookup u == some s

/-- `finish`: each instance's diagnostics. -/
def finish (res : List Res) : List Diag :=
  res.flatMap fun (_, _, ds) => ds

/-- `e` as weir's sets (`VecSet`) compare it: `canon`'s lists, and also its edges, their causes
and its loans, sorted. -/
def Eff.sorted (e : Eff) : Eff :=
  let e := e.canon
  let byLevel {α} (xs : List (Int × α)) : List (Int × α) := xs.mergeSort fun a b => a.1 ≤ b.1
  { e with aborts := byLevel e.aborts, susp := byLevel e.susp, whyA := byLevel e.whyA,
           whyS := byLevel e.whyS,
           loans := e.loans.mergeSort fun (a, b, x) (c, d, y) =>
             a < c || (a == c && (b < d || (b == d && (!x || y)))) }

/-- `s` with its handler's facts `sorted`: a handler that installs itself with its Δ_inst
permuted publishes, round after round, the same edges in another order. -/
def Summary.sorted (s : Summary) : Summary :=
  { s with handler := s.handler.map fun hi => { hi with facts :=
      { hi.facts with own := hi.facts.own.map (·.map Eff.sorted), esc := hi.facts.esc.sorted,
                      clauses := hi.facts.clauses.map (·.map Eff.sorted),
                      fin := hi.facts.fin.map Eff.sorted } } }

/-- Whether every state of `cycle` is the same (`Summary.sorted`): a cycle that only reorders
edges is weir's fixpoint. -/
def reorders (cycle : List (List (Inst × Summary))) : Bool :=
  let sorted := cycle.map (·.map fun (u, s) => (u, s.sorted))
  sorted.all (stable · (sorted.headD []))

/-- Rounds (core.md §3.7, *Rounds*): every round checks every reached instance against the
summaries of the previous one (`hist`, latest first), so no check sees another of its round.
Until they are stable: the last round's results. Rounds that repeat an earlier state never end;
then also the states of the cycle and every state so far, which `settle` starts over from. -/
def rounds (p : Program) (roots : List Inst) (floors : Floors := []) :
    List Res × Option (List (List (Inst × Summary)) × List (List (Inst × Summary))) :=
  go maxRounds [] []
where
  go : Nat → List (List (Inst × Summary)) → List Res →
      List Res × Option (List (List (Inst × Summary)) × List (List (Inst × Summary)))
  | 0, _, res => (res, none)
  | n + 1, hist, _ =>
    let known := hist.headD []
    let res := runRound p (diverging p) known roots floors
    let sums := res.map fun (u, s, _) => (u, s)
    if stable sums known then (res, none)
    else match hist.findIdx? (stable sums ·) with
      | some k => (res, some (hist.take (k + 1), hist))
      | none => go n (sums :: hist) res

/-- The bounds unit `u`'s inference starts from: those its capability parameters declare. -/
def instStart (p : Program) : Inst → List Bound
  | .body f => ((fnDecl p f).map (declaredBounds p ·)).getD []
  | .handler h => ((handlerDecl p h).map (startBounds p ·.caps)).getD []
  | .drop s => ((structDecl p s).map (startBounds p ·.dropCaps)).getD []

/-- Everything the bounds `s` publishes require: met with it, any bounds of the unit are at most
those (weir reads the constraints that narrowed them, `InstSummary::why`). -/
def Summary.needs (s : Summary) : List Need :=
  let caps := s.bounds.zipIdx.flatMap fun (b, i) =>
    let all : List Narrowing :=
      b.sig.kinds.map (fun (op, k) => .kind op k) ++ BoundAttr.all.map .attr ++ [.row b.sig.row]
    (all.filter b.satisfies).map (.cap i)
  let iface : List IfaceStep := match s.handler with
    | none => []
    | some hi =>
      let answer : List IfaceStep := match hi.answer with
        | .open_ k => (if k.destr != .linear then [.answerDestruct] else [])
            ++ (if k.destr == .forget then [.answerForget] else [])
            ++ (if k.copy then [.answerCopy] else [])
            ++ (if k.portable then [.answerPortable] else [])
            ++ (if k.quiet then [.answerQuiet] else [])
        | _ => []
      answer ++ [.resumeWithout ⟨!hi.resume.edges.a, !hi.resume.edges.s⟩]
      ++ (if hi.resume.migrates then [] else [.resumeNoMigrate])
      ++ (if hi.resume.diverges then [] else [.resumeTerminates])
  caps ++ iface.map .iface

/-- `floors` with what each unit's bounds require in some round of `states`, if that narrows any
unit's start. -/
def Floors.narrow (p : Program) (floors : Floors) (states : List (List (Inst × Summary))) :
    Option Floors :=
  let floors' := (uniq (states.flatMap (·.map (·.1)))).map fun u =>
    let floor := (floors.lookup u).getD []
    let start := UnitBounds.start (instStart p u) floor
    let new := states.flatMap fun st => ((st.lookup u).map (·.needs)).getD []
    (u, floor, uniq (new.filter (!start.satisfies ·)))
  if floors'.all (·.2.2.isEmpty) then none
  else some (floors'.map fun (u, floor, new) => (u, floor ++ new))

/-- How many times the rounds may start over: each start strictly narrows a unit's bounds, in
finitely many components, so far above any program's. -/
def maxStarts : Nat := 1000

/-- The rounds' results under `floors`, or, where rounds repeat a state, those of `next`, the
rounds started over (`settle_bounds`, R-Bound clause 20): every unit from the bounds it had in each
round of the cycle, met, or, where they already start from all of those, in every round since the
last start. A failure is blamed on its first fact the unit's bounds can remove, so a cause a later
round adds to that fact moves the blame, and a need may come and go; kept, needs only add up. -/
def settleFrom (p : Program) (roots : List Inst) (next : Floors → List Res) (floors : Floors) :
    List Res :=
  match rounds p roots floors with
  | (res, none) => res
  | (res, some (cycle, hist)) =>
    if reorders cycle then res
    else match (floors.narrow p cycle).orElse fun _ => floors.narrow p hist with
      | some floors' => next floors'
      | none => res

/-- The rounds' results, started over until no round repeats a state (`settleFrom`). -/
def settle (p : Program) (roots : List Inst) : Nat → Floors → List Res
  | 0, floors => (rounds p roots floors).1
  | n + 1, floors => settleFrom p roots (settle p roots n) floors

/-- The diagnostics of the last round. -/
def runInstances (p : Program) (roots : List Inst) : List Diag :=
  finish (settle p roots maxStarts [])

/-- Every handler's and every drop glue's body instance, reached or not. -/
def unitRoots (p : Program) : List Inst :=
  (p.handlers.map (·.name)).eraseDups.map Inst.handler ++
  (p.structs.filter (·.drop.isSome)).map (Inst.drop ·.name)

/-- `check_main`: every function's body instance, `main`'s only when the root supplies its
capabilities (W-Root otherwise), and every handler's and glue's. -/
def checkProgram (p : Program) : List Diag :=
  let decls := checkDecls p
  let start := ((p.structs.map (·.line) ++ p.fns.map (·.line) ++ p.handlers.map (·.line)).filter
    (· > 0)).min?.getD 0
  let (mainDiags, mainOk) : List Diag × Bool := match fnDecl p "main" with
    | none => ([{ rule := "W-Name", line := start }], false)
    | some m =>
      let root : List Diag := if m.params.isEmpty then [] else [{ rule := "W-Root", line := m.line }]
      match m.caps.find? fun (cp : CapParam) => (rootSig cp.effect).isNone with
      | some cp => (root ++ [{ rule := "W-Root", line := cp.line }], false)
      | none => (root, true)
  let roots := (p.fns.map (·.name)).eraseDups.filterMap fun f =>
    if f == "main" && !mainOk then none else some (Inst.body f)
  decls ++ mainDiags ++ runInstances p (roots ++ unitRoots p)

/-- Every unit's summary as the converged round settled it: what `KW.W2.factsOf` reads W₄'s
certificate fields from. -/
def summaries (p : Program) : List (Inst × Summary) :=
  let roots := (p.fns.map (·.name)).eraseDups.map Inst.body ++ unitRoots p
  (settle p roots maxStarts []).map fun (u, s, _) => (u, s)

/-- Each function's capability bounds as its body instance settled them (R-Bound), as (effect,
kinds without the suspending ops it never pauses through: `Summary.pauses`, decision 16956; those
without the aborting ops its A edges never come from either: `Summary.abortOps`, decision 341; a
call through it then takes no A edge from them): what `KW.W2.certify` hands the proved
checker, which checks the body at the first and its calls at the second. -/
def bodyBounds (p : Program) :
    List (String × List (String × List (String × Kind) × List (String × Kind))) :=
  let roots := (p.fns.map (·.name)).eraseDups.map Inst.body ++ unitRoots p
  (settle p roots maxStarts []).filterMap fun (u, s, _) =>
    match u with
    | .body f => some (f, s.bounds.zipIdx.map fun (b, i) =>
        let ops := s.abortOps i
        let ks := b.sig.kinds.filter fun (op, k) => !(kindEdges k).s || s.pauses.contains (i, op)
        (b.sig.effect, ks, ks.filter fun (op, k) => !(kindEdges k).a || ops.all (·.contains op)))
    | _ => none

/-- The (kind, line) points `KW.check`'s `Release(o)` nodes visit (research s6-kernel-regions
§2.4): `release` (`releaseValue`, `destroy` of an owner) and `backing` (`enterBackings`, a region
capability `o.alloc`), at the line of the drop point or allocation, over each unit's check
against the summaries the rounds settled, which is its final one. -/
def walkVisits (p : Program) : List (String × Nat) :=
  let roots := (p.fns.map (·.name)).eraseDups.map Inst.body ++ unitRoots p
  let res := (settle p roots maxStarts [])
  -- Drop glue releases the tracked or pool owners its struct's fields hold after its body, where
  -- the run last was (`glueFields`): at its tail.
  let glue := p.structs.flatMap fun s => match s.drop with
    | some b =>
      if s.fields.any (fun f => holdsOwner p (CTy.of f.ty)) then
        [("release", tailLine b), ("backing", tailLine b)]
      else []
    | none => []
  let act : M (List (String × Nat)) := do
    let mut out := glue
    for (u, _, _) in res do
      modify fun s => { s with diags := [], checking := u.key, visits := [] }
      discard <| chkInst fuel u
      out := out ++ (← get).visits
    return out.eraseDups
  act.run' { prog := p, diverging := diverging p, reach := reachMap p,
             known := res.map (fun (u, s, _) => (u, s)), reached := res.map (·.1) }

/-- One report per mistake (`report_ended_loan`'s `reported_loan`, decision 7207): of the R-Loan
reports of uses of ended loans (`Diag.loan`), in reporting order, a later use of a loan ended at
one place adds nothing, and nor does a use of a loan whose end lies on the line of a report kept
for a loan of an overlapping place (that report's use, `*m = 5` through an ended `m`, ended this
one, `w = &n`: rustc's E0502/E0506 name both borrows once). A dropped report's key is the kept
one's from then on. Weir keys by spans, the model by lines (`LoanKey`); weir's check runs it per
code unit, which the lines keep apart. Weir's "the end lies on the report's use" is span
containment, which the line stands for but where both loans ended in one run of ends before the
report (`LoanKey.endedWith`): two loans one write ended (`x = 1; let a = *p` ends `p`'s and `q`'s)
are two mistakes, the use after the write of the one not inside it (decision 7385). -/
def loanOnce (ds : List Diag) : List Diag :=
  go ds [] 0
where
  /-- `seen`: each key reported, with the index and line of the report it belongs to. -/
  go : List Diag → List (LoanKey × Nat × Nat) → Nat → List Diag
  | [], _, _ => []
  | d :: ds, seen, n =>
    match d.loan with
    | none => d :: go ds seen (n + 1)
    | some k =>
      let same (r : LoanKey) : Bool := r.loan == k.loan && r.line == k.line && r.endLine == k.endLine
      match seen.find? (same ·.1) with
      | some _ => go ds seen n
      | none =>
        let beside := (seen.filter fun (r, _, line) =>
          line == k.endLine && !r.endedWith k && r.base.any k.base.contains &&
            pathsMeet r.path k.path).map (·.2)
        match (beside.map (·.1)).min? with
        | some i => go ds (seen ++ [(k, i, (beside.find? (·.1 == i)).elim 0 (·.2))]) n
        | none => d :: go ds (seen ++ [(k, n, d.line)]) (n + 1)

/-- `loanOnce` keeps the first report, so it leaves no list of reports empty (`checkProgram_nil`). -/
theorem loanOnce_ne_nil {d : Diag} {ds : List Diag} : loanOnce (d :: ds) ≠ [] := by
  unfold loanOnce loanOnce.go
  cases d.loan <;> simp

end Check

/-- Kernel W's typing check: empty when the program is accepted. -/
def check (p : Program) : List Diag :=
  ((Check.loanOnce (Check.checkProgram p)).map fun d =>
    { d with msg := "", blame := [], loan := none }).eraseDups

end KW
