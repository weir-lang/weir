/-
Kernel W: the fragment of Core W that the kernel model covers (design decision 22, core.md §9).

A Kernel W program is a Core W program that uses only the constructs below; `weir kernel
file.w` exports one as JSON (the derived `FromJson` encoding of `Program`), or says which
construct puts it outside the fragment. Names are resolved by the exporter: every `var`
names a local in scope or is ill-formed, and every item name is unique.

Enums (decision 160) hold payloads of fragment types other than continuations and queues, and
none whose destruction runs drop glue. `&mut` types and borrows are in the fragment (decision
2460): locals, parameters, results, fields and payloads of `&mut T`, `&mut p`, `*r = v` through
one and reborrows `&mut *r`. Outside the fragment: closures and `fn` types, generic, `fix`,
`affine` and recursive enums, the prelude's enums, homed enums, a region parameter its function
names, `Rc`, `loop`, externs, aliases, `shield`, spawning, `migrate`, struct invariants, handler
attributes other than `shared`, and a `pub` function with a capability parameter declared
`migrates` whose body installs a handler or names its capability parameters more than once (its
R-Bound would see R-Migrate's token check, which the fragment does not model: under such a bound
a capability parameter may migrate the task).
Drop glue may take capabilities (`drop[c: E]`), which `destroy[caps] x` passes or the `destroy`
site's innermost capabilities of those effects supply. The prelude's `Alloc` and `Free` are in
the fragment as capabilities (decision 785): `main` takes them from the root, functions,
handlers and glue take them as parameters, and R-FrameAlloc reads them; in a program with no
user handler of either their ops are performed only by a box's allocation and reclaim, which the
root's heap serves with nothing observable, and the exporter writes each of their ops with no
parameters and a `unit` result (keeping W₂–W₄'s exports). Structs hold fields as data (decision
822): a literal evaluates its operands in written order and destruction reaches every field.
Field places are in the fragment (S6 R3, decision 2260): `p.f` of a place through any borrows
it holds, `e.f` of a temporary (`Expr.project`), and glue's `self.f`, which may move a field out
(a linear one left owned is R-Linear at the glue's block, `StructDecl.dropLine`).
Generic `fn` items are in the fragment (decision 2760): type parameters bounded by a destruction
kind, `copy`, `portable` and `drops {c, …}` over the function's capability parameters (`TParam`),
`Ty.param` carrying those bounds wherever it is written, and calls with one type argument per
parameter, which the run erases. Generic structs, enums, effects and handlers, `fix`, `reflect`
and `canon` bounds, defaults, a generic `main` and a call without its type
arguments stay outside. A generic call's drop glue view (`Unseen::Glue`, R-TypeBound clause 11)
reads the pool's scheduling points, which `KW.check` models (decision 3600).
Heap boxes are in the fragment (S6 R4, decision 2860): `Box[_] T` (and `Box[heap] T` in `main`,
where `_` is the heap) as `Ty.box`, in locals, parameters and results;
`new[c] lit` through an `Alloc` capability `c` (`Expr.new`); derefs and field places through a
box; and `destroy` of one, which runs its contents' glue and then reclaims its storage through a
`Free` (or `Alloc`) that `destroy[caps]` passes or the innermost in scope supplies.
Arena owners are in the fragment (S6 R5, decision 3550): `arena[c]()` over a capability name or
a region capability `x.alloc` (S6 R6c), `with o { … }` activating it (`Expr.activate`),
`alloc_ref`/`leak_ref` over an owner operand that is a place, an owner or a borrow of one
(`Expr.allocRef`), `Ref[o] T` (`Ty.rref`) and `Box[o] T` (`Ty.rbox`; `Box[_]` stays `Ty.box`) in
`let` annotations and `fn` signatures, and the region capabilities `o.alloc`/`o.free` in calls,
`with`, `new` and `destroy[caps]`, which the exporter writes as the strings `"o.alloc"`/`"o.free"`.
An owner's type (`Ty.owner`) may be written anywhere (S6 R6c, decision 3778): `let`
annotations, parameters (one that is or borrows an owner binds its region, which the signature's
other types may name), results (`FnDecl.retLine` is where one is written), fields, payloads and op
parameters. An owner's scope end releases its region through its backing, as do a function's or
clause's end for its owner parameters and an assignment for its old value; an owner operand that
is no place stays outside.
Tracked arenas and pools are in the fragment (S6 R6a, decisions 3772–3773): `tracked_arena[c]()`
and `pool[c]()` (`Expr.tracked`, `Expr.pool`), their owner types with release lists
(`Ty.tracked`, `Ty.pool`, the list as `Ty.nil`/`Ty.cons`), `Gen[r] T` (`Ty.gen`, `r` a binder or
`_`), `alloc_ref` into a tracked region, `gen_new`/`gen_get`/`gen_set`/`gen_free`/`gen_live` with
owner operands that are places, and `*[pa] g` (`Place.gen`). Outside stay a handler field
holding a tracked or pool owner, a parameter borrowing an unbranded one whose region its
function names (in a type or as an owner operand), and a type argument borrowing an unbranded
one.
Homes, region parameters and boxes in fields are in the fragment (S6 R6b): a homed struct `N[r]`
(`Ty.hstruct`, R-Home clause 1; its unwritten home exported filled), `home` in a field's
`Box`/`Ref` (`Ty.rbox "home"`/`Ty.rref "home"`), boxes and `Ref`s in struct fields (destruction
reclaims a field's box through a `Free`, an arena box through its owner), `Box[heap]` outside
`main` and `Ref[heap]` (`Ty.rbox "heap"`/`Ty.rref "heap"`), region parameters `<r: region>`
(`FnDecl.regions`) that its types and capabilities do not name, region-indexed capability
parameters `Alloc[r]`/`Free[r]` (`CapParam.region`), and an op result naming `heap`. Boxes in
payloads, homed enums, an op parameter naming `heap`, a home on a parameter written on its own
line (`Param` has no line), and an owned struct (an owner field in a homed struct, R-Home
clause 15, whose literal gives the struct the owner's region as its home) stay outside.
User allocators are in the fragment (S6 R7, decisions 3781–3782): a user `Alloc` handler with
`region c` (`HandlerDecl.regionFrom`: it serves the region of its capability parameter `c`), a
user `Free` one with or without it, their `alloc`/`free`/`resize` clauses, allocator ops
performed on any allocator capability, `Mem[_]` (`Ty.mem`, linear, a block of the heap, run as
`()`), the prelude's `Layout` (`Ty.layout`, a request, run as an object that moves) and
`&mut Mem[_]` only as `resize`'s parameter. `new[a]` through a user `Alloc` runs its `alloc`
clause, and a heap box's reclaim the innermost serving `Free`'s `free` clause. `Mem` and
`Layout` in fields and payloads, an `Alloc` handler without `region`, and an arena owner in a
program with a user allocator (whose refills would run a clause inside one transition, decision
3782) stay outside.
-/
module

public import Lean.Data.Json

@[expose] public section

namespace KW

open Lean (FromJson ToJson)

/-- Control kinds (core.md §1.2). -/
inductive Kind
  | tail | fallible | raise | terminal | linear | once
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

/-- Destruction kinds of a struct. -/
inductive Destr
  | forget | destruct | linear
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

/-- A type parameter `T: destr copy portable drops {c, …}` of a generic `fn` (R-TypeBound
clause 1): `destr` is the written upper destruction kind (`none`: `destruct`, or `forget` when
`copy`), and `drops` the written `drops` bound, capability parameters of the `fn` (`none`: not
written, so the body's destroyers bound it, clause 9). `line` is the parameter's. -/
structure TParam where
  name : String
  destr : Option Destr := none
  copy : Bool := false
  portable : Bool := false
  drops : Option (List String) := none
  line : Nat
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

inductive Ty
  | unit | int | bool | str
  /-- `!`: the type of an expression that does not complete normally. -/
  | never
  /-- A struct. -/
  | struct (name : String)
  /-- An enum. -/
  | enum (name : String)
  /-- `&T`, a shared borrow. -/
  | ref (t : Ty)
  /-- `&mut T`, an exclusive borrow (decision 2460). -/
  | refMut (t : Ty)
  /-- `Cont[T, k]`: linear. -/
  | cont (t : Ty) (k : Kind)
  /-- `Queue[T, k]`: a linear queue of `Cont[T, k]`. -/
  | queue (t : Ty) (k : Kind)
  /-- A type parameter of the generic `fn` whose signature or body names it, with its declared
  bounds (R-TypeBound, decision 2760): the exporter writes them at every occurrence, so a type
  is read without the `fn`'s `tparams` in view. -/
  | param (tp : TParam)
  /-- `Box[_] T` (or `Box[heap] T` in `main`, where `_` is the heap): an owned heap allocation
  (S6 R4). Every box in the fragment is in its code unit's ambient region, which only the heap
  instantiates, so the type names no region. -/
  | box (t : Ty)
  /-- `Arena` or `Arena[r]`: an arena owner (S6 R5), branded by the region binder `r` when
  written. The exporter writes one only in a `let` annotation. -/
  | owner (brand : Option String)
  /-- `Ref[r] T`: a value placed in region `r` (S6 R5): `_` (the code unit's ambient region) or a
  region binder, resolved by `KW.check` where the type is written. -/
  | rref (r : String) (t : Ty)
  /-- `Box[r] T` with `r` written other than `_` (S6 R5): a box in region `r`, resolved as
  `rref`'s. `Box[_] T` stays `box`. -/
  | rbox (r : String) (t : Ty)
  /-- `Tracked[r; T, …]` (S6 R6): a tracked arena owner, branded by `r` when written, with its
  release list `stores` (the types `alloc_ref` stored whose release needs glue or a free, the
  owner's own region written `home`), a `nil`/`cons` list. -/
  | tracked (brand : Option String) (stores : Ty)
  /-- `Pool[r; T, …]` (S6 R6): a pool owner, branded and listing its release list as `tracked`. -/
  | pool (brand : Option String) (stores : Ty)
  /-- The empty release list. A list is written in `Ty` itself, not as a `List Ty`, so `Ty` stays
  a plain inductive type (Lean's `induction` and its `DecidableEq` deriving refuse nested ones). -/
  | nil
  /-- A release list: its first type and the rest. -/
  | cons (hd tl : Ty)
  /-- `Gen[r] T` (S6 R6): a generation-checked handle to a node of pool region `r`. -/
  | gen (r : String) (t : Ty)
  /-- `N[r]` (S6 R6): a homed struct (R-Home clause 1), `r` written `_`, `home`, `heap` or a
  region binder, resolved as `rref`'s. -/
  | hstruct (name r : String)
  /-- `N[r]`: a homed enum, as `hstruct`. -/
  | henum (name r : String)
  /-- `Mem[r]` (S6 R7): a linear storage block of region `r`, an allocator's currency. -/
  | mem (r : String)
  /-- The prelude's `Layout` (S6 R7): a copy value describing a block's size and alignment. -/
  | layout
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

structure Param where
  name : String
  ty : Ty
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A bound attribute (src/syntax/ast.rs `BoundAttr`), in the order R-Bound inference tries them
(`BoundAttr::ALL`). -/
inductive BoundAttr
  | any | quiet | local_ | terminates | movable | forget | shared
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

/-- The order R-Bound inference tries the attributes in. -/
def BoundAttr.all : List BoundAttr :=
  [.any, .quiet, .local_, .terminates, .movable, .forget, .shared]

/-- A component a `pub` function's bound admits only when declared (src/syntax/ast.rs `BoundOptIn`):
`migrates` keeps `any` off, `cross` keeps `local_` off. -/
inductive BoundOptIn
  | migrates | cross
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

/-- A declared capability bound `E { op: kind, … } attrs opt-ins row { A, … }` (R-Bound); each
attribute narrows the default, which admits every handler of `E`. `optIn` is `none` when no
opt-in is written; `line` is where the bound is written, `none` when nothing is. -/
structure BoundDecl where
  kinds : List (String × Kind) := []
  attrs : List BoundAttr := []
  optIn : Option (List BoundOptIn) := none
  row : Option (List String) := none
  line : Option Nat := none
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A capability parameter of a function, a handler (Δ_inst) or drop glue, with its declared
bound: a `pub` function's bound, inference's start elsewhere (R-Bound). `region` is the region
an `Alloc[r]`/`Free[r]` parameter serves (S6 R6, R-Owner clause 4), `none` when unindexed. -/
structure CapParam where
  name : String
  effect : String
  bound : BoundDecl := {}
  line : Nat := 0
  region : Option String := none
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A place: a local, a field of the handler state (`self.f`, in a clause or `finally`) or of the
struct drop glue destroys (`self.f` in glue), a field of the struct a place holds (`p.f`, through
any borrows `p` holds: weir's auto-deref), a dereference of a place holding a borrow, or the node
`*[pa] g` of the `Gen` handle place `g` holds, checked through `Panic` capability `pa` (S6 R6,
R-GenCheck clause 6). -/
inductive Place
  | var (x : String)
  | selfField (f : String)
  | deref (p : Place)
  | field (p : Place) (f : String)
  | gen (pa : String) (g : Place)
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A `match` arm's pattern: a variant and its binders (`_` binds nothing), each with its line. -/
structure Pat where
  variant : String
  binders : List (String × Nat)
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

inductive BinOp
  | add | sub | lt | gt | le | ge | eq
  deriving Repr, BEq, DecidableEq, Inhabited, FromJson, ToJson

/-- Every expression carries the 1-based source line of its first token (`line`), so verdicts
compare as (rule, line) sets. A Core W block `{ s1; …; tail }` is a chain of `let_`/`seq`
whose last element is the tail (`unit` when there is none); a `let`'s scope is the rest of
its block. -/
inductive Expr
  | unit (line : Nat)
  | int (line : Nat) (n : Int)
  | bool (line : Nat) (b : Bool)
  | str (line : Nat) (s : String)
  /-- Read a place: copies a copy value, moves anything else. -/
  | read (line : Nat) (p : Place)
  | let_ (line : Nat) (x : String) (ty : Option Ty) (e : Expr) (body : Expr)
  | seq (line : Nat) (a : Expr) (b : Expr)
  | if_ (line : Nat) (c : Expr) (t : Expr) (e : Expr)
  | bin (line : Nat) (op : BinOp) (a : Expr) (b : Expr)
  /-- `Name {}` of a struct declared without fields. -/
  | structLit (line : Nat) (name : String)
  /-- `Name { f: e, … }`, or a literal of a struct declared with fields: `fields[i]` (its name and
  line) is initialised by `args[i]`, in written order. -/
  | fieldLit (line : Nat) (name : String) (fields : List (String × Nat)) (args : List Expr)
  | destroy (line : Nat) (x : String)
  /-- `destroy[caps] x`: each drop glue parameter takes the first of `caps` of its effect, else the
innermost in scope. -/
  | destroyCaps (line : Nat) (caps : List String) (x : String)
  | discard (line : Nat) (x : String)
  | forget (line : Nat) (x : String)
  /-- `&p`. -/
  | borrow (line : Nat) (p : Place)
  /-- `&mut p`: an exclusive borrow, which may write (decision 2460). -/
  | borrowMut (line : Nat) (p : Place)
  /-- `p = e`: an expression of type `Unit`. -/
  | assign (line : Nat) (p : Place) (e : Expr)
  /-- `f<targs>[caps](args)`: the type arguments, each with the line R-TypeBound reports it at,
  which the run erases. -/
  | call (line : Nat) (f : String) (targs : List (Ty × Nat)) (caps : List String)
      (args : List Expr)
  /-- `c.op(args)`. -/
  | perform (line : Nat) (c : String) (op : String) (args : List Expr)
  /-- `with c = H[caps](args) { body }`. -/
  | with_ (line : Nat) (c : String) (h : String) (caps : List String) (args : List Expr)
      (body : Expr)
  /-- `e on_abort { guard }`. -/
  | onAbort (line : Nat) (e : Expr) (guard : Expr)
  /-- `abort(v)`, in a `fallible` clause. -/
  | abort (line : Nat) (e : Expr)
  | resume (line : Nat) (k : String) (e : Expr)
  | cancel (line : Nat) (k : String)
  | coin (line : Nat)
  | event (line : Nat) (e : Expr)
  /-- `queue()`: its type comes from where it is used. -/
  | queue (line : Nat)
  | push (line : Nat) (q : Place) (k : String)
  | pop (line : Nat) (q : Place)
  | dropEmpty (line : Nat) (q : Place)
  /-- `V(args)`, or `V` written without parentheses (`bare`): a value of the enum declaring `v`. -/
  | variant (line : Nat) (v : String) (bare : Bool) (args : List Expr)
  /-- `match e { … }`: arm `i` is `pats[i] => bodies[i]`. By value (`borrow = none`) the payloads
  move into the binders; `match &p` (`some false`) and `match &mut p` (`some true`), whose `e`
  is the read of place `p`, bind borrows into the payloads. -/
  | match_ (line : Nat) (borrow : Option Bool) (e : Expr) (pats : List Pat) (bodies : List Expr)
  /-- `e.f` of a temporary `e`: the field moves out and the rest of the struct is dropped. -/
  | project (line : Nat) (e : Expr) (f : String)
  /-- `new[c] lit`: `lit` (a `structLit`, `fieldLit` or `variant`) evaluated, then boxed through
  the `Alloc` capability `c` (S6 R4), or through the region capability `o.alloc` (S6 R5,
  `regionCap?`). -/
  | new (line : Nat) (c : String) (e : Expr)
  /-- `arena[c]()`: a new arena owner whose backing is the `Alloc` capability `c` (S6 R5). -/
  | arena (line : Nat) (c : String)
  /-- `with o { body }`: activates the region of owner `o`, so `o.alloc` is available in `body`
  (R-Owner; S6 R5). -/
  | activate (line : Nat) (o : String) (body : Expr)
  /-- `alloc_ref(o, e)` (`leak = false`) or `leak_ref(o, e)` (`leak = true`): `e` placed in the
  region of the owner operand `o`, a place that is or borrows an owner (R-Home clause 6), a `Ref`
  to it the value (R-RegionRef, R-Forget; S6 R5). -/
  | allocRef (line : Nat) (leak : Bool) (o : Place) (e : Expr)
  /-- `tracked_arena[c]()`: a new tracked arena owner backed by `Alloc` capability `c` (S6 R6). -/
  | tracked (line : Nat) (c : String)
  /-- `pool[c]()`: a new pool owner backed by `Alloc` capability `c` (S6 R6, R-GenCheck). -/
  | pool (line : Nat) (c : String)
  /-- `gen_new(o, e)`: `e` stored in a new node of the pool owner operand `o`'s region, a `Gen`
  handle to it the value (R-GenCheck clause 2). -/
  | genNew (line : Nat) (o : Place) (e : Expr)
  /-- `gen_get[pa](g)`: a copy of the node handle `g` refers to (R-GenCheck clause 5). -/
  | genGet (line : Nat) (pa : String) (g : Expr)
  /-- `gen_set[pa](g, v)`: the node replaced whole by `v`, the old value the result. -/
  | genSet (line : Nat) (pa : String) (g : Expr) (v : Expr)
  /-- `gen_free[pa](o, g)`: the node moved out of the pool `o` and its slot's generation bumped. -/
  | genFree (line : Nat) (pa : String) (o : Place) (g : Expr)
  /-- `gen_live(o, g)`: whether `g` refers to a live node of pool `o`. -/
  | genLive (line : Nat) (o : Place) (g : Expr)
  deriving Repr, BEq, Inhabited, FromJson, ToJson

def Expr.line : Expr → Nat
  | .unit l | .int l _ | .bool l _ | .str l _ | .read l _ | .let_ l .. | .seq l .. | .if_ l ..
  | .bin l .. | .structLit l _ | .fieldLit l .. | .destroy l _ | .destroyCaps l .. | .discard l _
  | .forget l _
  | .borrow l _ | .borrowMut l _ | .assign l .. | .call l .. | .perform l .. | .with_ l .. | .onAbort l ..
  | .abort l _ | .resume l .. | .cancel l _ | .coin l | .event l _ | .queue l | .push l ..
  | .pop l _ | .dropEmpty l _ | .variant l .. | .match_ l .. | .project l .. | .new l ..
  | .arena l _ | .activate l .. | .allocRef l .. | .tracked l _ | .pool l _ | .genNew l ..
  | .genGet l .. | .genSet l .. | .genFree l .. | .genLive l .. => l

/-- A capability argument naming a region capability `o.alloc` or `o.free` (S6 R5), which the
exporter writes as that string (no binder's name has a `.`): the owner `o`, and whether it is
`alloc`. Every other capability argument names a capability in scope. -/
def regionCap? (c : String) : Option (String × Bool) :=
  match c.splitOn "." with
  | [o, "alloc"] => some (o, true)
  | [o, "free"] => some (o, false)
  | _ => none

structure OpDecl where
  kind : Kind
  name : String
  params : List Param
  ret : Ty
  /-- The line of the op's declaration (its parameter and result types are written there). -/
  line : Nat
  /-- The parameters declared `keep` (R-HandOut clause 4): what a clause stores through another
  parameter may borrow them. -/
  keeps : List String := []
  deriving Repr, BEq, Inhabited, ToJson

/-- `keeps` may be absent (exports before decision 2460, as `CheckTest`'s): no `keep` parameter. -/
instance : FromJson OpDecl where
  fromJson? j := do
    let keeps ← match j.getObjVal? "keeps" with
      | .ok k => FromJson.fromJson? k
      | .error _ => pure []
    pure { kind := ← j.getObjValAs? Kind "kind", name := ← j.getObjValAs? String "name",
           params := ← j.getObjValAs? (List Param) "params", ret := ← j.getObjValAs? Ty "ret",
           line := ← j.getObjValAs? Nat "line", keeps }

structure EffectDecl where
  name : String
  ops : List OpDecl
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- Whether a capability of effect `sub` is one of effect `sup` (`Index::includes`, W-Cap
clause 7): the same effect, or the prelude's `effect Alloc : Free`, the fragment's one inclusion
(the exporter keeps a user `effect E : P` outside). -/
def includesEffect (sub sup : String) : Bool :=
  sub == sup || (sub == "Alloc" && sup == "Free")

/-- A struct field: R-Kinds clause 3 reports at `line`. -/
structure FieldDecl where
  name : String
  ty : Ty
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A struct, its fields in declaration order; `drop` is its glue, which takes the capabilities
`dropCaps` and whose block starts at `dropLine` (0 without glue), where R-Linear reports a linear
field the glue leaves owned; `copy` makes it bitcopy. -/
structure StructDecl where
  name : String
  destr : Destr
  copy : Bool
  fields : List FieldDecl := []
  drop : Option Expr
  dropCaps : List CapParam := []
  dropLine : Nat := 0
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A variant of an enum: its payload types. -/
structure VariantDecl where
  name : String
  payload : List Ty
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- An enum; `copy` makes it bitcopy. It has no drop glue of its own: destroying one destroys
its payloads. -/
structure EnumDecl where
  name : String
  destr : Destr
  copy : Bool
  variants : List VariantDecl
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

structure Clause where
  kind : Kind
  op : String
  params : List Param
  cont : Option String
  body : Expr
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- A handler item. Clause bodies are typed in `caps` (Δ_inst) and `self`; `finBody` is its
`finally`, where `finallyCap` binds the handler's own capability. -/
structure HandlerDecl where
  name : String
  caps : List CapParam
  fields : List Param
  /-- The fields declared `mut`, which its clauses and `finally` may write (R-SharedState). -/
  mutFields : List String := []
  effect : String
  shared : Bool
  clauses : List Clause
  finallyCap : Option String
  finBody : Option Expr
  /-- The line of the `finally` block's `{` (0 without one): where its leftovers are reported. -/
  finLine : Nat
  /-- `region c` (S6 R7): an `Alloc`/`Free` handler serving the region of capability `c`. -/
  regionFrom : Option String := none
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

structure FnDecl where
  name : String
  /-- `pub`: its bounds are what it declares (R-Bound). -/
  isPub : Bool := false
  /-- `<T: bounds, …>`: none for a monomorphic `fn` (R-TypeBound). -/
  tparams : List TParam := []
  caps : List CapParam
  /-- `<r: region, …>`: the region parameters (S6 R6, R-Home clause 6), each with its line. -/
  regions : List (String × Nat) := []
  params : List Param
  ret : Ty
  /-- The line the result type is written on, where R-Escape reports a result naming a region
  an owner parameter owns (S6 R6c); 0 when it is the function's line. -/
  retLine : Nat := 0
  body : Expr
  line : Nat
  deriving Repr, BEq, Inhabited, FromJson, ToJson

/-- The root supplies `main`'s capabilities by effect: `Throw` (raise; reaching it ends the run
as `unwind`), `Process`, `Fatal`, `Panic` (terminal; halt), `Signal`, `Stderr` (tail). -/
structure Program where
  effects : List EffectDecl
  structs : List StructDecl
  enums : List EnumDecl := []
  handlers : List HandlerDecl
  fns : List FnDecl
  deriving Repr, BEq, Inhabited, FromJson, ToJson

end KW
