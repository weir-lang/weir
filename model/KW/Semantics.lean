/-
Small-step semantics of Kernel W (design decision 22, core.md §9): the explicit-continuation
machine of src/interp.rs restricted to the fragment of `KW.Syntax`, with each dynamic monitor
as a stuck state.

The frame stack `k` is data (head = top), so a continuation is a prefix of it: a suspending
perform moves the frames from the perform site down to and including its handler's `withBody`
delimiter into a `Cont`; `resume` pushes them back above a `resumeRet` marker. Locals live in a
cell store, so captured frames keep their bindings and a borrow names a cell, not a frame.
`step` is one transition and is not recursive; `runPath` drives it with fuel, `explore` runs
every `coin()` path. Every definition here is total.

Arena regions (S6 R5) are `State.regions`; an owner is held as `Value.box` of an object of type
`ownerTy`, a `Ref` as a borrow of the region cell `alloc_ref` placed its value in. Each release of
a region and each run of its backing is appended to `State.visits`, the walk record `kw` compares
with `KW.Check.walkVisits` (research/s6-kernel-regions.md §2.4). Lines the frames do not carry (a
`let`'s, a statement's) are found in the program's code.

Differences from interp.rs, all invisible to the run categories: fuel counts machine steps (not
evaluations), there is no depth limit (fuel bounds the stack), a `let` closes its own scope
instead of its block's (same drop order), a reference cycle followed by `push`/`pop` ends
inconclusive at once instead of after the remaining fuel, and a region's backing runs at every
allocation through it and at its release, where interp.rs runs an arena's only for a chunk (a
pool's per block, as here; the root's backing, the only one the corpus has, does nothing
observable).
-/
module

public import KW.Syntax

@[expose] public section

namespace KW

/-- The monitors of the fragment (core.md §4). -/
inductive Monitor
  | linear | explicitDrop | resume | cleanupEscape | terminalReturn | receiverLoan
  | borrowLiveness | contCapture | objectLiveness | ambient | shape | regionLiveness
  /-- A stale `Gen` handle used where no `Panic` capability checks it (S6 R6, R-GenCheck). -/
  | generation
  /-- A shared borrow used after storage it freezes was written (decision 6500, core.md §8.23):
  noted at the walk that sees it (`frozenAt`), the run's violation where it ends unless another
  monitor's ended it (`runPathW`, `haltStop`, `limitStop`). -/
  | frozenReferent
  /-- One location a live activation's marked parameter holds in place accessed both through the
  parameter and by another route, and written by either (core.md §8.24, interp/alias.rs): noted at
  the access (`naNote`), the run's violation where it ends unless another monitor's ended it,
  after frozen-referent's (`frozenReport`, `haltStop`, `limitStop`). -/
  | noalias
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The monitor's name as weir prints it in `violation[<name>]`. -/
def Monitor.name : Monitor → String
  | .linear => "linear"
  | .explicitDrop => "explicit-drop"
  | .resume => "resume"
  | .cleanupEscape => "cleanup-escape"
  | .terminalReturn => "terminal-return"
  | .receiverLoan => "receiver-loan"
  | .borrowLiveness => "borrow-liveness"
  | .contCapture => "cont-capture"
  | .objectLiveness => "object-liveness"
  | .ambient => "ambient"
  | .shape => "shape"
  | .regionLiveness => "region-liveness"
  | .generation => "generation"
  | .frozenReferent => "frozen-referent"
  | .noalias => "noalias"

inductive Outcome
  /-- `shown` is weir's `show` of the value. -/
  | value (shown : String)
  /-- A root-raised abort unwound all of `main`. -/
  | unwind (msg : String)
  | halt (msg : String)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The four run categories of core.md §4; they are never conflated. -/
inductive RunResult
  | outcome (o : Outcome) (trace : List String)
  /-- `line` is the line of the expression evaluated last. -/
  | violation (m : Monitor) (detail : String) (line : Nat)
  | inconclusive
  | illFormed (what : String)
  deriving Repr, BEq, Inhabited

-- ---------------------------------------------------------------- machine state

/-- Where a place ends: a local's cell, a field of a handler instance's state, a whole object
(`self` in the drop glue of a fieldless struct), payload `j` of variant `v` of the enum stored at
`base` (a payload borrow: interp.rs's path `base.v:j`, walked again at each use), or field `f`
of the struct stored at `base` (interp.rs's path `base.f`, likewise walked again at each use;
`base` is already resolved through the borrows the place passed, as interp.rs's `resolve`). -/
inductive Loc
  | cell (c : Nat)
  | field (i : Nat) (f : String)
  | obj (o : Nat)
  | payload (base : Loc) (v : String) (j : Nat)
  | member (base : Loc) (f : String)
  /-- The contents of heap box `o` (interp.rs's `Root::Obj` of a boxed object; S6 R4). -/
  | box (o : Nat)
  deriving Repr, BEq, Inhabited

/-- The storage a place starts at. -/
def Loc.root : Loc → Loc
  | .payload b _ _ => b.root
  | .member b _ => b.root
  | l => l

/-- Equality of places, structurally (`Loc` has no lawful `BEq`). -/
def Loc.eqb : Loc → Loc → Bool
  | .cell c, .cell d => c == d
  | .field i f, .field j g => i == j && f == g
  | .obj o, .obj p => o == p
  | .box o, .box p => o == p
  | .payload a x j, .payload b y k => a.eqb b && x == y && j == k
  | .member a f, .member b g => a.eqb b && f == g
  | _, _ => false

/-- `a` lies in `b`: it is `b`, or a payload or field of a place that lies in `b`. Two places meet
when one lies in the other (frozen-referent: a write of either is seen by a walk to the other). -/
def Loc.within (a b : Loc) : Bool :=
  a.eqb b || match a with
    | .payload a' _ _ => a'.within b
    | .member a' _ => a'.within b
    | _ => false

/-- Where in handler state a borrow made of or through it lies (interp/place.rs `Lies`): in storage
no handle owns, reached through an `&mut` the state holds that was made outside it (`open`), in the
state's own storage, its fields and what its boxes hold (`own`, `Freeze.state`), or past a handle
the state holds (`handle`). -/
inductive Lies
  | open
  | own
  | handle
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Where a borrow's walk ended, for frozen-referent (interp/place.rs `Past`): in no handle's
storage (`no`), past a region cell or pool node (`handle`, `FREE`'s old meaning: no borrow freezes
it), or of or through handler state, and where in it (`state lies`). -/
inductive Past
  | no
  | handle
  | state (lies : Lies)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An instance past `INTERNED` (interp/place.rs `NO_INST`), which `Insts` cannot name. -/
def noInst : Nat := 2 ^ 32 - 1

/-- Instance `i` as `Access.inst` and `Zone.state` name it (interp/place.rs `inst_id`): `noInst`
from `2 ^ 31` on, where interp's `Insts` tags an index into its table of sets (`INTERNED`). -/
def instId (i : Nat) : Nat := if i < 2 ^ 31 then i else noInst

/-- The instances whose state a borrow was made of or through, or a walk passed (interp/place.rs
`Insts`, `Access.inst`, `Zone.state`): distinct, in the order passed (interp keeps two in place and
interns three or more in its process-wide table `SETS`, which names each set by one index, so a
list of any length is what it names); `[]` (interp's `NONE`) when none. `[]` is never fresh
(`Access.fresh`) and names no instance receiver-loan checks (`checkAccess`). -/
abbrev Insts := List Nat

/-- Instance `j` alone (interp/place.rs `Insts::one`): `[]` for `noInst`. -/
def Insts.one (j : Nat) : Insts := if j == noInst then [] else [j]

/-- Adds the instances `b` names to `out`, in order, skipping one already there (interp/place.rs
`Insts::and`: its loop over two in place, and over the interned sets' ids). -/
def Insts.add (out : Insts) : List Nat → Insts
  | [] => out
  | j :: b => if out.contains j then out.add b else (out ++ [j]).add b

/-- The instances of `a` and then of `b` (interp/place.rs `Insts::and`): `[]` if either names
none. -/
def Insts.and (a b : Insts) : Insts := if a.isEmpty || b.isEmpty then [] else a.add b

/-- What a borrow remembers of its making (interp/place.rs `Access`; its `write` is `Value.ref`'s):
the run's write stamp when it was taken (`epoch`), where its walk ended (`past`), the instances of
or through whose state it was made, each with its clause entries when the borrow was taken (`inst`,
interp's `Insts`; `[]` unless `Past.state`), for a borrow rooted at handler state, its root
instance's clause entries then (`seen`), and whether a `finally` running above every clause on the
stack made it of or through a `shared` instance's state (`fin`, interp's `Access::fin`; `zoneAccess`).
The interpreter stamps a clause entry on the write clock and compares `entered[i] > epoch` for the
root instance and each recorded one; an entry's stamp is later than every borrow taken before it
and no later than any taken after, so each count compared with the instance's gives the same
answers (receiver-loan: `checkAccess`; freshness: `Access.fresh`). A reference no walk made
(`alloc_ref`'s) is `unstamped`. -/
structure Access where
  epoch : Nat
  past : Past := .no
  inst : List (Nat × Nat) := []
  seen : Nat := 0
  fin : Bool := false
  /-- The reference's own provenance tag (per-borrow tags, docs/research/per-borrow-tags.md): each
  borrow a walk makes gets a fresh child of the tag of the reference the walk passed last
  (`epochOf`, `Zone.via`; `0` above the first), a copy of an `&mut` a fresh child of its own
  (`copyV`), and an activation each parameter native code marks a fresh child of its argument's
  (`naEnter`); a reference no walk made (`alloc_ref`'s) has `0`. Interp's `Place::via` (core.md
  §8.24) is the tag's nearest activation ancestor, so "based on the parameter" is still "a
  descendant of its tag" (`descends`). -/
  via : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The instances an access records (interp/place.rs `Access::inst`), without their counts. -/
def Access.insts (a : Access) : Insts := a.inst.map (·.1)

/-- A reference no walk made (interp/place.rs `Access::unstamped`): taken before any write, in no
handle's storage. -/
def Access.unstamped : Access := { epoch := 0 }

inductive Value
  | unit
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  /-- A fieldless struct; its identity carries the destroyed/leaked flags. -/
  | obj (o : Nat)
  /-- A struct with fields: its identity, and its fields' values in declaration order (`none`
  once moved out). -/
  | fobj (o : Nat) (fields : List (Option Value))
  /-- `&p`, already resolved through the borrows it passed: what it remembers of its making
  (`Access`), and `write` whether it is `&mut p` or a `match &mut` binder's (receiver-loan,
  frozen-referent; interp.rs `Access`). -/
  | ref (l : Loc) (a : Access) (write : Bool)
  | cont (k : Nat)
  | queue (q : Nat)
  /-- A value of enum `ty` of variant `v`: its payloads, `none` once moved out. interp.rs gives
  it an object identity, which nothing in the fragment observes: a payload borrow names the
  storage holding the enum, and a bitcopy enum is copied whole. -/
  | enum (ty v : String) (payload : List (Option Value))
  /-- A box (S6 R4, in an arena's region from R5): object `o`, whose flags say whether it was
  reclaimed or leaked and which holds the boxed value (`Obj.content`). An arena owner (S6 R5,
  interp.rs `Value::Owner`) is one too, of an object of type `ownerTy` that holds nothing: like a
  box it moves and is never copied, and no invariant of W₂–W₄ admits one. -/
  | box (o : Nat)
  /-- A `Gen` handle (S6 R6, interp.rs `Value::Gen`): slot `slot` of pool region `r` at
  generation `gen`. It is copied, and no invariant of W₂–W₄ admits one. -/
  | gen (r slot gen : Nat)
  deriving Repr, BEq, Inhabited

inductive Bind
  | cell (c : Nat)
  | cap (i : Nat)
  | selfInst (i : Nat)
  | selfObj (o : Nat)
  deriving Repr, BEq, Inhabited

/-- Innermost binding first. -/
abbrev Env := List (String × Bind)

def lookup (env : Env) (x : String) : Option Bind :=
  (env.find? (·.1 == x)).map (·.2)

inductive Payload
  /-- A `raise` op, caught at the `with` where its clause runs. -/
  | raise (op : String) (args : List Value)
  /-- `abort(v)` from a `fallible` clause: `v` is the `with`'s value. -/
  | abort (v : Value)
  | cancel
  deriving Repr, BEq, Inhabited

/-- An abort travelling to the `withBody` delimiter of instance `target`. -/
structure Unwind where
  target : Nat
  payload : Payload
  deriving Repr, BEq, Inhabited

def Unwind.name (u : Unwind) : String :=
  match u.payload with
  | .raise op _ => op
  | .abort _ => "abort"
  | .cancel => "cancel"

/-- What evaluated operands are for. -/
inductive Then
  | fn (f : FnDecl) (caps : List Nat)
  | perform (i : Nat) (op : String)
  | with_ (h : HandlerDecl) (c : String) (caps : List Nat) (body : Expr)
  | push (q : Place)
  /-- Builds a value of enum `ty` of variant `v` from its payloads. -/
  | variant (ty v : String)
  /-- Builds a struct `ty`: operand `i` initialises field `slots[i]` (`literal_slots`). -/
  | struct (ty : String) (slots : List Nat)
  /-- `alloc_ref(o, □)` (`leak = false`) or `leak_ref(o, □)` on `line` (S6 R5, interp/builtin.rs
  `Builtin::AllocRef`). -/
  | allocRef (leak : Bool) (o : Place) (line : Nat)
  /-- `gen_new(o, □)` on `line` (S6 R6, interp/region.rs `gen_op`). -/
  | genNew (o : Place) (line : Nat)
  /-- `gen_get[caps](□)`, `gen_set[caps](□, □)`: the `Panic` capabilities, resolved before the
  operands (none: the generation monitor on a stale handle). -/
  | genGet (caps : List Nat)
  | genSet (caps : List Nat)
  /-- `gen_free[caps](o, □)` on `line`, and `gen_live(o, □)`: the owner is read after the handle. -/
  | genFree (caps : List Nat) (o : Place) (line : Nat)
  | genLive (o : Place)
  deriving Repr, BEq, Inhabited

/-- Frames of the explicit continuation. -/
inductive Frame
  /-- `let x = □; body`. -/
  | let_ (x : String) (body : Expr) (env : Env)
  /-- The scope of locals: they end, in reverse, when it is left. -/
  | cells (cs : List Nat)
  | seq (b : Expr) (env : Env)
  | if_ (t e : Expr) (env : Env)
  | binR (op : BinOp) (rhs : Expr) (env : Env)
  | binL (op : BinOp) (lhs : Int)
  /-- Operands left to evaluate and those done, in order. -/
  | args (rest : List Expr) (done : List Value) (env : Env) (then_ : Then)
  | event
  | assign (p : Place) (env : Env)
  | abort (inst : Nat)
  | resume (k : String) (env : Env)
  | call (cells : List Nat)
  /-- `excl`: the clause holds its instance's receiver loan. -/
  | clause (inst : Nat) (op : String) (cells : List Nat) (excl : Bool)
  /-- Under a terminal clause: returning or unwinding through it is terminal-return. -/
  | terminal (op : String)
  /-- The delimiter: continuations capture up to and including it; unwinds stop here. -/
  | withBody (inst : Nat)
  /-- Completion of a `with`: `finally`, then deactivation. -/
  | withOuter (inst : Nat)
  /-- `finally` is running; `v` is the `with`'s value. -/
  | finally (inst : Nat) (v : Value)
  /-- Below resumed frames: gives the loan back to the clause that resumed. -/
  | resumeRet (inst : Nat) (loan : Bool) (cancel : Bool)
  | guard (g : Expr) (env : Env)
  /-- A guard or `finally` run as cleanup; `pending` continues when it returns. -/
  | cleanup (pending : Unwind)
  | dropBody (obj : Nat)
  /-- What a destroyed value's fields hold, destroyed in order (interp.rs `DestroyList`):
  `explicit` goes to the first item's glue, the rest resolve at the `destroy` site `env`. -/
  | destroyList (vs : List Value) (explicit : Option (List Nat)) (env : Env)
  /-- `match □ { … }` by value: the scrutinee's payloads go to the chosen arm's binders. -/
  | match_ (pats : List Pat) (bodies : List Expr) (env : Env)
  /-- `□.f` of a temporary: the field moves out, the rest is dropped (interp.rs `project`). -/
  | project (f : String)
  /-- Below the drop glue of a struct with fields, whose `self` is cell `c`: the fields the glue
  left there are destroyed in order (interp.rs `drop_fields`), resolving at the `destroy` site
  `env`. -/
  | glueFields (c : Nat) (env : Env)
  /-- `new[c] □` at the site `env`: the literal's value is boxed through `Alloc` instance `i`
  (interp.rs `Then::New`, `K::Alloced`). -/
  | alloc (i : Nat) (env : Env)
  /-- `new`'s value `v`, held while a user allocator's `alloc` clause runs above (S6 R7,
  interp.rs `K::Alloced`): boxed when the clause returns its block; an abort out of the clause
  destroys it at the site `env`, as the allocation's own operand (R-Edge clause 11). -/
  | allocated (v : Value) (env : Env)
  /-- Below the destruction of box `o`'s contents: its storage is reclaimed through a `Free`
  found in `explicit`, else at the `destroy` site `env` (interp.rs `ListEnd::Reclaim`,
  `reclaim`); it stays below a user `free` clause it runs, so an abort out of that clause escapes
  drop glue (S6 R7). -/
  | reclaim (o : Nat) (explicit : Option (List Nat)) (env : Env)
  /-- The release of tracked or pool region `r` (S6 R6, interp/drop.rs `destroy` of an owner,
  `ListEnd::Release`): its registered values left, newest first, each destroyed with `explicit`
  and the `destroy` site `env`, then the region is released, recorded at `line`. -/
  | release (r line : Nat) (vs : List Value) (explicit : Option (List Nat)) (env : Env)
  /-- The operand a trapping built-in owns while its `Panic` op runs (interp.rs `K::Trapped`):
  an abort that unwinds it destroys it with the capabilities `env` resolves (R-Edge clause 11). -/
  | trapped (v : Value) (env : Env)
  deriving Repr, BEq, Inhabited

inductive InstKind
  /-- A root handler of `main`, by effect. -/
  | root (effect : String)
  | user (h : HandlerDecl) (caps : List Nat)
  deriving Repr, BEq, Inhabited

structure Inst where
  kind : InstKind
  effect : String
  active : Bool
  fields : List (String × Option Value)
  /-- An exclusive clause of the instance is running and holds its receiver loan. -/
  loan : Bool
  /-- Clauses entered so far, which a borrow of or through the state remembers (`Access.seen`;
  interp.rs `M::entered`, the stamp of the latest entry, gives the same answers). -/
  entries : Nat
  deriving Repr, BEq, Inhabited

inductive ContState
  | fresh | resumed | cancelled
  deriving Repr, BEq, DecidableEq, Inhabited

structure Cont where
  /-- `none` once resumed or cancelled. -/
  frames : Option (List Frame)
  inst : Nat
  state : ContState
  deriving Repr, BEq, Inhabited

structure Cell where
  name : String
  /-- `none` once moved out. -/
  val : Option Value
  /-- `false` once its scope ended: a read through a borrow is then borrow-liveness. -/
  live : Bool
  deriving Repr, BEq, Inhabited

structure Obj where
  ty : String
  destroyed : Bool
  /-- `forget`/`discard` gave up ownership without destruction. -/
  leaked : Bool
  /-- A box's contents (S6 R4), or the value `alloc_ref`/`leak_ref` placed in a region cell (S6
  R5); `none` for every other object, and once moved, reclaimed or freed with its region. -/
  content : Option Value := none
  deriving Repr, BEq, Inhabited

inductive Mode
  | eval (e : Expr) (env : Env)
  | ret (v : Value)
  | unwind (u : Unwind)
  deriving Repr, BEq, Inhabited

/-- A region's class (interp/region.rs `RegionClass`; S6 R6): an arena, a tracked arena or a
pool. -/
inductive RegionClass
  | arena | tracked | pool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A pool slot (interp/region.rs `PoolSlot`): its generation, the node it holds, and whether it
is quarantined (its generation reached `u32::MAX`, so it is never reused). -/
structure Slot where
  gen : Nat
  obj : Option Nat
  quarantined : Bool := false
  deriving Repr, BEq, Inhabited

/-- An owner's region (S6 R5, interp/region.rs `Region`): its owner object, the `Alloc` instance
`arena[c]()` was given (its backing), whether it was released, and the objects placed in it:
boxes (`new[o.alloc]`) and the cells `alloc_ref`/`leak_ref` place values in. The heap is no
region: it is never released. A tracked arena or pool (S6 R6) destroys at its release the cells
`alloc_ref` and `gen_new` placed in it, newest first (interp/region.rs `tracked`: every cell of
`objs` that `leak_ref` did not give up), and a pool has its slot table and the slots `gen_free`
gave back (`freeList`, the last reused first). It records whether it holds a chunk its backing
gave it (interp/storage.rs `OwnerStore.chunks`, decision 3781) -/
structure Region where
  owner : Nat
  backing : Nat
  released : Bool := false
  objs : List Nat := []
  cls : RegionClass := .arena
  slots : List Slot := []
  freeList : List Nat := []
  chunk : Bool := false
  deriving Repr, BEq, Inhabited

/-- A live activation's marked parameter (interp/alias.rs `Act`, core.md §8.24): its tag, its
referent's place (`Loc`, resolved through the borrows its argument passed), the parameter's cell,
whose end ends the activation (`naEndCell`), what a hit names, whether it is `noalias readonly`
(checked as a `noalias` one), and every access during the activation of a location meeting the
referent: where, whether through the parameter (its tag's descendants), whether a write. -/
structure Act where
  tag : Nat
  loc : Loc
  cell : Nat
  who : String
  param : String
  readonly : Bool
  seen : List (Loc × Bool × Bool) := []
  deriving Repr, BEq, Inhabited

structure State where
  prog : Program
  mode : Mode
  /-- The frame stack, top first. -/
  k : List Frame
  cells : List Cell
  objs : List Obj
  insts : List Inst
  conts : List Cont
  queues : List (List Value)
  trace : List String
  /-- Answers for the first `coin()`s; later ones answer `false`. -/
  forced : List Bool
  /-- Every `coin()` answer so far. -/
  made : List Bool
  /-- Line of the expression evaluated last. -/
  line : Nat
  regions : List Region := []
  /-- Region capability instances (`o.alloc`/`o.free`, interp/env.rs `cap_arg`): the instance,
  its region, and the line of the expression whose capability list named it. -/
  regionInsts : List (Nat × Nat × Nat) := []
  /-- Locals declared holding an owner: the cell and the `let`'s line. -/
  ownerDecls : List (Nat × Nat) := []
  /-- The walk record (research/s6-kernel-regions.md §2.4): each release of a region and each run
  of a backing, with the line of the drop point or of the expression that allocated. -/
  visits : List (String × Nat) := []
  /-- Frozen-referent (decision 6500, interp/place.rs `stamp_write`): every program write so far
  (`writeLoc`), newest first, as the place it reached, handler state's included (interp.rs
  `Inst::stamps`). A write's stamp is its position counted from the oldest, from 1, so the run's
  write stamp is the log's length, which a borrow records (`epochOf`). -/
  writes : List Loc := []
  /-- The run's first frozen-referent hit, its detail and line (interp.rs `M::frozen`): noted,
  not raised (`frozenAt`). -/
  frozen : Option (String × Nat) := none
  /-- The provenance tree, one tag per borrow (interp/alias.rs `Na::parent` keeps only the
  activations' tags, the projection of this tree on them): tag `t ≥ 1`'s parent at index `t - 1`,
  tag `0` the root; the next tag is the length plus one (`naFresh`). Never shrunk: a tag older
  than every live activation's is never walked (`descends`), so keeping it changes no answer. -/
  parent : List Nat := []
  /-- Beside `writes` and aligned with it, newest first: the tag each logged write went through
  (`Zone.via` where `writeLoc`'s walk ended). -/
  writeVia : List Nat := []
  /-- The live activations with a marked parameter, oldest first (interp/alias.rs `Na::acts`). -/
  acts : List Act := []
  /-- The run's first `noalias` hit, its detail and line (interp/alias.rs `Na::hit`): noted, not
  raised (`naNote`). -/
  noalias : Option (String × Nat) := none
  deriving Repr, Inhabited

/-- One transition. -/
inductive Step
  | next (s : State)
  | final (o : Outcome) (trace : List String)
  /-- A monitor fired: the machine is stuck. -/
  | stuck (m : Monitor) (detail : String) (line : Nat)
  | illFormed (what : String)
  /-- A borrow cycle followed by `push`/`pop`/`drop_empty`. -/
  | inconclusive
  deriving Inhabited

/-- Why a transition stopped early. -/
inductive Stop
  | halt (msg : String) (trace : List String)
  | viol (m : Monitor) (detail : String)
  | ill (what : String)
  /-- A reference cycle (inconclusive). -/
  | limit

abbrev M := StateT State (Except Stop)

-- ---------------------------------------------------------------- helpers

def upd {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | a :: l, 0, f => f a :: l
  | a :: l, n + 1, f => a :: upd l n f

def viol {α : Type} (m : Monitor) (d : String) : M α := throw (.viol m d)

/-- A halt (`Panic`, `Fatal`, `Process`, a queue misuse) with trace `tr`, unless the run noted a
frozen-referent hit, which then is its violation (decision 6500, interp/place.rs `frozen_report`:
the hit stands where the run ends but by another monitor's violation), else a `noalias` hit
(interp/alias.rs `na_report`, after `frozen_report`). The model's `M` drops the state at a throw,
so the hits are read here, where the halt is thrown. -/
def haltStop {α : Type} (m : String) (tr : List String) : M α := do
  match (← get).frozen with
  | some (d, _) => throw (.viol .frozenReferent d)
  | none =>
    match (← get).noalias with
    | some (d, _) => throw (.viol .noalias d)
    | none => throw (.halt m tr)

/-- A reference cycle, which interp.rs follows until its fuel runs out (inconclusive), unless the
run noted a frozen-referent or `noalias` hit, which then is its violation (as `haltStop`). -/
def limitStop {α : Type} : M α := do
  match (← get).frozen with
  | some (d, _) => throw (.viol .frozenReferent d)
  | none =>
    match (← get).noalias with
    | some (d, _) => throw (.viol .noalias d)
    | none => throw .limit
def ill {α : Type} (w : String) : M α := throw (.ill w)

def findStruct (p : Program) (n : String) : Option StructDecl := p.structs.find? (·.name == n)
def findHandler (p : Program) (n : String) : Option HandlerDecl := p.handlers.find? (·.name == n)
def findFn (p : Program) (n : String) : Option FnDecl := p.fns.find? (·.name == n)
def findEnum (p : Program) (n : String) : Option EnumDecl := p.enums.find? (·.name == n)
/-- The enum declaring variant `v`, and the variant. -/
def findVariant (p : Program) (v : String) : Option (EnumDecl × VariantDecl) :=
  p.enums.findSome? fun e => (e.variants.find? (·.name == v)).map (e, ·)

/-- What the root supplies by effect, as src/prelude.rs `ROOT`. -/
def rootEffects : List String :=
  ["Panic", "Fatal", "Process", "Throw", "Signal", "Stderr", "Stdout", "Alloc", "Free"]

def push (f : Frame) : M Unit := modify fun s => { s with k := f :: s.k }

def cellAt (c : Nat) : M Cell := do
  match (← get).cells[c]? with
  | some x => pure x
  | none => ill "internal: no such cell"

def objAt (o : Nat) : M Obj := do
  match (← get).objs[o]? with
  | some x => pure x
  | none => ill "internal: no such object"

def instAt (i : Nat) : M Inst := do
  match (← get).insts[i]? with
  | some x => pure x
  | none => ill "internal: no such instance"

def contAt (c : Nat) : M Cont := do
  match (← get).conts[c]? with
  | some x => pure x
  | none => ill "internal: no such continuation"

def queueAt' (q : Nat) : M (List Value) := do
  match (← get).queues[q]? with
  | some x => pure x
  | none => ill "internal: no such queue"

def modifyCell (c : Nat) (f : Cell → Cell) : M Unit :=
  modify fun s => { s with cells := upd s.cells c f }
def modifyObj (o : Nat) (f : Obj → Obj) : M Unit :=
  modify fun s => { s with objs := upd s.objs o f }
def modifyInst (i : Nat) (f : Inst → Inst) : M Unit :=
  modify fun s => { s with insts := upd s.insts i f }
def modifyCont (c : Nat) (f : Cont → Cont) : M Unit :=
  modify fun s => { s with conts := upd s.conts c f }

def newCell (x : String) (v : Value) : M Nat :=
  modifyGet fun s => (s.cells.length, { s with cells := s.cells ++ [⟨x, some v, true⟩] })

def newObj (ty : String) : M Nat :=
  modifyGet fun s => (s.objs.length, { s with objs := s.objs ++ [⟨ty, false, false, none⟩] })

def newInst (kind : InstKind) (effect : String) (fields : List (String × Option Value)) : M Nat :=
  modifyGet fun s =>
    (s.insts.length, { s with insts := s.insts ++ [⟨kind, effect, true, fields, false, 0⟩] })

def newCont (frames : List Frame) (inst : Nat) : M Nat :=
  modifyGet fun s =>
    (s.conts.length, { s with conts := s.conts ++ [⟨some frames, inst, .fresh⟩] })

def newQueue : M Nat :=
  modifyGet fun s => (s.queues.length, { s with queues := s.queues ++ [[]] })

def emit (t : String) : M Unit := modify fun s => { s with trace := s.trace ++ [t] }

/-- `coin()`: the forced answer, else `false`; every answer is recorded. -/
def choose : M Bool :=
  modifyGet fun s =>
    let b := s.forced[s.made.length]?.getD false
    (b, { s with made := s.made ++ [b] })

/-- The type of an arena owner's object (S6 R5); weir shows an owner as `<region>`. -/
def ownerTy : String := "<region>"

/-- The type of the object `alloc_ref`/`leak_ref` place a value in (interp/place.rs
`ObjKind::Cell`; weir places a struct's own object instead, which nothing here observes). -/
def cellTy : String := "<cell>"

def isOwner (s : State) (o : Nat) : Bool := (s.objs[o]?.map (·.ty)) == some ownerTy

/-- The region owner object `o` owns. -/
def ownedRegion (s : State) (o : Nat) : Option Nat := s.regions.findIdx? (·.owner == o)

/-- Owner object `o` owns a tracked arena or pool not yet released, which only its `destroy`
releases (interp/region.rs `unreleased_owner`, S6 R6). -/
def unreleasedOwner (s : State) (o : Nat) : Bool :=
  match (ownedRegion s o).bind (s.regions[·]?) with
  | some reg => reg.cls != .arena && !reg.released
  | none => false

/-- The node slot `slot` of region `reg` holds at generation `g`, unless the handle is stale
(interp/region.rs `PoolTable::get`). -/
def slotNode (reg : Region) (slot g : Nat) : Option Nat :=
  match reg.slots[slot]? with
  | some sl => if !sl.quarantined && sl.gen == g then sl.obj else none
  | none => none

/-- The region object `o` is placed in. -/
def regionOfObj (s : State) (o : Nat) : Option Nat := s.regions.findIdx? (·.objs.contains o)

/-- The region a region capability instance serves, and the line where it was made. -/
def instRegion (s : State) (i : Nat) : Option (Nat × Nat) :=
  (s.regionInsts.find? (·.1 == i)).map (·.2)

/-- The type of the object a `Layout` request is (S6 R7): interp.rs's `Layout` struct, whose
`usize` fields nothing in the fragment reads, so it is an identity that moves. A block `Mem` is
`()`: interp.rs copies a `Value::Mem` as it does `()`, and only the `raw` monitor, outside the
fragment, reads its address and size. -/
def layoutTy : String := "Layout"

/-- Whether instance `i` serves the heap (interp.rs `Inst::region`, `free_cap`'s region test): a
root `Alloc`/`Free`, or a user allocator whose `region c` (S6 R7) names a capability serving it.
A region capability serves its owner's region, and a user allocator without `region` one of its
own (interp.rs `install`). `n` bounds the chain by the number of instances. -/
def servesHeap (s : State) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    (instRegion s i).isNone && match (s.insts[i]?.map (·.kind) : Option InstKind) with
    | some (.root e) => includesEffect e "Free"
    | some (.user h caps) =>
      match h.regionFrom.bind fun c => (h.caps.findIdx? (·.name == c)).bind (caps[·]?) with
      | some k => servesHeap s n k
      | none => false
    | none => false

/-- Whether a `with o { … }` of region `r` encloses `env` (interp/env.rs `activated`); the
activation binds the keyword `with`, which names no binder. -/
def activated (env : Env) (r : Nat) : Bool := env.any (· == ("with", .selfObj r))

def regionAt (r : Nat) : M Region := do
  match (← get).regions[r]? with
  | some x => pure x
  | none => throw (.ill "internal: no such region")

def modifyRegion (r : Nat) (f : Region → Region) : M Unit :=
  modify fun s => { s with regions := upd s.regions r f }

def placeIn (o r : Nat) : M Unit := modifyRegion r fun x => { x with objs := x.objs ++ [o] }

def visit (kind : String) (line : Nat) : M Unit :=
  modify fun s => { s with visits := s.visits ++ [(kind, line)] }

/-- Rust's `{:?}` of a string. -/
def escapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.toNat == 0 then "\\0"
  else if c.toNat < 0x20 || c.toNat == 0x7f then
    "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
  else c.toString

def debugStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

/-- weir's `show`. -/
def showValue (s : State) : Value → String
  | .unit => "()"
  | .int n => toString n
  | .bool b => toString b
  | .str x => debugStr x
  | .obj o => (s.objs[o]?.map (·.ty)).getD "?" ++ " { .. }"
  | .fobj o _ => (s.objs[o]?.map (·.ty)).getD "?" ++ " { .. }"
  | .ref .. => "<ref>"
  | .cont _ => "<cont>"
  | .queue _ => "<queue>"
  | .enum _ v ps => if ps.isEmpty then v else v ++ "(..)"
  -- interp.rs shows a box as its contents' object.
  | .box o =>
    if isOwner s o then "<region>" else
    match s.objs[o]?.bind (·.content) with
    | some (.obj c) | some (.fobj c _) => (s.objs[c]?.map (·.ty)).getD "?" ++ " { .. }"
    | some (.enum _ v ps) => if ps.isEmpty then v else v ++ "(..)"
    | _ => "?"
  | .gen .. => "<gen>"

def showV (v : Value) : M String := do pure (showValue (← get) v)

/-- `i64` wrapping arithmetic, as interp.rs. -/
def wrap (n : Int) : Int := (n + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

-- ---------------------------------------------------------------- destruction kinds

def isLinear (p : Program) (ty : String) : Bool :=
  (findStruct p ty).any (·.destr == .linear)

/-- R-NeedsDrop for a fieldless struct: linear or with drop glue. -/
def needsDrop (p : Program) (ty : String) : Bool :=
  (findStruct p ty).any fun s => s.destr == .linear || s.drop.isSome

def bitcopy (p : Program) (ty : String) : Bool := (findStruct p ty).any (·.copy)

/-- What its destruction must reach, of a type held by value (`Index::owns` non-empty): a
linear or glue struct, a linear enum, a continuation, a queue or a tracked arena or pool owner
(S6 R6), through fields and payloads. W-Type rejects a type holding itself by value, so the
number of declarations bounds the walk. -/
def ownsT (p : Program) : Nat → Ty → Bool
  | _, .cont .. | _, .queue .. | _, .tracked .. | _, .pool .. => true
  | 0, _ => false
  | k + 1, .struct s => (findStruct p s).any fun sd =>
    sd.destr == .linear || sd.drop.isSome || sd.fields.any (ownsT p k ·.ty)
  | k + 1, .enum x => (findEnum p x).any fun e =>
    e.destr == .linear || e.variants.any (·.payload.any (ownsT p k))
  | _, _ => false

/-- R-NeedsDrop for any struct (interp.rs `decl_needs_drop`): linear, with drop glue, or a field
that needs drop. -/
def needsDropT (p : Program) (ty : String) : Bool :=
  ownsT p (p.structs.length + p.enums.length + 1) (.struct ty)

def enumLinear (p : Program) (ty : String) : Bool := (findEnum p ty).any (·.destr == .linear)

/-- R-NeedsDrop for an enum (interp.rs `unmet` of a non-generic enum, `Index::needs_drop`):
linear, or a payload type that needs drop. The fragment has no recursive enum, so the number of
enums bounds the recursion. -/
def enumNeedsDrop (p : Program) (ty : String) : Bool :=
  go p.enums.length ty
where
  go : Nat → String → Bool
  | 0, _ => false
  | n + 1, ty => (findEnum p ty).any fun e => e.destr == .linear || e.variants.any fun v =>
    v.payload.any fun t => match t with
      | .struct s => needsDropT p s
      | .enum x => go n x
      | .cont .. | .queue .. => true
      | _ => false

-- ---------------------------------------------------------------- scope-exit monitors

/-- Whether a box's contents are of a linear type (interp.rs `unmet` of a boxed object). -/
def contentLinear : Option Value → M Bool
  | some (.obj o) | some (.fobj o _) => do pure (isLinear (← get).prog (← objAt o).ty)
  | some (.enum ty _ _) => do pure (enumLinear (← get).prog ty)
  | _ => pure false

/-- What giving up `v` unconsumed with its region violates (interp/drop.rs `unmet_val`). -/
def unmetVal : Value → M (Option Monitor)
  | .obj o | .fobj o _ => do
    let ob ← objAt o
    let p := (← get).prog
    if ob.destroyed || ob.leaked then pure none
    else if isLinear p ob.ty then pure (some .linear)
    else if needsDropT p ob.ty then pure (some .explicitDrop)
    else pure none
  | .enum ty _ _ => do
    let p := (← get).prog
    if enumLinear p ty then pure (some .linear)
    else if enumNeedsDrop p ty then pure (some .explicitDrop)
    else pure none
  | .cont c => do pure (if (← contAt c).state == .fresh then some .linear else none)
  | .queue _ => pure (some .linear)
  -- An owner owes its release while it is a tracked arena's or pool's (S6 R6).
  | .box o => do
    let s ← get
    if isOwner s o then return (if unreleasedOwner s o then some .explicitDrop else none)
    let ob ← objAt o
    if ob.destroyed || ob.leaked then pure none
    else if ← contentLinear ob.content then pure (some .linear)
    else pure (some .explicitDrop)
  | _ => pure none

/-- An allocation through region capability instance `i` of region `r` (interp.rs `perform` on
an `InstKind::Region`): the instance is active and its region live. -/
def allocThrough (i r : Nat) : M Unit := do
  let inst ← instAt i
  if !inst.active then
    viol .ambient s!"`alloc` performed on an inactive `{inst.effect}` handler"
  if (← regionAt r).released then viol .regionLiveness "an allocation through a released region"

/-- Region `r`'s backing runs once (research §2.3): an `alloc` (`take`: `owner_take`, a chunk,
node or table) or a `free` (`backing_free`), recorded at `line`. The root's does nothing
observable; a region capability's is an operation on that region in turn (`perform` on an
`InstKind::Region`): an `alloc` finds it live and active and bumps in it, taking that region's
own first chunk (decision 3781), a `free` only finds it live. A user allocator's would run its
clause in the middle of the transition, which the machine does not do, so the fragment keeps
owners beside user allocators out (decision 3782). `n` bounds the chain by the number of
regions. -/
def backingRun (take : Bool) (line : Nat) : Nat → Nat → M Unit
  | 0, _ => pure ()
  | n + 1, r => do
    visit "backing" line
    let b := (← regionAt r).backing
    match instRegion (← get) b with
    | some (r', made) =>
      if take then
        allocThrough b r'
        if !(← regionAt r').chunk then
          modifyRegion r' fun x => { x with chunk := true }
          backingRun true made n r'
      else if (← regionAt r').released then
        viol .regionLiveness "an allocation through a released region"
    | none =>
      match (← instAt b).kind with
      | .root _ => pure ()
      | .user h _ => ill s!"`{h.name}` backs a region owner, which the machine does not run"

/-- An allocation into region `r` on `line` (`owner_alloc`): its backing gives it a chunk at the
first one, and none after (decision 3781: every fragment allocation fits that chunk). -/
def ensureChunk (line r : Nat) : M Unit := do
  if !(← regionAt r).chunk then
    modifyRegion r fun x => { x with chunk := true }
    backingRun true line (← get).regions.length r

/-- One `alloc` of region `r`'s backing, for a chunk, node or table (`owner_take`). -/
def backingAlloc (line r : Nat) : M Unit := do backingRun true line (← get).regions.length r

/-- One `free` of region `r`'s backing (`backing_free`). -/
def backingFree (line r : Nat) : M Unit := do backingRun false line (← get).regions.length r

/-- At region `r`'s release, its chunk goes back to its backing if it took one
(`release_owner_storage`). -/
def giveChunk (line r : Nat) : M Unit := do
  if (← regionAt r).chunk then backingFree line r

/-- Region `r` is released at the drop point on `line` (interp/region.rs `finish_release`): an
owned box in it, or one a live cell of it holds, is region-liveness; a value left in it that must
be destroyed is linear or explicit-drop; then its objects' contents are freed and its backing takes
the storage back. -/
def releaseRegion (line r : Nat) : M Unit := do
  let reg ← regionAt r
  if reg.released then return
  visit "release" line
  modifyRegion r fun x => { x with released := true }
  let live (o : Nat) : M Bool := do
    let ob ← objAt o
    pure !(ob.destroyed || ob.leaked)
  for o in reg.objs do
    let ob ← objAt o
    let held ← match ob.content with
      | some (.box b) => live b
      | _ => pure false
    if (← live o) && (ob.ty != cellTy || held) then
      viol .regionLiveness "a region is released while an owned allocation in it is live"
  for o in reg.objs do
    let ob ← objAt o
    if ob.ty == cellTy && !(ob.destroyed || ob.leaked) then
      let s ← get
      let ty := match ob.content with
        | some (.obj c) | some (.fobj c _) => ((s.objs[c]?).map Obj.ty).getD cellTy
        | _ => cellTy
      match ← unmetVal' ob.content with
      | some .linear =>
        viol .linear s!"linear `{ty}` is unconsumed when its region is released"
      | some m => viol m s!"`{ty}` is released with its region without being destroyed"
      | none => pure ()
  for o in reg.objs do modifyObj o fun x => { x with content := none }
  giveChunk line r
where
  unmetVal' : Option Value → M (Option Monitor)
  | some v => unmetVal v
  | none => pure none

/-- Owner object `o` is dropped or destroyed on `line`: its region is released. -/
def releaseOwner (line o : Nat) : M Unit := do
  match ownedRegion (← get) o with
  | some r => releaseRegion line r
  | none => ill "internal: an owner without a region"

/-- Owner object `o`, held as `name`, is dropped on `line`: a tracked arena or pool owner not yet
released is explicit-drop (only its `destroy` runs its release, S6 R6); any other is released
(interp/drop.rs `dropped` of `Value::Owner`). -/
def dropOwner (line : Nat) (name : String) (o : Nat) : M Unit := do
  if unreleasedOwner (← get) o then viol .explicitDrop s!"region `{name}` is not released"
  releaseOwner line o

mutual
/-- Whether a field or payload of `v`, at any depth, is a box, which an owner it holds is. -/
def holdsBox : Value → Bool
  | .fobj _ fs => holdsBoxPs fs
  | .enum _ _ ps => holdsBoxPs ps
  | _ => false
def holdsBoxPs : List (Option Value) → Bool
  | [] => false
  | some (.box _) :: _ => true
  | some v :: ps => holdsBox v || holdsBoxPs ps
  | none :: ps => holdsBoxPs ps
end

mutual
/-- The arena owners a struct or enum holds are released where it is dropped, in declaration
order (interp/drop.rs `drop_inline`, R-Owner clause 13). -/
def releaseHeld (line : Nat) (name : String) : Value → M Unit
  | .fobj _ fs => releaseHeldPs line name fs
  | .enum _ _ ps => releaseHeldPs line name ps
  | .box o => do if isOwner (← get) o then dropOwner line name o
  | _ => pure ()
def releaseHeldPs (line : Nat) (name : String) : List (Option Value) → M Unit
  | [] => pure ()
  | none :: ps => releaseHeldPs line name ps
  | some v :: ps => do releaseHeld line name v; releaseHeldPs line name ps
end

/-- What a value dropped at a frame exit or unwind owes itself (interp.rs `dropped`); the owners
its fields hold are `droppedAt`'s. -/
def droppedOwn (name : String) : Value → M Unit
  | .obj o => do
    let s ← get
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return
    match findStruct s.prog ob.ty with
    | none => pure ()
    | some sd =>
      if sd.destr == .linear then
        viol .linear s!"linear `{name}: {ob.ty}` is unconsumed at scope exit"
      else if needsDrop s.prog ob.ty then
        viol .explicitDrop s!"`{name}: {ob.ty}` is still owned at scope exit"
  | .cont c => do
    if (← contAt c).state == .fresh then
      viol .resume s!"continuation `{name}` is dropped unconsumed"
  | .queue q => do
    if !(← queueAt' q).isEmpty then
      viol .resume s!"queue `{name}` is dropped holding continuations"
    else
      viol .linear s!"linear queue `{name}` is unconsumed at scope exit"
  | .enum ty _ _ => do
    let p := (← get).prog
    if enumLinear p ty then viol .linear s!"linear `{name}: {ty}` is unconsumed at scope exit"
    else if enumNeedsDrop p ty then viol .explicitDrop s!"`{name}: {ty}` is still owned at scope exit"
  | .fobj o _ => do
    let s ← get
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return
    match findStruct s.prog ob.ty with
    | none => pure ()
    | some sd =>
      if sd.destr == .linear then
        viol .linear s!"linear `{name}: {ob.ty}` is unconsumed at scope exit"
      else if needsDropT s.prog ob.ty then
        viol .explicitDrop s!"`{name}: {ob.ty}` is still owned at scope exit"
  -- A box owes its `destroy` whatever it holds; a linear one is linear's (interp.rs `unmet`).
  -- An owner is released here, at the line evaluated last (interp/drop.rs `dropped`).
  | .box o => do
    if isOwner (← get) o then
      dropOwner (← get).line name o
      return
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return
    if ← contentLinear ob.content then
      viol .linear s!"linear `{name}`, a box, is unconsumed at scope exit"
    viol .explicitDrop s!"`{name}`, a box, is still owned at scope exit"
  | _ => pure ()

/-- `dropped`, where an owner's release is recorded at `line` of the state (§2.4). -/
def droppedAt (line : State → Nat) (name : String) : Value → M Unit
  | .box o => do
    let s ← get
    if isOwner s o then dropOwner (line s) name o else droppedOwn name (.box o)
  | v => do
    droppedOwn name v
    if holdsBox v then releaseHeld (line (← get)) name v

/-- A value dropped at a frame exit or unwind (interp.rs `dropped`), at the line evaluated last. -/
def dropped (name : String) (v : Value) : M Unit := droppedAt (·.line) name v

theorem droppedAt_eq {line : State → Nat} {name : String} {v : Value} (h : ∀ o, v ≠ .box o)
    (hb : holdsBox v = false) : droppedAt line name v = droppedOwn name v := by
  cases v <;> first | exact absurd rfl (h _) | simp [droppedAt, hb]

def dropAll (name : String) (vs : List Value) : M Unit := do
  for v in vs do dropped name v

/-! ### `noalias` (core.md §8.24, interp/alias.rs) -/

/-- Whether a type is plain data (src/native/lower/layout.rs `plain_reach`), its named types
judged by `named`: scalars, strings, `Layout`, borrows and boxes of plain data. -/
def plainTy (named : String → Bool) : Ty → Bool
  | .unit | .int | .bool | .str | .never | .layout => true
  | .ref t | .refMut t | .box t | .rbox _ t => plainTy named t
  | .struct m | .hstruct m _ | .enum m | .henum m _ => named m
  | _ => false

/-- Whether everything a value of type `t` reaches is plain data no built-in writes behind a
borrow (layout.rs `plain_reach`): a struct's fields and an enum's payloads are; an undeclared name
is not, and one met again (`seen`) adds nothing. `n` bounds the named types visited: each adds a
declared name to `seen`, so `structs + enums + 1` never runs out (`paramAlias`). -/
def plainReach (p : Program) : Nat → List String → Ty → Bool
  | 0, _, _ => true
  | n + 1, seen, t => plainTy (fun m => seen.contains m ||
      match findStruct p m with
      | some sd => sd.fields.all fun f => plainReach p n (m :: seen) f.ty
      | none => match findEnum p m with
        | some e => e.variants.all fun v => v.payload.all (plainReach p n (m :: seen))
        | none => false) t

/-- How native code marks a parameter of type `t` (layout.rs `param_alias`, core.md §1.3):
`some false` for `&mut T` (`noalias`), `some true` for `&T` (`noalias readonly`), when `T` reaches
only plain data; `none`, unmarked, otherwise. A type
parameter is unmarked: interp.rs marks one its call instantiates with a borrow, and the model's
calls carry no type arguments at run time (core.md §9). -/
def paramAlias (p : Program) : Ty → Option Bool
  | .ref u => if plainReach p (p.structs.length + p.enums.length + 1) [] u then some true else none
  | .refMut u =>
    if plainReach p (p.structs.length + p.enums.length + 1) [] u then some false else none
  | _ => none

theorem paramAlias_none {P : Program} {t : Ty} (h1 : ∀ u, t ≠ .ref u) (h2 : ∀ u, t ≠ .refMut u) :
    paramAlias P t = none := by
  cases t <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _)

/-- Tag `v` descends from tag `t` in the tree `par` (interp/alias.rs `na_access`, which walks up
while above `t`): a tag's parent is older, so `n = v` steps reach `t` or pass below it. -/
def descends (par : List Nat) (t : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, v => if v ≤ t then v == t else descends par t n (par[v - 1]?.getD 0)

/-- Two places meet when one lies in the other: an access of a slot is one of every location it
holds in place (interp/race.rs `held_access`), and a referent's footprint is its slot and what that
holds in place (alias.rs `Foot`), so two accesses meeting the referent share a location of it
exactly when they meet. -/
def Loc.meets (a b : Loc) : Bool := a.within b || b.within a

/-- Activation `a` records an access of `l` through tag `via`, a write or not, when `l` meets its
referent (alias.rs `Foot::holds`); an access it already recorded adds nothing. -/
def Act.record (par : List Nat) (l : Loc) (via : Nat) (write : Bool) (a : Act) : Act :=
  let e := (l, descends par a.tag via via, write)
  if l.meets a.loc && !a.seen.contains e then { a with seen := a.seen ++ [e] } else a

/-- An access of `l`, through the parameter (`based`) or not, a write or not, completes a hit of
`a` (alias.rs: a location with a `P_*` bit, an `O_*` bit and a `*_WRITE` bit): `a` recorded an
access of a place meeting `l` by the other route, one of the two a write. -/
def Act.hitWith (a : Act) (l : Loc) (based write : Bool) : Bool :=
  a.seen.any fun (y, b, w) => b != based && l.meets y && (w || write)

/-- A hit's detail (alias.rs `na_access`). -/
def Act.msg (a : Act) : String :=
  s!"`{a.who}`'s {if a.readonly then "noalias readonly" else "noalias"} parameter `{a.param}`: a \
    location its referent holds was accessed through it and through another route during the \
    call, one of them a write"

/-- An access of `l` through tag `via`, a write or not (alias.rs `na_access`): every live
activation whose referent it meets records it, and the run's first hit is noted with the line,
not raised. Nothing is recorded while no activation is live (`Na::watching`). -/
def naNote (s : State) (l : Loc) (via : Nat) (write : Bool) : State :=
  if s.acts.isEmpty then s else
  let hit := s.acts.find? fun a => l.meets a.loc && a.hitWith l (descends s.parent a.tag via via) write
  { s with acts := s.acts.map (Act.record s.parent l via write),
           noalias := match s.noalias with
             | some h => some h
             | none => hit.map fun a => (a.msg, s.line) }

theorem naNote_nil {s : State} {l : Loc} {via : Nat} {write : Bool} (h : s.acts = []) :
    naNote s l via write = s := by
  simp [naNote, h]

/-- `naNote` changes only the activations' records and the noted hit. -/
theorem naNote_eq (s : State) (l : Loc) (via : Nat) (write : Bool) :
    naNote s l via write =
      { s with acts := (naNote s l via write).acts, noalias := (naNote s l via write).noalias } := by
  unfold naNote; split <;> rfl

section
variable {s : State} {l : Loc} {via : Nat} {write : Bool}
@[simp] theorem naNote_prog : (naNote s l via write).prog = s.prog := by unfold naNote; split <;> rfl
@[simp] theorem naNote_mode : (naNote s l via write).mode = s.mode := by unfold naNote; split <;> rfl
@[simp] theorem naNote_k : (naNote s l via write).k = s.k := by unfold naNote; split <;> rfl
@[simp] theorem naNote_cells : (naNote s l via write).cells = s.cells := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_objs : (naNote s l via write).objs = s.objs := by unfold naNote; split <;> rfl
@[simp] theorem naNote_insts : (naNote s l via write).insts = s.insts := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_conts : (naNote s l via write).conts = s.conts := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_queues : (naNote s l via write).queues = s.queues := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_trace : (naNote s l via write).trace = s.trace := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_forced : (naNote s l via write).forced = s.forced := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_made : (naNote s l via write).made = s.made := by unfold naNote; split <;> rfl
@[simp] theorem naNote_line : (naNote s l via write).line = s.line := by unfold naNote; split <;> rfl
@[simp] theorem naNote_regions : (naNote s l via write).regions = s.regions := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_regionInsts : (naNote s l via write).regionInsts = s.regionInsts := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_ownerDecls : (naNote s l via write).ownerDecls = s.ownerDecls := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_visits : (naNote s l via write).visits = s.visits := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_writes : (naNote s l via write).writes = s.writes := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_frozen : (naNote s l via write).frozen = s.frozen := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_parent : (naNote s l via write).parent = s.parent := by
  unfold naNote; split <;> rfl
@[simp] theorem naNote_writeVia : (naNote s l via write).writeVia = s.writeVia := by
  unfold naNote; split <;> rfl
end

/-- `naNote` in `M`. -/
def naAccess (l : Loc) (via : Nat) (write : Bool) : M Unit := modify fun s => naNote s l via write

/-- A fresh tag, a child of `par` (alias.rs `Na::fresh`). -/
def naFresh (par : Nat) : M Nat :=
  modifyGet fun s => (s.parent.length + 1, { s with parent := s.parent ++ [par] })

/-- The activation of `who`, whose parameters `ps` were just bound to cells `cs`, begins
(alias.rs `na_enter`): each parameter native code marks (`paramAlias`) holding a reference gets a
fresh tag, a child of its argument's, and is watched until its cell ends (`naEndCell`). -/
def naEnter (who : String) : List Param → List Nat → M Unit
  | p :: ps, c :: cs => do
    match paramAlias (← get).prog p.ty with
    | some ro =>
      match (← cellAt c).val with
      | some (.ref l a w) =>
        let t ← naFresh a.via
        modifyCell c fun x => { x with val := some (.ref l { a with via := t } w) }
        modify fun s => { s with acts := s.acts ++
          [{ tag := t, loc := l, cell := c, who, param := p.name, readonly := ro }] }
      | _ => pure ()
    | none => pure ()
    naEnter who ps cs
  | _, _ => pure ()

theorem naEnter_eq {who : String} {ps : List Param} {cs : List Nat}
    (h : ∀ q ∈ ps, (∀ u, q.ty ≠ .ref u) ∧ ∀ u, q.ty ≠ .refMut u) : naEnter who ps cs = pure () := by
  induction ps generalizing cs with
  | nil => cases cs <;> rfl
  | cons q ps ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have hq := h q (by simp)
      have ih' := ih (cs := cs) (fun r hr => h r (by simp [hr]))
      funext s
      simp [naEnter, paramAlias_none hq.1 hq.2, ih', bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, pure, StateT.pure]
      rfl

/-- Cell `c` ends, and with it the activation whose parameter it holds (alias.rs `na_end_cell`). -/
def naEndCell (c : Nat) : M Unit :=
  modify fun s => if s.acts.any (·.cell == c) then { s with acts := s.acts.filter (·.cell != c) } else s

/-- Ends locals in reverse creation order; each value still held is dropped, then the activation
whose parameter the cell holds ends (interp/drop.rs `end_cells`). -/
def endCells (cs : List Nat) : M Unit := do
  for c in cs.reverse do
    let cell ← cellAt c
    modifyCell c fun x => { x with live := false, val := none }
    match cell.val with
    | some v =>
      droppedAt (fun s => ((s.ownerDecls.find? (·.1 == c)).map (·.2)).getD s.line) cell.name v
    | none => pure ()
    naEndCell c

mutual
/-- What giving `v` up without running anything abandons (interp.rs `abandoned`): a struct with
drop glue, reached through fields and payloads. -/
def abandoned : Value → M Bool
  | .obj o => do
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return false
    pure ((findStruct (← get).prog ob.ty).any (·.drop.isSome))
  | .fobj o fs => do
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return false
    if (findStruct (← get).prog ob.ty).any (·.drop.isSome) then return true
    abandonedPs fs
  | .enum _ _ ps => abandonedPs ps
  | .box o => do
    let s ← get
    if isOwner s o then return unreleasedOwner s o
    let ob ← objAt o
    pure !(ob.destroyed || ob.leaked)
  | _ => pure false
def abandonedPs : List (Option Value) → M Bool
  | [] => pure false
  | none :: ps => abandonedPs ps
  | some v :: ps => do if ← abandoned v then pure true else abandonedPs ps
end

/-- `discard` consumes only linear values (R-Linear). -/
def discarded (name : String) : Value → M Unit
  | .obj o => do
    let s ← get
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return
    match findStruct s.prog ob.ty with
    | none => pure ()
    | some sd =>
      -- A fieldless linear struct owns nothing that discarding could abandon.
      if sd.destr == .linear then pure ()
      else if needsDrop s.prog ob.ty then
        viol .explicitDrop s!"`{name}: {ob.ty}` is discarded without being destroyed"
  -- An enum's payloads run no drop glue in the fragment, so a linear one abandons nothing.
  | .enum ty _ _ => do
    let p := (← get).prog
    if !enumLinear p ty && enumNeedsDrop p ty then
      viol .explicitDrop s!"`{name}: {ty}` is discarded without being destroyed"
  | .fobj o fs => do
    let s ← get
    let ob ← objAt o
    if ob.destroyed || ob.leaked then return
    match findStruct s.prog ob.ty with
    | none => pure ()
    | some sd =>
      if sd.destr == .linear then
        if ← abandonedPs fs then
          viol .explicitDrop s!"`{name}: {ob.ty}` is discarded owning drop glue it never runs"
      else if needsDropT s.prog ob.ty then
        viol .explicitDrop s!"`{name}: {ob.ty}` is discarded without being destroyed"
  -- A box of a linear value: only what its contents' fields abandon (interp.rs `discarded`).
  | .box o => do
    let ob ← objAt o
    if ob.destroyed || ob.leaked || isOwner (← get) o then return
    if ← contentLinear ob.content then
      let held := match ob.content with
        | some (.fobj _ fs) | some (.enum _ _ fs) => fs
        | _ => []
      if ← abandonedPs held then
        viol .explicitDrop s!"`{name}`, a box, is discarded owning drop glue it never runs"
    else viol .explicitDrop s!"`{name}`, a box, is discarded without being destroyed"
  | _ => pure ()

mutual
/-- `forget`/`discard` of a value held in place: ownership ends without destruction, of the value
and what its fields hold. -/
def leakIn (name : String) : Value → M Unit
  | .obj o => modifyObj o fun x => { x with leaked := true }
  | .fobj o fs => do
    modifyObj o fun x => { x with leaked := true }
    leakInPs name fs
  | .cont c => do
    if (← contAt c).state == .fresh then
      viol .resume s!"continuation `{name}` is abandoned unconsumed"
  | .queue q => do
    if !(← queueAt' q).isEmpty then
      viol .resume s!"queue `{name}` is abandoned holding continuations"
  -- No field or payload of the fragment holds a box.
  | .box o => modifyObj o fun x => { x with leaked := true }
  | _ => pure ()
def leakInPs (name : String) : List (Option Value) → M Unit
  | [] => pure ()
  | none :: ps => leakInPs name ps
  | some v :: ps => do leakIn name v; leakInPs name ps
end

/-- `forget`/`discard`: ownership ends without destruction, of the value, what its fields hold
and, of a box, what it holds (interp.rs `leak`); an arena owner's region is never released. -/
def leak (name : String) : Value → M Unit
  | .box o => do
    if isOwner (← get) o then return
    modifyObj o fun x => { x with leaked := true }
    match (← objAt o).content with
    | some v => leakIn name v
    | none => pure ()
  | v => leakIn name v

-- ---------------------------------------------------------------- places

/-- A read through a local whose scope ended: inside a resumed or cancelled continuation it is
cont-capture, otherwise a dangling borrow. -/
def deadCell {α : Type} (name : String) : M α := do
  let s ← get
  let m := if s.k.any (fun f => match f with | .resumeRet .. => true | _ => false)
    then Monitor.contCapture else Monitor.borrowLiveness
  viol m s!"`{name}` is used after its scope ended"

def checkObj (o : Nat) : M Unit := do
  let ob ← objAt o
  if ob.destroyed then viol .objectLiveness s!"`{ob.ty}` accessed after its destructor ran"

def inactiveState {α : Type} (inst : Inst) : M α :=
  viol .objectLiveness s!"state of an ended `{inst.effect}` handler is used"

/-- An access to an object of a released region (interp/place.rs `check_obj`; S6 R5). -/
def checkRegion (o : Nat) : M Unit := do
  let s ← get
  if let some r := regionOfObj s o then
    if (s.regions[r]?.map (·.released)) == some true then
      viol .regionLiveness s!"`{(← objAt o).ty}` accessed after its region was released"

/-- The contents of box or region cell `o` are reached; an owner holds none, so `*` or a field
step does not apply to it. -/
def checkBox (o : Nat) : M Unit := do
  if isOwner (← get) o then ill "`*` and field steps do not apply to <region>"
  checkObj o
  checkRegion o

/-- The index of field `f` in the declaration of object `o`'s struct (interp.rs `struct_field`). -/
def fieldIdx (o : Nat) (f : String) : M Nat := do
  let ty := (← objAt o).ty
  match (findStruct (← get).prog ty).bind (·.fields.findIdx? (·.name == f)) with
  | some j => pure j
  | none => ill s!"`{ty}` has no field `{f}`"

/-- The value `l` holds once the storage reaching it is checked: a payload place walks its base
(interp.rs `walk` into `v:j`), which must hold an enum still of variant `v` (else the shape
monitor, `field_index`); a field place walks its base, which must hold a struct whose object is
not destroyed (`check_obj`). -/
def locVal : Loc → M (Option Value)
  | .cell c => do
    let cell ← cellAt c
    if !cell.live then deadCell cell.name
    pure cell.val
  | .field i f => do
    let inst ← instAt i
    if !inst.active then inactiveState inst
    match inst.fields.find? (·.1 == f) with
    | some (_, v) => pure v
    | none => ill s!"`{inst.effect}` handler state has no field `{f}`"
  | .obj o => do checkObj o; pure none
  | .payload b v j => do
    match ← locVal b with
    | none => viol .objectLiveness "a moved-out place is read"
    | some (.enum _ x ps) =>
      if x != v then viol .shape s!"borrow into variant `{v}` read after enum became `{x}`"
      match ps[j]? with
      | some pv => pure pv
      | none => ill s!"variant `{v}` has no payload `{j}`"
    | some w => ill s!"`{v}:{j}` does not apply to {← showV w}"
  | .member b f => do
    match ← locVal b with
    | none => viol .objectLiveness "a moved-out place is read"
    | some (.fobj o fs) =>
      checkObj o
      match fs[← fieldIdx o f]? with
      | some fv => pure fv
      | none => ill s!"`{(← objAt o).ty}` has no field `{f}`"
    | some w => ill s!"`{f}` does not apply to {← showV w}"
  | .box o => do checkBox o; pure (← objAt o).content

/-- The storage at the root of a place is still there. -/
def checkRoot : Loc → M Unit
  | .cell c => do
    let cell ← cellAt c
    if !cell.live then deadCell cell.name
  | .field i f => do
    let inst ← instAt i
    if !inst.active then inactiveState inst
    if !inst.fields.any (·.1 == f) then
      ill s!"`{inst.effect}` handler state has no field `{f}`"
  | .obj o => checkObj o
  | .payload b v j => do discard (locVal (.payload b v j))
  | .member b f => do discard (locVal (.member b f))
  | .box o => checkBox o

/-- R-Loan for instance `i`, whose clause entries a borrow saw as `seen`: another clause of it was
entered since, so both held its state at once (`entered[i] > a.epoch` in interp/place.rs
`check_access`; here the entry count against the borrow's). For a `shared` receiver only a writing
borrow counts. -/
def checkEntry (i seen : Nat) (write : Bool) : M Unit := do
  let inst ← instAt i
  match inst.kind with
  | .user h _ =>
    if inst.entries > seen && (write || !h.shared) then
      viol .receiverLoan
        s!"a borrow of `{h.name}` state is used after another of its clauses was entered"
  | .root _ => pure ()

/-- `checkEntry` for each instance a borrow recorded, in order, with its count. -/
def checkEntries (write : Bool) : List (Nat × Nat) → M Unit
  | [] => pure ()
  | (i, c) :: r => do checkEntry i c write; checkEntries write r

/-- R-Loan (interp/place.rs `check_access`): a borrow of handler state is checked against its root
instance (`Access.seen`), and one made of or through handler state against each instance it
records (`Access.inst`): a borrow made through an instance's state (its `&mut`s and boxes) is one
of that state too (R-Loan clause 3, design decision 84), and one made through several instances'
states is one of each. -/
def checkAccess (l : Loc) (a : Access) (write : Bool) : M Unit := do
  match l.root with
  | .field i _ => checkEntry i a.seen write
  | _ => pure ()
  match a.past with
  | .state _ => checkEntries write a.inst
  | _ => pure ()

def slotVal : Loc → M (Option Value)
  | .cell c => do pure (← cellAt c).val
  | .field i f => do pure (((← instAt i).fields.find? (·.1 == f)).bind (·.2))
  | .obj _ => pure none
  | .payload b v j => locVal (.payload b v j)
  | .member b f => locVal (.member b f)
  | .box o => do pure (← objAt o).content

def setSlot (l : Loc) (v : Option Value) : M Unit :=
  match l with
  | .cell c => modifyCell c fun x => { x with val := v }
  | .field i f => modifyInst i fun x =>
      { x with fields := x.fields.map fun (n, old) => if n == f then (n, v) else (n, old) }
  | .obj _ => ill "a whole object is not assignable"
  | .payload b x j => do
    match ← locVal b with
    | some (.enum t y ps) => setSlot b (some (.enum t y (ps.set j v)))
    | _ => ill s!"`{x}:{j}` is not a payload"
  | .member b f => do
    match ← locVal b with
    | some (.fobj o fs) => setSlot b (some (.fobj o (fs.set (← fieldIdx o f) v)))
    | _ => ill s!"`{f}` is not a field"
  | .box o => modifyObj o fun x => { x with content := v }

/-- The node a `Gen` handle into pool region `r` reaches (interp/place.rs's walk at `*g`, S6 R6):
a released pool is region-liveness, and a stale handle here, which no `Panic` capability checked
(`genGuard` ran first where one was named), is the generation monitor. -/
def genNode (r slot g : Nat) : M Nat := do
  let reg ← regionAt r
  if reg.released then viol .regionLiveness "handle used after its pool was released"
  match slotNode reg slot g with
  | some o => pure o
  | none => viol .generation "stale `Gen` handle dereferenced with no `Panic` capability"

/-- What a walk is behind, for frozen-referent (interp/place.rs `Freeze`, decisions 6500, 6701): no
shared borrow (`clear`), inside what a shared borrow taken at write stamp `t` freezes (`frozen t`:
it goes on through `&mut` and box steps, W-Type clause 15), past a handle, which every copy of the
handle may write (a region cell or pool node; R-Loan clause 17), or past an instance's root, in its
state's own storage (`state`: its fields, what its boxes hold), which is as a handle's (R-Loan
clause 4) except inside what a fresh shared borrow of an instance's state freezes, unless a
`finally` made it of a `shared` instance's (`Fresh.own`, `Zone.pastHandle`). A handle or state zone carries the stamp of the shared borrow
whose frozen zone the walk left at the handle, or that was taken of the handle's storage
(`handle (some t)`): an `&mut` the handle's storage holds, made outside it, is a loan of storage
that is no handle's, which that borrow freezes again (R-Loan clause 21; decisions 6583, 6701,
7107). -/
inductive Freeze
  | clear
  | frozen (t : Nat)
  | handle (c : Option Nat)
  | state (c : Option Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The stamp of the shared borrow whose frozen zone the walk is in or left at a handle
(interp/place.rs `Freeze::carried`). -/
def Freeze.carried : Freeze → Option Nat
  | .clear => none
  | .frozen t => some t
  | .handle c | .state c => c

/-- Where a walk is (interp/place.rs `Zone`): what it is behind, and the instances whose state it
passed, or a borrow made of or through it, on its way (`state`). Another clause of a `shared`
instance may write what its state reaches under a shared borrow of it (R-Loan clause 4): a borrow
made there records the instances (`Past.state`) and freezes only until one of them enters a clause
(decision 7105). It carries the provenance tag of the reference the walk passed last (`via`,
interp/place.rs `Place::via`, which a walk through a reference takes from it and every other hop
keeps; `0` for a place no reference leads to), the tag the access it ends in goes through (`Na::via`). -/
structure Zone where
  freeze : Freeze
  state : Option Insts := none
  via : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Behind no shared borrow, past no handle (interp/place.rs `Zone::OPEN`). -/
def Zone.clear : Zone := { freeze := .clear }

/-- The state instances of a walk that passed `st` and then the instances `b` names
(interp/place.rs `merge`). -/
def mergeInst (st : Option Insts) (b : Insts) : Insts :=
  match st with
  | some s => s.and b
  | none => b

/-- What a walk is behind past a reference taken at `ep` that writes or not, its walk having ended
at `p` (interp/place.rs `Zone::through`'s second half): a shared borrow starts its own zone, which
past a handle carries its stamp; an `&mut` made past a handle keeps what the walk carried; an
`&mut` made outside one leads out of a handle's or the state's storage, back into the frozen zone
carried there or into the open. -/
def Freeze.through (f : Freeze) (ep : Nat) (write : Bool) : Past → Freeze
  | .no => if write then (match f with
      | .handle (some t) | .state (some t) => .frozen t
      | .handle none | .state none => .clear
      | f => f) else .frozen ep
  | _ => if write then .handle f.carried else .handle (some ep)

/-- Whether a borrow made of or through handler state is fresh (interp/place.rs `Fresh`): one of
its instances entered a clause since it was taken, or it names none (`no`: nothing past it is
frozen); none did and a `finally` made it of or through a `shared` instance's state (`yes`,
`Access.fin`: as one made outside the state, except over the state's own storage, which a clause
of that instance entered before it was taken may write, R-Loan clause 4); none did otherwise
(`own`: as one made outside the state, its own storage included; R-Loan clauses 14 and 15 hold in
the activation that took it, and a `shared` instance's clauses borrow no `mut` field,
R-SharedState clause 8). -/
inductive Fresh
  | no
  | yes
  | own
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The zone past a reference with access `a` that writes or not (interp/place.rs
`Zone::through`), made of or through handler state as fresh as `fresh` says (`Access.fresh`): one
not fresh freezes nothing past it; a fresh one is as one made outside the state, over the state's
own storage only for `Fresh.own`, else as one made past a handle. The walk goes on through the
reference's tag (`Access.via`). -/
def Zone.through (z : Zone) (a : Access) (write : Bool) (fresh : Fresh) : Zone :=
  match a.past with
  | .state lies =>
    let st := some (mergeInst z.state a.insts)
    match fresh, lies with
    | .no, .open => { freeze := .clear, state := st, via := a.via }
    | .no, _ => { freeze := .handle none, state := st, via := a.via }
    | _, .open | .own, .own =>
      { freeze := z.freeze.through a.epoch write .no, state := st, via := a.via }
    | _, _ => { freeze := z.freeze.through a.epoch write .handle, state := st, via := a.via }
  | p => { freeze := z.freeze.through a.epoch write p, state := if write then z.state else none,
           via := a.via }

/-- Instance `i` is a user handler's whose state its clauses hold exclusively (interp/place.rs
`M::exclusive_state`: an exclusive receiver with state). -/
def Inst.exclusiveState (x : Inst) : Bool :=
  match x.kind with
  | .user h _ => !h.shared && !h.fields.isEmpty
  | .root _ => false

/-- How fresh a reference made of or through handler state is (interp/place.rs `M::through`): `no`
unless it records instances none of which entered a clause since it was taken (`entered[i] <=
a.epoch`, here each count against the instance's); then `yes` when a `finally` made it of or
through a `shared` instance's state (`Access.fin`), else `own`. -/
def Access.fresh (a : Access) (insts : List Inst) : Fresh :=
  match a.past with
  | .state _ =>
    if a.inst.isEmpty || !a.inst.all (fun (j, c) => (insts[j]?).any (·.entries ≤ c)) then .no
    else if a.fin then .yes
    else .own
  | _ => .no

/-- The zone past a handle entered from `z`, into the state of instance `inst` if given
(interp/place.rs `Zone::past_handle`): what the walk carried. Inside what a fresh shared borrow of
an instance's state freezes (`Fresh.own`), the instance's own storage stays frozen. -/
def Zone.pastHandle (z : Zone) : Option Nat → Zone
  | none => { freeze := .handle z.freeze.carried, state := z.state, via := z.via }
  | some j =>
    { freeze := match z.freeze with | .frozen t => .frozen t | f => .state f.carried,
      state := some (mergeInst z.state (Insts.one j)), via := z.via }

/-- The zone a walk is in at storage rooted where `l` is (interp/place.rs `handle_root`,
`past_handle`): past an instance's root at handler state, with its instance, and past a handle at
a region cell or pool node (`cellTy`; a box is none); else `z`. -/
def enterZone (z : Zone) (l : Loc) : M Zone :=
  match l.root with
  | .field i _ => pure (z.pastHandle (some (instId i)))
  | .box o => do pure (if (← objAt o).ty == cellTy then z.pastHandle none else z)
  | _ => pure z

/-- The writes logged after write stamp `t`, newest first. -/
def writesAfter (ws : List Loc) (t : Nat) : List Loc := ws.take (ws.length - t)

/-- The detail of a frozen-referent hit at `l` (interp/place.rs `frozen`). -/
def frozenMsg (s : State) (l : Loc) : String :=
  let what := match l.root with
    | .cell c => s!"`{((s.cells[c]?).map Cell.name).getD "?"}`"
    | .obj o | .box o => s!"a `{((s.objs[o]?).map Obj.ty).getD "?"}`"
    | .field i _ => s!"the state of a `{((s.insts[i]?).map Inst.effect).getD "?"}` handler"
    | _ => "storage"
  s!"a shared borrow is used after {what}, which it freezes, was written"

/-- Frozen-referent (interp/place.rs `frozen`): in the zone of a shared borrow taken at stamp `t`,
a walk that passes slot `l` (`whole = false`: it goes on from it) or ends there (`whole`: what the
slot holds in place counts too) sees the writes since `t` of `l` or of a place `l` lies in, and,
`whole`, of one lying in `l`. The run's first such hit is noted, not raised. -/
def frozenAt (z : Zone) (l : Loc) (whole : Bool) : M Unit :=
  match z.freeze with
  | .frozen t => modify fun s =>
    if s.frozen.isNone && (writesAfter s.writes t).any (fun w => l.within w || (whole && w.within l))
    then { s with frozen := some (frozenMsg s l, s.line) } else s
  | _ => pure ()

/-- Follows `n` dereferences from `l`, in zone `z` there, to the place reached and the zone it is
in. A stored borrow is already resolved to a `Loc`, so each hop consumes one dereference; each slot
a hop leaves is checked against the zone (`frozenAt`), the place reached is not (`walkTo`). -/
def walk (z : Zone) (l : Loc) : Nat → M (Loc × Zone)
  | 0 => do checkRoot l; pure (l, ← enterZone z l)
  | n + 1 => do
    checkRoot l
    let z ← enterZone z l
    match l with
    | .obj _ => ill "a struct is dereferenced"
    | _ =>
      frozenAt z l false
      match ← slotVal l with
      | none => viol .objectLiveness "a moved-out place is read"
      | some (.ref q a w) => do
        checkAccess q a w
        walk (z.through a w (a.fresh (← get).insts)) q n
      | some (.box o) => walk z (.box o) n
      | some (.gen r sl g) => do walk z (.box (← genNode r sl g)) n
      | some v => ill s!"`*` does not apply to {← showV v}"

/-- `walk`, and the place reached checked whole against the zone (interp/place.rs `walk_in`'s
end): a read, a write, a borrow or a `match` there. -/
def walkTo (z : Zone) (l : Loc) (n : Nat) : M (Loc × Zone) := do
  let (l, z) ← walk z l n
  frozenAt z l true
  pure (l, z)

/-- Follows the borrows stored at `l`, in zone `z`, to the storage a field step reads from
(interp.rs `walk` auto-dereferencing at a field step), and the zone there. A chain longer than
the slot count is a cycle, which interp.rs follows until its fuel runs out (`limitStop`). -/
def autoDeref (z : Zone) : Nat → Loc → M (Loc × Zone)
  | 0, _ => limitStop
  | n + 1, l => do
    let z ← enterZone z l
    match ← slotVal l with
    | some (.ref q a w) => do
      frozenAt z l false
      checkAccess q a w
      checkRoot q
      autoDeref (z.through a w (a.fresh (← get).insts)) n q
    -- A field step through a box reads its contents (interp.rs `walk`).
    | some (.box o) => do frozenAt z l false; checkRoot (.box o); autoDeref z n (.box o)
    | _ => pure (l, z)

/-- A syntactic place: its root, how many dereferences follow, and the zone its root is in. `self`
itself is only addressable as a whole in drop glue. A field step resolves its base through the
borrows it passes at once, so the place it names is the storage it reaches, in the zone it
reached it in. -/
def place (env : Env) : Place → M (Loc × Nat × Zone)
  | .var x => do
    match lookup env x with
    | some (.cell c) => pure (.cell c, 0, .clear)
    | some (.selfObj o) => pure (.obj o, 0, .clear)
    | some (.selfInst i) => do
      let inst ← instAt i
      if !inst.active then inactiveState inst
      ill "handler state is used whole, not by field"
    | _ => ill s!"`{x}` is not a place in scope"
  | .selfField f => do
    match lookup env "self" with
    | some (.selfInst i) => pure (.field i f, 0, .clear)
    | some (.selfObj o) => do
      checkObj o
      ill s!"`{(← objAt o).ty}` has no field `{f}`"
    -- The drop glue of a struct with fields: `self` is the cell holding it.
    | some (.cell c) => pure (.member (.cell c) f, 0, .clear)
    | _ => ill "`self` is not a place in scope"
  | .deref q => do
    let (l, n, z) ← place env q
    pure (l, n + 1, z)
  | .field q f => do
    let (l, n, z) ← place env q
    let (l, z) ← walk z l n
    let s ← get
    let (l, z) ← autoDeref z (s.cells.length + (s.insts.map (·.fields.length)).sum + 1) l
    pure (.member l f, 0, z)
  -- A pool node in place (S6 R6): as `*g`, its handle checked by `genGuard` before the access.
  | .gen _ q => do
    let (l, n, z) ← place env q
    pure (l, n + 1, z)

mutual
def copyable : Value → M Bool
  | .obj o => do pure (bitcopy (← get).prog (← objAt o).ty)
  | .fobj o _ => do pure (bitcopy (← get).prog (← objAt o).ty)
  | .cont _ | .queue _ | .box _ => pure false
  | .enum ty _ ps => do
    pure ((findEnum (← get).prog ty).any (·.copy) && (← copyablePs ps))
  | _ => pure true
/-- Every payload still present is copyable (interp.rs `bitcopy` of an enum). -/
def copyablePs : List (Option Value) → M Bool
  | [] => pure true
  | none :: ps => copyablePs ps
  | some v :: ps => do pure ((← copyable v) && (← copyablePs ps))
end

mutual
/-- A bitcopy struct is copied into a fresh object, with copies of its fields; an enum with its
payloads; other copy values are shared. A copy of an `&mut` a walk made is a reborrow through it
(decision 86, ExclKernel's E1): a fresh child of its tag, stamped now (a writing borrow's `epoch`
is read by no monitor: `Freeze.through` ignores it), docs/research/per-borrow-tags.md; a shared
borrow's copy is the same borrow and keeps its tag and stamp, as does a reference no walk made
(`alloc_ref`'s, tag `0`), a handle every copy of which is the same. -/
def copyV : Value → M Value
  | .obj o => do pure (.obj (← newObj (← objAt o).ty))
  | .fobj o fs => do
    let o' ← newObj (← objAt o).ty
    pure (.fobj o' (← copyPs fs))
  | .enum ty x ps => do pure (.enum ty x (← copyPs ps))
  | .ref l a true =>
    if a.via == 0 then pure (.ref l a true) else do
      let ep := (← get).writes.length
      let t ← naFresh a.via
      pure (.ref l { a with epoch := ep, via := t } true)
  | v => pure v
def copyPs : List (Option Value) → M (List (Option Value))
  | [] => pure []
  | none :: ps => do pure (none :: (← copyPs ps))
  | some v :: ps => do
    let v ← copyV v
    pure (some v :: (← copyPs ps))
end

/-- Reads a place `n` dereferences from `l`, in zone `z`: copies a copyable value, moves anything
else out. The copy is a read of the place reached, the move a write (interp/place.rs `read`'s
`race`), through the tag its walk ended in (`naAccess`). -/
def readLoc (z : Zone) (l : Loc) (n : Nat) : M Value := do
  let (l, z) ← walkTo z l n
  match l with
  | .obj o =>
    if ← copyable (.obj o) then do naAccess l z.via false; copyV (.obj o)
    else do naAccess l z.via true; pure (.obj o)
  | _ =>
    match ← slotVal l with
    | none => viol .objectLiveness "a moved-out place is read"
    | some v =>
      if ← copyable v then do naAccess l z.via false; copyV v
      else do naAccess l z.via true; setSlot l none; pure v

/-- Inspects a place without moving. -/
def peekLoc (z : Zone) (l : Loc) (n : Nat) : M Value := do
  let (l, _) ← walkTo z l n
  match l with
  | .obj o => pure (.obj o)
  | _ =>
    match ← slotVal l with
    | none => viol .objectLiveness "a moved-out place is read"
    | some v => pure v

/-- Logs a program write of `l` (interp/place.rs `stamp_write`), whose stamp is the log's new
length: of a handler state field too, which a walk inside what a fresh shared borrow of its
instance's state freezes checks (`Fresh.own`); and the tag it went through (`writeVia`). -/
def stampWrite (l : Loc) (via : Nat) : M Unit :=
  modify fun s => { s with writes := l :: s.writes, writeVia := via :: s.writeVia }

/-- Writes `v` at a place `n` dereferences from `l`, in zone `z`: an access of the place reached
through the tag its walk ended in (`naAccess`, interp/place.rs's `race` before the store), then
the store, logged (`stampWrite`), and the old value dropped. -/
def writeLoc (z : Zone) (l : Loc) (n : Nat) (v : Value) : M Unit := do
  let (l, z) ← walkTo z l n
  let old ← slotVal l
  naAccess l z.via true
  setSlot l (some v)
  stampWrite l z.via
  match old with
  | some o => dropped "assigned-over value" o
  | none => pure ()

def readVar (env : Env) (x : String) : M Value :=
  match lookup env x with
  | some (.cell c) => readLoc .clear (.cell c) 0
  | _ => ill s!"`{x}` is not a value in scope"

/-- What a consuming form (`discard`, `forget`, `destroy`, `resume`) takes from a local: a copy
of a copyable value, as `readLoc` gives, else the value itself (decision 124). -/
def takeVar (env : Env) (x : String) : M Value := do
  match lookup env x with
  | some (.cell c) =>
    let cell ← cellAt c
    if !cell.live then deadCell x
    match cell.val with
    | none => viol .objectLiveness s!"`{x}` used after it was moved"
    | some v =>
      if ← copyable v then copyV v
      else do modifyCell c fun y => { y with val := none }; pure v
  | _ => ill s!"`{x}` is not a value in scope"

def takeCont (env : Env) (k : String) : M Nat := do
  match ← takeVar env k with
  | .cont c => pure c
  | v => ill s!"`{k}` is {← showV v}, not a continuation"

/-- Follows borrows to a queue. A chain longer than the slot count is a cycle, which interp.rs
follows until its fuel runs out. -/
def chaseQueue : Nat → Value → M Nat
  | _, .queue q => pure q
  | 0, .ref .. => limitStop
  | n + 1, .ref l _ _ => do chaseQueue n (← peekLoc .clear l 0)
  | _, v => do ill s!"{← showV v} is not a queue"

def queueOf (env : Env) (q : Place) : M Nat := do
  let (l, n, z) ← place env q
  let v ← peekLoc z l n
  let s ← get
  chaseQueue (s.cells.length + (s.insts.map (·.fields.length)).sum + 1) v

-- ---------------------------------------------------------------- control helpers

def cap (env : Env) (c : String) : M Nat :=
  match lookup env c with
  | some (.cap i) => pure i
  | _ => ill s!"`{c}` is not a capability in scope"

def capArgs (env : Env) (cs : List String) : M (List Nat) := cs.mapM (cap env)

/-- The region of the owner local `o` holds, or borrows once (interp/region.rs `region_named`). -/
def regionNamed (env : Env) (o : String) : M Nat := do
  match lookup env o with
  | some (.cell c) =>
    let v ← match ← peekLoc .clear (.cell c) 0 with
      | .ref l _ _ => peekLoc .clear l 0
      | v => pure v
    match v with
    | .box b =>
      match ownedRegion (← get) b with
      | some r => pure r
      | none => ill s!"`{o}` is not a region owner"
    | _ => ill s!"`{o}` is not a region owner"
  | _ => ill s!"`{o}` is not a region owner in scope"

/-- How a leak names its owner operand: the local, or the operand. A function of its own, so
that `thenDo`'s equations need not split a nested `Place` match (an importing module realizes
them at the command line's heartbeats). -/
def Place.ownerLabel : Place → String
  | .var x => x
  | _ => "the owner operand"

/-- The region of the owner the owner operand place `o` holds or borrows, through every borrow
(interp/region.rs `owner_at`). -/
def ownerAt (env : Env) (o : Place) : M Nat := do
  let (l, n, z) ← place env o
  go ((← get).cells.length + 1) (← peekLoc z l n)
where
  go : Nat → Value → M Nat
  | _, .box b => do
    match ownedRegion (← get) b with
    | some r => pure r
    | none => ill "an owner operand holds no region owner"
  | n + 1, .ref l _ _ => do go n (← peekLoc .clear l 0)
  | 0, .ref .. => limitStop
  | _, _ => ill "an owner operand holds no region owner"

/-- A capability argument (interp/env.rs `cap_arg`): a capability in scope, or a region
capability `o.alloc`/`o.free` (no binder's name has a `.`), a new instance of `Alloc`/`Free`
serving `o`'s region, made where the expression naming it runs; `o.alloc` is active only inside a
`with o { … }`. -/
def capArg (env : Env) (c : String) : M Nat :=
  match lookup env c with
  | some (.cap i) => pure i
  | _ =>
    match regionCap? c with
    | some (o, alloc) => do
      let r ← regionNamed env o
      let eff := if alloc then "Alloc" else "Free"
      let i ← newInst (.root eff) eff []
      modifyInst i fun x => { x with active := !alloc || activated env r }
      modify fun s => { s with regionInsts := s.regionInsts ++ [(i, r, s.line)] }
      pure i
    | none => ill s!"`{c}` is not a capability in scope"

def capArgsR (env : Env) (cs : List String) : M (List Nat) := cs.mapM (capArg env)

theorem capArgsR_eq {env : Env} :
    ∀ {cs : List String}, (∀ c ∈ cs, ∃ i, lookup env c = some (.cap i)) →
      capArgsR env cs = capArgs env cs
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨i, hi⟩ := h c (List.mem_cons_self ..)
    have ih := capArgsR_eq (cs := cs) fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    simp only [capArgsR, capArgs] at ih ⊢
    simp only [List.mapM_cons, ih]
    simp [capArg, cap, hi]

/-- Binds parameters to fresh cells; a count mismatch is ill-formed (W-Arity). -/
def bindParams (env : Env) (ps : List Param) (vs : List Value) : M (Env × List Nat) := do
  if ps.length != vs.length then
    ill s!"{vs.length} arguments for {ps.length} parameters"
  let mut env := env
  let mut cs := []
  for (p, v) in ps.zip vs do
    let c ← newCell p.name v
    cs := cs ++ [c]
    env := (p.name, .cell c) :: env
  pure (env, cs)

/-- An owner bound to a parameter cell is released where its unit ends, recorded at the unit's
`line` (§2.4, S6 R6c), as `noteOwnerDecl` records a `let`'s. -/
def noteParamOwners (line : Nat) : List Nat → List Value → M Unit
  | c :: cs, v :: vs => do
    if v matches .box _ || holdsBox v then
      modify fun s => { s with ownerDecls := s.ownerDecls ++ [(c, line)] }
    noteParamOwners line cs vs
  | _, _ => pure ()

theorem noteParamOwners_eq {line : Nat} {cs : List Nat} {vs : List Value}
    (h : ∀ v ∈ vs, ∀ o, v ≠ .box o) (hb : ∀ v ∈ vs, holdsBox v = false) :
    noteParamOwners line cs vs = pure () := by
  induction vs generalizing cs with
  | nil => cases cs <;> simp [noteParamOwners]
  | cons v vs ih =>
    cases cs with
    | nil => simp [noteParamOwners]
    | cons c cs =>
      have hv : ∀ o, v ≠ .box o := h v (by simp)
      have ih' := ih (cs := cs) (fun w hw => h w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
      have hb' := hb v (by simp)
      cases v <;> first | exact absurd rfl (hv _) | simp [noteParamOwners, ih', hb']

def handlerEnv (i : Nat) : M Env := do
  match (← instAt i).kind with
  | .user h caps =>
    let env := (h.caps.zip caps).foldl (fun e (p, c) => (p.name, Bind.cap c) :: e) []
    pure (("self", .selfInst i) :: env)
  | .root _ => ill "internal: a root instance has no clauses"

/-- Entering a clause of an exclusive instance while another clause holds its loan. -/
def checkLoan (i : Nat) (op : String) : M Unit := do
  let inst ← instAt i
  match inst.kind with
  | .user h _ =>
    if !h.shared && inst.loan then
      viol .receiverLoan
        s!"clause `{op}` of `{h.name}` entered while another clause holds the receiver loan"
  | .root _ => pure ()

/-- Runs a clause body; an exclusive one takes the receiver loan, and `cont` is bound to the
clause's `cont k` name. -/
def callClause (i : Nat) (h : HandlerDecl) (cl : Clause) (args : List Value)
    (cont : Option Nat) : M Mode := do
  let excl := !h.shared
  if excl then
    checkLoan i cl.op
    modifyInst i fun x => { x with loan := true }
  modifyInst i fun x => { x with entries := x.entries + 1 }
  let env ← handlerEnv i
  let (env, cells) ← bindParams env cl.params args
  noteParamOwners cl.line cells args
  -- Native code marks a clause's parameters only when it holds no continuation (interp.rs
  -- `call_clause`).
  if cl.cont.isNone then naEnter cl.op cl.params cells
  let (env, cells) ← match cl.cont, cont with
    | some k, some c => do
      let id ← newCell k (.cont c)
      pure ((k, Bind.cell id) :: env, cells ++ [id])
    | _, _ => pure (env, cells)
  push (.clause i cl.op cells excl)
  pure (.eval cl.body env)

/-- Resumes (`some v`) or cancels (`none`) a continuation: its frames go back on the stack above
a `resumeRet` that holds the resuming clause's loan meanwhile. -/
def resumeCont (c : Nat) (v : Option Value) : M Mode := do
  let ct ← contAt c
  match ct.state with
  | .resumed => viol .resume "a continuation is resumed twice"
  | .cancelled => viol .resume "a continuation is resumed after cancel"
  | .fresh => pure ()
  let some frames := ct.frames | ill "internal: a fresh continuation without frames"
  modifyCont c fun x =>
    { x with state := if v.isSome then .resumed else .cancelled, frames := none }
  let loan := (← instAt ct.inst).loan
  modifyInst ct.inst fun x => { x with loan := false }
  modify fun s => { s with k := frames ++ Frame.resumeRet ct.inst loan v.isNone :: s.k }
  match v with
  | some v => pure (.ret v)
  | none => pure (.unwind ⟨ct.inst, .cancel⟩)

/-- Handler state dies with the handler: whatever is left in it is dropped here. -/
def finishWith (i : Nat) : M Unit := do
  let inst ← instAt i
  modifyInst i fun x => { x with active := false, fields := x.fields.map fun (n, _) => (n, none) }
  for (n, v) in inst.fields do
    match v with
    | some v => dropped ("self." ++ n) v
    | none => pure ()

/-- Leaves a `with`: its `finally` (with the own capability as its binder), then deactivation. -/
def exitWith (i : Nat) (v : Value) : M Mode := do
  match (← instAt i).kind with
  | .user h _ =>
    match h.finBody with
    | none => do finishWith i; pure (.ret v)
    | some fb => do
      let env ← handlerEnv i
      let env := match h.finallyCap with
        | some c => (c, Bind.cap i) :: env
        | none => env
      push (.finally i v)
      pure (.eval fb env)
  | .root _ => ill "internal: a root instance has no `with`"

/-- The capabilities drop glue of `ty` runs with (interp.rs `drop_caps`): for each parameter, the
first of `destroy[caps]` (`explicit`) of an effect including its own, else the innermost at the
`destroy` site (`env.rs` `includes`); none is the ambient monitor. -/
def glueEnv (env : Env) (explicit : Option (List Nat)) (ty : String) (cps : List CapParam) :
    M Env :=
  bySite cps
where
  bySite : List CapParam → M Env
  | [] => pure []
  | cp :: rest => do
    let s ← get
    let fits i := (s.insts[i]?.map (includesEffect ·.effect cp.effect)) == some true
    let found := ((explicit.getD []).find? fits).orElse fun _ => env.findSome? fun (_, b) =>
      match b with
      | .cap i => if fits i then some i else none
      | _ => none
    match found with
    | none => viol .ambient s!"the drop glue of `{ty}` uses `{cp.effect}`, and none is in scope"
    | some i => return (cp.name, .cap i) :: (← bySite rest)

mutual
/-- Destroying a payload (interp.rs `drop_fields`, then `destroy` of each item): the fragment's
payloads run no drop glue, so nothing is pushed. -/
def destroyDeep : Value → M Unit
  | .obj o => do
    checkObj o
    let s ← get
    let ty := (← objAt o).ty
    if isLinear s.prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    if ((findStruct s.prog ty).bind (·.drop)).isSome then
      ill s!"the drop glue of payload `{ty}` is outside the fragment"
    modifyObj o fun x => { x with destroyed := true }
  | .fobj o fs => do
    checkObj o
    let s ← get
    let ty := (← objAt o).ty
    if isLinear s.prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    if ((findStruct s.prog ty).bind (·.drop)).isSome then
      ill s!"the drop glue of payload `{ty}` is outside the fragment"
    modifyObj o fun x => { x with destroyed := true }
    destroyPs fs
  | .enum ty _ ps => do
    if enumLinear (← get).prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    destroyPs ps
  | .queue q => do
    if !(← queueAt' q).isEmpty then viol .resume "a queue is destroyed holding continuations"
  | .cont c => do
    if (← contAt c).state == .fresh then viol .resume "a continuation is destroyed unconsumed"
  | .box _ => ill "a box in a payload is outside the fragment"
  | _ => pure ()
def destroyPs : List (Option Value) → M Unit
  | [] => pure ()
  | none :: ps => destroyPs ps
  | some v :: ps => do destroyDeep v; destroyPs ps
end

/-- What a destroyed struct's fields hold that destruction reaches, in declaration order: a box
in a field is destroyed and reclaimed with it (S6 R6), an owner there released. -/
def fieldItems (fs : List (Option Value)) : List Value :=
  fs.filterMap fun v => match v with
    | some (.obj o) => some (.obj o)
    | some (.fobj o ps) => some (.fobj o ps)
    | some (.enum ty x ps) => some (.enum ty x ps)
    | some (.cont c) => some (.cont c)
    | some (.queue q) => some (.queue q)
    | some (.box o) => some (.box o)
    | _ => none

/-- `destroy` of owner object `o` (interp/drop.rs `destroy` of `Value::Owner`): an arena's
region is released; a tracked arena's or pool's release first destroys what it registered, the
cells `alloc_ref` and `gen_new` placed in it (not `leak_ref`'s) and not yet destroyed, newest
first, each value taken out of its cell (S6 R6, R-RegionRef clause 9, R-GenCheck clause 3). -/
def destroyOwner (env : Env) (explicit : Option (List Nat)) (o : Nat) : M Mode := do
  let s ← get
  let some r := ownedRegion s o | ill "internal: an owner without a region"
  let reg ← regionAt r
  if reg.cls == .arena then
    releaseRegion s.line r
    return .ret .unit
  let mut items := []
  for c in reg.objs.reverse do
    let ob ← objAt c
    if ob.ty == cellTy && !ob.destroyed && !ob.leaked then
      modifyObj c fun x => { x with destroyed := true, content := none }
      if let some v := ob.content then items := items ++ [v]
  push (.release r s.line items explicit env)
  pure (.ret .unit)

/-- `destroy`: drop glue runs under a `dropBody` frame, with its capabilities (`glueEnv`), then
the object is destroyed. -/
def destroyV (env : Env) (explicit : Option (List Nat)) : Value → M Mode
  | .obj o => do
    checkObj o
    let s ← get
    let ty := (← objAt o).ty
    if isLinear s.prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    match (findStruct s.prog ty).bind (·.drop) with
    | some body => do
      let caps ← glueEnv env explicit ty (((findStruct s.prog ty).map (·.dropCaps)).getD [])
      push (.dropBody o)
      pure (.eval body (("self", .selfObj o) :: caps.reverse))
    | none => do
      modifyObj o fun x => { x with destroyed := true }
      pure (.ret .unit)
  -- Glue first, under `dropBody`, with `self` a cell holding the struct, from which it may move
  -- fields; then the fields it left, in declaration order (`glueFields`, interp.rs
  -- `drop_fields`), the explicit capabilities going to the first one only when there is no glue.
  | .fobj o fs => do
    checkObj o
    let s ← get
    let ty := (← objAt o).ty
    if isLinear s.prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    let items := fieldItems fs
    match (findStruct s.prog ty).bind (·.drop) with
    | some body => do
      let caps ← glueEnv env explicit ty (((findStruct s.prog ty).map (·.dropCaps)).getD [])
      let c ← newCell "self" (.fobj o fs)
      push (.glueFields c env)
      push (.dropBody o)
      pure (.eval body (("self", .cell c) :: caps.reverse))
    | none => do
      modifyObj o fun x => { x with destroyed := true }
      push (.destroyList items explicit env)
      pure (.ret .unit)
  | .queue q => do
    if !(← queueAt' q).isEmpty then viol .resume "a queue is destroyed holding continuations"
    pure (.ret .unit)
  | .cont c => do
    if (← contAt c).state == .fresh then viol .resume "a continuation is destroyed unconsumed"
    pure (.ret .unit)
  | .enum ty _ ps => do
    if enumLinear (← get).prog ty then
      viol .linear s!"linear `{ty}` is destroyed instead of consumed"
    destroyPs ps
    pure (.ret .unit)
  -- The contents' destruction (glue, then fields), then the storage's reclaim (`reclaim`;
  -- interp.rs `drop_fields` ending in `ListEnd::Reclaim`). `destroy` of an owner releases its
  -- region (interp/drop.rs `destroy` of `Value::Owner`).
  | .box o => do
    if isOwner (← get) o then return ← destroyOwner env explicit o
    checkObj o
    checkRegion o
    let ob ← objAt o
    push (.reclaim o explicit env)
    match ob.content with
    | some v => push (.destroyList [v] explicit env)
    | none => pure ()
    pure (.ret .unit)
  | _ => pure (.ret .unit)

/-- `v.f` of a temporary `v` (interp.rs `project`): field `f` moves out, the rest is dropped,
and a linear struct or one with drop glue cannot be taken apart this way. -/
def projectV (f : String) : Value → M Mode
  | .fobj o fs => do
    checkObj o
    let s ← get
    let ty := (← objAt o).ty
    let j ← fieldIdx o f
    let some (some x) := fs[j]? | viol .objectLiveness "a moved-out place is read"
    let some sd := findStruct s.prog ty | ill s!"no struct `{ty}`"
    for (w, k) in fs.zipIdx do
      if k != j then
        if let some w := w then dropped ((sd.fields[k]?.map (·.name)).getD "_") w
    if sd.destr == .linear then
      viol .linear s!"linear temporary `{ty}` is consumed only in part"
    if sd.drop.isSome then viol .explicitDrop s!"temporary `{ty}` is not destroyed"
    pure (.ret x)
  | .obj o => do
    checkObj o
    ill s!"`{(← objAt o).ty}` has no field `{f}`"
  -- A boxed temporary (interp.rs `project` of a boxed object): its storage is never reclaimed.
  | .box b => do
    checkObj b
    match (← objAt b).content with
    | some (.fobj o fs) => do
      let s ← get
      let ty := (← objAt o).ty
      let j ← fieldIdx o f
      let some (some _) := fs[j]? | viol .objectLiveness "a moved-out place is read"
      let some sd := findStruct s.prog ty | ill s!"no struct `{ty}`"
      for (w, k) in fs.zipIdx do
        if k != j then
          if let some w := w then dropped ((sd.fields[k]?.map (·.name)).getD "_") w
      if sd.destr == .linear then
        viol .linear s!"linear temporary `{ty}` is consumed only in part"
      viol .explicitDrop s!"temporary `{ty}` is not destroyed"
    | some (.obj o) => ill s!"`{(← objAt o).ty}` has no field `{f}`"
    | _ => ill s!"`.{f}` of a box that holds no struct"
  | w => do ill s!"`.{f}` of {← showV w}, which is not a struct"

/-- A suspending op captures the frames down to its handler's delimiter, then runs the clause
above the `with`. -/
def suspend (i : Nat) (h : HandlerDecl) (cl : Clause) (args : List Value) : M Mode := do
  checkLoan i cl.op
  let s ← get
  let isDelim := fun (f : Frame) => match f with | .withBody j => j == i | _ => false
  match s.k.findIdx? isDelim with
  | none => viol .ambient s!"`{cl.op}` suspends outside the body of its handler"
  | some j =>
    set { s with k := s.k.drop (j + 1) }
    let c ← newCont (s.k.take (j + 1)) i
    callClause i h cl args (some c)

def firstMsg (args : List Value) : String :=
  match args with
  | .str m :: _ => m
  | _ => ""

def perform (i : Nat) (op : String) (args : List Value) : M Mode := do
  let inst ← instAt i
  if !inst.active then
    viol .ambient s!"`{op}` performed on an inactive `{inst.effect}` handler"
  match inst.kind with
  | .root eff =>
    match eff with
    | "Panic" | "Fatal" => do
      let m := firstMsg args
      haltStop m ((← get).trace ++ ["fatal:" ++ m])
    | "Process" => do haltStop "abort" (← get).trace
    | "Throw" => pure (.unwind ⟨i, .raise op args⟩)
    | "Signal" => do emit ("signal:" ++ firstMsg args); pure (.ret .unit)
    | "Stderr" => do emit ("stderr:" ++ firstMsg args); pure (.ret .unit)
    | "Alloc" | "Free" | "Stdout" => pure (.ret .unit)
    | e => ill s!"no root semantics for `{e}`"
  | .user h _ =>
    match h.clauses.find? (·.op == op) with
    | none => ill s!"handler `{h.name}` has no clause `{op}`"
    | some cl =>
      match cl.kind with
      | .tail | .fallible => callClause i h cl args none
      | .raise => pure (.unwind ⟨i, .raise op args⟩)
      | .terminal => do push (.terminal op); callClause i h cl args none
      | .linear | .once => suspend i h cl args

/-- Evaluates operands left to right, then does `t`. -/
def args (es : List Expr) (env : Env) (t : Then) (thenDo : List Value → M Mode) : M Mode :=
  match es with
  | [] => thenDo []
  | e :: rest => do push (.args rest [] env t); pure (.eval e env)

/-- The declared field each operand of a literal of `sd` initialises (interp.rs `literal_slots`):
an unknown, repeated or missing field is ill-formed before any operand runs. -/
def literalSlots (sd : StructDecl) (fs : List (String × Nat)) : M (List Nat) := do
  let mut slots := []
  for (f, _) in fs do
    let some j := sd.fields.findIdx? (·.name == f) | ill s!"`{sd.name}` has no field `{f}`"
    if slots.contains j then ill s!"field `{f}` is given twice"
    slots := slots ++ [j]
  if let some (d, _) := sd.fields.zipIdx.find? (fun (_, j) => !slots.contains j) then
    ill s!"this `{sd.name}` literal does not give field `{d.name}`"
  pure slots

/-- A region cell holding `v` (interp/builtin.rs `alloc_ref`'s `ObjKind::Cell`). -/
def newRegionCell (v : Value) : M Nat :=
  modifyGet fun s => (s.objs.length,
    { s with objs := s.objs ++ [{ ty := cellTy, destroyed := false, leaked := false,
                                  content := some v }] })

/-- A new owner of class `cls` whose backing is the `Alloc` capability `c` (interp/builtin.rs
`backing_alloc`, interp/region.rs `new_owner`): `tracked_arena[c]()` or `pool[c]()` (S6 R6). -/
def newOwner (cls : RegionClass) (env : Env) (c : String) : M Mode := do
  let i ← capArg env c
  let inst ← instAt i
  if inst.effect != "Alloc" then ill "an owner takes an `Alloc` capability"
  if !inst.active then viol .ambient "an owner backed by an inactive `Alloc` handler"
  if let some (r, _) := instRegion (← get) i then
    if (← regionAt r).released then viol .regionLiveness "an owner backed by a released region"
  let o ← newObj ownerTy
  modify fun s => { s with regions := s.regions ++ [{ owner := o, backing := i, cls }] }
  pure (.ret (.box o))

/-- The `Panic` capabilities a pool operation names: none (`""`, Syntax.lean) or one. -/
def panicCaps (env : Env) (pa : String) : M (List Nat) :=
  if pa == "" then pure [] else capArgs env [pa]

/-- A stale or foreign `Gen` handle (interp/region.rs `gen_bad`): with no `Panic` capability the
generation monitor, else `panic` performed on it with the handle's kind (`trigger_panic`). -/
def genBad (caps : List Nat) (what kind : String) : M Mode :=
  match caps with
  | [] => viol .generation s!"{what} with no `Panic` capability"
  | p :: _ => do
    if (← instAt p).effect != "Panic" then ill "capability supplied to panic site is not `Panic`"
    perform p "panic" [.str s!"{kind} pool handle"]

/-- `gen_new(o, v)` on `line` (interp/region.rs `gen_op`): the owner, read after `v`, must own a
live pool; the node is a cell of the region, registered for its release, in a slot `gen_free`
gave back (the last first, at its generation) or a fresh one at generation 1. -/
def genNewDo (env : Env) (o : Place) (line : Nat) (v : Value) : M Mode := do
  let r ← ownerAt env o
  let reg ← regionAt r
  if reg.released then viol .regionLiveness "allocation into a released region"
  if reg.cls != .pool then ill "`gen_new` takes a pool region owner"
  backingAlloc line r
  let c ← newRegionCell v
  placeIn c r
  let reg ← regionAt r
  match reg.freeList.getLast? with
  | some sl =>
    let g := ((reg.slots[sl]?).map (·.gen)).getD 1
    modifyRegion r fun x =>
      { x with freeList := x.freeList.dropLast, slots := x.slots.set sl { gen := g, obj := some c } }
    pure (.ret (.gen r sl g))
  | none =>
    modifyRegion r fun x => { x with slots := x.slots ++ [{ gen := 1, obj := some c }] }
    pure (.ret (.gen r reg.slots.length 1))

/-- `gen_get[caps](h)`: a copy of the node a live handle reaches; a stale one is `genBad`. -/
def genGetDo (caps : List Nat) : Value → M Mode
  | .gen r sl g => do
    let reg ← regionAt r
    if reg.released then viol .regionLiveness "handle read after its pool was released"
    let some c := slotNode reg sl g | genBad caps "stale `Gen` handle dereferenced" "stale"
    checkObj c
    let some v := (← objAt c).content | viol .objectLiveness "a moved-out place is read"
    if !(← copyable v) then viol .objectLiveness "non-copy value read through `gen_get`"
    pure (.ret (← copyV v))
  | _ => ill "`gen_get` takes a `Gen` handle"

/-- `gen_set[caps](h, v)`: the node replaced whole, the old value the result; at a stale handle
`v` is the panic site's own operand (`trapped`) while `panic` runs. -/
def genSetDo (caps : List Nat) (env : Env) (h v : Value) : M Mode := do
  let .gen r sl g := h | ill "`gen_set` takes a `Gen` handle"
  let reg ← regionAt r
  if reg.released then viol .regionLiveness "handle written after its pool was released"
  let some c := slotNode reg sl g | do
    if !caps.isEmpty then push (.trapped v env)
    genBad caps "stale `Gen` handle dereferenced" "stale"
  checkObj c
  let some old := (← objAt c).content | viol .objectLiveness "a moved-out place is read"
  modifyObj c fun x => { x with content := some v }
  pure (.ret old)

/-- `gen_free[caps](o, h)` on `line`: the node moves out of pool `o`, whose slot's generation is
bumped and the slot given back (quarantined at `u32::MAX` instead), and the node's storage goes
back through the backing; a foreign or stale handle is `genBad`. -/
def genFreeDo (caps : List Nat) (env : Env) (o : Place) (line : Nat) (h : Value) : M Mode := do
  let r ← ownerAt env o
  let reg ← regionAt r
  if reg.released then viol .regionLiveness "pool accessed after it was released"
  if reg.cls != .pool then ill "`gen_free` takes a pool region owner"
  let .gen gr sl g := h | ill "`gen_free` takes a `Gen` handle"
  if gr != r then return ← genBad caps "foreign `Gen` handle freed" "foreign"
  let some c := slotNode reg sl g | genBad caps "stale `Gen` handle freed" "stale"
  modifyRegion r fun x =>
    if g == 4294967295 then
      { x with slots := x.slots.set sl { gen := g, obj := none, quarantined := true } }
    else { x with slots := x.slots.set sl { gen := g + 1, obj := none }, freeList := x.freeList ++ [sl] }
  checkObj c
  backingFree line r
  let some v := (← objAt c).content | viol .objectLiveness "a moved-out place is read"
  modifyObj c fun x => { x with destroyed := true, content := none }
  pure (.ret v)

/-- `gen_live(o, h)`: whether `h` is a live handle of pool `o`. -/
def genLiveDo (env : Env) (o : Place) (h : Value) : M Mode := do
  let r ← ownerAt env o
  let reg ← regionAt r
  if reg.released then viol .regionLiveness "pool accessed after it was released"
  if reg.cls != .pool then ill "`gen_live` takes a pool region owner"
  let .gen gr sl g := h | ill "`gen_live` takes a `Gen` handle"
  pure (.ret (.bool (gr == r && (slotNode reg sl g).isSome)))

/-- Whether a place goes through a pool node `*[pa] g` (S6 R6). -/
def Place.hasGen : Place → Bool
  | .gen .. => true
  | .deref q | .field q _ => q.hasGen
  | _ => false

/-- R-GenCheck at an access through `*[pa] g` (interp/region.rs `gen_guard`): each handle on the
path is checked before the access, innermost first. A stale one panics through `pa`, the stored
value `pending` the panic site's own operand meanwhile; `none` lets the access go on. -/
def genGuard (env : Env) (pending : Option Value) : Place → M (Option Mode)
  | .field q _ | .deref q => genGuard env pending q
  | .gen pa q => do
    if let some m ← genGuard env pending q then return some m
    let (l, n, z) ← place env q
    match ← peekLoc z l n with
    | .gen r sl g =>
      let reg ← regionAt r
      if reg.released then viol .regionLiveness "handle used after its pool was released"
      if (slotNode reg sl g).isSome then return none
      let caps ← capArgs env [pa]
      if let some v := pending then push (.trapped v env)
      return some (← genBad caps "stale `Gen` handle dereferenced" "stale")
    | _ => return none
  | _ => pure none

/-- A read of a field or pool node place, its handles checked first (`genGuard`). -/
def readGuarded (env : Env) (p : Place) : M Mode := do
  if p.hasGen then
    if let some m ← genGuard env none p then return m
  let (l, n, z) ← place env p
  pure (.ret (← readLoc z l n))

/-- A store of `v` into a field or pool node place, its handles checked first (`genGuard`). -/
def assignGuarded (env : Env) (p : Place) (v : Value) : M Mode := do
  if p.hasGen then
    if let some m ← genGuard env (some v) p then return m
  let (l, n, z) ← place env p
  writeLoc z l n v
  pure (.ret .unit)

/-- The release of region `r` (`Frame.release`): its values destroyed in turn, then the region
released (interp.rs `ListEnd::Release`). -/
def releaseStep (r line : Nat) (explicit : Option (List Nat)) (env : Env) : List Value → M Mode
  | [] => do releaseRegion line r; pure (.ret .unit)
  -- Each value is destroyed at the release's `destroy` (an owner it holds is released there).
  | x :: rest => do
    push (.release r line rest explicit env)
    modify fun s => { s with line }
    destroyV env explicit x

def thenDo (t : Then) (vs : List Value) (env : Env) : M Mode :=
  match t with
  | .fn f caps => do
    if f.caps.length != caps.length then
      ill s!"`{f.name}` takes {f.caps.length} capabilities, given {caps.length}"
    let cenv := (f.caps.zip caps).foldl (fun e (p, c) => (p.name, Bind.cap c) :: e) []
    let (fenv, cells) ← bindParams cenv f.params vs
    noteParamOwners f.line cells vs
    naEnter f.name f.params cells
    push (.call cells)
    pure (.eval f.body fenv)
  | .perform i op => perform i op vs
  | .with_ h c caps body => do
    let fields := (h.fields.map (·.name)).zip (vs.map some)
    let i ← newInst (.user h caps) h.effect fields
    push (.withOuter i)
    push (.withBody i)
    pure (.eval body ((c, .cap i) :: env))
  | .push q => do
    let id ← queueOf env q
    let v := vs.headD .unit
    modify fun s => { s with queues := upd s.queues id (· ++ [v]) }
    pure (.ret .unit)
  | .variant ty v => pure (.ret (.enum ty v (vs.map some)))
  | .struct ty slots => do
    let o ← newObj ty
    let fields := (List.range slots.length).map fun j => (slots.findIdx? (· == j)).bind (vs[·]?)
    pure (.ret (.fobj o fields))
  -- The value is evaluated, then the owner read (interp/builtin.rs `Builtin::AllocRef`): its
  -- region must be live; the allocation takes the region's first chunk; `leak_ref` gives the value up as
  -- `forget` does. The `Ref` names the cell.
  | .allocRef lk o line => do
    let v := vs.headD .unit
    let r ← ownerAt env o
    if (← regionAt r).released then viol .regionLiveness "allocation into a released region"
    ensureChunk line r
    let c ← newRegionCell v
    placeIn c r
    if lk then
      modifyObj c fun x => { x with leaked := true }
      leak o.ownerLabel v
    pure (.ret (.ref (.box c) .unstamped true))
  | .genNew o line => genNewDo env o line (vs.headD .unit)
  | .genGet caps => genGetDo caps (vs.headD .unit)
  | .genSet caps => genSetDo caps env (vs.headD .unit) ((vs.drop 1).headD .unit)
  | .genFree caps o line => genFreeDo caps env o line (vs.headD .unit)
  | .genLive o => genLiveDo env o (vs.headD .unit)

/-- The first arm of variant `x` (interp.rs `arms.iter().find`). -/
def armFor (pats : List Pat) (bodies : List Expr) (x : String) : Option (Pat × Expr) :=
  (pats.zip bodies).find? (·.1.variant == x)

/-- Where a borrow whose walk ended at `l` in zone `z` was made, and its instances (interp/place.rs
`access_in`): of or through handler state with the zone's instances, lying where the zone says
(`Lies`), else past a handle if the zone is one's, else in no handle's storage. -/
def zonePast (z : Zone) (l : Loc) : Past × Insts :=
  let lies : Lies := match z.freeze with
    | .handle _ => .handle
    | .state _ => .own
    | .clear | .frozen _ => .open
  match z.state, l.root with
  | some s, _ => (.state lies, s)
  | none, .field i _ => (.state .own, Insts.one (instId i))
  | none, _ => (match lies with | .open => .no | _ => .handle, [])

/-- Instance `j`'s clause entries in `s` (0 for none). -/
def entriesAt (s : State) (j : Nat) : Nat := ((s.insts[j]?).map (·.entries)).getD 0

/-- A `finally` runs above every clause on stack `k`, top first (interp/place.rs `M::in_finally`):
the code running is a `finally`'s, or a callee's it called. -/
def inFinally : List Frame → Bool
  | [] => false
  | .finally _ _ :: _ => true
  | .clause .. :: _ => false
  | _ :: k => inFinally k

/-- Whether a borrow recording instances `inst`, made now, is one a `finally` made of or through a
`shared` instance's state (interp/place.rs `access_in`'s `fin`): `inFinally`, and one of them is
not exclusive (`Inst.exclusiveState`). -/
def finAt (s : State) (inst : Insts) : Bool :=
  inFinally s.k && inst.any fun j => !(s.insts[j]?).any Inst.exclusiveState

/-- What a borrow of storage that is not handler state, reached in zone `z`, remembers: the run's
write stamp, `zonePast`, the clause entries of each instance it records, and `finAt`. -/
def zoneAccess (s : State) (z : Zone) (l : Loc) : Access :=
  let (past, inst) := zonePast z l
  { epoch := s.writes.length, past, inst := inst.map fun j => (j, entriesAt s j),
    fin := finAt s inst, via := z.via }

/-- What a borrow of `l`, reached in zone `z`, remembers (interp/place.rs `access_in`): of handler
state also its root instance's clause entries (receiver-loan), else `zoneAccess`; and a fresh tag
of its own, a child of the tag of the reference the walk passed last (`naFresh z.via`; per-borrow
tags, docs/research/per-borrow-tags.md: interp's tag is the tag's nearest activation ancestor). -/
def epochOf (z : Zone) (l : Loc) : M Access := do
  let a ← match l.root with
    | .field i _ => do
      let x ← instAt i
      pure { zoneAccess (← get) z l with seen := x.entries }
    | _ => do pure (zoneAccess (← get) z l)
  let t ← naFresh z.via
  pure { a with via := t }

/-- A shared borrow past a field, `&*(*[pa] g).r` among them, its handles checked first
(`genGuard`): what `g`'s node holds is read. -/
def borrowGuarded (env : Env) (p : Place) : M Mode := do
  if p.hasGen then
    if let some m ← genGuard env none p then return m
  let (l, n, z) ← place env p
  let (l, z) ← walkTo z l n
  let epoch ← epochOf z l
  pure (.ret (.ref l epoch false))

def notEnum {α : Type} : Value → M α
  | .obj o => do checkObj o; ill s!"`match` on `{(← objAt o).ty}`, which is not an enum"
  | w => do ill s!"`match` on {← showV w}, which is not an enum"

/-- The arm `match &p` (`write = false`) or `match &mut p` takes for the enum stored at `l`, which
the scrutinee's walk reached in zone `z`: each binder borrows its payload, a place walked again
at each use (interp.rs `eval_match`). -/
def matchRefArm (env : Env) (l : Loc) (z : Zone) (write : Bool) (pats : List Pat)
    (bodies : List Expr) : M Mode := do
  match ← peekLoc .clear l 0 with
  | .enum _ x ps =>
    let some (pat, body) := armFor pats bodies x | ill s!"`match` has no arm for variant `{x}`"
    if pat.binders.length != ps.length then
      ill s!"variant `{x}` has {ps.length} payload(s), pattern binds {pat.binders.length}"
    let epoch ← epochOf z l
    let mut env := env
    let mut cs := []
    for ((b, _), j) in pat.binders.zipIdx do
      if b != "_" then
        let c ← newCell b (.ref (.payload l x j) epoch write)
        cs := cs ++ [c]
        env := (b, .cell c) :: env
    push (.cells cs)
    pure (.eval body env)
  | w => notEnum w

/-- The arm `match v` takes: the payloads move into its binders, and those bound to `_` are
dropped (interp.rs `match_val`). -/
def matchValArm (env : Env) (v : Value) (pats : List Pat) (bodies : List Expr) : M Mode := do
  match v with
  | .enum _ x ps =>
    let some (pat, body) := armFor pats bodies x | ill s!"`match` has no arm for variant `{x}`"
    if pat.binders.length != ps.length then
      ill s!"variant `{x}` has {ps.length} payload(s), pattern binds {pat.binders.length}"
    let mut env := env
    let mut cs := []
    let mut gone := []
    for ((b, _), pv) in pat.binders.zip ps do
      let some w := pv | viol .objectLiveness "a moved-out place is read"
      if b == "_" then gone := gone ++ [w]
      else
        let c ← newCell b w
        cs := cs ++ [c]
        env := (b, .cell c) :: env
    dropAll "_" gone
    push (.cells cs)
    pure (.eval body env)
  | w => notEnum w

def binop (op : BinOp) (x y : Int) : Value :=
  match op with
  | .add => .int (wrap (x + y))
  | .sub => .int (wrap (x - y))
  | .lt => .bool (decide (x < y))
  | .gt => .bool (decide (x > y))
  | .le => .bool (decide (x ≤ y))
  | .ge => .bool (decide (x ≥ y))
  | .eq => .bool (x == y)

-- ---------------------------------------------------------------- transitions

def eval (e : Expr) (env : Env) : M Mode :=
  match e with
  | .unit _ => pure (.ret .unit)
  | .int _ n => pure (.ret (.int n))
  | .bool _ b => pure (.ret (.bool b))
  | .str _ s => pure (.ret (.str s))
  | .read _ (.var x) => do pure (.ret (← readVar env x))
  -- A field or pool node place: its `Gen` handles are checked first (S6 R6, `genGuard`).
  | .read _ (.field q f) => readGuarded env (.field q f)
  | .read _ (.gen pa q) => readGuarded env (.gen pa q)
  | .read _ p => do
    let (l, n, z) ← place env p
    pure (.ret (← readLoc z l n))
  | .let_ _ x _ init body => do push (.let_ x body env); pure (.eval init env)
  | .seq _ a b => do push (.seq b env); pure (.eval a env)
  | .if_ _ c t f => do push (.if_ t f env); pure (.eval c env)
  | .bin _ op a b => do push (.binR op b env); pure (.eval a env)
  | .structLit _ n => do
    match findStruct (← get).prog n with
    | none => ill s!"no struct `{n}`"
    | some _ => pure (.ret (.obj (← newObj n)))
  | .fieldLit _ n fs as => do
    match findStruct (← get).prog n with
    | none => ill s!"no struct `{n}`"
    | some sd =>
      let t := Then.struct n (← literalSlots sd fs)
      args as env t (thenDo t · env)
  | .destroy _ x => do destroyV env none (← takeVar env x)
  | .destroyCaps _ cs x => do
    let v ← takeVar env x
    destroyV env (some (← capArgsR env cs)) v
  | .discard _ x => do
    let v ← takeVar env x
    discarded x v
    leak x v
    pure (.ret .unit)
  | .forget _ x => do
    match lookup env x with
    | some (.cell _) => do leak x (← takeVar env x)
    | _ => pure ()
    pure (.ret .unit)
  | .borrow _ (.deref (.field q f)) => borrowGuarded env (.deref (.field q f))
  | .borrow _ p => do
    let (l, n, z) ← place env p
    let (l, z) ← walkTo z l n
    let epoch ← epochOf z l
    pure (.ret (.ref l epoch false))
  | .borrowMut _ p => do
    let (l, n, z) ← place env p
    let (l, z) ← walkTo z l n
    let epoch ← epochOf z l
    pure (.ret (.ref l epoch true))
  | .assign _ p rhs => do push (.assign p env); pure (.eval rhs env)
  | .call _ f _ caps as => do
    match lookup env f with
    | some (.cell c) => do
      let _ ← peekLoc .clear (.cell c) 0
      ill s!"`{f}` is not callable"
    | _ =>
      match findFn (← get).prog f with
      | none => ill s!"no function `{f}`"
      | some fd => do
        let ids ← capArgsR env caps
        let t := Then.fn fd ids
        args as env t (thenDo t · env)
  | .perform _ c op as => do
    let i ← cap env c
    let t := Then.perform i op
    args as env t (thenDo t · env)
  | .with_ _ c hn caps as body => do
    match findHandler (← get).prog hn with
    | none => ill s!"no handler `{hn}`"
    | some h => do
      if h.caps.length != caps.length || h.fields.length != as.length then
        ill s!"`{hn}` takes {h.caps.length} capabilities and {h.fields.length} fields"
      let ids ← capArgsR env caps
      let t := Then.with_ h c ids body
      args as env t (thenDo t · env)
  | .onAbort _ x g => do push (.guard g env); pure (.eval x env)
  | .abort _ x => do
    match lookup env "self" with
    | some (.selfInst i) => do push (.abort i); pure (.eval x env)
    | _ => ill "`abort` outside a clause"
  | .resume _ k x => do push (.resume k env); pure (.eval x env)
  | .cancel _ k => do resumeCont (← takeCont env k) none
  | .coin _ => do pure (.ret (.bool (← choose)))
  | .event _ x => do push .event; pure (.eval x env)
  | .queue _ => do pure (.ret (.queue (← newQueue)))
  | .push l q k => do
    -- The value is evaluated before the queue is found, as interp.rs's `push` builtin.
    let t := Then.push q
    args [.read l (.var k)] env t (thenDo t · env)
  | .pop _ q => do
    let id ← queueOf env q
    match ← queueAt' id with
    | [] => haltStop "pop from an empty queue" (← get).trace
    | v :: rest => do
      modify fun s => { s with queues := upd s.queues id fun _ => rest }
      pure (.ret v)
  | .dropEmpty _ q => do
    let (l, n, z) ← place env q
    match ← readLoc z l n with
    | .queue id =>
      if (← queueAt' id).isEmpty then pure (.ret .unit)
      else haltStop "drop_empty on a non-empty queue" (← get).trace
    | _ => ill "`drop_empty` takes a queue"
  | .variant _ v bare as => do
    match findVariant (← get).prog v with
    | none => ill s!"no variant `{v}`"
    | some (e, vd) =>
      if bare && !vd.payload.isEmpty then
        ill s!"variant `{v}` takes {vd.payload.length} arguments"
      if !bare && as.length != vd.payload.length then
        ill s!"variant `{v}` takes {vd.payload.length} arguments, given {as.length}"
      let t := Then.variant e.name v
      args as env t (thenDo t · env)
  | .match_ _ none x pats bodies => do push (.match_ pats bodies env); pure (.eval x env)
  | .match_ _ (some w) (.read _ q) pats bodies => do
    let (l, n, z) ← place env q
    let (l, z) ← walkTo z l n
    matchRefArm env l z w pats bodies
  | .match_ .. => ill "a place is a variable, a field or a dereference"
  | .project _ x f => do push (.project f); pure (.eval x env)
  -- The capability resolves before the literal's operands run (interp.rs `cap_arg`).
  | .new _ c x => do
    let i ← capArg env c
    push (.alloc i env)
    pure (.eval x env)
  -- A new region whose backing is `c`'s instance, an active `Alloc` of a live region
  -- (interp/builtin.rs `backing_alloc`, interp/region.rs `alloc_live`, `new_owner`).
  | .arena _ c => do
    let i ← capArg env c
    let inst ← instAt i
    if inst.effect != "Alloc" then ill "`arena` takes an `Alloc` capability"
    if !inst.active then viol .ambient "`arena` backed by an inactive `Alloc` handler"
    if let some (r, _) := instRegion (← get) i then
      if (← regionAt r).released then viol .regionLiveness "`arena` backed by a released region"
    let o ← newObj ownerTy
    modify fun s => { s with regions := s.regions ++ [{ owner := o, backing := i }] }
    pure (.ret (.box o))
  -- The body runs with `o`'s region active (interp.rs `ExprKind::Activate`).
  | .activate _ o body => do
    let r ← regionNamed env o
    pure (.eval body (("with", .selfObj r) :: env))
  | .allocRef l lk o x => do
    let t := Then.allocRef lk o l
    args [x] env t (thenDo t · env)
  -- S6 R6: tracked arenas, pools and the pool operations, whose `Panic` capabilities resolve
  -- before their operands run (interp/builtin.rs `builtin`).
  | .tracked _ c => newOwner .tracked env c
  | .pool _ c => newOwner .pool env c
  | .genNew l o x => do
    let t := Then.genNew o l
    args [x] env t (thenDo t · env)
  | .genGet _ pa g => do
    let t := Then.genGet (← panicCaps env pa)
    args [g] env t (thenDo t · env)
  | .genSet _ pa g v => do
    let t := Then.genSet (← panicCaps env pa)
    args [g, v] env t (thenDo t · env)
  | .genFree l pa o g => do
    let t := Then.genFree (← panicCaps env pa) o l
    args [g] env t (thenDo t · env)
  | .genLive _ o g => do
    let t := Then.genLive o
    args [g] env t (thenDo t · env)

/-- A box holding `v` (interp.rs `K::Alloced`). -/
def newBox (v : Value) : M Nat :=
  modifyGet fun s => (s.objs.length,
    { s with objs := s.objs ++ [{ ty := "Box", destroyed := false, leaked := false,
                                  content := some v }] })

/-- The instance a heap box's reclaim frees through (interp.rs `reclaim`, `free_cap`): the first
of `destroy[caps]` (`explicit`) that frees the heap (its effect includes `Free`, and it serves
the heap, `servesHeap`), else the innermost at the `destroy` site `env`; none is the ambient
monitor. The root's `free` does nothing observable; a user allocator's runs its clause (S6 R7). -/
def freeCap (env : Env) (explicit : Option (List Nat)) : M Nat := do
  let s ← get
  let frees i := (s.insts[i]?.map (includesEffect ·.effect "Free")) == some true &&
    servesHeap s s.insts.length i
  let found := ((explicit.getD []).find? frees).orElse fun _ => env.findSome? fun (_, b) =>
    match b with
    | .cap i => if frees i then some i else none
    | _ => none
  match found with
  | none => viol .ambient "reclaiming a box needs a `Free` for the heap, and none is in scope"
  | some i => pure i

/-- `new`'s literal value `v`, evaluated at the site `env`, is boxed through `Alloc` instance `i`.
Through a region capability the box is placed in its region, which must be live, and the
region's backing gives it its first chunk, the run recorded where the capability was named
(interp.rs `perform` on an `InstKind::Region`, `owner_alloc`; `K::Alloced`'s `live_region` is the
same check here). A user allocator's `alloc` clause runs on a fresh `Layout` above an `allocated`
frame that boxes `v` in the heap once the clause returns its block (S6 R7, `K::Alloced`); the
root's is the heap itself. -/
def allocBox (i : Nat) (env : Env) (v : Value) : M Mode := do
  let inst ← instAt i
  if inst.effect != "Alloc" then ill s!"`new` allocates through `{inst.effect}`, not `Alloc`"
  match instRegion (← get) i with
  | none =>
    match inst.kind with
    | .user h _ =>
      if !servesHeap (← get) (← get).insts.length i then
        ill s!"`{h.name}` allocates in a region the fragment does not make"
      push (.allocated v env)
      perform i "alloc" [.obj (← newObj layoutTy)]
    | .root _ =>
      if !inst.active then
        viol .ambient s!"`alloc` performed on an inactive `{inst.effect}` handler"
      pure (.ret (.box (← newBox v)))
  | some (r, made) =>
    allocThrough i r
    ensureChunk made r
    let o ← newBox v
    placeIn o r
    pure (.ret (.box o))

/-- Below the destruction of box `o`'s contents, its storage is reclaimed: an arena box's goes with
its region; a heap box's through `freeCap`'s instance, whose `free` a user allocator runs as a
clause on the box's block above this frame again, so the box is marked reclaimed first and the
frame's second return only returns (S6 R7). -/
def reclaimBox (o : Nat) (explicit : Option (List Nat)) (env : Env) : M Mode := do
  if (← objAt o).destroyed then return .ret .unit
  modifyObj o fun x => { x with destroyed := true, content := none }
  if (regionOfObj (← get) o).isNone then
    let i ← freeCap env explicit
    if let .user .. := (← instAt i).kind then
      push (.reclaim o explicit env)
      return ← perform i "free" [.unit]
  pure (.ret .unit)

/-- The immediate subexpressions of `e`. -/
def Expr.subs : Expr → List Expr
  | .let_ _ _ _ e b | .seq _ e b | .bin _ _ e b | .onAbort _ e b => [e, b]
  | .if_ _ c t f => [c, t, f]
  | .fieldLit _ _ _ as | .call _ _ _ _ as | .perform _ _ _ as | .variant _ _ _ as => as
  | .with_ _ _ _ _ as b => as ++ [b]
  | .assign _ _ e | .abort _ e | .resume _ _ e | .event _ e | .project _ e _ | .new _ _ e
  | .activate _ _ e | .allocRef _ _ _ e | .genNew _ _ e | .genGet _ _ e | .genFree _ _ _ e
  | .genLive _ _ e => [e]
  | .genSet _ _ g v => [g, v]
  | .match_ _ _ e _ bs => e :: bs
  | _ => []

/-- The first answer of `f` in `e` and its subexpressions, searched `fuel` levels deep. -/
def Expr.findLine (f : Expr → Option Nat) : Nat → Expr → Option Nat
  | 0, _ => none
  | n + 1, e => (f e).orElse fun _ => e.subs.findSome? (Expr.findLine f n)

/-- The first answer of `f` in the code of `p`: what the walk record needs of a drop point the
machine's frames do not carry. -/
def progLine (p : Program) (f : Expr → Option Nat) : Option Nat :=
  let bodies := p.fns.map (·.body) ++
    p.handlers.flatMap (fun h => h.clauses.map (·.body) ++ h.finBody.toList) ++
    p.structs.filterMap (·.drop)
  bodies.findSome? (Expr.findLine f 100000)

/-- The line of the `let x = …` of `p` whose scope is `body`. -/
def letLine (p : Program) (x : String) (body : Expr) : Option Nat :=
  progLine p fun e => match e with
    | .let_ l y _ _ b => if y == x && b == body then some l else none
    | _ => none

/-- The line of the statement of `p` that `b` follows. -/
def stmtLine (p : Program) (b : Expr) : Option Nat :=
  progLine p fun e => match e with
    | .seq _ a b' => if b' == b then some a.line else none
    | _ => none

/-- A `let` binding an owner records its line, where the local's scope end releases it (§2.4). -/
def noteOwnerDecl (c : Nat) (x : String) (body : Expr) (v : Value) : M Unit :=
  if v matches .box _ || holdsBox v then
    modify fun s =>
      { s with ownerDecls := s.ownerDecls ++ [(c, (letLine s.prog x body).getD s.line)] }
  else pure ()

theorem noteOwnerDecl_eq {c : Nat} {x : String} {body : Expr} {v : Value}
    (h : ∀ o, v ≠ .box o) (hb : holdsBox v = false) : noteOwnerDecl c x body v = pure () := by
  cases v <;> first | exact absurd rfl (h _) | simp [noteOwnerDecl, hb]

/-- A value returns to frame `f`. -/
def retFrame (f : Frame) (v : Value) : M Mode :=
  match f with
  | .let_ x body env => do
    let c ← newCell x v
    noteOwnerDecl c x body v
    push (.cells [c])
    pure (.eval body ((x, .cell c) :: env))
  | .cells cs => do endCells cs; pure (.ret v)
  | .seq b env => do
    droppedAt (fun s => (stmtLine s.prog b).getD s.line) "_" v
    pure (.eval b env)
  | .if_ t e env =>
    match v with
    | .bool c => pure (.eval (if c then t else e) env)
    | _ => ill "an `if` condition is not a `Bool`"
  | .binR op rhs env =>
    match v with
    | .int x => do push (.binL op x); pure (.eval rhs env)
    | _ => ill "an arithmetic or comparison operand is not an `Int`"
  | .binL op x =>
    match v with
    | .int y => pure (.ret (binop op x y))
    | _ => ill "an arithmetic or comparison operand is not an `Int`"
  | .args rest done env t =>
    match rest with
    | [] => thenDo t (done ++ [v]) env
    | e :: rest => do push (.args rest (done ++ [v]) env t); pure (.eval e env)
  | .event =>
    match v with
    | .str s => do emit s; pure (.ret .unit)
    | _ => ill "`event` takes a `Str`"
  -- A store into a field or pool node place: its `Gen` handles are checked first (S6 R6).
  | .assign (.field q f) env => assignGuarded env (.field q f) v
  | .assign (.gen pa q) env => assignGuarded env (.gen pa q) v
  | .assign p env => do
    let (l, n, z) ← place env p
    writeLoc z l n v
    pure (.ret .unit)
  | .abort i => pure (.unwind ⟨i, .abort v⟩)
  | .resume k env => do resumeCont (← takeCont env k) (some v)
  | .call cs => do endCells cs; pure (.ret v)
  | .clause i _ cs excl => do
    endCells cs
    if excl then modifyInst i fun x => { x with loan := false }
    pure (.ret v)
  | .terminal op => viol .terminalReturn s!"terminal clause `{op}` returned"
  | .withBody _ | .guard .. => pure (.ret v)
  | .withOuter i => exitWith i v
  | .finally i result => do
    dropped "finally value" v
    finishWith i
    pure (.ret result)
  | .resumeRet i loan cancel => do
    modifyInst i fun x => { x with loan := loan }
    pure (.ret (if cancel then .unit else v))
  | .cleanup pending => do
    dropped "cleanup value" v
    pure (.unwind pending)
  | .dropBody o => do
    dropped "drop glue value" v
    modifyObj o fun x => { x with destroyed := true }
    pure (.ret .unit)
  | .destroyList vs explicit env =>
    match vs with
    | [] => pure (.ret .unit)
    | x :: rest => do push (.destroyList rest none env); destroyV env explicit x
  | .match_ pats bodies env => matchValArm env v pats bodies
  | .project f => projectV f v
  | .glueFields c env => do
    let cell ← cellAt c
    modifyCell c fun x => { x with live := false, val := none }
    match cell.val with
    | some (.fobj _ fs) => do push (.destroyList (fieldItems fs) none env); pure (.ret v)
    | _ => ill "internal: drop glue's `self` was moved"
  | .alloc i env => allocBox i env v
  | .allocated w _ => do pure (.ret (.box (← newBox w)))
  | .reclaim o explicit env => reclaimBox o explicit env
  | .release r line vs explicit env => releaseStep r line explicit env vs
  | .trapped .. => ill "a `Panic` op returned"

/-- An unwind passes frame `f`. -/
def unwindFrame (f : Frame) (u : Unwind) : M Mode :=
  match f with
  | .cells cs | .call cs => do endCells cs; pure (.unwind u)
  | .clause i _ cs excl => do
    endCells cs
    if excl then modifyInst i fun x => { x with loan := false }
    pure (.unwind u)
  | .terminal op => viol .terminalReturn s!"terminal clause `{op}` propagated abort `{u.name}`"
  | .withBody i =>
    if u.target != i then pure (.unwind u) else
    match u.payload with
    | .raise op as => do
      match (← instAt i).kind with
      | .user h _ =>
        match h.clauses.find? (·.op == op) with
        | some cl => callClause i h cl as none
        | none => ill s!"handler `{h.name}` has no clause `{op}`"
      | .root _ => ill "internal: a root instance has no `with`"
    | .abort v => pure (.ret v)
    | .cancel => pure (.ret .unit)
  -- An unwind is a `with` exit: `finally` runs as cleanup, then the unwind resumes.
  | .withOuter i => do push (.cleanup u); exitWith i .unit
  | .finally i v => do
    dropped "with value" v
    finishWith i
    pure (.unwind u)
  | .resumeRet i loan _ => do
    modifyInst i fun x => { x with loan := loan }
    pure (.unwind u)
  | .guard g env => do push (.cleanup u); pure (.eval g env)
  | .cleanup pending =>
    viol .cleanupEscape
      s!"abort `{u.name}` escaped an `on_abort` block while `{pending.name}` was pending"
  | .dropBody o => do
    viol .cleanupEscape s!"abort `{u.name}` escaped the drop glue of `{(← objAt o).ty}`"
  | .destroyList .. | .glueFields .. | .reclaim .. | .release .. =>
    viol .cleanupEscape s!"abort `{u.name}` escaped drop glue"
  -- The trapping built-in's own operand is destroyed as the unwind leaves it (interp.rs
  -- `K::Trapped`), at the destroy site's capabilities, as cleanup.
  | .trapped x env => do push (.cleanup u); destroyV env none x
  -- Operands evaluated but not yet delivered die with the frame that holds them.
  | .args _ done _ _ => do dropAll "evaluated operand" done; pure (.unwind u)
  | .let_ .. | .seq .. | .if_ .. | .binR .. | .binL .. | .event | .assign .. | .abort _
  | .resume .. | .match_ .. | .project _ | .alloc .. => pure (.unwind u)
  -- An aborted allocation destroys its own operand, then the unwind goes on (interp.rs
  -- `K::Alloced`, R-Edge clause 11).
  | .allocated w env => do push (.cleanup u); destroyV env none w

def setMode (m : Mode) : M Unit := modify fun s => { s with mode := m }

/-- One transition of a state whose stack is not empty. -/
def stepM : M Unit := do
  let s ← get
  match s.mode with
  | .eval e env => do
    set { s with line := e.line }
    setMode (← eval e env)
  | .ret v =>
    match s.k with
    | [] => ill "internal: return from an empty stack"
    | f :: k => do set { s with k := k }; setMode (← retFrame f v)
  | .unwind u =>
    match s.k with
    | [] => ill "internal: unwind from an empty stack"
    | f :: k => do set { s with k := k }; setMode (← unwindFrame f u)

/-- Why the run ended when an abort reached the root: its message, or the op's name. -/
def unwindReason (u : Unwind) : String :=
  match u.payload with
  | .raise _ (.str m :: _) => m
  | _ => u.name

def step (s : State) : Step :=
  match s.mode, s.k with
  | .ret v, [] => .final (.value (showValue s v)) s.trace
  | .unwind u, [] =>
    match s.insts[u.target]? with
    | some { kind := .root _, .. } => .final (.unwind (unwindReason u)) s.trace
    | _ =>
      .stuck .ambient s!"abort `{u.name}` reached the root with no active handler" s.line
  | mode, _ =>
    let line := match mode with
      | .eval e _ => e.line
      | _ => s.line
    match stepM.run s with
    | .ok ((), s') => .next s'
    | .error (.halt m tr) => .final (.halt m) tr
    | .error (.viol m d) => .stuck m d line
    | .error (.ill w) => .illFormed w
    -- A reference cycle: interp.rs follows it until its fuel runs out.
    | .error .limit => .inconclusive

/-- The state before `main` runs: one root instance per capability parameter of `main`. -/
def initialMain (p : Program) (forced : List Bool) : Except String State := do
  let some main := findFn p "main" | throw "the program has no `main`"
  let mut insts : List Inst := []
  let mut env : Env := []
  for cp in main.caps do
    if !rootEffects.contains cp.effect then
      throw s!"the root supplies no `{cp.effect}` for `main`'s `{cp.name}`"
    env := (cp.name, .cap insts.length) :: env
    insts := insts ++ [⟨.root cp.effect, cp.effect, true, [], false, 0⟩]
  pure {
    prog := p, mode := .eval main.body env, k := [.call []], cells := [], objs := [],
    insts := insts, conts := [], queues := [], trace := [], forced := forced, made := [],
    line := main.line }

/-- A handler whose `region c` names none of its capability parameters (S6 R7) is ill-formed:
interp.rs finds out where it installs one, the model before the run, which a run category does not
tell apart. Then `initialMain`. -/
def initial (p : Program) (forced : List Bool) : Except String State :=
  if p.handlers.any fun h => h.regionFrom.any fun c => !h.caps.any (·.name == c) then
    .error "a handler's `region` names none of its capabilities"
  else initialMain p forced

/-- Runs at most `fuel` transitions, keeping the state it stopped in. -/
def driveS : Nat → State → RunResult × State
  | 0, s => (.inconclusive, s)
  | n + 1, s =>
    match step s with
    | .next s' => driveS n s'
    | .final o tr => (.outcome o tr, s)
    | .stuck m d l => (.violation m d l, s)
    | .illFormed w => (.illFormed w, s)
    | .inconclusive => (.inconclusive, s)

/-- The run's result with its frozen-referent hit (interp/place.rs `frozen_report`, decision
6500), else its `noalias` hit (interp/alias.rs `na_report`): a run that ended other than by a
monitor's violation (an outcome, a halt, a reference cycle, an ill-formed construct, fuel) in state
`s` with a hit noted ends in it, at the hit's line. A hit the step that halts or meets a cycle
noted is raised there (`haltStop`, `limitStop`); one noted in a step that then finds an ill-formed
construct is dropped with that step's state. -/
def frozenReport (r : RunResult) (s : State) : RunResult :=
  match r, s.frozen with
  | .violation .., _ => r
  | _, some (d, l) => .violation .frozenReferent d l
  | _, none =>
    match s.noalias with
    | some (d, l) => .violation .noalias d l
    | none => r

/-- Runs `main` with `forced` as the first `coin()` answers; returns every answer made. -/
def runPath (p : Program) (fuel : Nat) (forced : List Bool) : RunResult × List Bool :=
  match initial p forced with
  | .error w => (.illFormed w, [])
  | .ok s =>
    let (r, s') := driveS fuel s
    (frozenReport r s', s'.made)

/-- The objects values `vs` hold (interp/drop.rs `owned_objs`): a struct and its fields', a box
and its contents'; `n` bounds the walk. -/
def heldObjs (s : State) : Nat → List Value → List Nat
  | 0, _ | _, [] => []
  | n + 1, v :: vs => match v with
    | .obj o => o :: heldObjs s n vs
    | .fobj o fs => o :: heldObjs s n (fs.filterMap id ++ vs)
    | .enum _ _ ps => heldObjs s n (ps.filterMap id ++ vs)
    | .box o => o :: heldObjs s n (((s.objs[o]?).bind (·.content)).toList ++ vs)
    | _ => heldObjs s n vs

/-- The end-of-run sweep of the heap (interp/drop.rs `sweep`, decision 335), on a run that ended
other than by a halt in state `s`: a heap box neither destroyed nor leaked, and not held by the
value `main` returned, which the root then owns, is explicit-drop. It runs after `step`'s last
transition, as weir's after its step loop, so `NeverStuck` does not state it; no box exists in
W₂–W₄. -/
def heapSweep (s : State) : Option String :=
  let handed := match s.mode with
    | .ret v => heldObjs s (s.objs.length * 64 + 64) [v]
    | _ => []
  let live := (List.range s.objs.length).find? fun o => (s.objs[o]?).any fun ob =>
    ob.ty == "Box" && !ob.destroyed && !ob.leaked && (regionOfObj s o).isNone && !handed.contains o
  live.map fun o => s!"a `Box {((s.objs[o]?).bind (·.content)).map (showValue s) |>.getD "?"}` in \
    the heap is neither destroyed nor leaked when the run ends"

/-- `runPath`, with the path's walk record (§2.4), the end-of-run heap sweep (`heapSweep`) and the
frozen-referent report (`frozenReport`), in interp.rs `run_main`'s order. -/
def runPathW (p : Program) (fuel : Nat) (forced : List Bool) :
    RunResult × List Bool × List (String × Nat) :=
  match initial p forced with
  | .error w => (.illFormed w, [], [])
  | .ok s =>
    let (r, s') := driveS fuel s
    let r := match r with
      | .outcome (.halt _) _ => r
      | .outcome _ _ => match heapSweep s' with
        | some d => .violation .explicitDrop d s'.line
        | none => r
      | _ => r
    (frozenReport r s', s'.made, s'.visits)

structure Exploration where
  /-- Paths run, one per distinct sequence of `coin()` answers. -/
  paths : Nat
  /-- Every path was run. -/
  exhaustive : Bool
  /-- Paths that ran out of fuel. -/
  inconclusive : Nat
  /-- The first path that ended in a violation or found an ill-formed construct. -/
  stopped : Option (List Bool × RunResult)
  /-- Each path's walk record, in run order. -/
  visits : List (List (String × Nat))
  deriving Repr, Inhabited

def exploreGo (p : Program) (fuel : Nat) : Nat → List Bool → Exploration → Exploration
  | 0, _, ex => ex
  | n + 1, forced, ex =>
    let (r, made, vs) := runPathW p fuel forced
    let ex := { ex with paths := ex.paths + 1, visits := ex.visits ++ [vs] }
    match r with
    | .violation .. | .illFormed _ => { ex with stopped := some (made, r) }
    | _ =>
      let ex := match r with
        | .inconclusive => { ex with inconclusive := ex.inconclusive + 1 }
        | _ => ex
      -- The next path flips the last `false` answer and drops the answers after it.
      match (List.range made.length).reverse.find? (fun j => made[j]? == some false) with
      | some j => exploreGo p fuel n (made.take j ++ [true]) ex
      | none => { ex with exhaustive := true }

/-- Runs `main` once per sequence of `coin()` answers, depth first with `false` before `true`,
until a violation or an ill-formed construct, or `maxPaths` paths. The default path runs first. -/
def explore (p : Program) (fuel maxPaths : Nat) : Exploration :=
  exploreGo p fuel maxPaths [] ⟨0, false, 0, none, []⟩

end KW
