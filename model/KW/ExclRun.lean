/-
Executable readings of `ExclInv` over per-borrow tags (docs/research/per-borrow-tags.md §5; round
r8400, ported from round r8100's parked `r8100-excl-run-wip`, which read the shared half only).
`kw --excl-inv` runs the default path and reports, per reading (`Reading`), the first step at which
it fails; `just model-diff` and `just model-matrices-diff` fail an accepted program on which a
reading `Reading.gates` names fails (model/judge.sh `excl_report`, decision 8489).

Eager readings ask, before every step, a property of every borrow the state stores (live cells,
objects' contents, instances' fields): the machine does not know which stored borrow is live, so
they fail at the write that makes a *dead* borrow stale too, and do not gate.
- `shared`: r8100's reading, a shared borrow outside handle storage calm on its own place;
- `deep`: the same over frozen-referent's reach (its place and, through the `&mut`s held in place
  there, theirs: `CalmAt`'s second half);
- `excl`: the exclusive half's X2, an `&mut` outside handle storage whose place no write since its
  epoch met through a tag not descending from its own;
- `rel`: X1, two stored borrows meeting, one writing, with unrelated tags.
The at-use readings ask it only of a borrow a step uses, live by definition: every stored borrow
is watched by a synthetic activation of its tag and place for one step, run beside the real one,
and a use is an access of its place through a descendant of its tag (`Act.record`'s `based`).
`use-shared` and `use-excl` are `shared` and `excl` of the used borrow, and gate; `use-rel` is a
stored borrow taken after the used one, meeting it, one writing, not through it (E3, E4 ended the
used one), live or not, and does not gate (`Reading.gates`).
-/
module

public import KW.Semantics

@[expose] public section

namespace KW.ExclRun

/-- The values `vs` hold in place: each, a struct's fields, an enum's payloads (a box's contents
are an object's, read from `State.objs`); `n` bounds the walk. -/
def flat : Nat → List Value → List Value
  | 0, _ | _, [] => []
  | n + 1, v :: vs => v :: match v with
    | .fobj _ fs => flat n (fs.filterMap id ++ vs)
    | .enum _ _ ps => flat n (ps.filterMap id ++ vs)
    | _ => flat n vs

/-- What the state stores: live cells' values, objects' contents, instances' fields. -/
def stored (s : State) : List Value :=
  (s.cells.filter (·.live)).filterMap (·.val) ++ s.objs.filterMap (·.content) ++
    s.insts.flatMap fun i => i.fields.filterMap (·.2)

/-- The writes logged after write stamp `t`, newest first, each with the tag it went through. -/
def writesVia (s : State) (t : Nat) : List (Loc × Nat) :=
  (s.writes.zip s.writeVia).take (s.writes.length - t)

/-- `l` lies in handle storage, which `ExclInv` exempts (E2): handler state (receiver-loan plays
the exclusive half there), a region cell or a pool node. -/
def handleStorage (s : State) (l : Loc) : Bool :=
  match l.root with
  | .field _ _ => true
  | .box o => (s.objs[o]?).any (·.ty == cellTy)
  | _ => false

/-- A shared borrow made in no handle's storage that a write since its epoch met on its own place
(r8100's reading). -/
def staleShared (s : State) : Value → Bool
  | .ref l a false => a.past == .no &&
      (writesAfter s.writes a.epoch).any fun w => l.within w || w.within l
  | _ => false

/-- The places frozen-referent's walk from `l` reaches through `&mut`s held in place, `l` first;
`n` bounds the depth. -/
def reachMut (s : State) : Nat → Loc → List Loc
  | 0, l => [l]
  | n + 1, l =>
    let held := match (slotVal l).run' s with
      | .ok (some v) => flat 1000 [v]
      | _ => []
    l :: held.flatMap fun
      | .ref q _ true => reachMut s n q
      | _ => []

/-- `staleShared` over frozen-referent's reach (`CalmAt`). -/
def staleDeep (s : State) : Value → Bool
  | .ref l a false => a.past == .no &&
      (reachMut s 8 l).any fun q =>
        (writesAfter s.writes a.epoch).any fun w => q.within w || w.within q
  | _ => false

/-- The exclusive half's failure: an `&mut` outside handle storage whose place a write since its
epoch met through a tag not descending from its own. -/
def staleExcl (s : State) : Value → Bool
  | .ref l a true => a.past == .no && !handleStorage s l &&
      (writesVia s a.epoch).any fun (w, t) => w.meets l && !descends s.parent a.via t t
  | _ => false

/-- The stored borrows `ExclInv` constrains: made in no handle's storage, outside it. -/
def storedRefs (s : State) : List (Loc × Access × Bool) := (flat 100000 (stored s)).filterMap fun
  | .ref l a w => if a.past == .no && !handleStorage s l then some (l, a, w) else none
  | _ => none

/-- Tags `t` and `u` are related in the tag tree: one descends from the other. -/
def related (s : State) (t u : Nat) : Bool := descends s.parent t u u || descends s.parent u t t

/-- The exclusive half's relation part, eagerly: two stored borrows meeting, one writing, with
unrelated tags. -/
def unrelatedPair (s : State) (rs : List (Loc × Access × Bool)) : Bool :=
  rs.any fun (l, a, w) => rs.any fun (m, b, x) =>
    (w || x) && a.via != b.via && l.meets m && !related s a.via b.via

/-- At a use of the stored borrow `(l, a, w)`: a borrow stored then, taken after it (a younger
tag), meeting it, one of the two writing, and not taken through it. Taking it ended the used one
(E3, E4), so on an accepted program it is never used again. -/
def youngerUnrelated (s : State) (rs : List (Loc × Access × Bool)) : Loc × Access × Bool → Bool
  | (l, a, w) => rs.any fun (m, b, x) =>
      (w || x) && b.via > a.via && l.meets m && !descends s.parent a.via b.via b.via

/-- The cell number from which synthetic activations are numbered (no real cell reaches it). -/
def sentinel : Nat := 1000000000

/-- One synthetic activation per stored borrow: its tag and place, numbered by its index. -/
def watch (rs : List (Loc × Access × Bool)) : List Act :=
  rs.zipIdx.map fun ((l, a, w), i) =>
    ({ tag := a.via, loc := l, cell := sentinel + i, who := "excl", param := "",
       readonly := !w } : Act)

/-- The stored borrows a step from `s` uses: an access of a place meeting one's through a
descendant of its tag, seen by its synthetic activation in a copy of the step. -/
def usedRefs (s : State) (rs : List (Loc × Access × Bool)) : List (Loc × Access × Bool) :=
  if rs.isEmpty then [] else
  match step { s with acts := s.acts ++ watch rs } with
  | .next s' =>
    (s'.acts.filter fun a => a.cell ≥ sentinel && a.seen.any (·.2.1)).filterMap fun a =>
      rs[a.cell - sentinel]?
  | _ => []

/-- The borrow as a value, for the per-value readings. -/
def asV : Loc × Access × Bool → Value
  | (l, a, w) => .ref l a w

/-- The readings of `ExclInv` `kw --excl-inv` reports, in its order: the eager ones, then those
at use. -/
inductive Reading where
  | shared | deep | excl | rel | useShared | useExcl | useRel
  deriving DecidableEq

def Reading.all : List Reading := [.shared, .deep, .excl, .rel, .useShared, .useExcl, .useRel]

/-- `all` lists every reading, so a new one is reported, and classified by `gates`. -/
theorem Reading.mem_all (r : Reading) : r ∈ Reading.all := by cases r <;> decide

def Reading.name : Reading → String
  | .shared => "shared" | .deep => "deep" | .excl => "excl" | .rel => "rel"
  | .useShared => "use-shared" | .useExcl => "use-excl" | .useRel => "use-rel"

/-- The readings `just model-diff` and `just model-matrices-diff` fail an accepted program on
(model/judge.sh `excl_report`, decision 8489): `use-shared` and `use-excl`, which ask only of the
borrow a step uses, live by definition. The eager ones read dead borrows too (a stale borrow never
used again fails them on accepted programs), so they need liveness and do not gate; nor does
`use-rel`, whose partner (the younger borrow) is any stored one, live or dead: it fails on 111
accepted, monitor-quiet programs of the reserved-source matrix, a reserved operand's `&mut` copied
(a fresh tag at the copy, not at the activation) and a shared borrow of its source taken by a
later operand, stored outward and dead by the activation (decision 8490;
spikes/r8400-tag-spike/findings/). A new reading is classified here, or `kw` does not build. -/
def Reading.gates : Reading → Bool
  | .useShared | .useExcl => true
  | .shared | .deep | .excl | .rel | .useRel => false

/-- Whether reading `r` fails before the step from `s`, `rs` the borrows `s` stores and `us` those
the step uses. -/
def Reading.fails (s : State) (rs us : List (Loc × Access × Bool)) : Reading → Bool
  | .shared => rs.any (staleShared s ∘ asV)
  | .deep => rs.any (staleDeep s ∘ asV)
  | .excl => rs.any (staleExcl s ∘ asV)
  | .rel => unrelatedPair s rs
  | .useShared => us.any (staleShared s ∘ asV)
  | .useExcl => us.any (staleExcl s ∘ asV)
  | .useRel => us.any (youngerUnrelated s rs)

/-- The first (step, line) each reading of `Reading.all` fails at, in its order, and the steps at
which frozen-referent's and `noalias`'s hits are first noted. -/
structure Firsts where
  readings : List (Reading × Option (Nat × Nat)) := Reading.all.map (·, none)
  frozen : Option (Nat × Nat) := none
  noalias : Option (Nat × Nat) := none

/-- Runs the default path from `s`, checking each reading not yet failed before every step. -/
def drive : Nat → Nat → State → Firsts → RunResult × Firsts
  | 0, _, _, f => (.inconclusive, f)
  | n + 1, k, s, f =>
    let rs := storedRefs s
    let us := usedRefs s rs
    let f := { f with
      readings := f.readings.map fun (r, o) => (r, o <|> if r.fails s rs us then some (k, s.line) else none)
      frozen := f.frozen <|> s.frozen.map fun (_, l) => (k, l)
      noalias := f.noalias <|> s.noalias.map fun (_, l) => (k, l) }
    match step s with
    | .next s' => drive n (k + 1) s' f
    | .final o tr => (.outcome o tr, f)
    | .stuck m d l => (.violation m d l, f)
    | .illFormed w => (.illFormed w, f)
    | .inconclusive => (.inconclusive, f)

def show1 (name : String) : Option (Nat × Nat) → String
  | none => s!"{name} ok"
  | some (k, l) => s!"{name} {k}@{l}"

/-- The `excl:` and `excl-gate:` lines for the default path of `p`: `excl:` each reading of
`Reading.all`, then frozen-referent's and `noalias`'s noted hits, `excl-gate:` the readings that
gate, each `<name> ok` or `<name> <step>@<line>` (the first step it fails at). `plant`, a test's
(`KW_EXCL_PLANT`), fails that reading at step 0. -/
def report (p : Program) (fuel : Nat) (plant : Option Reading := none) : List String :=
  match initial p [] with
  | .error _ => ["excl: ill-formed", "excl-gate: ill-formed"]
  | .ok s =>
    let (_, f) := drive fuel 0 s {}
    let rs := f.readings.map fun (r, o) => (r, if plant == some r then some (0, s.line) else o)
    let line (rs : List (Reading × Option (Nat × Nat))) := rs.map fun (r, o) => show1 r.name o
    ["excl: " ++ " ".intercalate (line rs ++ [show1 "frozen" f.frozen, show1 "noalias" f.noalias]),
      "excl-gate: " ++ " ".intercalate (line (rs.filter (·.1.gates)))]

end KW.ExclRun
