/-
The refinement fragment's case count (research/w4-kernel.md §7, step 9's slices): over `weir kernel`
exports (one JSON file per corpus case inside Kernel W), how many satisfy `FragW4R ∧ DeclW3`
(`Refine/FragFacts.lean`), and, for slice planning, the same under widened code predicates.
Run by `model/scripts/frag-count.sh`. The `this tree` row reads the tree's own `codeS1` (the count
of the tree it is run on, as long as `declB` transcribes `DeclW3` field by field: kept in step by
review only); the widenings extend the tree's `codeS1` by the next slices' forms, cumulatively, and
`--list` names the cases each adds over the tree.

Usage: lake env lean --run scripts/FragCount.lean <dir>   (files `<dir>/{accept,reject}/*.json`)
-/
import KW.Refine.FragFacts

open KW KW.W2 KW.Refine

/-- A widening of `codeS1` for slice planning (round 3715, research/w4-kernel.md §7): each flag
admits one slice's forms over the tree's `codeS1`. All flags false is `codeS1`. -/
structure Var where
  /-- A non-suspending clause body holding an `abort` may borrow (`clauseB`'s `abort` restriction
  dropped, decision 3520's follow-up). -/
  abortB : Bool := false
  /-- `match &*o` of a borrow local outside suspending clause tails (restriction 9). -/
  derefM : Bool := false
  /-- A function returning a borrow takes no `match &*o` (the `DeclW3` conjunct `derefM` needs). -/
  derefMRet : Bool := false
  /-- B2: `self.f = e`. -/
  asgField : Bool := false
  /-- C1: `&self.f`, `match &self.f`. -/
  borrowField : Bool := false
  /-- C2: op results borrowing handler state (`OpsInert` dropped). -/
  opBorrow : Bool := false
  /-- F: struct fields and field places. -/
  fieldPl : Bool := false
  /-- S2b: `*b = e` through a `match &mut` binder (outside `codeS1` since decision 6535). -/
  asgDeref : Bool := false
  /-- `&mut` of a local as a `let` initializer whose body uses the binder only as `*r` and
  `*r = e` (`Check.nonDerefNames`), and `&mut` types in `let` annotations (round r8100, KWMut). -/
  mutLocal : Bool := false
  /-- `&mut` operands: `&mut` anywhere in code, `&mut` parameter types (functions, ops, clauses). -/
  mutCall : Bool := false
  /-- `&mut` in result types (functions, ops). -/
  mutRes : Bool := false

/-- `&mut` read as `&`, in a type (for the syntactic fragment of a widened program). -/
def eraseTy : Ty → Ty
  | .refMut t | .ref t => .ref (eraseTy t)
  | t => t

/-- A type the widening admits where `allow` says an `&mut` may stand: W₄'s once `&mut` is read
as `&`, and no `&mut` (`Check.tyMut`) unless allowed. -/
def tyV (allow : Bool) (t : Ty) : Bool := W4.tyW4 (eraseTy t) && (allow || !Check.tyMut t)

def retV (allow : Bool) (t : Ty) : Bool := W4.retW4 (eraseTy t) && (allow || !Check.tyMut t)

mutual
def codeV (v : Var) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .read _ (.var _) | .structLit .. => true
  | .read _ (.deref q) => derefVar q
  | .read _ (.selfField _) => true
  | .read _ (.field ..) => v.fieldPl
  | .borrow _ (.var x) => x != "self"
  | .borrow _ (.selfField _) => v.borrowField
  | .borrow _ (.field ..) => v.fieldPl
  | .borrowMut _ (.var x) => v.mutCall && x != "self"
  | .destroy .. | .discard .. | .forget .. => true
  | .assign _ (.var x) e =>
    x != "self" && codeV v e && !(W4.consumes e).contains x && !(borrowsOf e).contains x
  | .assign _ (.deref (.var b)) e => v.asgDeref && b != "self" && codeV v e
  | .assign _ (.selfField _) e => v.asgField && codeV v e
  | .let_ _ r ann (.borrowMut _ (.var x)) b =>
    v.mutLocal && x != "self" && r != "self" && ann.all (tyV true) &&
      (v.mutCall || !(Check.nonDerefNames b).contains r) && codeV v b
  | .let_ _ _ ann a b =>
    ann.all (tyV v.mutLocal) && codeV v a && codeV v b && disj (asgs b) (W4.consumes a ++ borrowsOf a)
  | .seq _ a b | .bin _ _ a b =>
    codeV v a && codeV v b && disj (asgs b) (W4.consumes a ++ borrowsOf a)
  | .onAbort _ a b => codeV v a && codeV v b && guardSide a b
  | .if_ _ c t e =>
    codeV v c && codeV v t && codeV v e && disj (asgs t ++ asgs e) (W4.consumes c ++ borrowsOf c)
  | .event _ e | .abort _ e => codeV v e
  | .call _ _ ts _ args => ts.isEmpty && codesV v args && (asgsL args).isEmpty
  | .perform _ _ _ args => codesV v args && (asgsL args).isEmpty
  | .with_ _ _ _ _ args body =>
    codesV v args && (asgsL args).isEmpty && disj (asgs body) (W4.consumesL args ++ borrowsOfL args) &&
      codeV v body && disj (asgs body) (borrowsOf body)
  | .variant _ _ _ args => codesV v args && (asgsL args).isEmpty
  | .fieldLit _ _ _ args => v.fieldPl && codesV v args && (asgsL args).isEmpty
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && codeV v x && codesV v bodies &&
      disj (asgsL bodies) (W4.consumes x ++ borrowsOf x)
  | .match_ _ (some m) (.read _ (.var x)) pats bodies =>
    x != "self" && (pats.length == bodies.length) && codesV v bodies && disj (asgsL bodies) [x] &&
      (!m || !Check.muWhole pats bodies)
  | .match_ _ (some false) (.read _ (.deref (.var o))) pats bodies =>
    v.derefM && o != "self" && (pats.length == bodies.length) && codesV v bodies
  | .match_ _ (some false) (.read _ (.selfField _)) pats bodies =>
    v.borrowField && (pats.length == bodies.length) && codesV v bodies
  | _ => false
def codesV (v : Var) : List Expr → Bool
  | [] => true
  | e :: es => codeV v e && codesV v es
end

/-- Some `match &*o` in the expression. -/
partial def hasDerefM : Expr → Bool
  | .match_ _ (some false) (.read _ (.deref _)) _ _ => true
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e | .project _ e _ | .new _ _ e => hasDerefM e
  | .let_ _ _ _ a b | .seq _ a b | .bin _ _ a b | .onAbort _ a b => hasDerefM a || hasDerefM b
  | .if_ _ c t e => hasDerefM c || hasDerefM t || hasDerefM e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    args.any hasDerefM
  | .with_ _ _ _ _ args body => args.any hasDerefM || hasDerefM body
  | .match_ _ _ x _ bodies => hasDerefM x || bodies.any hasDerefM
  | _ => false

/-- `clauseB` with the `abort` restriction dropped. -/
def clauseBV (v : Var) (cl : Clause) : Bool :=
  if v.abortB then bfree cl.body || !(hasGuard cl.body || cl.kind == .raise) else clauseB cl

/-- `DeclW3` as a decision, field by field, with `codeS1` widened by `v` (`tree`: the tree's own
`codeS1` and `clauseB`). -/
def declB (v : Var) (p : Program) (tree : Bool := false) : Bool :=
  let code := if tree then codeS1 else codeV v
  -- fnBody
  p.fns.all (fun fd => code fd.body) &&
  (!v.derefMRet || tree || p.fns.all (fun fd => !isRefTy fd.ret || !hasDerefM fd.body)) &&
  -- dropBody
  p.structs.all (fun sd => sd.drop.all code) &&
  -- finBody
  p.handlers.all (fun h => h.finBody.all code) &&
  -- clauseBody
  p.handlers.all (fun h => h.clauses.all fun cl =>
    if kindS cl.kind then
      match cl.cont with
      | some kn => kn != "self" && cl.params.all (·.name != kn) && tailS kn cl.body
      | none => false
    else code cl.body) &&
  -- raiseBody
  p.handlers.all (fun h => h.clauses.all fun cl => cl.kind != .raise || (asgs cl.body).isEmpty) &&
  -- dropFree, finFree, clauseFree, suspB
  p.structs.all (fun sd => sd.drop.all bfree) &&
  p.handlers.all (fun h => h.finBody.all bfree) &&
  p.handlers.all (fun h => h.clauses.all fun cl => if tree then clauseB cl else clauseBV v cl) &&
  -- fnSig, clauseSig, opSig
  p.fns.all (fun fd => fd.params.all (tyV v.mutCall ·.ty) && retV v.mutRes fd.ret) &&
  p.handlers.all (fun h => h.clauses.all fun cl => cl.params.all (tyV v.mutCall ·.ty)) &&
  p.effects.all (fun ed => ed.ops.all fun od =>
    od.params.all (tyV v.mutCall ·.ty) && retV v.mutRes od.ret) &&
  -- inert, bare, finGuard, fieldsMd, mutFree, fieldsNd, clauseCopy
  (v.opBorrow || !stateful p || p.effects.all fun ed => ed.ops.all fun od => !isRefTy od.ret) &&
  (v.fieldPl || p.structs.all (fun sd => sd.fields.isEmpty)) &&
  p.handlers.all (fun h => h.fields.isEmpty || h.finBody.all (!hasGuard ·)) &&
  p.handlers.all (fun h => h.fields.all fun f => !W2.md p f.ty) &&
  (v.asgField || p.handlers.all (fun h => !h.fields.any fun f => h.mutFields.contains f.name)) &&
  p.handlers.all (fun h => (h.fields.map (·.name)).Nodup) &&
  (v.borrowField || p.handlers.all (fun h => h.clauses.all fun cl =>
    (Check.selfFieldsOf cl.body).all fun x => (W2.fieldTy p h.name x).all (W2.copyTy p)))

def fragB (p : Program) : Bool := inW2 p || W3.inW3 p || W4.inW4 p

/-- Every `&mut` of the program stands where `v` admits one (the `&mut` slices only; for the
check₂ level, whose syntactic fragment is `fragB` of the program with `&mut` read as `&`). -/
partial def mutE (v : Var) : Expr → Bool
  | .let_ _ r _ (.borrowMut _ (.var _)) b =>
    v.mutLocal && (v.mutCall || !(Check.nonDerefNames b).contains r) && mutE v b
  | .borrowMut .. => v.mutCall
  | .let_ _ _ ann a b => ann.all (fun t => v.mutLocal || !Check.tyMut t) && mutE v a && mutE v b
  | .assign _ _ e | .event _ e | .abort _ e | .resume _ _ e | .project _ e _ | .new _ _ e => mutE v e
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => mutE v a && mutE v b
  | .if_ _ c t e => mutE v c && mutE v t && mutE v e
  | .call _ _ _ _ args | .perform _ _ _ args | .variant _ _ _ args | .fieldLit _ _ _ args =>
    args.all (mutE v)
  | .with_ _ _ _ _ args body => args.all (mutE v) && mutE v body
  | .match_ _ b x pats bodies =>
    (b != some true || !Check.muWhole pats bodies || v.mutCall) && mutE v x && bodies.all (mutE v)
  | _ => true

def mutFit (v : Var) (p : Program) : Bool :=
  let noM (ok : Bool) (t : Ty) := ok || !Check.tyMut t
  p.fns.all (fun fd => fd.params.all (noM v.mutCall ·.ty) && noM v.mutRes fd.ret && mutE v fd.body) &&
  p.structs.all (fun sd => sd.fields.all (noM v.fieldPl ·.ty) && sd.drop.all (mutE v)) &&
  p.enums.all (·.variants.all (·.payload.all (noM v.fieldPl))) &&
  p.effects.all (·.ops.all fun od => od.params.all (noM v.mutCall ·.ty) && noM v.mutRes od.ret) &&
  p.handlers.all fun h => h.fields.all (noM v.fieldPl ·.ty) && h.finBody.all (mutE v) &&
    h.clauses.all fun cl => cl.params.all (noM v.mutCall ·.ty) && mutE v cl.body

def variants : List (String × Var) :=
  let a : Var := { abortB := true, asgDeref := true }
  let d : Var := { a with derefM := true, derefMRet := true }
  let b2 : Var := { d with asgField := true }
  let c1 : Var := { b2 with borrowField := true }
  let c2 : Var := { c1 with opBorrow := true }
  [("abort restriction dropped", a),
   ("+ match &*o outside suspending tails (no borrow-returning fn takes one)", d),
   ("+ B2 (self.f = e)", b2),
   ("+ C1 (&self.f, match &self.f)", c1),
   ("+ C2 (op results borrow state)", c2),
   ("+ F (struct fields, field places)", { c2 with fieldPl := true })]

/-- The `&mut` sub-slices of research/kernel-reach.md §8, cumulative over the tree's `codeS1`
(round r8100, KWMut). -/
def mutVariants : List (String × Var) :=
  let s : Var := { asgDeref := true }
  let l : Var := { s with mutLocal := true }
  let c : Var := { l with mutCall := true }
  let r : Var := { c with mutRes := true }
  [("S2b (*b = e through a match &mut binder)", s),
   ("+ let r = &mut x, r used as *r and *r = e", l),
   ("+ &mut operands and parameters", c),
   ("+ &mut results", r),
   ("+ fields (struct fields, field places)", { r with fieldPl := true })]

/-- The program, and the program with `&mut` read as `&` (`borrowMut`, `refMut`). -/
def decode (txt : String) : Except String (Program × Program) := do
  let p ← Lean.Json.parse txt >>= Lean.fromJson? (α := Program)
  let et := (txt.replace "\"borrowMut\":" "\"borrow\":").replace "\"refMut\":" "\"ref\":"
  let pe ← Lean.Json.parse et >>= Lean.fromJson? (α := Program)
  return (p, pe)

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: FragCount <dir>"; return 2
  let verbose := args.contains "--list"
  -- `--table`: one line per export of `<dir>` (flat), its name, then per `&mut` sub-slice a pair
  -- of flags, check₂'s widened fragment and the refinement's (scripts/kernel_reach.py `mut`)
  if args.contains "--table" then
    for e in (← (System.FilePath.mk dir).readDir) do
      if e.fileName.endsWith ".json" then
        match decode (← IO.FS.readFile e.path) with
        | .ok (p, pe) =>
          let fr := fragB p
          let cols := mutVariants.map fun (_, v) =>
            s!"{if fragB pe && mutFit v p then 1 else 0}{if fragB pe && declB v p then 1 else 0}"
          IO.println s!"{e.fileName}\t{if fr then 1 else 0}{if fr && declB {} p true then 1 else 0}\t{Check.usesMut p}\t{" ".intercalate cols}"
        | .error err => IO.eprintln s!"{e.fileName}: cannot decode: {err}"; return 2
    return 0
  let mut progs : Array (String × Bool × Program × Program) := #[]
  for sub in ["accept", "reject"] do
    let d : System.FilePath := dir ++ "/" ++ sub
    if !(← d.pathExists) then continue
    for e in (← d.readDir).qsort (·.fileName < ·.fileName) do
      if e.fileName.endsWith ".json" then
        match decode (← IO.FS.readFile e.path) with
        | .ok (p, pe) => progs := progs.push (e.fileName.dropEnd 5 |>.toString, sub == "accept", p, pe)
        | .error err => IO.eprintln s!"{e.fileName}: cannot decode: {err}"; return 2
  IO.println s!"exported (inside Kernel W): {progs.size} ({(progs.filter (·.2.1)).size} accepted)"
  let inFrag := progs.filter fun (_, _, p, _) => fragB p
  IO.println s!"FragW4R: {inFrag.size} ({(inFrag.filter (·.2.1)).size} accepted)"
  let tree := inFrag.filter fun (_, _, p, _) => declB {} p true
  let base := tree
  IO.println s!"FragW4R ∧ DeclW3 [this tree's codeS1]: {tree.size} ({(tree.filter (·.2.1)).size} accepted)"
  let cnt (xs : Array (String × Bool × Program × Program)) := s!"{xs.size} ({(xs.filter (·.2.1)).size} accepted)"
  let list (ok : Array (String × Bool × Program × Program)) (base : Array (String × Bool × Program × Program)) : IO Unit := do
    if verbose then
      for (n, a, _, _) in ok do
        if !(base.any fun (m, _, _, _) => m == n) then
          IO.println s!"  + {if a then "accept" else "reject"}/{n}"
  for (name, v) in variants do
    let ok := inFrag.filter fun (_, _, p, _) => declB v p
    IO.println s!"FragW4R ∧ DeclW3 [{name}]: {cnt ok}"
    list ok base
  -- the `&mut` sub-slices: check₂'s syntactic fragment (`fragB` with `&mut` read as `&`, every
  -- `&mut` where the slice admits one) and the refinement fragment, each with how many use `&mut`
  let wfrag := progs.filter fun (_, _, p, _) => fragB p
  IO.println s!"Frag (check₂'s fragment): {cnt wfrag}; usesMut: {cnt (wfrag.filter fun (_, _, p, _) => Check.usesMut p)}"
  for (name, v) in mutVariants do
    let f2 := progs.filter fun (_, _, p, pe) => fragB pe && mutFit v p
    IO.println s!"Frag widened [{name}]: {cnt f2}; usesMut: {cnt (f2.filter fun (_, _, p, _) => Check.usesMut p)}"
    list f2 wfrag
    let ok := progs.filter fun (_, _, p, pe) => fragB pe && declB v p
    IO.println s!"FragW4R ∧ DeclW3 widened [{name}]: {cnt ok}; usesMut: {cnt (ok.filter fun (_, _, p, _) => Check.usesMut p)}"
    list ok base
  return 0
