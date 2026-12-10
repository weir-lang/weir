/-
Kernel WR (research/s6-kernel-regions.md §5, P1): the sub-fragment of Kernel W the region proofs
are about. It is W₂'s shape (no `&`, `*`, assignment, handler state, suspension, queues,
`resume`/`cancel`, generic calls) plus S6 R2–R5's data, boxes and arena owners:
- structs with fields of W₂ types as data: a literal with fields (`Expr.fieldLit`), and reads of
  copy fields `x.f.g`, through a box or a `Ref` the local holds (`(*x).f` too), which move
  nothing; drop glue of a struct with fields (its `self` unusable, as in W₂); a bitcopy struct's
  fields are copy (R-Kinds); no field is linear, and a linear struct holds nothing that must be
  destroyed (`structInWR`);
- heap boxes (`Ty.box` of W₂ types) in locals, parameters and results: `new[c] lit` through an
  `Alloc` capability, `destroy` of a box (its contents' destruction, then the reclaim through a
  `Free` or `Alloc` in scope);
- in function bodies only, arena owners: `let o = arena[c]()` over a named `Alloc` capability, the
  owner never read as a value, forgotten or discarded afterwards (so it is never moved); `with o {
  … }` activating it; `new[o.alloc] lit`; `alloc_ref(o, v)`/`leak_ref(o, v)`; `destroy o`; and the
  implicit release where its `let` ends.
Clause bodies, `finally` and drop glue use no owner, so no value whose type names a region crosses
a unit boundary (every parameter, result, op and field type is region-free). Outside WR: region
capabilities given to calls, `with` or `destroy[caps]` (R-Home's instantiation of `_`), drop glue
with capabilities, `e.f` of a temporary, a bare `*x` read, `Ref`/box annotations naming a region
(check₂'s types name regions by level, not by binder), owners in clauses, and R6/R7's constructs.

`check₂` (KW/W2.lean) checks WR as it checks W₂ (its WR arms: `fieldLit`, field reads, `new`,
`arena`, `activate`, `allocRef`, and `destroyOk`, `ownerNamed` in `destroy` and `let`). `kw` prints
its verdict on WR as `proof WR:`; `model/diff.sh` tallies it and fails on a stuck run of a program
it accepts. Its soundness claim is `KW.Soundness.WRSound` (KW/Soundness/WRClaim.lean).
-/
module

public import KW.W2

@[expose] public section

namespace KW.WR

open W2

/-- The types of WR locals, parameters and results: W₂'s, and heap boxes of them. -/
def tyWR : Ty → Bool
  | .box t => tyW2 t
  | t => tyW2 t

/-- A place a field is read from: a local, `*x` of a local, or a field of one. -/
def fieldPath : Place → Bool
  | .var _ | .deref (.var _) => true
  | .field q _ => fieldPath q
  | _ => false

/-- A capability named in a call, `with` or `destroy[caps]`: never a region capability. -/
def namedCap (c : String) : Bool := (regionCap? c).isNone

/-- `new`'s literal: a struct or a variant. -/
def litForm : Expr → Bool
  | .structLit .. | .fieldLit .. | .variant .. => true
  | _ => false

mutual
/-- A WR expression. `fb`: a function body, where owners may be bound; `os`: the owner locals in
scope, which are used only as owner operands (never read, forgotten or discarded). -/
def exprInWR (fb : Bool) (os : List String) : Expr → Bool
  | .unit _ | .int .. | .bool .. | .str .. | .coin _ | .structLit .. | .destroy .. => true
  | .read _ (.var x) | .discard _ x | .forget _ x => !os.contains x
  | .read _ (.field q _) => fieldPath q
  | .let_ _ x ann a b =>
    match a with
    | .arena _ c => fb && ann.isNone && namedCap c && exprInWR fb (x :: os) b
    | _ => ann.all tyWR && exprInWR fb os a && exprInWR fb (os.filter (· != x)) b
  | .seq _ a b | .bin _ _ a b | .onAbort _ a b => exprInWR fb os a && exprInWR fb os b
  | .if_ _ c t e => exprInWR fb os c && exprInWR fb os t && exprInWR fb os e
  | .event _ e | .abort _ e => exprInWR fb os e
  | .call _ _ ts caps args => ts.isEmpty && caps.all namedCap && exprsInWR fb os args
  | .perform _ _ _ args => exprsInWR fb os args
  | .with_ _ c _ caps args body =>
    args.isEmpty && caps.all namedCap && exprInWR fb (os.filter (· != c)) body
  | .variant _ _ _ args | .fieldLit _ _ _ args => exprsInWR fb os args
  | .match_ _ none x pats bodies =>
    (pats.length == bodies.length) && exprInWR fb os x && armsInWR fb os pats bodies
  | .new _ c lit =>
    (match regionCap? c with
      | some (o, true) => fb && os.contains o
      | some (_, false) => false
      | none => true) && litForm lit && exprInWR fb os lit
  | .activate _ o body => fb && os.contains o && exprInWR fb os body
  | .allocRef _ _ (.var o) e => fb && os.contains o && exprInWR fb os e
  | _ => false
def exprsInWR (fb : Bool) (os : List String) : List Expr → Bool
  | [] => true
  | e :: es => exprInWR fb os e && exprsInWR fb os es
/-- Arm bodies, whose binders shadow owner names. -/
def armsInWR (fb : Bool) (os : List String) : List Pat → List Expr → Bool
  | pat :: pats, body :: bodies =>
    exprInWR fb (os.filter fun o => !pat.binders.any (·.1 == o)) body && armsInWR fb os pats bodies
  | _, _ => true
end

/-- A field type of a bitcopy struct is copy: a scalar or a bitcopy struct (R-Kinds). -/
def copyField (p : Program) : Ty → Bool
  | .unit | .int | .bool | .str => true
  | .struct n => bitcopy p n
  | _ => false

/-- A WR struct: fields of W₂ types with distinct names, copy ones if it is bitcopy, and drop
glue without capabilities. Its destruction (glue, then its fields', `destroyList`) never reaches a
linear field, which WR's glue cannot consume (its `self` is unusable; R-Kinds clause 3, R-Linear at
the glue), and a linear struct holds nothing that must be destroyed, which `discard` would abandon
(R-Linear clause 5). -/
def structInWR (p : Program) (s : StructDecl) : Bool :=
  s.dropCaps.isEmpty && decide (s.fields.map (·.name)).Nodup && s.fields.all (tyW2 ·.ty) &&
    (!s.copy || s.fields.all (copyField p ·.ty)) && s.drop.all (exprInWR false []) &&
    s.fields.all (fun f => destrTy p f.ty != .linear) &&
    (s.destr != .linear || s.fields.all (fun f => !md p f.ty))

/-- A WR handler: a W₂ handler whose bodies are WR code without owners. -/
def handlerInWR (h : HandlerDecl) : Bool :=
  !h.shared && h.fields.isEmpty &&
    h.clauses.all (fun cl => kindW2 cl.kind && cl.params.all (tyW2 ·.ty) && exprInWR false [] cl.body) &&
    h.finBody.all (exprInWR false [])

/-- Kernel WR: every function body is WR code (owners allowed), every drop glue, clause and
`finally` WR code without owners, every declared type a W₂ type (a function's parameters and
result may be heap boxes of them), every op of a kind that does not suspend, and enums as W₂'s. -/
def inWR (p : Program) : Bool :=
  p.fns.all (fun fd => exprInWR true [] fd.body && fd.params.all (tyWR ·.ty) &&
      (fd.ret == .never || tyWR fd.ret)) &&
    p.structs.all (structInWR p) &&
    p.handlers.all handlerInWR &&
    p.effects.all (·.ops.all fun od => kindW2 od.kind && od.params.all (tyW2 ·.ty) && retW2 od.ret) &&
    p.enums.all fun e => e.destr == .forget && e.variants.all (·.payload.all payloadW2)

end KW.WR
