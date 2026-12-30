/-
The certificate validator (docs/research/certify.md): the proved checker `check₂` run on a program
under the certificate `W2.certify` builds from `KW.check`'s inferred bounds, inside a fragment a
soundness theorem covers. `certify p = true` gives `NeverStuck p` by `certify_sound`
(`KW/Soundness/Certify.lean`) through `w2_sound`, `w3_sound` or `w4_sound` alone: `KW.check` and
`weir check` only propose the certificate, and whatever they get wrong can cost a program its
certificate, never make a stuck program certified. `kw --certify` prints the verdict.
-/
module

public import KW.Check
public import KW.W4
public import KW.WR

@[expose] public section

namespace KW.Certify

open KW W2

/-- The certificate `kw` hands `check₂`: function bodies at the bounds `KW.check` inferred without
the suspending ops the function never pauses through, calls at them without the aborting ops its A
edges never come from (`Check.bodyBounds`), and
the handler pairs `W2.certify` grows from them. -/
def cert (p : Program) : Cert :=
  let bb := Check.bodyBounds p
  let bounds := bb.map fun (f, bs) => (f, bs.map fun (e, ks, _) => (⟨e, ks⟩ : W2.Sig))
  let calls := bb.map fun (f, bs) => (f, bs.map fun (e, _, ks) => (⟨e, ks⟩ : W2.Sig))
  W2.certify p bounds calls

/-- The smallest fragment with a soundness theorem that holds `p`, and the theorem's name. -/
def fragment (p : Program) : Option (String × String) :=
  if inW2 p then some ("W₂", "w2_sound")
  else if W3.inW3 p then some ("W₃", "w3_sound")
  else if W4.inW4 p then some ("W₄", "w4_sound")
  else none

/-- `p` is inside a proved fragment and `check₂` accepts it under `cert p`; `certify_sound`. -/
def certify (p : Program) : Bool := (fragment p).isSome && check₂ p (cert p)

/-! ## Reasons, for the user: not part of the verdict -/

/-- The first conjunct of `W4.inW4` (the widest proved fragment, holding W₂ and W₃) `p` fails. -/
def outsideReason (p : Program) : String :=
  let mk := W4.mtK p
  match p.fns.find? fun fd => !W4.finInM mk false fd.body with
  | some fd => s!"function {fd.name}: its body"
  | none =>
  match p.fns.find? fun fd => !(fd.params.all (W4.tyW4 ·.ty) && W4.retW4 fd.ret) with
  | some fd => s!"function {fd.name}: its signature's types"
  | none =>
  match p.structs.find? fun s => !(s.bare && s.drop.all W4.exprInW4l) with
  | some s => s!"struct {s.name}"
  | none =>
  match p.handlers.find? fun h => !W4.handlerInW4m mk h with
  | some h => s!"handler {h.name}"
  | none =>
  match p.effects.find? fun e => !e.ops.all fun od => od.params.all (W4.tyW4 ·.ty) && W4.retW4 od.ret with
  | some e => s!"effect {e.name}: an op's signature's types"
  | none =>
  match p.enums.find? fun e => !(e.destr == .forget && e.variants.all (·.payload.all payloadW2)) with
  | some e => s!"enum {e.name}"
  | none =>
  if !W4.progArgsOk p then "a call's or perform's operands (W4.progArgsOk)"
  else "an op result borrowing exclusive handler state beside a raise clause"

/-- The first part of `check₂ p C` that fails, in its order. -/
def rejectReason (p : Program) (C : Cert) : String :=
  match p.fns.find? (!fnOk p C ·) with
  | some fd =>
    if (fnSigs p C fd).length != fd.caps.length || (fnCalls p C fd).length != fd.caps.length then
      s!"function {fd.name}: no certificate signature per capability"
    else match chk p C (fnCtxW p C fd) fd.body with
      | none => s!"function {fd.name}: its body"
      | some _ => s!"function {fd.name}: its result, abort paths or result origins"
  | none =>
  match p.structs.find? (!glueOk p C ·) with
  | some s => s!"the drop glue of struct {s.name}"
  | none =>
  if !mainOk p C then "main's capabilities against the root handlers"
  else match C.handlers.find? (!certOk p C ·) with
  | some ce => s!"handler {ce.handler} at a `with` site's signatures"
  | none => "a repeated enum or variant name"

/-- `kw --certify`'s line. -/
def report (p : Program) : String :=
  match fragment p with
  | none =>
    let off := if W4.inW4k p then "outside the proved W₄ (inside W₄'s syntax, W4.inW4k)"
      else if WR.inWR p then "outside W₂, W₃ and W₄ (inside WR, whose soundness is not proved)"
      else "outside W₂, W₃ and W₄"
    s!"not certified: {off}: {outsideReason p}"
  | some (f, thm) =>
    let C := cert p
    if check₂ p C then s!"certified: {f} ({thm})"
    else s!"not certified: in {f}, check₂ rejects {rejectReason p C}"

end KW.Certify
