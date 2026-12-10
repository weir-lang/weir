/-
The part of `chk`'s `with` arm after the operands (W₄: a `with` with arguments). The machine
evaluates a `with`'s operands in an `args` frame before it installs the handler (`thenDo`'s
`.with_` arm), so the configuration typing states what is left to check once the operands are
evaluated: `chkWithTail`, from the context they leave. `chk_with_eq` splits `chk` of a `with` into
`chkArgs` then `chkWithTail`.
-/
module

public import KW.W2

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert}

/-- `chk`'s `with` arm once the operands checked, leaving `Γ0`: the binding of the capability, the
body, the aborts that end at or pass the `with`, its `finally`'s entry and aborts. Its abort points
are the operands' (`aarr`), then those of the body and of `finally`. -/
def chkWithTail (p : Program) (C : Cert) (c : String) (h : HandlerDecl) (caps : List String)
    (ce : HCert) (aarr : List Arr) (Γ0 : Ctx) (body : Expr) : Option Out :=
  match withEntry p ce h caps Γ0 with
  | none => none
  | some we =>
  match chk p C ((c, we) :: Γ0) body with
  | some ⟨T, _ :: Γb, arr, bos⟩ =>
    let wty := ce.wty
    let own := (arr.filter (·.cap == c)).map (·.ctx.tail)
    let pass := (arr.filter (·.cap != c)).map Arr.tail
    let esc := withEscs h ce caps c arr
    let finAb := h.finBody.isSome && ce.finAb
    let Tw := if T = .never then (if own.isEmpty then .never else wty) else T
    let joined := if T = .never then
        (match own with
         | [] => some Γb
         | L :: Ls => joinAll p L Ls)
      else joinAll p Γb own
    match joined with
    | none => none
    | some Γj =>
      match finUse p h caps (Ctx.prune Γj) (tyOs T bos), finArrs p h caps (pass ++ esc) with
      | some Γa, some pe =>
        let fin := if finAb && decide (Tw ≠ .never) then escArrs (finOps ce.finEscs) caps Γa else []
        if T ≠ .never ∧ wty ≠ .never ∧ T ≠ wty then none
        else if Ctx.reachesFrom Γb Γb.length (tyOs T bos) then none
        else if !(esc ++ fin).all (fun r => r.ctx.abortFreeTo p r.cap) then none
        else if finAb && (!(pass ++ esc).isEmpty || (Tw ≠ .never && md p Tw)) then none
        else some ⟨Tw, Γa, aarr ++ pe ++ fin, tyOs T bos⟩
      | _, _ => none
  | _ => none

/-- `chk` of a `with`: its operands at the handler's field types, then `chkWithTail`; a dead
operand ends the `with` there. -/
theorem chk_with_eq {Γ : Ctx} {ln : Nat} {c hn : String} {caps : List String} {as : List Expr}
    {body : Expr} :
    chk p C Γ (.with_ ln c hn caps as body) =
      match findHandler p hn, capSigs Γ caps with
      | some h, some sigs =>
        match findCert C hn sigs with
        | none => none
        | some ce =>
          if h.caps.length = caps.length then
            match chkArgs p C Γ [] (h.fields.map (·.ty)) as with
            | none => none
            | some (Γ0, aarr, adead, _) =>
              if adead then some ⟨.never, Γ0, aarr, []⟩
              else chkWithTail p C c h caps ce aarr Γ0 body
          else none
      | _, _ => none := by
  rw [chk]
  rfl

end KW.Soundness
