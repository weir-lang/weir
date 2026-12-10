/-
`finally`'s context as weir binds it (`finCtxH`: its own capability at the handler's signature)
and what carries a check of `finally` in it over to `check₂`'s `W2.finCtxW` (own capability at
`finSig`): `FinConv`. Also the unit capability entries the refinement relates (decision 2483): in a
program with handler state every capability is an instance (`capE`, `capsCtxE`, `finOwnE`).
-/
module

public import KW.W3

@[expose] public section

namespace KW.Refine

/-- A unit's capability at signature `s`: in a program with handler state an instance of unknown
reach that is not `shared` and keeps no borrow (`W2.capsCtxW` under the unit certificate's empty
loan pairs and modes), else a capability (decision 2483). -/
def capE (p : Program) (s : W2.Sig) : W2.Entry :=
  if W2.stateful p then .inst ⟨s, false, none, none, []⟩ else .cap s

/-- A unit's capability parameters at `sigs`, last innermost: `W2.capsCtxW` under no loan pairs
and modes (decision 2483). -/
def capsCtxE (p : Program) (cps : List CapParam) (sigs : List W2.Sig) : W2.Ctx :=
  (cps.zip sigs).reverse.map fun (c, s) => (c.name, capE p s)

/-- `finally`'s own capability at signature `s`: in a program with handler state the instance
`W2.finCtxW` binds (it enters `self` and Δ_inst, op results `res`), else a capability (decision
2483). -/
def finOwnE (p : Program) (h : HandlerDecl) (res : Option (List (String × W2.OpRes))) (s : W2.Sig) :
    W2.Entry :=
  if W2.stateful p then
    .inst ⟨s, h.shared, some (h.caps.length :: List.range h.caps.length), res, []⟩
  else .cap s

/-- `capsCtxW`'s instances from index `k` on under no loan pairs and modes are `capE`'s (decision
2483). -/
theorem capsCtxW_insts_nil (p : Program) (hs : W2.stateful p = true) :
    ∀ (l : List (CapParam × W2.Sig)) (k : Nat),
      (l.zipIdx k).map (fun ((c, s), a) => (c.name, W2.Entry.inst
        ⟨s, ([] : List Bool).getD a false, none, none,
          (([] : List (Nat × Nat)).filter (·.2 == a)).map (·.1)⟩)) =
      l.map fun (c, s) => (c.name, capE p s)
  | [], _ => rfl
  | (c, s) :: l, k => by
    simp only [List.zipIdx_cons, List.map_cons, capsCtxW_insts_nil p hs l (k + 1), capE, hs]
    rfl

/-- `W2.capsCtxW` under no loan pairs and modes (the unit certificate's) is `capsCtxE` (decision
2483). -/
theorem capsCtxW_nil (p : Program) (cps : List CapParam) (sigs : List W2.Sig) :
    W2.capsCtxW p [] [] cps sigs = capsCtxE p cps sigs := by
  unfold W2.capsCtxW capsCtxE
  split
  · rename_i hs
    rw [capsCtxW_insts_nil p hs, List.map_reverse]
  · rename_i hs
    simp only [Bool.not_eq_true] at hs
    simp [W2.capsCtx, capE, hs]

/-- `finally`'s context with its own capability (if any) at the handler's signature, as weir
binds it, then `self` (`W2.selfE`: owning the non-copy fields of a handler with fields, slice B)
and Δ_inst's capabilities (decision 2483: instances where there is handler state, op results as
the certificate's pair states them). -/
def finCtxH (p : Program) (C : W2.Cert) (h : HandlerDecl) (sigs : List W2.Sig) : W2.Ctx :=
  ((h.finallyCap.map fun c =>
      (c, finOwnE p h ((W2.findCert C h.name sigs).map (·.results)) (W2.handlerSig p h))).toList ++
    [("self", W2.selfE p h true)]) ++ capsCtxE p h.caps sigs

/-- `finally`'s `self`: `.other`, or for a handler with fields `.selfS` owning some fields. -/
theorem selfE_true_cases (p : Program) (h : HandlerDecl) :
    W2.selfE p h true = .other ∨ ∃ fs, W2.selfE p h true = .selfS h.name (some fs) := by
  unfold W2.selfE; split <;> simp

/-- `finally`'s check with its own capability at the handler's signature carries over to `finSig`
(`check₂`'s `finCtxW` under no loan pairs and modes): same type, and every abort point is one of
the handler-signature check's, through the same capability with the same value, by some of its ops
(a `with`'s escapes keep only the ops `finSig` still lists, decision 747). -/
def FinConv (p : Program) (C : W2.Cert) (h : HandlerDecl) (fb : Expr) (sigs : List W2.Sig) : Prop :=
  ∀ o, W2.chk p C (finCtxH p C h sigs) fb = some o → ∃ o', W2.chk p C (W2.finCtxW p C h sigs) fb = some o' ∧
    o'.ty = o.ty ∧ ∀ a' ∈ o'.arr, ∃ a ∈ o.arr, a'.cap = a.cap ∧ a'.val = a.val ∧ ∀ op ∈ a'.ops, op ∈ a.ops

end KW.Refine
