/-
The simulation of a `linear`/`once` clause's body (an S3 tail of its `cont` binder, `tailS`:
`resume k(v)` and `cancel k` reached through `let`, `;`, `if`, by-value `match` arms and `match &*o`
arms, W₂ code or deref reads elsewhere). Weir types `resume` at the clause's `with` type and
`cancel` at `()`, both live; `check₂` types them `!` and asks every must-destroy local to be
consumed there. Nothing runs between a tail's `resume`/`cancel` and the clause's end but scope
ends, so weir's quiet scope ends after the tail (`EndFree`) give what `check₂` asks at the
`resume`/`cancel`.
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.EffWhy

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- Weir's state `s'` at the end of a tail run from `s`: the flow is dead, or every must-destroy
local bound at `s` is unowned (the scope ends right after the tail are quiet). -/
def EndFree (p : Program) (s s' : St) : Prop :=
  s'.flow.dead = true ∨ ∀ id ∈ locIds (binds s.ctx),
    Check.mustDestroy p (s.ctx.locals.getD id default).ty = true → s'.flow.get id = false

/-- What `chk` says of a tail's abort points: through a capability weir binds (never `self`), with,
per op it is by, a cause in weir's effect `e` that holds at its W₂ signature. -/
def TailArr (s : St) (Γ : W2.Ctx) (e : Check.Eff) (arr : List W2.Arr) : Prop :=
  ∀ r ∈ arr, r.cap ≠ "self" ∧ ∃ ci, ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) ∧
    ∀ sg, capSig (W2.Ctx.find Γ r.cap) = some sg → CauseOps e ci sg r.ops

theorem TailArr.nil {s : St} {Γ : W2.Ctx} {e : Check.Eff} : TailArr s Γ e [] := fun _ h => by cases h

theorem TailArr.append {s : St} {Γ : W2.Ctx} {e : Check.Eff} {a b : List W2.Arr}
    (ha : TailArr s Γ e a) (hb : TailArr s Γ e b) : TailArr s Γ e (a ++ b) := fun r hr =>
  (List.mem_append.mp hr).elim (ha r) (hb r)

/-- A larger effect keeps every cause. -/
theorem TailArr.mono {s : St} {Γ : W2.Ctx} {e e' : Check.Eff} {arr : List W2.Arr}
    (h : TailArr s Γ e arr) (he : EffLe e e') : TailArr s Γ e' arr := fun r hr => by
  obtain ⟨hs, ci, hci, hc⟩ := h r hr
  exact ⟨hs, ci, hci, fun sg hsg => (hc sg hsg).mono (he _)⟩

/-- Only weir's bindings matter of the state. -/
theorem TailArr.of_binds {s s' : St} {Γ : W2.Ctx} {e : Check.Eff} {arr : List W2.Arr}
    (hb : binds s'.ctx = binds s.ctx) (h : TailArr s' Γ e arr) : TailArr s Γ e arr := by
  unfold TailArr at h ⊢; rw [← hb]; exact h

/-- A `let` body's abort points once its local's scope ends: none goes through the local. -/
theorem TailArr.pop {s s' : St} {Γ : W2.Ctx} {e : Check.Eff} {arr : List W2.Arr} {x : String}
    {id : Nat} {en : W2.Entry} (hb : binds s'.ctx = (x, .loc id) :: binds s.ctx)
    (h : TailArr s' ((x, en) :: Γ) e arr) : TailArr s Γ e (arr.map W2.Arr.tail) := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨hs, ci, hci, hc⟩ := h r' hr'
  rw [hb] at hci
  have hxr : (x == r'.cap) = false := by
    cases hx : (x == r'.cap)
    · rfl
    · simp [hx] at hci
  refine ⟨hs, ci, by simpa [W2.Arr.tail, List.find?_cons, hxr] using hci, fun sg hsg => ?_⟩
  exact hc sg (by simpa [W2.Arr.tail, W2.Ctx.find, hxr] using hsg)

/-- A W₂ outcome simulated in a suspending clause's context (not `fallible`): its abort points
go through capabilities weir binds (one to `self` is a `fallible` clause's), each with a cause. -/
theorem post_tailArr {p : Program} {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {E : List Nat} {o : W2.Out} {i : Check.Info} (hp : PostE p C s Γ cm mk E o i s')
    (hcl : ∀ cl, s.ctx.clause = some cl → W2.kindS cl.kind = true) : TailArr s Γ i.eff o.arr := by
  intro r hr
  have hs : r.cap ≠ "self" := fun hs => by
    obtain ⟨cl, hcl', hk, -⟩ := hp.selfOk r hr hs
    have := hcl cl hcl'
    rw [hk] at this; simp [W2.kindS] at this
  obtain ⟨t, hnl, -⟩ := hp.eff r hr
  rcases hnl with ⟨ci, hb, -⟩ | ⟨hs', -⟩
  · exact ⟨hs, ci, hb, hp.cause r hr ci hb⟩
  · exact absurd hs' hs

/-- What weir's check of the tail `e` of the binder `k` (via `run`) and `chk` agree on: from a
state the invariant relates to `Γ` (a suspending clause's context: no guard, no mask, `k` an owned
`Cont`, read nowhere but by `resume`/`cancel`, every borrow into the perform site's frame or dead:
`SideNode .frame`, decision 1512), a quiet run
whose end is `EndFree` has `chk` succeed at `!` with abort points only through capabilities, each
with a cause in weir's effect (`TailArr`); and a tail that may `cancel` and has no code of type `!`
has type `()` (the clause's `with` type has no error type in it). -/
def TailAt (p : Program) (C : W2.Cert) (run : Expr → Check.M Check.Info) (e : Expr) : Prop :=
  ∀ s Γ cm mk (k : String) (T : Ty) (kd : Kind),
    tailS k e = true → synOK e = true → W4.argsIn (W4.sigOf p) e = true →
    contUseS k e = true →
    s.ctx.withs = [] → s.ctx.guards = [] →
    s.ctx.resumeTy = none →
    (∀ cl, s.ctx.clause = some cl → W2.kindS cl.kind = true ∧ cl.withTy.hasErr = false ∧
      cl.withTy ≠ .never) →
    (∀ x, maskOf Γ mk x = false) → true ∉ mk → (∀ x t, W2.Ctx.find Γ x ≠ some (.held t)) →
    (∀ x r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false) →
    (∀ x ∈ W2.fv e, x ≠ k → ∀ T' kd' o, W2.Ctx.find Γ x ≠ some (.loc (.cont T' kd') o)) →
    W2.Ctx.find Γ k = some (.loc (.cont T kd) true) → ImmCtxP (SideNode .frame) Γ →
    NoSelfFin Γ → Inv p C s Γ cm mk →
    QS (run e) s fun i s' => Ctl p s s' ∧ WInv p s' ∧
      (EndFree p s s' ∨ i.ty = .never →
        ∃ o, W2.chk p C Γ e = some o ∧ o.ty = .never ∧ TailArr s Γ i.eff o.arr) ∧
      (W3.noDiv e = true → i.ty.hasErr = false ∧
        (W2.cancels e = true → i.ty = .unit ∧ s'.flow.dead = false))
def TailE (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n → TailAt p C (Check.chkExpr n) e
def TailK (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e < n + 1 → TailAt p C (Check.chkKind n) e
def TailB (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e, 3 * wd e + 1 < n → TailAt p C (Check.chkBlock n) e
def TailC (p : Program) (C : W2.Cert) (n : Nat) : Prop :=
  ∀ e blk, 3 * wd e + 1 < n → TailAt p C (Check.chkChain n blk) e

/-- Every tail statement at a fuel. -/
structure Tails (p : Program) (C : W2.Cert) (n : Nat) : Prop where
  tailE : TailE p C n
  tailK : TailK p C n
  tailB : TailB p C n
  tailC : TailC p C n

/-- Every tail statement at every fuel up to `n`. -/
def TailsLe (p : Program) (C : W2.Cert) (n : Nat) : Prop := ∀ m ≤ n, Tails p C m

end KW.Refine
