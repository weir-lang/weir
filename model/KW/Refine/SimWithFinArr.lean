/-
`chk`'s abort points carry a value only to a clause's own `with` (`abort(v)`, through `self`).
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.SimWithSiteW2

@[expose] public section

namespace KW.Refine
open KW.W2

/-- An abort point to `self`, or one that carries no value. -/
def ArrVal (r : Arr) : Prop := r.cap = "self" ∨ r.val = .never

theorem fin_all3 {A B D : List Arr} (ha : ∀ r ∈ A, ArrVal r) (hb : ∀ r ∈ B, ArrVal r)
    (hd : ∀ r ∈ D, ArrVal r) : ∀ r ∈ A ++ B ++ D, ArrVal r := fun r hr => by
  simp only [List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact ha r hr
  · exact hb r hr
  · exact hd r hr

theorem fin_app {A B : List Arr} (ha : ∀ r ∈ A, ArrVal r) (hb : ∀ r ∈ B, ArrVal r) :
    ∀ r ∈ A ++ B, ArrVal r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r hr
  · exact hb r hr

theorem fin_escArrs {E : Nat → List String} {caps : List String} {L : Ctx} :
    ∀ r ∈ escArrs E caps L, ArrVal r := fun _ hr => .inr (escArrs_val hr)

section
variable {p : Program} {C : Cert}

theorem fin_arr_chk (e : Expr) {Γ : Ctx} {o : Out} (h : chk p C Γ e = some o) :
    ∀ r ∈ o.arr, ArrVal r :=
  site_arr_chk e h

theorem fin_arr_args (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node} (h : chkArgs p C Γ done ts es = some r) :
    ∀ a ∈ r.2.1, ArrVal a :=
  site_arr_args es h

theorem fin_arr_arms (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out} (h : armOuts p C Γ en pats bodies = some os) : ∀ x ∈ os, ∀ r ∈ x.arr, ArrVal r :=
  site_arr_arms pats bodies h

end

end KW.Refine
