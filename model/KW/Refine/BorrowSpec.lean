/-
Weir's `&x` of a local (S1b): a quiet `chkKind` of `.borrow l (.var x)` finds `x`'s local `id`,
owned or of a copy type, none of what its origins reach dead (`qs_checkDeps_ok`); its value
borrows what `id`'s origins reach, `id` itself and the fresh loan `&x` takes (`takeLoan`), which
`loanSt` pushes as an unowned local with no origins (`pushLoan`, whose lemmas cover it).
-/
module

public import KW.Refine.AsgSpec
public import KW.Refine.SimCallSpecs
public import KW.Refine.Stale
public import KW.Refine.Deref

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- What `&x` of local `id` leaves (`takeLoan`, line `l`): a loan local pushed, unowned and with no
origins, and its shared loan of `id` in force. -/
def loanSt (s : St) (id l : Nat) : St := pushLoan s ⟨false, [id], [], [], [], [], []⟩ l

/-- The binding weir's `lookup` finds is `localOf`'s. -/
theorem localOf_of_binds {c : Check.Ctx} {x : String} {id : Nat}
    (hb : ((binds c).find? (·.1 == x)).map (·.2) = some (.loc id)) : c.localOf x = some id := by
  unfold Check.Ctx.localOf
  rw [findSome_reverse_find]
  unfold binds at hb
  rw [hb]

/-- `placeOrigins` of a local other than `self`: what its origins reach, and itself. -/
theorem qs_placeOrigins_var {x : String} {id : Nat} {s : St} {P : List Nat → St → Prop}
    (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (h : P (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id])) s) :
    QS (Check.placeOrigins (.var x)) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  unfold Check.placeOrigins
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [Check.placeSelfRooted, hxs, Bool.false_eq_true, ↓reduceIte, Check.placeRoot]
  qs_bindc
  refine cons_qs_lookupLocal (fun id' hb' => ?_) (fun hn => absurd hb (hn id))
  rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'
  dsimp only; intro _ _
  qs_bindc; apply qs_origins; intro _ _
  qs_bindc; apply qs_reach; intro _ _
  qs_bindc; apply qs_local; intro _ _
  exact qs_pure (by simpa using h)

/-- `nonUnique` of a place not from `self`, with no `shared` node: false. -/
theorem qs_nonUnique_var {q : Place} {s : St} {P : Bool → St → Prop} (hsh : s.ctx.shared = none)
    (h : P false s) : QS (Check.nonUnique q false) s P := by
  unfold Check.nonUnique
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsh]
  exact qs_pure h

/-- `takeLoan` of a local `x` other than `self`, shared: the fresh loan local (`loanSt`), then
T1's renewal of the exclusive loans of an overlapping place it is not taken through
(`sharedEndsExclusive`, decision 7220): a `RenewSt` step. -/
theorem qs_takeLoan_var {p : Program} {x : String} {id l : Nat} {s : St} {P : Option Nat → St → Prop}
    (hw : WInv p s) (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (h : ∀ s', RenewSt (loanSt s id l) s' → P (some s.ctx.locals.size) s') :
    QS (Check.takeLoan (.var x) false l) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  have hk := (pushLoan_winv ⟨false, [id], [], [], [], [], []⟩ l hw).loanK
  unfold Check.takeLoan
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  simp only [Check.loanPlace, hxs, Bool.false_eq_true, ↓reduceIte, localOf_of_binds hb,
    Option.map_some]
  qs_bindc; exact asg_qs_newLocal fun _ _ => by
    simp only [Check.noteRoute_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    qs_bindc; apply qs_modifyCtx; intro _ _
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact qs_bind' (fr_sharedEndsExclusive _ _ _) (fun _ => fr_pure _)
      (qs_mono (qs_sharedEndsExclusive_renew hk) fun _ s2 h2 _ _ => qs_pure (h s2 h2))

set_option maxHeartbeats 4000000 in
/-- The borrow `&x` of a local other than `self` (S1b): quiet only where `x` names a local `id`,
owned or of a copy type, nothing its origins reach but itself dead, not `self`'s struct; the value
borrows what `id`'s origins reach, `id` and the loan it takes, in `loanSt`, after which T1 renews
the exclusive loans of `x` (`RenewSt`, decision 7220). -/
theorem qs_borrowVar {p : Program} {n l : Nat} {x : String} {s : St} {P : Check.Info → St → Prop}
    (hw : WInv p s)
    (hum : Check.usesMut s.prog = false) (hm : s.mute = 0) (hx : x ≠ "self") (hsh : s.ctx.shared = none)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬ (s.flow.get id = false ∧ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = false) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      (s.ctx.locals.getD id default).ty ≠ .struct "self" →
      ∀ s', RenewSt (loanSt s id l) s' →
      P { ty := .ref (s.ctx.locals.getD id default).ty,
          origins := Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id]) ++
            [s.ctx.locals.size]) } s') :
    QS (Check.chkKind (n + 1) (.borrow l (.var x))) s P := by
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_placeTy_var hm hx
    fun id hb hown hq => ?_)
  intro _ _
  dsimp only
  have hself : ¬ ((s.ctx.locals.getD id default).ty == .struct "self") = true →
      (s.ctx.locals.getD id default).ty ≠ .struct "self" := fun h e => h (by rw [e]; rfl)
  split
  · qs_bindc; exact qs_err hm
  rename_i hc
  qs_bindc; apply qs_pure; intro _ _
  refine qs_bind' (fr_placeOrigins _) (fun _ => by fr_tac) (qs_placeOrigins_var hx hb ?_)
  intro _ _
  try dsimp only
  have hk : ∀ (k : Option Nat → Check.M Check.Info), (∀ r, Fr (k r)) →
      (∀ s', RenewSt (loanSt s id l) s' → QS (k (some s.ctx.locals.size)) s' P) →
      QS (Check.takeLoan (.var x) false l >>= k) s P := fun k hkf hq =>
    qs_bind' (fr_takeLoan _ _ _ _ _ _) hkf (qs_takeLoan_var hw hx hb fun s' hs' _ _ => hq s' hs')
  split
  · qs_bindc
    refine qs_nonUnique_var hsh ?_
    intro _ _
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hk _ (fun r => by fr_tac) ?_
    exact fun s' hs' => qs_pure (h id hb hown hq (hself hc) s' hs')
  · refine hk _ (fun r => by fr_tac) ?_
    exact fun s' hs' => qs_pure (h id hb hown hq (hself hc) s' hs')

/-! ## What `loanSt` keeps -/

section
variable {p : Program} {s : St} {id l : Nat}

theorem loanSt_orig {j : Nat} (hj : j < s.ctx.locals.size) :
    (loanSt s id l).flow.orig j = s.flow.orig j :=
  (pushLoan_ofix s _ l).2 j hj

/-- `&x` changes the ownership of no local older than its loan. -/
theorem loanSt_keep (hw : WInv p s) (N : List String) : Keep N s (loanSt s id l) :=
  ⟨fun j hj _ ho => by
      rw [loanSt, pushLoan_get, ite_eq_right (by have := hw.bindSz j hj; omega)]; exact ho,
    fun _ _ hF hn => by simp_all [loanSt, pushLoan],
    fun _ _ _ hF hF' _ _ _ _ _ _ hFi => by
      change s.aborted.lookup _ = _ at hF'; rw [hF] at hF'; cases hF'; exact hFi⟩

/-- `Corr` across `&x`: the locals only grow, the bound locals' ownership and the existing locals'
origins are kept. -/
theorem loanSt_corr {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size)
    (h : Corr p s s.flow G cm bs Γ mk) : Corr p (loanSt s id l) (loanSt s id l).flow G cm bs Γ mk := by
  exact Corr.push_ext h (pushLoan_locExt s _ l) rfl rfl (pushLoan_oKeep s _ l)
    (fun j hj => by rw [loanSt, pushLoan_get, ite_eq_right (by omega)]) hbs

end

end KW.Refine
