/-
Weir's `match &*o` through a borrow local (S3, decision 3521): a quiet `matchScrut` of `some false`
and `.read lx (.deref (.var o))` finds `o`'s local `id` as `*o` does (`qs_placeTy_deref` over
`qs_placeTy_var`), of type `&u`; it borrows what `id`'s origins reach (`placeOrigins` through a
borrow), takes a shared loan of the place `id` lends (`borrowTarget`, `loanStD`) and then the
variant node of each storage node `id`'s origins reach (`placeStorage` through a borrow,
`shapeOf … false`, `shapeStL`: a borrow parameter's referent, a `.frame` node, is variant storage).
-/
module

public import KW.Refine.MatchRefSpec

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

/-- What `takeLoan (.deref (.var x))` of a borrow local `id` leaves (line `l`): a loan local pushed,
unowned and with no origins, and its shared loan of the place `id` lends (`borrowTarget`) in
force. -/
def loanStD (s : St) (x : String) (id l : Nat) : St :=
  let lp := Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }
  pushLoan s ⟨false, lp.base, lp.path, lp.through, lp.behind, lp.below, []⟩ l

/-- One step of `shapeOf … false` at storage node `i` (`shapeSt`, accumulating). -/
def shapeStep (s : St) (out : List Nat) (i : Nat) : List Nat × St :=
  if vstor s.prog s.ctx i then
    match s.ctx.variants.lookup i with
    | some v => (Check.uniq (out ++ [v]), s)
    | none => (Check.uniq (out ++ [s.ctx.locals.size]), varSt s i)
  else (out, s)

/-- `shapeOf ss false` from accumulator `out`: the nodes it returns and the state it leaves. -/
def shapeStL : List Nat → List Nat → St → List Nat × St
  | out, [], s => (out, s)
  | out, i :: is, s => shapeStL (shapeStep s out i).1 is (shapeStep s out i).2

theorem shapeStL_append (l1 l2 : List Nat) : ∀ (out : List Nat) (s : St),
    shapeStL out (l1 ++ l2) s = shapeStL (shapeStL out l1 s).1 l2 (shapeStL out l1 s).2 := by
  induction l1 with
  | nil => intro out s; rfl
  | cons i is ih => intro out s; simp only [List.cons_append, shapeStL]; exact ih _ _

/-- `placeOrigins` of `*x`, `x` a borrow local other than `self`: what its origins reach. -/
theorem qs_placeOrigins_derefVar {x : String} {id : Nat} {u : CTy} {s : St} {P : List Nat → St → Prop}
    (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hu : (s.ctx.locals.getD id default).ty = .ref u)
    (h : P (s.flow.reach (s.flow.orig id)) s) :
    QS (Check.placeOrigins (.deref (.var x))) s P := by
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
  have hu' : (s.ctx.locals[id]?.getD default).ty = .ref u := by simpa using hu
  exact qs_pure (by simpa [hu'] using h)

/-- `takeLoan` of `*x`, `x` a borrow local other than `self`, shared: the fresh loan local
(`loanStD`), then T1's renewal of the exclusive loans of an overlapping place it is not taken
through (`sharedEndsExclusive`, decision 7220): a `RenewSt` step. -/
theorem qs_takeLoan_derefVar {p : Program} {x : String} {id l : Nat} {u : CTy} {s : St}
    {P : Option Nat → St → Prop} (hw : WInv p s)
    (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hu : (s.ctx.locals.getD id default).ty = .ref u)
    (h : ∀ s', RenewSt (loanStD s x id l) s' → P (some s.ctx.locals.size) s') :
    QS (Check.takeLoan (.deref (.var x)) false l) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  have hk := (pushLoan_winv ⟨false, (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }).base,
    (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }).path,
    (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }).through,
    (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }).behind,
    (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }).below, []⟩ l hw).loanK
  unfold Check.takeLoan
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  have hlp : Check.loanPlace s.prog s.ctx s.flow (.deref (.var x)) =
      some (Check.borrowTarget s.prog s.ctx s.flow (.var x) { base := [id] }) := by
    have hu' : (s.ctx.locals[id]?.getD default).ty = .ref u := by simpa using hu
    simp [Check.loanPlace, hxs, localOf_of_binds hb, Check.Ctx.placeTyOf, hu']
  simp only [hlp]
  qs_bindc; exact asg_qs_newLocal fun _ _ => by
    simp only [Check.noteRoute_free (hw.prog ▸ hw.mutFree.prog), pure_bind]
    qs_bindc; apply qs_modifyCtx; intro _ _
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact qs_bind' (fr_sharedEndsExclusive _ _ _) (fun _ => fr_pure _)
      (qs_mono (qs_sharedEndsExclusive_renew hk) fun _ s2 h2 _ _ => qs_pure (h s2 h2))

/-- `placeStorage` of `*x`, `x` a borrow local other than `self`: what its origins reach. -/
theorem qs_placeStorage_derefVar {x : String} {id : Nat} {u : CTy} {s : St} {P : List Nat → St → Prop}
    (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hu : (s.ctx.locals.getD id default).ty = .ref u)
    (h : P (Check.uniq (s.flow.reach (s.flow.orig id))) s) :
    QS (Check.placeStorage (.deref (.var x))) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  unfold Check.placeStorage
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [Check.placeSelfRooted, hxs, Bool.false_eq_true, ↓reduceIte, Check.placeRoot]
  qs_bindc
  refine cons_qs_lookupLocal (fun id' hb' => ?_) (fun hn => absurd hb (hn id))
  rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'
  dsimp only; intro _ _
  qs_bindc; apply qs_local; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  simp only [hu, Check.carriesBorrow, ↓reduceIte]
  qs_bindc; apply qs_origins; intro _ _
  qs_bindc; apply qs_reach; intro _ _
  exact qs_pure (by simpa using h)

/-- `shapeOf ss false` is `shapeStL`. -/
theorem qs_shapeOf_false {ss : List Nat} {s : St} {P : List Nat → St → Prop}
    (h : P (shapeStL [] ss s).1 (shapeStL [] ss s).2) : QS (Check.shapeOf ss false) s P := by
  unfold Check.shapeOf
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn ss (fun done (r : List Nat) st =>
      r = (shapeStL [] done s).1 ∧ st = (shapeStL [] done s).2)
      (fun _ _ => by fr_tac) ?_ ss [] rfl [] s ⟨rfl, rfl⟩) fun r st ⟨h1, h2⟩ _ _ => ?_)
  · intro done a rest r st _ ⟨hr, hst⟩
    subst hr hst
    simp only [shapeStL_append, shapeStL]
    generalize shapeStL [] done s = X
    obtain ⟨out, st⟩ := X
    dsimp only
    unfold shapeStep
    refine qs_bind' (fr_variantStorage _) (fun _ => by fr_tac) (qs_variantStorage fun _ _ => ?_)
    split <;> rename_i hv
    · refine qs_bind' (fr_variantNode _) (fun _ => by fr_tac) (qs_variantNode ?_)
      cases hl : st.ctx.variants.lookup a <;> simp only
      all_goals repeat (first | exact ⟨_, rfl, rfl, rfl⟩ | (intro _ _) | apply qs_pure)
    · exact qs_pure ⟨_, rfl, rfl, rfl⟩
  · subst h1 h2
    exact qs_pure h

/-- The scrutinee of `match &*o` through a borrow local `o` other than `self` (S3): quiet only where
`*o` is (`o` names a local `id` of type `&u`, owned or of a copy type, nothing its origins reach
but itself dead); its type is `u`, and it borrows what `id`'s origins reach, the loan it takes
(`loanStD`, then T1's renewal `s'`, decision 7220) and the variant nodes of the storage `id`'s
origins reach there (`shapeStL`). -/
theorem qs_matchScrut_deref {p : Program} {chk : Expr → Check.M Check.Info} {lx : Nat} {o : String}
    {s : St} {P : CTy × Check.Eff × List Nat × Check.Owner × Bool → St → Prop} (hw : WInv p s)
    (hum : Check.usesMut s.prog = false) (hm : s.mute = 0) (ho : o ≠ "self") (hsh : s.ctx.shared = none)
    (hty : ∀ id, ((binds s.ctx).find? (·.1 == o)).map (·.2) = some (.loc id) →
      id < s.ctx.locals.size ∧ ∃ u, (s.ctx.locals.getD id default).ty = .ref u)
    (h : ∀ id u, ((binds s.ctx).find? (·.1 == o)).map (·.2) = some (.loc id) →
      (s.ctx.locals.getD id default).ty = .ref u →
      ¬ (s.flow.get id = false ∧ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = false) →
      (∀ o' ∈ s.flow.reach (s.flow.orig id), o' ≠ id → DeadF s.prog s s.flow o' = false) →
      ∀ s', RenewSt (loanStD s o id lx) s' →
      P (u, {}, Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [s.ctx.locals.size]) ++
            (shapeStL [] (Check.uniq (s'.flow.reach (s'.flow.orig id))) s').1),
          .foreign, false)
        (shapeStL [] (Check.uniq (s'.flow.reach (s'.flow.orig id))) s').2) :
    QS (Check.matchScrut chk (some false) (.read lx (.deref (.var o)))) s P := by
  unfold Check.matchScrut
  dsimp only
  qs_bindc; apply qs_prog; intro _ _
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_placeTy_deref hm (qs_placeTy_var hm ho
    fun id hb hown hq => ?_))
  intro _
  obtain ⟨hlt, u, hu⟩ := hty id hb
  rw [hu]
  refine ⟨fun u' hu' => ?_, fun h => by simp at h, fun h => by simp at h⟩
  rcases hu' with hu' | hu' | hu' | ⟨_, hu'⟩ | ⟨_, hu'⟩ <;> cases hu'
  intro _ _
  simp only
  refine qs_bind' (fr_placeOrigins _) (fun _ => by fr_tac) (qs_placeOrigins_derefVar ho hb hu ?_)
  intro _ _
  refine qs_bind' (fr_takeLoan _ _ _ _ _ _) (fun _ => by fr_tac) (qs_takeLoan_derefVar hw ho hb hu ?_)
  intro s' hs' _ _
  dsimp only
  have hb' : ((binds s'.ctx).find? (·.1 == o)).map (·.2) = some (.loc id) := by
    rw [hs'.binds]; exact hb
  have hu' : (s'.ctx.locals.getD id default).ty = .ref u := by
    have hl : id < (loanStD s o id lx).ctx.locals.size := by
      unfold loanStD pushLoan; dsimp only; rw [Array.size_push]; omega
    rw [hs'.ext.getD hl]
    unfold loanStD pushLoan; dsimp only; rw [call_getD_push, ite_eq_right (by omega)]; exact hu
  have hsh' : s'.ctx.shared = none := by rw [hs'.ctx_eq]; exact hsh
  refine qs_bind' (fr_nonUnique _ _) (fun _ => by fr_tac) (qs_nonUnique_var hsh' ?_)
  intro _ _
  refine qs_bind' (fr_placeStorage _) (fun _ => by fr_tac) (qs_placeStorage_derefVar ho hb' hu' ?_)
  intro _ _
  refine qs_bind' (fr_shapeOf _ _) (fun _ => by fr_tac) (qs_shapeOf_false ?_)
  intro _ _
  exact qs_pure (h id u hb hu hown hq s' hs')

end KW.Refine
