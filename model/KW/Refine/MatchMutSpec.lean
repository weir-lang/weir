/-
Weir's `match &mut x` of a local (S2b, decision 3522). The scrutinee (`matchScrut`'s plain path,
`usesMut` false): `x`'s type, `sharedWrite` (a local is no shared place), `x`'s origins, the
exclusive loan (`takeLoan q true`: `pushLoan`, then `endLoans` renews every other loan of `x` in
force, a `RenewSt` step), `x`'s variant node (`shapeSt`). Each arm's binders (`matchBinders (some
true)`) are `let`s of `.refMut` types, each followed, when the scrutinee's origins hold a loan and
the variant is known, by its binder loan (`pushLoan`): `declsStL` over items `(decl, loan?)`, whose
scope entries skip the loan locals (`declsPsL`). The arm lemmas of `SimMatch.lean` over them.
-/
module

public import KW.Refine.SimMatchRef

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

/-! ## The scrutinee -/

section scrut
variable {p : Program}

/-- `endLoans` renews loans only (`qs_writeEndsLoans_renew`'s loop). -/
theorem qs_endLoans_renew {lp : Check.LoanPlace} {keep : List Nat} {n : Nat} {s : St}
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.endLoans lp keep n) s fun _ s' => RenewSt s s' := by
  unfold Check.endLoans
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  refine qs_bind' (by fr_tac) (fun _ => fr_pure _) (qs_mono (qs_forIn_renew (RenewSt s)
    (fun _ _ => by fr_tac) ?_ s (RenewSt.refl s)) fun _ s2 h2 _ _ => qs_pure h2)
  rintro ⟨l, loan⟩ hmem s1 h1
  dsimp only
  split
  · exact qs_pure h1
  · qs_bindc; apply qs_getFlow; intro _ _
    split
    · exact qs_pure h1
    · exact qs_bind' (fr_renewLoan l _) (fun _ => fr_pure _)
        (qs_mono (qs_renewLoan h1 (hk _ hmem)) fun _ s2 h2 _ _ => qs_pure h2)

/-- `takeLoan` of a local `x` other than `self`, exclusive (`match &mut x`): the loan local pushed,
then the renewal of every other loan of `x` (`endLoans`). -/
theorem qs_takeLoan_mut {x : String} {id l : Nat} {s : St} {P : Option Nat → St → Prop}
    (hw : WInv p s) (hx : x ≠ "self")
    (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (h : ∀ s', RenewSt (pushLoan s ⟨true, [id], [], [], []⟩ l) s' → P (some s.ctx.locals.size) s') :
    QS (Check.takeLoan (.var x) true l) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  have hk := (pushLoan_winv ⟨true, [id], [], [], []⟩ l hw).loanK
  unfold Check.takeLoan
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  simp only [Check.loanPlace, hxs, Bool.false_eq_true, ↓reduceIte, localOf_of_binds hb,
    Option.map_some]
  qs_bindc; exact asg_qs_newLocal fun _ _ => by
    qs_bindc; apply qs_modifyCtx; intro _ _
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    exact qs_bind' (fr_endLoans _ _ _) (fun _ => fr_pure _)
      (qs_mono (qs_endLoans_renew hk) fun _ s2 h2 _ _ => qs_pure (h s2 h2))

/-- `sharedWrite` of a local changes nothing when quiet (W-Type is its only effect). -/
theorem qs_sharedWrite_var {x : String} {l : Nat} {s : St} {P : Unit → St → Prop} (h : P () s) :
    QS (Check.sharedWrite (.var x) l) s P := by
  unfold Check.sharedWrite
  qs_tac
  all_goals exact h

/-- The scrutinee of `match &mut x` of a local other than `self` (S2b): quiet only where `&x`
would be; its type is `id`'s, and it borrows what `&x` does (the exclusive loan, after which the
other loans of `x` are renewed: `RenewSt`) and `id`'s variant node. -/
theorem qs_matchScrut_mut {chk : Expr → Check.M Check.Info} {lx : Nat} {x : String} {s : St}
    {P : CTy × Check.Eff × List Nat × Check.Owner × Bool → St → Prop}
    (hw : WInv p s) (hx : x ≠ "self")
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬ (s.flow.get id = false ∧ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = false) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      ∀ s', RenewSt (pushLoan s ⟨true, [id], [], [], []⟩ lx) s' →
      P ((s.ctx.locals.getD id default).ty, {},
          Check.uniq (Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id]) ++
            [s.ctx.locals.size]) ++ (shapeSt p s' id).1),
          .foreign, false)
        (shapeSt p s' id).2) :
    QS (Check.matchScrut chk (some true) (.read lx (.var x))) s P := by
  have hm := hw.mute
  unfold Check.matchScrut
  dsimp only
  qs_bindc; apply qs_prog; intro _ _
  simp only [hw.prog ▸ hw.mutFree.prog, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_placeTy_var hm hx
    fun id hb hown hq => ?_)
  intro _ _
  simp only
  refine qs_bind' (fr_sharedWrite _ _) (fun _ => by fr_tac) (qs_sharedWrite_var ?_)
  intro _ _
  refine qs_bind' (fr_placeOrigins _) (fun _ => by fr_tac) (qs_placeOrigins_var hx hb ?_)
  intro _ _
  refine qs_bind' (fr_takeLoan _ _ _ _ _) (fun _ => by fr_tac) (qs_takeLoan_mut hw hx hb ?_)
  intro s' hs' _ _
  dsimp only
  have hc' := hs'.ctx_eq
  have hb' : ((binds s'.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) := by
    rw [hs'.binds]; exact hb
  have hsh : s'.ctx.shared = none := by rw [hc']; exact hw.mutFree.shared
  refine qs_bind' (fr_nonUnique _ _) (fun _ => by fr_tac) (qs_nonUnique_var hsh ?_)
  intro _ _
  refine qs_bind' (fr_placeStorage _) (fun _ => by fr_tac) (qs_placeStorage_var hx hb' ?_)
  intro _ _
  refine qs_bind' (fr_shapeOf _ _) (fun _ => by fr_tac) (qs_shapeOf_one ?_)
  intro _ _
  have hp' : s'.prog = p := by rw [hs'.keeps.prog]; exact hw.prog
  rw [hp']
  exact qs_pure (h id hb hown hq s' hs')

/-- A loan local changes the ownership of no bound local (`loanSt_keep`). -/
theorem pushLoan_keep {s : St} {L : Check.Loan} {l : Nat} (hw : WInv p s) (N : List String) :
    Keep N s (pushLoan s L l) :=
  ⟨fun j hj _ ho => by
      rw [pushLoan_get, ite_eq_right (by have := hw.bindSz j hj; omega)]; exact ho,
    fun _ _ hF hn => by simp_all [pushLoan],
    fun _ _ _ hF hF' _ _ _ _ _ _ hFi => by
      change s.aborted.lookup _ = _ at hF'; rw [hF] at hF'; cases hF'; exact hFi⟩

/-- The exclusive loan, the renewal it makes, then `x`'s variant node keep the frame. -/
theorem scrutM {s s' : St} {id lx : Nat} (hw : WInv p s)
    (h : RenewSt (pushLoan s ⟨true, [id], [], [], []⟩ lx) s') : ScrutR p s (shapeSt p s' id).2 := by
  have hw0 := pushLoan_winv ⟨true, [id], [], [], []⟩ lx hw
  have hc0 := pushLoan_ctl ⟨true, [id], [], [], []⟩ lx hw
  have hw1 := h.winv hw0
  have hc1 := hc0.trans (h.ctl hw0)
  exact ⟨hc1.trans (shapeSt_ctl hw1), shapeSt_winv hw1,
    fun N => ((pushLoan_keep hw N).trans (h.keep hw0) hc0 hw).trans (shapeSt_keep hw1 N) hc1 hw,
    ((pushLoan_stk _ _ hw).trans hc0 (h.stk hw0)).trans hc1 (shapeSt_stk hw1),
    fun hf => shapeSt_frLive hw1 (h.frLive hw0 (pushLoan_frLive _ _ hw hf))⟩

/-- The scrutinee of `match &mut x` as a frame (`qs_scrutR`). -/
theorem qs_scrutM {chk : Expr → Check.M Check.Info} {lx : Nat} {y : String} {s : St}
    {Q : CTy → Prop} (hw : WInv p s) (hy : y ≠ "self")
    (hq : ∀ id, ((binds s.ctx).find? (·.1 == y)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      Q (s.ctx.locals.getD id default).ty) :
    QS (Check.matchScrut chk (some true) (.read lx (.var y))) s fun r s1 =>
      r.2.2.2.2 = false ∧ Q r.1 ∧ ScrutR p s s1 :=
  qs_matchScrut_mut hw hy fun id hb _ hd _ hs' => ⟨rfl, hq id hb hd, scrutM hw hs'⟩

end scrut

/-! ## `matchArmPat` of `match &mut` -/

/-- `matchArmPat` of an exclusive by-borrow arm through a unique path (`qs_matchArmPat_ref`). -/
theorem qs_matchArmPat_mut {sty : CTy} {en? : Option EnumDecl} {pat : Pat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchArmPat sty en? (some true) false pat) s fun vd? s' => s' = s ∧
      vd? = armVd s.prog en? pat ∧ ((en?.isSome = true ∨ sty = .never) → vd?.isSome = true) ∧
      ∀ vd, vd? = some vd → pat.binders.length = vd.payload.length := by
  unfold Check.matchArmPat
  qs_bindc; apply qs_prog; intro _ _
  rcases en? with _ | en
  · simp only [armVd, Option.isSome_none, Bool.false_eq_true, Bool.false_or, false_or]
    cases hv : Option.map (fun (x : EnumDecl × VariantDecl) => x.snd) (Check.variantDecl s.prog pat.variant) with
    | none =>
      simp only [Option.isNone_none, Bool.and_true]
      split
      · exact qs_err_bind hm (fun _ => by fr_tac)
      · rename_i hc
        refine qs_pure ⟨rfl, rfl, fun h => ?_, fun _ h => nomatch h⟩
        exfalso; apply hc; simp [h]
    | some vd =>
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false]
      split
      · exact qs_err_bind hm (fun _ => by fr_tac)
      · rename_i ha
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        refine qs_pure ⟨rfl, rfl, fun _ => rfl, fun v h => ?_⟩
        cases h
        simpa using ha
  · simp only [armVd, Option.isSome_some, Bool.true_or, true_or, forall_const]
    cases hv : List.find? (fun (v : VariantDecl) => v.name == pat.variant) en.variants with
    | none =>
      simp only [Option.isNone_none, Bool.and_true, ite_true]
      exact qs_err_bind hm (fun _ => by fr_tac)
    | some vd =>
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false]
      split
      · exact qs_err_bind hm (fun _ => by fr_tac)
      · rename_i ha
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        refine qs_pure ⟨rfl, rfl, rfl, fun v h => ?_⟩
        cases h
        simpa using ha

/-! ## The binders of `match &mut`: `let`s, each with its binder loan -/

/-- A binder of `match &mut` and its binder loan, if it takes one. -/
abbrev MItem := MDecl × Option Check.Loan

/-- The locals one binder adds: itself, and its binder loan. -/
def mW (it : MItem) : Nat := match it.2 with
  | none => 1
  | some _ => 2

/-- The state after one binder: a `let`'s declaration, then its loan local. -/
def mItem (o : Check.Owner) (s : St) (it : MItem) : St :=
  match it.2 with
  | none => seqDecl s it.1.1 it.1.2.1 it.1.2.2.1 it.1.2.2.2 o
  | some L => pushLoan (seqDecl s it.1.1 it.1.2.1 it.1.2.2.1 it.1.2.2.2 o) L it.1.2.2.1

/-- The state after the binders `ds`. -/
def declsStL (o : Check.Owner) (ds : List MItem) (s : St) : St := ds.foldl (mItem o) s

/-- The scope entries of the binders `ds` from local `n` on: the loan locals are in no scope. -/
def declsPsL : Nat → List MItem → List (String × Binding)
  | _, [] => []
  | n, it :: ds => (it.1.1, .loc n) :: declsPsL (n + mW it) ds

/-- The locals `ds` add. -/
def mWs (ds : List MItem) : Nat := (ds.map mW).sum

section decls
variable {p : Program} {C : W2.Cert}

theorem mW_pos (it : MItem) : 1 ≤ mW it := by
  unfold mW; split <;> omega

theorem mItem_size (o : Check.Owner) (s : St) (it : MItem) :
    (mItem o s it).ctx.locals.size = s.ctx.locals.size + mW it := by
  unfold mItem mW
  split <;> simp [seqDecl, pushLoan]

theorem declsStL_snoc (o : Check.Owner) (ds : List MItem) (it : MItem) (s : St) :
    declsStL o (ds ++ [it]) s = mItem o (declsStL o ds s) it := by
  simp [declsStL, List.foldl_append]

theorem declsStL_size (o : Check.Owner) : ∀ (ds : List MItem) (s : St),
    (declsStL o ds s).ctx.locals.size = s.ctx.locals.size + mWs ds
  | [], s => rfl
  | it :: ds, s => by
    show (declsStL o ds (mItem o s it)).ctx.locals.size = _
    rw [declsStL_size o ds, mItem_size]; simp [mWs]; omega

theorem mWs_snoc (ds : List MItem) (it : MItem) : mWs (ds ++ [it]) = mWs ds + mW it := by
  simp [mWs]

theorem declsPsL_snoc : ∀ (n : Nat) (ds : List MItem) (it : MItem),
    declsPsL n (ds ++ [it]) = declsPsL n ds ++ [(it.1.1, .loc (n + mWs ds))]
  | n, [], it => by simp [declsPsL, mWs]
  | n, e :: ds, it => by
    simp only [List.cons_append, declsPsL, declsPsL_snoc (n + mW e) ds it]
    simp only [mWs, List.map_cons, List.sum_cons]
    rw [Nat.add_assoc]

theorem mItem_keep (o : Check.Owner) (s : St) (it : MItem) :
    (mItem o s it).mute = s.mute ∧ (mItem o s it).prog = s.prog := by
  unfold mItem; split <;> exact ⟨rfl, rfl⟩

theorem mItem_frame (o : Check.Owner) (s : St) (it : MItem) :
    (mItem o s it).ctx.frame = s.ctx.frame := by
  unfold mItem; split <;> rfl

theorem declsStL_keep (o : Check.Owner) : ∀ (ds : List MItem) (s : St),
    (declsStL o ds s).mute = s.mute ∧ (declsStL o ds s).prog = s.prog
  | [], _ => ⟨rfl, rfl⟩
  | it :: ds, s => by
    obtain ⟨h1, h2⟩ := declsStL_keep o ds (mItem o s it)
    obtain ⟨h3, h4⟩ := mItem_keep o s it
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem mItem_winv (o : Check.Owner) {s : St} (it : MItem) (hw : WInv p s) :
    WInv p (mItem o s it) := by
  unfold mItem; split
  · exact seqDecl_winv hw
  · exact pushLoan_winv _ _ (seqDecl_winv hw)

theorem declsStL_winv (o : Check.Owner) : ∀ (ds : List MItem) (a : St), WInv p a →
    WInv p (declsStL o ds a)
  | [], _, h => h
  | it :: ds, _, h => declsStL_winv o ds _ (mItem_winv o it h)

theorem mItem_binds (o : Check.Owner) (s : St) (it : MItem) :
    binds (mItem o s it).ctx = (it.1.1, .loc s.ctx.locals.size) :: binds s.ctx := by
  unfold mItem; split
  · exact seqDecl_binds
  · exact seqDecl_binds (t := it.1.2.1) (l := it.1.2.2.1) (os := it.1.2.2.2) (o := o)

/-- The bindings `ds` add. -/
theorem declsStL_binds (o : Check.Owner) : ∀ (ds : List MItem) (a : St),
    binds (declsStL o ds a).ctx = (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx
  | [], _ => rfl
  | it :: ds, a => by
    show binds (declsStL o ds (mItem o a it)).ctx = _
    rw [declsStL_binds o ds, mItem_binds, mItem_size]
    simp [declsPsL]

theorem mItem_locExt (o : Check.Owner) (s : St) (it : MItem) : LocExt s (mItem o s it) := by
  unfold mItem; split
  · exact seqDecl_locExt
  · exact seqDecl_locExt.trans (pushLoan_locExt _ _ _)

theorem declsStL_misc (o : Check.Owner) : ∀ (ds : List MItem) (a : St),
    LocExt a (declsStL o ds a) ∧ (declsStL o ds a).ctx.pending = a.ctx.pending ∧
      (declsStL o ds a).ctx.frame = a.ctx.frame ∧ (declsStL o ds a).known = a.known ∧
      (declsStL o ds a).ctx.guards = a.ctx.guards
  | [], _ => ⟨⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl, rfl⟩
  | it :: ds, a => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := declsStL_misc o ds (mItem o a it)
    have e : (mItem o a it).ctx.pending = a.ctx.pending ∧ (mItem o a it).ctx.frame = a.ctx.frame ∧
        (mItem o a it).known = a.known ∧ (mItem o a it).ctx.guards = a.ctx.guards := by
      unfold mItem; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨(mItem_locExt o a it).trans h1, h2.trans e.1, h3.trans e.2.1, h4.trans e.2.2.1,
      h5.trans e.2.2.2⟩

theorem declsStL_same (o : Check.Owner) : ∀ (ds : List MItem) (a : St),
    (declsStL o ds a).ctx.withs = a.ctx.withs ∧ (declsStL o ds a).ctx.clause = a.ctx.clause ∧
    (declsStL o ds a).ctx.level = a.ctx.level
  | [], _ => ⟨rfl, rfl, rfl⟩
  | it :: ds, a => by
    obtain ⟨h1, h2, h3⟩ := declsStL_same o ds (mItem o a it)
    have e : (mItem o a it).ctx.withs = a.ctx.withs ∧ (mItem o a it).ctx.clause = a.ctx.clause ∧
        (mItem o a it).ctx.level = a.ctx.level := by
      unfold mItem; split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨h1.trans e.1, h2.trans e.2.1, h3.trans e.2.2⟩

theorem declsStL_gw (o : Check.Owner) (ds : List MItem) (a : St) :
    (declsStL o ds a).ctx.guards = a.ctx.guards ∧ (declsStL o ds a).ctx.withs = a.ctx.withs :=
  ⟨(declsStL_misc o ds a).2.2.2.2, (declsStL_same o ds a).1⟩

theorem declsStL_scopes (o : Check.Owner) : ∀ (ds : List MItem) (a : St),
    ∃ P, (declsStL o ds a).ctx.scopes = P ++ a.ctx.scopes
  | [], _ => ⟨[], rfl⟩
  | it :: ds, a => by
    obtain ⟨P, hP⟩ := declsStL_scopes o ds (mItem o a it)
    have e : (mItem o a it).ctx.scopes = [(it.1.1, .loc a.ctx.locals.size)] :: a.ctx.scopes := by
      unfold mItem; split <;> rfl
    exact ⟨P ++ [[(it.1.1, .loc a.ctx.locals.size)]], by rw [List.append_assoc]; rw [e] at hP; exact hP⟩

theorem declsPsL_ids : ∀ (n : Nat) (ds : List MItem),
    (locIds (declsPsL n ds)).Nodup ∧ ∀ id ∈ locIds (declsPsL n ds), n ≤ id
  | _, [] => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | n, it :: ds => by
    obtain ⟨h1, h2⟩ := declsPsL_ids (n + mW it) ds
    have hw := mW_pos it
    simp only [declsPsL, locIds, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun h => by have := h2 n h; omega, h1⟩, fun id hid => ?_⟩
    rcases hid with rfl | hid
    · omega
    · have := h2 id hid; omega

theorem declsPsL_mem : ∀ (n : Nat) (ds : List MItem) (e : String × Binding), e ∈ declsPsL n ds →
    (∃ d ∈ ds, e.1 = d.1.1) ∧ ∃ id, e.2 = .loc id
  | _, [], _, h => nomatch h
  | n, d :: ds, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨d, List.mem_cons_self, rfl⟩, n, rfl⟩
    · obtain ⟨⟨d', hd', he⟩, hid⟩ := declsPsL_mem (n + mW d) ds e h
      exact ⟨⟨d', List.mem_cons_of_mem _ hd', he⟩, hid⟩

theorem declsPsL_length : ∀ (n : Nat) (ds : List MItem), (declsPsL n ds).length = ds.length
  | _, [] => rfl
  | n, d :: ds => by simp [declsPsL, declsPsL_length (n + mW d) ds]

/-- A match arm's scope pushed over `a` keeps the stack (`GStack.arm`). -/
theorem GStack.armL {a : St} (h : GStack p a) (o : Check.Owner) (ds : List MItem) :
    GStack p (withScopes (declsStL o ds a) (declsPsL a.ctx.locals.size ds :: a.ctx.scopes)) := by
  obtain ⟨hl, hpe, hfr, -, hgd⟩ := declsStL_misc o ds a
  obtain ⟨hsw, hscl, hlv⟩ := declsStL_same o ds a
  exact h.extend (s' := withScopes (declsStL o ds a) (declsPsL a.ctx.locals.size ds :: a.ctx.scopes))
    (xs := [declsPsL a.ctx.locals.size ds]) (ws := []) (ps := []) hgd rfl
    (by simp [withScopes, hsw]) (fun _ _ _ h => nomatch h) (by simp [withScopes, hpe]) (fun _ h => nomatch h)
    (by simp [withScopes, hlv]) ⟨hl.1, hl.2⟩ hfr hscl

theorem FrLive.mItem (o : Check.Owner) {a : St} (it : MItem) (hw : WInv p a) (h : FrLive a) :
    FrLive (KW.Refine.mItem o a it) := by
  unfold KW.Refine.mItem; split
  · exact FrLive.seqDecl hw h
  · exact pushLoan_frLive _ _ (seqDecl_winv hw) (FrLive.seqDecl hw h)

theorem FrLive.declsStL (o : Check.Owner) : ∀ (ds : List MItem) (a : St), WInv p a → FrLive a →
    FrLive (KW.Refine.declsStL o ds a)
  | [], _, _, h => h
  | it :: ds, _, hw, h =>
    FrLive.declsStL o ds _ (mItem_winv o it hw) (FrLive.mItem o it hw h)

theorem mItem_stk (o : Check.Owner) {a : St} (it : MItem) (hw : WInv p a) :
    StaleK a (mItem o a it) := by
  unfold mItem; split
  · exact fun f id hf hid h => seqDecl_stale hw hf hid h
  · exact fun f id hf hid h => pushLoan_stk _ _ (seqDecl_winv hw) f id hf
      (by rw [seqDecl_size]; omega) (seqDecl_stale hw hf hid h)

theorem declsStL_stk (o : Check.Owner) : ∀ (ds : List MItem) (a : St), WInv p a →
    StaleK a (declsStL o ds a)
  | [], _, _ => StaleK.refl _
  | it :: ds, a, hw => fun f id hf hid h =>
    declsStL_stk o ds _ (mItem_winv o it hw) f id (by rw [mItem_frame]; exact hf)
      (by rw [mItem_size]; omega)
      (mItem_stk o it hw f id hf hid h)

/-- A binder of another name keeps a local of a dead frame node. -/
theorem DeadSt.mItem {o : Check.Owner} {a : St} {it : MItem} {y : String} {id f : Nat}
    (hy : y ≠ it.1.1) (h : DeadSt a y id f) : DeadSt (KW.Refine.mItem o a it) y id f := by
  have h1 := h.seqDecl (x := it.1.1) (t := it.1.2.1) (l := it.1.2.2.1) (os := it.1.2.2.2) (o := o) hy
  unfold KW.Refine.mItem; split
  · exact h1
  · exact DeadSt.of (s := KW.Refine.seqDecl a it.1.1 it.1.2.1 it.1.2.2.1 it.1.2.2.2 o) rfl rfl
      (pushLoan_locExt _ _ _) (fun hs => ⟨(hs.1.set
        (j := (KW.Refine.seqDecl a it.1.1 it.1.2.1 it.1.2.2.1 it.1.2.2.2 o).ctx.locals.size)
        (b := false) (by have := h1.2.2.2.2.1; omega)).setOrig
        (j := (KW.Refine.seqDecl a it.1.1 it.1.2.1 it.1.2.2.1 it.1.2.2.2 o).ctx.locals.size)
        (o := []) (by have := h1.2.2.2.2.2.2.1; omega), hs.2⟩) h1

/-- A match arm's binders of other names keep a local of a dead frame node. -/
theorem DeadSt.declsStL {o : Check.Owner} : ∀ {ds : List MItem} {a : St} {y : String} {id f : Nat},
    (∀ d ∈ ds, y ≠ d.1.1) → DeadSt a y id f → DeadSt (KW.Refine.declsStL o ds a) y id f
  | [], _, _, _, _, _, h => h
  | d :: ds, a, _, _, _, hy, h =>
    DeadSt.declsStL (ds := ds) (a := KW.Refine.mItem o a d)
      (fun d' hd' => hy d' (List.mem_cons_of_mem _ hd')) (h.mItem (hy d List.mem_cons_self))

theorem pushLoan_bindTy {s : St} {L : Check.Loan} {l : Nat} (hb : BindTy s) (hw : WInv p s) :
    BindTy (pushLoan s L l) := by
  intro j hj
  show ((s.ctx.locals.push _).getD j default).ty.hasErr = false
  rw [call_getD_push, ite_eq_right (by have := hw.bindSz j hj; omega)]
  exact hb j hj

/-- The site-lemma facts after an arm's binders (`decls_good`). -/
theorem decls_goodL (o : Check.Owner) : ∀ (ds : List MItem) (a : St) (sc : W2.Scope),
    (∀ d ∈ ds, d.1.1 ≠ "self") → (∀ d ∈ ds, d.1.2.1.hasErr = false) →
    WInv p a → Glob p C a → CapScope p a sc → BindTy a →
    ∃ sc', WInv p (declsStL o ds a) ∧ Glob p C (declsStL o ds a) ∧
      CapScope p (declsStL o ds a) sc' ∧ BindTy (declsStL o ds a)
  | [], _, sc, _, _, hw, hg, hcs, hbt => ⟨sc, hw, hg, hcs, hbt⟩
  | it :: ds, a, sc, hx, ht, hw, hg, hcs, hbt => by
    have hx0 := hx _ List.mem_cons_self
    have ht0 := ht _ List.mem_cons_self
    have hg1 : Glob p C (mItem o a it) := by
      unfold mItem; split
      · exact seqDecl_glob hg
      · exact { (seqDecl_glob (x := it.1.1) (t := it.1.2.1) (l := it.1.2.2.1) (os := it.1.2.2.2)
          (o := o) hg) with }
    have hcs1 : CapScope p (mItem o a it) ((it.1.1, none) :: sc) := by
      unfold mItem; split
      · exact seqDecl_capScope hcs hx0
      · exact seqDecl_capScope (t := it.1.2.1) (l := it.1.2.2.1) (os := it.1.2.2.2) (o := o) hcs hx0
    have hbt1 : BindTy (mItem o a it) := by
      unfold mItem; split
      · exact seqDecl_bindTy hbt ht0 hw
      · exact pushLoan_bindTy (seqDecl_bindTy hbt ht0 hw) (seqDecl_winv hw)
    exact decls_goodL o ds _ _ (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      (fun d hd => ht d (List.mem_cons_of_mem _ hd)) (mItem_winv o it hw) hg1 hcs1 hbt1

/-! ### The end of the arm's scope -/

/-- The flow after the scope of the binders `ds` from local `n` ends: the binders unowned. -/
def endFlL (f : Flow) : Nat → List MItem → Flow
  | _, [] => f
  | n, it :: ds => (endFlL f (n + mW it) ds).set n false

/-- The state after the scope of the binders `ds` made from `a` ends, from `s7`. -/
def endStL (a : St) (ds : List MItem) (s7 : St) : St :=
  seqReset (withScopes s7 a.ctx.scopes) (endFlL s7.flow a.ctx.locals.size ds)

theorem endFlow_declsPsL (f : Flow) : ∀ (n : Nat) (ds : List MItem),
    endFlow f (declsPsL n ds).reverse = endFlL f n ds
  | _, [] => rfl
  | n, d :: ds => by
    simp only [declsPsL, List.reverse_cons, endFlL]
    rw [endFlow_snoc, endFlow_declsPsL f (n + mW d) ds]; rfl

theorem endFlL_get_lt (f : Flow) : ∀ (n : Nat) (ds : List MItem) (j : Nat), j < n →
    (endFlL f n ds).get j = f.get j
  | _, [], _, _ => rfl
  | n, d :: ds, j, h => by
    show ((endFlL f (n + mW d) ds).set n false).get j = _
    rw [Flow.get_set, ite_eq_right (by omega), endFlL_get_lt f (n + mW d) ds j (by omega)]

theorem endFlL_orig (f : Flow) : ∀ (n : Nat) (ds : List MItem) (j : Nat),
    (endFlL f n ds).orig j = f.orig j
  | _, [], _ => rfl
  | n, d :: ds, j => endFlL_orig f (n + mW d) ds j

/-- The end of an arm's scope keeps an older local's dead frame node. -/
theorem endStL_stale {a s7 : St} {ds : List MItem} {f id : Nat} (hf : f < a.ctx.locals.size)
    (h : StaleAll s7 f id) : StaleAll (endStL a ds s7) f id :=
  ⟨⟨by show (endFlL s7.flow a.ctx.locals.size ds).get f = false
       rw [endFlL_get_lt _ _ _ _ hf]; exact h.1.1,
    by show f ∈ (endFlL s7.flow a.ctx.locals.size ds).orig id
       rw [endFlL_orig]; exact h.1.2⟩, h.2⟩

theorem endStL_cons (a : St) (o : Check.Owner) (it : MItem) (ds : List MItem) (s7 : St) :
    seqEnd (endStL (mItem o a it) ds s7) a.ctx.scopes a.ctx.locals.size = endStL a (it :: ds) s7 := by
  simp only [endStL, seqEnd, seqReset, withScopes, endFlL, mItem_size]

/-- The frame of an arm's binders and the end of their scope (`decls_frame`). -/
theorem decls_frameL (o : Check.Owner) {N : List String} : ∀ (ds : List MItem) (a s7 : St),
    WInv p a → Ctl p (declsStL o ds a) s7 → WInv p s7 → Keep N (declsStL o ds a) s7 →
    Ctl p a (endStL a ds s7) ∧ WInv p (endStL a ds s7) ∧
      Keep (filtN N (ds.map (·.1))) a (endStL a ds s7)
  | [], a, s7, _, hc, hw, hk => by
    have he : endStL a [] s7 = s7 := withScopes_of hc.scopes
    rw [he]
    exact ⟨hc, hw, hk⟩
  | it :: ds, a, s7, hwa, hc, hw, hk => by
    obtain ⟨⟨x, t, l, os⟩, L?⟩ := it
    obtain ⟨hc1, hw1, hk1⟩ := decls_frameL o ds (mItem o a ((x, t, l, os), L?)) s7
      (mItem_winv o _ hwa) hc hw hk
    have hD : Ctl p (seqDecl a x t l os o) (endStL (mItem o a ((x, t, l, os), L?)) ds s7) ∧
        Keep (filtN N (ds.map (·.1))) (seqDecl a x t l os o)
          (endStL (mItem o a ((x, t, l, os), L?)) ds s7) := by
      cases L? with
      | none => exact ⟨hc1, hk1⟩
      | some L =>
        have hwD : WInv p (seqDecl a x t l os o) := seqDecl_winv hwa
        have hcL := pushLoan_ctl L l hwD
        exact ⟨hcL.trans hc1, (pushLoan_keep hwD _).trans hk1 hcL hwD⟩
    have h2 := seq_let_ctl (o := o) hwa hD.1 (Or.inl rfl)
    have h3 := seq_let_winv (o := o) hwa hD.1 hw1 (Or.inl rfl)
    have h4 := seq_let_keep (o := o) hwa hD.1 hD.2 (Or.inl rfl)
    rw [endStL_cons] at h2 h3 h4
    exact ⟨h2, h3, h4⟩

/-! ### `matchBinders (some true)` -/

/-- `setAt` at two distinct indices commutes, the first within the array. -/
theorem setAt_comm {α} (a : Array α) {i j : Nat} (v w d : α) (hi : i < a.size) (hij : i ≠ j) :
    Check.setAt (Check.setAt a j v d) i w d = Check.setAt (Check.setAt a i w d) j v d := by
  unfold Check.setAt
  rw [ite_eq_left hi]
  by_cases hj : j < a.size
  · rw [ite_eq_left hj, ite_eq_left (by simpa using hi), ite_eq_left (by simpa using hj)]
    apply Array.ext
    · simp
    · intro k h1 h2
      simp only [Array.set!_eq_setIfInBounds]
      grind
  · rw [ite_eq_right hj, ite_eq_left (by simp; omega), ite_eq_right (by simpa using hj)]
    apply Array.ext
    · simp
    · intro k h1 h2
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_push,
        Array.getElem_append, Array.size_setIfInBounds, Array.size_append]
      grind

/-- The binder's declaration and its loan local commute on the flow. -/
theorem flow_loan_comm (g : Flow) (N : Nat) (os : List Nat) (l : Nat) (o : Check.Owner)
    (hN : N < g.origins.size) :
    ((((g.set (N + 1) false).setOrig (N + 1) []).recordStores N os l true).setOrig N os).setOwner N o =
      ((((g.recordStores N os l true).setOrig N os).setOwner N o).set (N + 1) false).setOrig (N + 1) [] := by
  obtain ⟨ow, og, st, dd, own⟩ := g
  simp only [Flow.set, Flow.setOrig, Flow.recordStores, Flow.setOwner, Flow.mk.injEq, true_and,
    and_true]
  exact setAt_comm og _ _ _ hN (by omega)


/-- One binder with its loan, over a scope `ps :: S` (`withScopes_seqDecl`). -/
theorem withScopes_seqDeclL (X : St) (ps : List (String × Binding))
    (S : List (List (String × Binding))) (b : String) (t : CTy) (bl : Nat) (os : List Nat)
    (o : Check.Owner) (L : Check.Loan) :
    (let s1 := unitDecl (withScopes X (ps :: S)) b t bl ps S
     let s2 := unitPush s1 ⟨"loan", .loan, .unit, s1.ctx.level, bl⟩ false []
     let s3 : St := { s2 with ctx := { s2.ctx with loans := s2.ctx.loans ++ [(s1.ctx.locals.size, L)] } }
     { s3 with flow := ((s3.flow.recordStores X.ctx.locals.size os bl true).setOrig
        X.ctx.locals.size os).setOwner X.ctx.locals.size o }) =
      withScopes (pushLoan (seqDecl X b t bl os o) L bl)
        ((ps ++ [(b, .loc X.ctx.locals.size)]) :: S) := by
  simp only [unitDecl, unitPush, withScopes, pushLoan, seqDecl, Array.size_push]
  rw [flow_loan_comm _ _ _ _ _ (by
    simp only [Flow.setOrig]
    unfold Check.setAt; split
    · rename_i h; simp only [Array.size_set!]; exact h
    · simp <;> omega)]

/-- The loan a binder of `match &mut` takes: the scrutinee's loan `ln` (local `src`) refined to
the `j`th payload of variant `vd`. -/
def binderLoan (ln : Check.Loan) (vd : VariantDecl) (j src : Nat) : Check.Loan :=
  ⟨ln.excl, ln.base, ln.path ++ [s!"{vd.name}.{j}"], Check.uniq (ln.via ++ [src]), ln.behind⟩

/-- What `matchBinders (some true)` leaves from `a` (`MbSpec`'s form): binders `ds`, each a `let`
of a `.refMut` of its payload, with or without its binder loan, in one scope. -/
abbrev MbSpecL (vd? : Option VariantDecl) (sOs : List Nat) (sOwner : Check.Owner)
    (binders : List (String × Nat)) (a : St) : Prop :=
  QS (Check.matchBinders (some true) vd? sOs sOwner binders) a fun ids s' => ∃ ds : List MItem,
    s' = withScopes (declsStL sOwner ds a) (declsPsL a.ctx.locals.size ds :: a.ctx.scopes) ∧
    ids = locIds (declsPsL a.ctx.locals.size ds) ∧
    ds.map (·.1.1) = (binders.map (·.1)).filter (· != "_") ∧ (ds.map (·.1.1)).Nodup ∧
    ∀ d ∈ ds, ∃ j < binders.length, d.1.2.1 = .refMut (mbTy vd? j)

set_option maxHeartbeats 4000000 in
/-- `matchBinders` of `match &mut x` (S2b). -/
theorem qs_matchBindersM {vd? : Option VariantDecl} {sOs : List Nat} {o : Check.Owner}
    {binders : List (String × Nat)} {s : St} (hm : s.mute = 0) : MbSpecL vd? sOs o binders s := by
  unfold MbSpecL Check.matchBinders
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_pushScope; intro _ _
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn binders (fun done (r : List Nat × List String × Nat) st =>
      ∃ ds : List MItem,
        st = withScopes (declsStL o ds s) (declsPsL s.ctx.locals.size ds :: s.ctx.scopes) ∧
        r.1 = locIds (declsPsL s.ctx.locals.size ds) ∧ r.2.1 = ds.map (·.1.1) ∧
        r.2.1 = (done.map (·.1)).filter (· != "_") ∧ r.2.1.Nodup ∧ r.2.2 = done.length ∧
        ∀ d ∈ ds, ∃ j < done.length, d.1.2.1 = .refMut (mbTy vd? j))
      (fun _ _ => by fr_tac) ?_ binders [] rfl ([], [], 0) _
      ⟨[], rfl, rfl, rfl, rfl, List.nodup_nil, rfl, fun _ h => nomatch h⟩)
      fun r st ⟨ds, h1, h2, h3, h4, h5, _, h7⟩ _ _ => qs_pure ⟨ds, h1, h2, h3 ▸ h4, h3 ▸ h5, h7⟩)
  intro done a rest r st _ ⟨ds, hst, hids, hnm, hnames, hnd, hj, hty⟩
  obtain ⟨ids, names, j⟩ := r
  obtain ⟨b, bl⟩ := a
  dsimp only at hids hnm hnames hj ⊢
  subst hst hids hnm hj
  have hmX : (withScopes (declsStL o ds s) (declsPsL s.ctx.locals.size ds :: s.ctx.scopes)).mute = 0 :=
    (declsStL_keep o _ s).1.trans hm
  have hX : s.ctx.locals.size + mWs ds = (declsStL o ds s).ctx.locals.size :=
    (declsStL_size o ds s).symm
  have htyS : ∀ it : MItem, it.1.2.1 = .refMut (mbTy vd? done.length) →
      ∀ d ∈ ds ++ [it], ∃ j < (done ++ [(b, bl)]).length, d.1.2.1 = .refMut (mbTy vd? j) := by
    intro it hit d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨j, hj, e⟩ := hty d hd
      exact ⟨j, by simp; omega, e⟩
    · rw [List.mem_singleton] at hd; subst hd
      exact ⟨done.length, by simp, hit⟩
  split
  · rename_i hb
    have hnames' : List.filter (fun x => x != "_") (List.map (fun x => x.1) (done ++ [(b, bl)])) =
        List.map (fun x => x.1.1) ds ++ [b] := by
      rw [List.map_append, List.filter_append, ← hnames]; simp [hb]
    split
    · exact qs_err_bind hmX (fun _ => by fr_tac)
    · rename_i hc
      have hnd' : (List.map (fun x : MItem => x.1.1) ds ++ [b]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, by simp, fun a ha c hc' e => ?_⟩
        simp only [List.mem_singleton] at hc'
        subst hc' e
        exact hc (by simpa using ha)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare rfl fun _ _ => ?_)
      simp only [Check.carriesBorrow, ite_true, beq_self_eq_true]
      qs_bindc; apply qs_getCtx; intro _ _
      split
      · rename_i src vd _
        qs_bindc; apply unit_qs_newLocal; intro _ _
        qs_bindc; apply qs_modifyCtx; intro _ _
        qs_bindc; apply qs_modifyFlow; intro _ _
        refine qs_pure ⟨_, rfl, ds ++ [((b, .refMut (mbTy vd? done.length), bl,
          Check.uniq (sOs ++ [(declsStL o ds s).ctx.locals.size + 1])),
          some (binderLoan (((declsStL o ds s).ctx.loans.lookup src).getD default) vd done.length
            src))], ?_, ?_, ?_,
          hnames'.symm,
          hnd', by simp, htyS _ rfl⟩
        · rw [declsStL_snoc, declsPsL_snoc, hX]
          have hL := withScopes_seqDeclL (declsStL o ds s) (declsPsL s.ctx.locals.size ds)
            s.ctx.scopes b (.refMut (mbTy vd? done.length)) bl
            (Check.uniq (sOs ++ [(declsStL o ds s).ctx.locals.size + 1])) o
            (binderLoan (((declsStL o ds s).ctx.loans.lookup src).getD default) vd done.length src)
          simp only [unitDecl, unitPush, withScopes, Array.size_push] at hL ⊢
          exact hL
        · rw [declsPsL_snoc, hX, seq_locIds_append]; rfl
        · simp
      · qs_bindc; apply qs_modifyFlow; intro _ _
        refine qs_pure ⟨_, rfl, ds ++ [((b, .refMut (mbTy vd? done.length), bl, sOs), none)], ?_, ?_,
          ?_, hnames'.symm, hnd', by simp, htyS _ rfl⟩
        · rw [declsStL_snoc, declsPsL_snoc, hX]
          exact withScopes_seqDecl _ _ _ _ _ _ _ _
        · rw [declsPsL_snoc, hX, seq_locIds_append]; rfl
        · simp
  · rename_i hb
    refine qs_pure ⟨_, rfl, ds, rfl, rfl, rfl, ?_, hnd, by simp, fun d hd => ?_⟩
    · rw [List.map_append, List.filter_append, ← hnames]; simp at hb; simp [hb]
    · obtain ⟨j, hj, e⟩ := hty d hd
      exact ⟨j, by simp; omega, e⟩

end decls

/-! ## One arm of `match &mut` (`SimMatch.lean`'s arm lemmas over `MbSpecL`) -/

section arms
variable {p : Program} {C : W2.Cert} {n : Nat}

/-- The binder types of `match &mut` have no error type where the variant is known. -/
theorem mut_ty {vd? : Option VariantDecl} {binders : List (String × Nat)} {ds : List MItem}
    (hty : ∀ d ∈ ds, ∃ j < binders.length, d.1.2.1 = .refMut (mbTy vd? j))
    (hv : ∃ vd, vd? = some vd ∧ binders.length = vd.payload.length) :
    ∀ d ∈ ds, d.1.2.1.hasErr = false := by
  obtain ⟨vd, rfl, hl⟩ := hv
  intro d hd
  obtain ⟨j, hj, e⟩ := hty d hd
  rw [e]
  have hj' : j < vd.payload.length := hl ▸ hj
  simp [mbTy, List.getElem?_eq_getElem hj', CTy.hasErr, CTy.of_hasErr]

/-- The binders' names are the pattern's. -/
theorem mut_names {binders : List (String × Nat)} {ds : List MItem}
    (hnames : ds.map (·.1.1) = (binders.map (·.1)).filter (· != "_")) :
    ∀ d ∈ ds, ∃ b ∈ binders, b.1 ≠ "_" ∧ b.1 = d.1.1 := by
  intro d hd
  have : d.1.1 ∈ ds.map (·.1.1) := List.mem_map_of_mem hd
  rw [hnames] at this
  obtain ⟨hb, hb_⟩ := List.mem_filter.mp this
  obtain ⟨b, hbm, hbe⟩ := List.mem_map.mp hb
  exact ⟨b, hbm, by rw [hbe]; simpa using hb_, hbe⟩

set_option maxHeartbeats 4000000 in
/-- One arm of `match &mut` as a frame (`arm_frameB`). -/
theorem arm_frameL (hCB : CtlB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St} {N : List String}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hmb : MbSpecL vd? sOs sOwner pat.binders a)
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hwa : WInv p a) (hgb : GSyn a body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hcont : ∀ bi os sE, Ctl p a sE → WInv p sE → Keep N a sE →
      ((codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
        (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∃ vd, vd? = some vd ∧ pat.binders.length = vd.payload.length) →
        bi.ty.hasErr = false) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨ds, hs1, hids, hnames, hnd, hty⟩ hm1 _ => ?_)
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsStL sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsStL_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.armL hwa.stack sOwner ds)
  have hgood : QS (Check.chkBlock n body) s1 fun bi _ =>
      (codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
        (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∃ vd, vd? = some vd ∧ pat.binders.length = vd.payload.length) → bi.ty.hasErr = false := by
    by_cases hH : codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
        (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∃ vd, vd? = some vd ∧ pat.binders.length = vd.payload.length
    · obtain ⟨hwb2, hGB, hkb, hsynb, hself, hg, ⟨sc, hcs⟩, hbt, hv⟩ := hH
      have hx : ∀ d ∈ ds, d.1.1 ≠ "self" := by
        intro d hd
        obtain ⟨b, hb, -, he⟩ := mut_names hnames d hd
        rw [← he]; exact hself b hb
      obtain ⟨sc', -, hgD, hcsD, hbtD⟩ :=
        decls_goodL (C := C) sOwner ds a sc hx (mut_ty hty hv) hwa hg hcs hbt
      have hg1 : Glob p C s1 := by rw [hs1]; exact { hgD with }
      have hcs1 : CapScope p s1 sc' := by
        intro x hx'; rw [hb1]; exact hcsD x hx'
      have hbt1 : BindTy s1 := by
        intro id hid; rw [hb1] at hid; rw [hs1]; exact hbtD id hid
      exact qs_mono (hGB body hkb s1 sc' hwb2 hsynb hw1
        (hgb.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)) hg1 hcs1 hbt1) fun _ _ h _ => h
    · exact qs_of fun h => absurd h hH
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hCB body s1 hwb hw1 hgb1) hgood)
      fun bi s7 ⟨⟨hc7, hw7, hk7, _⟩, hgd⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPsL a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPsL_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hsE' : sE = endStL a ds (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endStL, ← endFlow_declsPsL]; rfl
  have hbs1 : binds (withScopes s1 (declsStL sOwner ds a).ctx.scopes).ctx = binds s1.ctx := hb1.symm
  have hcD : Ctl p (declsStL sOwner ds a) (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    have := ctl_withScopes hc7 (declsStL sOwner ds a).ctx.scopes hbs1
    rw [hs1] at this; exact this
  have hwD7 : WInv p (withScopes s7 (declsStL sOwner ds a).ctx.scopes) :=
    winv_withScopes (by rw [binds_withScopes_eq s7 s1, hbs1]; exact (seq_ctl_binds hc7).symm) hw7
      (GStack.back (sc := declsPsL a.ctx.locals.size ds :: a.ctx.scopes) hwD.stack
        (by rw [← hs1]; exact hc7))
  have hkD : Keep (W2.fv body) (declsStL sOwner ds a)
      (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    have hx : ∀ u id, Crossed s1.ctx u id →
        Crossed (withScopes s1 (declsStL sOwner ds a).ctx.scopes).ctx u id := by
      obtain ⟨P', hP'⟩ := declsStL_scopes sOwner ds a
      have hg1 : s1.ctx.guards = a.ctx.guards := by
        rw [hs1]; exact (declsStL_misc sOwner ds a).2.2.2.2
      have hfl : (P' ++ a.ctx.scopes).flatMap List.reverse =
          ([declsPsL a.ctx.locals.size ds] ++ a.ctx.scopes).flatMap List.reverse := by
        rw [← hP']; exact hbs1.trans (by rw [hs1]; rfl)
      rw [List.flatMap_append, List.flatMap_append] at hfl
      intro u id h
      exact (Crossed.of_binds (c := s1.ctx) (c' := (withScopes s1 (declsStL sOwner ds a).ctx.scopes).ctx)
        (P := [declsPsL a.ctx.locals.size ds]) (P' := P') (A := a.ctx.scopes) rfl
        (by rw [hs1]; rfl) hP' (by rw [hg1]; exact hwa.depthLe) (List.append_cancel_right hfl)).mpr h
    have := keep_withScopes hk7 (declsStL sOwner ds a).ctx.scopes (declsStL sOwner ds a).ctx.scopes
      hbs1 hx
    rw [hs1] at this; exact this
  obtain ⟨hcE, hwE, hkE⟩ := decls_frameL sOwner ds a _ hwa hcD hwD7 hkD
  rw [← hsE'] at hcE hwE hkE
  refine hcont bi os sE hcE hwE (hkE.mono fun y hy => ?_) hgd
  obtain ⟨hy1, hy2⟩ := mem_filtN hy
  refine hN y hy1 fun b hb hb_ e => ?_
  have : b.1 ∈ ds.map (·.1.1) := by
    rw [hnames]; exact List.mem_filter.mpr ⟨List.mem_map_of_mem hb, by simpa using hb_⟩
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp this
  exact hy2 d.1 (List.mem_map_of_mem hd) (e.trans hde.symm)

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop of `match &mut` as a frame (`step_frameB`). -/
theorem step_frameM (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeT body = true) (hgb : GSyn s2 body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hG : G → (codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
      (∀ b ∈ pat.binders, b.1 ≠ "self")) ∧
      Glob p C s2 ∧ (∃ sc, CapScope p s2 sc) ∧ BindTy s2 ∧ (en?.isSome = true ∨ sty = .never))
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? (some true) false pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopF p N G s2 e0 b' st' := by
  obtain ⟨he0, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      Keep N s2 (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, -, hc, hw, hk, -⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, Keep.refl N _⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw, seq_reset_keep (s4 := seqReset st jf) hk⟩
  obtain ⟨hmst, hca, hwa, hka⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_frameL (C := C) (a := seqReset st s2.flow) (N := N) hCB (qs_matchBindersM hwa.mute)
    (fun _ _ => by fr_tac) hwb hwa (hgb.mv hca.guards) hN
    fun bi os sE hcE hwE hkE hgood => ?_
  have hc2E : Ctl p s2 sE := hca.trans hcE
  have hk2E : Keep N s2 sE := hka.trans hkE hca hw2
  have hbt : G → bi.ty.hasErr = false := by
    intro g
    obtain ⟨⟨hwb2, hGB, hkb, hsynb, hself⟩, hg, ⟨sc, hcs⟩, hbt, hso⟩ := hG g
    obtain ⟨hg', hcs', hbt'⟩ := seq_good_pre hw2 hg hcs hbt hca
    obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome hso)
    exact hgood ⟨hwb2, hGB, hkb, hsynb, hself, hg', ⟨sc, hcs'⟩, hbt', vd, hvd', hlen vd hvd'⟩
  qs_bindc; apply qs_getFlow; intro _ _
  cases jflow with
  | none =>
    have hI' : joined = none ∧ st = s2 := by
      rcases hI with ⟨-, h1, h2⟩ | ⟨jf, h, -⟩
      · exact ⟨h1, h2⟩
      · cases h
    obtain ⟨rfl, rfl⟩ := hI'
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _),
      Or.inr ⟨sE.flow, rfl, hc2E, hwE, hk2E, fun g => ⟨_, _, rfl, armTy_hasErr (hbt g)⟩⟩⟩
  | some jf =>
    obtain ⟨jf', hjf, hc4, hw4, hk4, hgj⟩ : ∃ jf', some jf = some jf' ∧
        Ctl p s2 (seqReset st jf') ∧ WInv p (seqReset st jf') ∧ Keep N s2 (seqReset st jf') ∧
        (G → ∃ t ow, joined = some (t, ow) ∧ t.hasErr = false) := by
      rcases hI with ⟨h, -⟩ | h
      · cases h
      · exact h
    cases hjf
    have hmE : sE.mute = 0 := hwE.mute
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    obtain ⟨hc6, hw6, hk6⟩ := seq_if_frame (N := N) hw2 hc4 hw4 hk4 hcE hwE hkE hj
    cases joined with
    | none =>
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
      refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _),
        Or.inr ⟨j, rfl, hc6, hw6, hk6, fun g => ⟨_, _, rfl, armTy_hasErr (hbt g)⟩⟩⟩
    | some tw =>
      obtain ⟨t, ow⟩ := tw
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
      subst sE' hr
      refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _),
        Or.inr ⟨j, rfl, hc6, hw6, hk6, fun g => ⟨t', ow', rfl, ?_⟩⟩⟩
      obtain ⟨t0, ow0, h0, h1⟩ := hgj g
      cases h0
      have := CTy.join_hasErr _ _ h1 (armTy_hasErr (f := sE.flow) (hbt g))
      rw [ht'] at this
      exact this

/-- A local an arm declares is no older than the arm's start. -/
theorem declsPsL_rev_ge {n : Nat} {ds : List MItem} {id : Nat}
    (h : id ∈ locIds (declsPsL n ds).reverse) : n ≤ id := by
  obtain ⟨x, hx⟩ := mem_locIds h
  exact (declsPsL_ids n ds).2 id (locIds_of_mem (List.mem_reverse.mp hx))

set_option maxHeartbeats 4000000 in
/-- One arm of `match &mut` keeps the frame node owned (`arm_frB`). -/
theorem arm_frL (hCB : CtlB p n) (hFB : FrB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hmb : MbSpecL vd? sOs sOwner pat.binders a)
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeS1 body = true) (hwa : WInv p a)
    (hgb : GSyn a body)
    (hcont : ∀ bi os sE, sE.mute = 0 → sE.ctx.frame = a.ctx.frame → (FrLive a → FrLive sE) →
      QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨ds, hs1, hids, _⟩ hm1 _ => ?_)
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsStL sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsStL_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.armL hwa.stack sOwner ds)
  have hfD : (declsStL sOwner ds a).ctx.frame = a.ctx.frame := (declsStL_misc sOwner ds a).2.2.1
  have hf1 : FrLive a → FrLive s1 := fun h => by
    rw [hs1]; exact FrLive.ctx (s := declsStL sOwner ds a) rfl rfl rfl
      (FrLive.declsStL sOwner ds a hwa h)
  have hfr1 : s1.ctx.frame = a.ctx.frame := by rw [hs1]; exact hfD
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hCB body s1 (w2T hwb) hw1 hgb1) (hFB body s1 hwb hw1 hgb1))
      fun bi s7 ⟨⟨hc7, hw7, _⟩, hf7⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPsL a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPsL_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hfrE : sE.ctx.frame = a.ctx.frame := by rw [hsE]; exact hc7.frame.trans hfr1
  refine hcont bi os sE (by rw [hsE]; exact hm7.trans hw1.mute) hfrE fun h => ?_
  have h7 := hf7 (hf1 h)
  rw [hsE]
  refine FrLive.of_eq (hc7.frame.symm ▸ rfl) (fun fr hfr => endFlow_get fr _ _ fun hm' => ?_) rfl h7
  have hlt := frame_lt hwa (hfr1.symm.trans (hc7.frame.symm.trans hfr))
  have := declsPsL_rev_ge hm'
  omega

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop of `match &mut` keeps the frame node owned (`step_frB`). -/
theorem step_frM (hCB : CtlB p n) (hFB : FrB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeS1 body = true) (hgb : GSyn s2 body)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hF : LoopFr s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? (some true) false pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopFr s2 b' st' := by
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      (FrLive s2 → FrLive (seqReset st s2.flow)) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, hjf, hc, hw⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, fun h => FrLive.reset rfl h h⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw,
        fun h => FrLive.reset (s4 := seqReset st jf) hc.frame h (hF jf hjf h)⟩
  obtain ⟨hmst, hca, hwa, hfa⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_frL (a := seqReset st s2.flow) hCB hFB (qs_matchBindersM hwa.mute)
    (fun _ _ => by fr_tac) hwb hwa (hgb.mv hca.guards) fun bi os sE hmE hfrE hfE => ?_
  have hfr2E : sE.ctx.frame = s2.ctx.frame := hfrE.trans hca.frame
  have h2E : FrLive s2 → FrLive sE := fun h => hfE (hfa h)
  qs_bindc; apply qs_getFlow; intro _ _
  cases jflow with
  | none =>
    have hj0 : joined = none := by
      rcases hI with ⟨-, h1, -⟩ | ⟨jf, h, -⟩
      · exact h1
      · cases h
    subst hj0
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    exact qs_pure ⟨_, rfl, fun jf hjf h => by
      cases hjf; exact FrLive.ctx (s := sE) rfl rfl rfl (h2E h)⟩
  | some jf =>
    have hjf : FrLive s2 → FrLive (seqReset st jf) := hF jf rfl
    have hcj : Ctl p s2 (seqReset st jf) := by
      rcases hI with ⟨h, -⟩ | ⟨jf', hj', hc, -⟩
      · cases h
      · cases hj'; exact hc
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    have hfj : FrLive s2 → FrLive (seqReset sE j) := fun h =>
      FrLive.merge (s4 := seqReset st jf) hj (hfr2E.trans hcj.frame.symm) (hjf h) (h2E h)
    cases joined with
    | none =>
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
      exact qs_pure ⟨_, rfl, fun jf' hjf' h => by cases hjf'; exact hfj h⟩
    | some tw =>
      obtain ⟨t, ow⟩ := tw
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
      subst sE' hr
      exact qs_pure ⟨_, rfl, fun jf' hjf' h => by cases hjf'; exact hfj h⟩

set_option maxHeartbeats 4000000 in
/-- One arm of `match &mut` assigning nothing keeps the dead frame node (`arm_stkB`). -/
theorem arm_stkL (hCB : CtlB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hmb : MbSpecL vd? sOs sOwner pat.binders a)
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hab : asgs body = []) (hwa : WInv p a)
    (hgb : GSyn a body) (hq : GuardsQ a)
    (hcont : ∀ bi os sE, sE.mute = 0 → StaleK a sE → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨ds, hs1, hids, _⟩ hm1 _ => ?_)
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsStL sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsStL_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.armL hwa.stack sOwner ds)
  have hfD : (declsStL sOwner ds a).ctx.frame = a.ctx.frame := (declsStL_misc sOwner ds a).2.2.1
  have hlD : a.ctx.locals.size ≤ (declsStL sOwner ds a).ctx.locals.size :=
    (declsStL_misc sOwner ds a).1.1
  have hst1 : StaleK a s1 := by rw [hs1]; exact declsStL_stk sOwner ds a hwa
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (hCB body s1 hwb hw1 hgb1) fun bi s7 ⟨hc7, hw7, _, hst7⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPsL a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPsL_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hsE' : sE = endStL a ds (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endStL, ← endFlow_declsPsL]; rfl
  refine hcont bi os sE (by rw [hsE]; exact hm7.trans hw1.mute) fun f id hf hid h => ?_
  have h1 := hst1 f id hf hid h
  have hq1 : GuardsQ s1 := fun g hg => hq g (by
    rw [hs1] at hg; rw [← (declsStL_misc sOwner ds a).2.2.2.2]; exact hg)
  have h7 := hst7 hab hq1 f id (by rw [hs1]; exact hfD.trans hf)
    (by rw [hs1]; exact Nat.lt_of_lt_of_le hid hlD) h1
  rw [hsE']
  exact endStL_stale (hwa.frame f hf).1 h7

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop of `match &mut` over an arm assigning nothing keeps the dead frame
node (`step_stkB`). -/
theorem step_stkM (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeT body = true) (hab : asgs body = []) (hgb : GSyn s2 body)
    (hq : GuardsQ s2)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? (some true) false pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopK s2 b' st' := by
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      StaleK s2 (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, hjf, hc, hw⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, StaleK.refl _⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw, reset_stk (s4 := seqReset st jf) (hK jf hjf)⟩
  obtain ⟨hmst, hca, hwa, hsa⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_stkL (a := seqReset st s2.flow) hCB (qs_matchBindersM hwa.mute) (fun _ _ => by fr_tac)
    hwb hab hwa (hgb.mv hca.guards) (hq.ctl hca) fun bi os sE hmE hsE => ?_
  have h2E : StaleK s2 sE := hsa.trans hca hsE
  qs_bindc; apply qs_getFlow; intro _ _
  cases jflow with
  | none =>
    have hj0 : joined = none := by
      rcases hI with ⟨-, h1, -⟩ | ⟨jf, h, -⟩
      · exact h1
      · cases h
    subst hj0
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    exact qs_pure ⟨_, rfl, fun jf hjf => by cases hjf; exact h2E⟩
  | some jf =>
    have hjf : StaleK s2 (seqReset st jf) := hK jf rfl
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    have hsj : StaleK s2 (seqReset sE j) := fun f id hf hid h =>
      ⟨hj.stale (hjf f id hf hid h).1 (h2E f id hf hid h).1, (h2E f id hf hid h).2⟩
    cases joined with
    | none =>
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
      exact qs_pure ⟨_, rfl, fun jf' hjf' => by cases hjf'; exact hsj⟩
    | some tw =>
      obtain ⟨t, ow⟩ := tw
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
      subst sE' hr
      exact qs_pure ⟨_, rfl, fun jf' hjf' => by cases hjf'; exact hsj⟩

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop of `match &mut`: the arm's body names no local of a dead frame node
its binders do not shadow (`nstep_armB`). -/
theorem nstep_armM (hB : NStB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Check.Flow} {jos : List Nat} {st : St}
    {L : List String}
    (hp : HEffs p) (hw2 : WInv p s2) (hgb : GSyn s2 body) (hq : GuardsQ s2) (hc2 : Ctl p s s2)
    (hst2 : StaleK s s2) (hwb : codeS1 body = true) (ha : asgs body = []) (hkb : 3 * wd body + 1 < n)
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) (hcov : NoStale s L) :
    QS (do
      let vd? ← Check.matchArmPat sty en? (some true) false pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r _ => ∃ b', r = .yield b' ∧ NoStale s (L ++ narmFv (pat, body)) := by
  obtain ⟨-, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      StaleK s2 (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, hjf, hc, hw, -, -⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, fun _ _ _ _ h => h⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw,
        fun fr id hf hid h => ⟨h.1, (hK jf hjf fr id hf hid h).2⟩⟩
  obtain ⟨hmst, hca, hwa, hsa⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  change QS _ (seqReset st s2.flow) _
  have hga : GSyn (seqReset st s2.flow) body := hgb.ctl hca
  have hqa : GuardsQ (seqReset st s2.flow) := hq.ctl hca
  generalize seqReset st s2.flow = a at hca hwa hga hsa hqa ⊢
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => by fr_tac)
    (qs_mono (qs_matchBindersM (vd? := vd?) (sOs := sOs) (o := sOwner) (binders := pat.binders) hm)
      fun ids s1 ⟨ds, hs1, _, hnm, _⟩ _ _ => ?_)
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := by
    rw [hs1, binds_withScopes_cons]; rfl
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1, hbD]) (declsStL_winv sOwner ds a hwa)
      (GStack.armL hwa.stack sOwner ds)
  have hgb1 : GSyn s1 body := hga.mv (by rw [hs1]; exact (declsStL_gw sOwner ds a).1)
  have hq1 : GuardsQ s1 := fun g hg => hqa g (by
    rw [hs1] at hg; rw [← (declsStL_misc sOwner ds a).2.2.2.2]; exact hg)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB body hkb s1 hp hwb ha hw1 hq1 hgb1) fun bi _ hnb _ _ => ?_)
  have hcv : NoStale s (L ++ narmFv (pat, body)) := by
    refine hcov.append fun y hy id f hd => ?_
    obtain ⟨hy, hfu⟩ := List.mem_filter.mp hy
    have hyd : ∀ d ∈ ds, y ≠ d.1.1 := by
      intro d hd e
      obtain ⟨b, hbm, hb_, hbe⟩ := mut_names hnm d hd
      have hy_ : y ≠ "_" := by rw [e, ← hbe]; exact hb_
      have hany : pat.binders.any (·.1 == y) = true :=
        List.any_eq_true.mpr ⟨b, hbm, by simp [hbe, e]⟩
      simp [hany, hy_] at hfu
    have hda : DeadSt (declsStL sOwner ds a) y id f :=
      ((hd.stk (hc2.trans hca) (hst2.trans hc2 hsa)).declsStL hyd)
    exact hnb y hy id f (DeadSt.of (s := declsStL sOwner ds a) (by rw [hb1, hbD])
      (by rw [hs1]; rfl) (by rw [hs1]; exact ⟨Nat.le_refl _, fun _ _ h => h⟩)
      (fun h => by rw [hs1]; exact h) hda)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_of fun _ _ => ?_)
  exact qs_pure ⟨_, rfl, hcv⟩

end arms

theorem wd_matchMut {l lx : Nat} {y : String} {pats : List Pat} {bodies : List Expr} :
    wd (.match_ l (some true) (.read lx (.var y)) pats bodies) =
      wd (.match_ l none (.read lx (.var y)) pats bodies) := by
  simp [wd]

end KW.Refine
