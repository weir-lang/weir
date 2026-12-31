/-
Weir's `match &x` of a local (S2, decision 3510): a quiet `matchScrut` of `some false` and
`.read lx (.var x)` finds `x`'s local `id` as `&x` does (`qs_borrowVar`), takes the same loan
(`loanSt`) and then `id`'s variant node (`shapeOf [id] false`, `shapeSt`: fresh the first time, where
`id` may hold a shape); the payload binders are borrows declared as a `let` declares its local,
each borrowing what the scrutinee does (`mbDeclsR`).
-/
module

public import KW.Refine.BorrowSpec
public import KW.Refine.SimMatch

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding Local LKind Flow CTy)

/-- Weir's `variantStorage` of local `s` as a function of the context (S2). -/
def vstor (p : Program) (c : Check.Ctx) (s : Nat) : Bool :=
  let l := c.locals.getD s default
  match l.kind with
  | .var | .selfField => Check.holdsVariant p l.ty
  | .referent =>
    c.selfDeps == some s ||
      (let behind := match l.ty with
        | .ref t | .refMut t => t
        | t => t
       Check.holdsVariant p behind || Check.repointsToShape p behind)
  | .selfState | .state | .frame => true
  | _ => false

/-- What `variantNode id` leaves when `id` has none yet: a `.variant` local pushed, unowned and with
no origins, recorded as `id`'s (S2). -/
def varSt (s : St) (id : Nat) : St :=
  let l := s.ctx.locals.getD id default
  { s with
    ctx := { s.ctx with
      locals := s.ctx.locals.push ⟨l.name, .variant, .unit, l.level, l.decl⟩,
      variants := s.ctx.variants ++ [(id, s.ctx.locals.size)] },
    flow := (s.flow.set s.ctx.locals.size false).setOrig s.ctx.locals.size [] }

/-- `shapeOf [id] false` (S2): the nodes it returns, `id`'s variant node where `id` may hold a shape
(fresh the first time), and the state it leaves. -/
def shapeSt (p : Program) (s : St) (id : Nat) : List Nat × St :=
  if vstor p s.ctx id then
    match s.ctx.variants.lookup id with
    | some v => ([v], s)
    | none => ([s.ctx.locals.size], varSt s id)
  else ([], s)

/-- `placeStorage` of a local other than `self`: the local. -/
theorem qs_placeStorage_var {x : String} {id : Nat} {s : St} {P : List Nat → St → Prop}
    (hx : x ≠ "self") (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (h : P [id] s) : QS (Check.placeStorage (.var x)) s P := by
  have hxs : (x == "self") = false := by simpa using hx
  unfold Check.placeStorage
  qs_bindc; apply qs_getCtx; intro _ _
  simp only [Check.placeSelfRooted, hxs, Bool.false_eq_true, ↓reduceIte, Check.placeRoot]
  qs_bindc
  refine cons_qs_lookupLocal (fun id' hb' => ?_) (fun hn => absurd hb (hn id))
  rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'
  intro _ _; exact qs_pure h

theorem qs_variantStorage {i : Nat} {s : St} {P : Bool → St → Prop} (h : P (vstor s.prog s.ctx i) s) :
    QS (Check.variantStorage i) s P := by
  unfold Check.variantStorage
  qs_bindc; apply qs_local; intro _ _
  unfold vstor at h
  cases hk : (s.ctx.locals.getD i default).kind <;> simp only [hk] at h ⊢
  all_goals try exact qs_pure h
  · qs_bindc; apply qs_getCtx; intro _ _
    split
    · rename_i he; simp only [he, Bool.true_or] at h; exact qs_pure h
    · rename_i he; simp only [he, Bool.false_or] at h
      qs_bindc; apply qs_prog; intro _ _; exact qs_pure h

theorem qs_variantNode {i : Nat} {s : St} {P : Nat → St → Prop}
    (h : match s.ctx.variants.lookup i with
      | some v => P v s
      | none => P s.ctx.locals.size (varSt s i)) :
    QS (Check.variantNode i) s P := by
  unfold Check.variantNode
  qs_bindc; apply qs_getCtx; intro _ _
  cases hl : s.ctx.variants.lookup i <;> simp only [hl] at h ⊢
  · qs_bindc; apply qs_local; intro _ _
    qs_bindc; apply asg_qs_newLocal; intro _ _
    qs_bindc; apply qs_modifyCtx; intro _ _
    exact qs_pure h
  · exact qs_pure h

/-- `shapeOf [id] false` is `shapeSt`. -/
theorem qs_shapeOf_one {i : Nat} {s : St} {P : List Nat → St → Prop}
    (h : P (shapeSt s.prog s i).1 (shapeSt s.prog s i).2) : QS (Check.shapeOf [i] false) s P := by
  unfold Check.shapeOf
  simp only [List.forIn_cons, List.forIn_nil, Bool.false_eq_true, ↓reduceIte]
  unfold shapeSt at h
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) ?_
  refine qs_bind' (fr_variantStorage _) (fun _ => by fr_tac) (qs_variantStorage fun _ _ => ?_)
  split <;> rename_i hv
  · rw [ite_eq_left hv] at h
    refine qs_bind' (fr_variantNode _) (fun _ => by fr_tac) (qs_variantNode ?_)
    cases hl : s.ctx.variants.lookup i <;> simp only [hl] at h ⊢
    all_goals repeat (first | exact h | (intro _ _) | apply qs_pure)
  · rw [ite_eq_right hv] at h
    repeat (first | exact h | (intro _ _) | apply qs_pure)

/-- The scrutinee of `match &x` of a local other than `self` (S2): quiet only where `&x` is (`x`
names a local `id`, owned or of a copy type, nothing its origins reach but itself dead); its type
is `id`'s, and it borrows what `&x` does and `id`'s variant node, in `shapeSt` after `loanSt` and
T1's renewal `s'` (decision 7220). -/
theorem qs_matchScrut_var {p : Program} {chk : Expr → Check.M Check.Info} {lx : Nat} {x : String}
    {s : St} {P : CTy × Check.Eff × List Nat × Check.Owner × Bool → St → Prop} (hw : WInv p s)
    (hum : Check.usesMut s.prog = false) (hm : s.mute = 0) (hx : x ≠ "self") (hsh : s.ctx.shared = none)
    (h : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ¬ (s.flow.get id = false ∧ Check.isCopy s.prog (s.ctx.locals.getD id default).ty = false) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      ∀ s', RenewSt (loanSt s id lx) s' →
      P ((s.ctx.locals.getD id default).ty, {},
          Check.uniq (Check.uniq (Check.uniq (s.flow.reach (s.flow.orig id) ++ [id]) ++
            [s.ctx.locals.size]) ++ (shapeSt s.prog s' id).1),
          .foreign, false)
        (shapeSt s.prog s' id).2) :
    QS (Check.matchScrut chk (some false) (.read lx (.var x))) s P := by
  unfold Check.matchScrut
  dsimp only
  qs_bindc; apply qs_prog; intro _ _
  simp only [hum, Bool.false_eq_true, ↓reduceIte]
  refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_placeTy_var hm hx
    fun id hb hown hq => ?_)
  intro _ _
  simp only
  refine qs_bind' (fr_placeOrigins _) (fun _ => by fr_tac) (qs_placeOrigins_var hx hb ?_)
  intro _ _
  refine qs_bind' (fr_takeLoan _ _ _ _ _ _) (fun _ => by fr_tac) (qs_takeLoan_var hw hx hb ?_)
  intro s' hs' _ _
  dsimp only
  have hc' := hs'.ctx_eq
  have hb' : ((binds s'.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) := by
    rw [hs'.binds]; exact hb
  have hsh' : s'.ctx.shared = none := by rw [hc']; exact hsh
  refine qs_bind' (fr_nonUnique _ _) (fun _ => by fr_tac) (qs_nonUnique_var hsh' ?_)
  intro _ _
  refine qs_bind' (fr_placeStorage _) (fun _ => by fr_tac) (qs_placeStorage_var hx hb' ?_)
  intro _ _
  refine qs_bind' (fr_shapeOf _ _) (fun _ => by fr_tac) (qs_shapeOf_one ?_)
  intro _ _
  have hp' : s'.prog = s.prog := hs'.keeps.prog
  rw [hp']
  exact qs_pure (h id hb hown hq s' hs')

/-- `matchArmPat` of a shared by-borrow arm through a unique path: as by value, no drop check. -/
theorem qs_matchArmPat_ref {sty : CTy} {en? : Option EnumDecl} {pat : Pat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchArmPat sty en? (some false) false pat) s fun vd? s' => s' = s ∧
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

/-- The binders `matchBinders (some false)` declares from payload index `j` (S2): each `_`-free one
a borrow of its payload's type, borrowing what the scrutinee does. -/
def mbDeclsR (vd? : Option VariantDecl) (sOs : List Nat) : Nat → List (String × Nat) → List MDecl
  | _, [] => []
  | j, (b, bl) :: bs =>
    (if b != "_" then [(b, .ref (mbTy vd? j), bl, sOs)] else []) ++ mbDeclsR vd? sOs (j + 1) bs

theorem mbDeclsR_snoc (vd? : Option VariantDecl) (sOs : List Nat) (b : String) (bl : Nat) :
    ∀ (j : Nat) (bs : List (String × Nat)), mbDeclsR vd? sOs j (bs ++ [(b, bl)]) =
      mbDeclsR vd? sOs j bs ++ (if b != "_" then [(b, .ref (mbTy vd? (j + bs.length)), bl, sOs)] else [])
  | j, [] => by simp [mbDeclsR]
  | j, (c, cl) :: bs => by
    simp only [List.cons_append, mbDeclsR, mbDeclsR_snoc vd? sOs b bl (j + 1) bs, List.append_assoc,
      List.length_cons]
    rw [show j + 1 + bs.length = j + (bs.length + 1) by omega]

set_option maxHeartbeats 4000000 in
/-- `matchBinders` of `match &x` (S2): its binders declared as `let`s are, in one scope. -/
theorem qs_matchBindersR {vd? : Option VariantDecl} {sOs : List Nat} {o : Check.Owner}
    {binders : List (String × Nat)} {s : St} (hm : s.mute = 0) :
    QS (Check.matchBinders (some false) vd? sOs o binders) s fun ids s' =>
      s' = withScopes (declsSt o (mbDeclsR vd? sOs 0 binders) s)
        (declsPs s.ctx.locals.size (mbDeclsR vd? sOs 0 binders) :: s.ctx.scopes) ∧
      ids = locIds (declsPs s.ctx.locals.size (mbDeclsR vd? sOs 0 binders)) ∧
      ((mbDeclsR vd? sOs 0 binders).map (·.1)).Nodup := by
  unfold Check.matchBinders
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_pushScope; intro _ _
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn binders (fun done (r : List Nat × List String × Nat) st =>
      st = withScopes (declsSt o (mbDeclsR vd? sOs 0 done) s)
        (declsPs s.ctx.locals.size (mbDeclsR vd? sOs 0 done) :: s.ctx.scopes) ∧
      r.1 = locIds (declsPs s.ctx.locals.size (mbDeclsR vd? sOs 0 done)) ∧
      r.2.1 = (mbDeclsR vd? sOs 0 done).map (·.1) ∧ r.2.1.Nodup ∧ r.2.2 = done.length)
      (fun _ _ => by fr_tac) ?_ binders [] rfl ([], [], 0) _ ⟨rfl, rfl, rfl, List.nodup_nil, rfl⟩)
      fun r st ⟨h1, h2, h3, h4, _⟩ _ _ => by
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        exact qs_pure ⟨h1, h2, h3 ▸ h4⟩)
  intro done a rest r st _ ⟨hst, hids, hnames, hnd, hj⟩
  obtain ⟨ids, names, j⟩ := r
  obtain ⟨b, bl⟩ := a
  dsimp only at hids hnames hj ⊢
  subst hst hids hnames hj
  have hd := mbDeclsR_snoc vd? sOs b bl 0 done
  simp only [Nat.zero_add] at hd
  have hmX : (withScopes (declsSt o (mbDeclsR vd? sOs 0 done) s)
      (declsPs s.ctx.locals.size (mbDeclsR vd? sOs 0 done) :: s.ctx.scopes)).mute = 0 :=
    (declsSt_keep o _ s).1.trans hm
  split
  · rename_i hb
    have hd' : mbDeclsR vd? sOs 0 (done ++ [(b, bl)]) = mbDeclsR vd? sOs 0 done ++
        [(b, .ref (mbTy vd? done.length), bl, sOs)] := by
      rw [hd, ite_eq_left hb]
    split
    · exact qs_err_bind hmX (fun _ => by fr_tac)
    · rename_i hc
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare rfl fun _ _ => ?_)
      simp only [show ((some false : Option Bool) == some true) = false from rfl, Bool.false_eq_true,
        ite_false, Check.carriesBorrow, ite_true]
      qs_bindc; apply qs_modifyFlow; intro _ _
      refine qs_pure ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hd', declsSt_snoc, declsPs_snoc, ← declsSt_size o, ← withScopes_seqDecl]; rfl
      · rw [hd', declsPs_snoc, ← declsSt_size o, seq_locIds_append]; rfl
      · rw [hd']; simp
      · rw [List.nodup_append]
        refine ⟨hnd, by simp, fun a ha c hc' e => ?_⟩
        simp only [List.mem_singleton] at hc'
        subst hc' e
        exact hc (by simpa using ha)
      · simp
  · rename_i hb
    have hd' : mbDeclsR vd? sOs 0 (done ++ [(b, bl)]) = mbDeclsR vd? sOs 0 done := by
      rw [hd, ite_eq_right hb, List.append_nil]
    exact qs_pure ⟨_, rfl, by rw [hd'], by rw [hd'], by rw [hd'], hnd, by simp⟩

/-! ## What `shapeSt` keeps (as `loanSt`'s lemmas) -/

section
variable {p : Program} {s : St} {id : Nat}

theorem varSt_get (j : Nat) :
    (varSt s id).flow.get j = if j = s.ctx.locals.size then false else s.flow.get j := by
  simp only [varSt, Flow.get_setOrig, Flow.get_set]

theorem varSt_locExt : LocExt s (varSt s id) := LocExt.push rfl

theorem varSt_ofix : OFix s (varSt s id) :=
  ⟨by simp [varSt], fun j hj => by
    show ((s.flow.set _ false).setOrig _ []).orig j = _
    rw [Flow.orig_setOrig, ite_eq_right (by omega)]; rfl⟩

/-- `shapeOf` leaves the state as it is, or `varSt`. -/
theorem shapeSt_cases (p : Program) (s : St) (id : Nat) :
    (shapeSt p s id).2 = s ∨ (shapeSt p s id).2 = varSt s id := by
  unfold shapeSt
  split
  · split
    · exact .inl rfl
    · exact .inr rfl
  · exact .inl rfl

theorem shapeSt_ctl (hw : WInv p s) : Ctl p s (shapeSt p s id).2 := by
  rcases shapeSt_cases p s id with h | h <;> rw [h]
  · exact Ctl.refl p _
  · exact ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, varSt_locExt,
      fun j hj => by rw [varSt_get, ite_eq_right (by have := hw.pendSz j hj; omega)],
      AbExt.of_eq rfl, rfl, rfl,
      fun fr j _ hj _ h => OrigOn.of_eq (by rw [varSt_ofix.2 j hj]; exact h) rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The frame invariant across `shapeOf`; its fresh variant node is a `.variant` local (`varK`). -/
theorem shapeSt_winv (hw : WInv p s) : WInv p (shapeSt p s id).2 := by
  rcases shapeSt_cases p s id with h | h <;> rw [h]
  · exact hw
  have hsz : (varSt s id).ctx.locals.size = s.ctx.locals.size + 1 := by simp [varSt]
  have hlv : ∀ j, j < s.ctx.locals.size → lvlOf (varSt s id) j = lvlOf s j := fun j hj => by
    unfold lvlOf varSt; rw [call_getD_push, ite_eq_right (by omega)]
  have hL : LocExt s (varSt s id) := varSt_locExt
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, ?_, ?_, hw.pendFresh, hw.pendNG, ?_, ?_, ?_,
    ?_, ?_, hw.guardLe, fun u F hF => by have := hw.abSz u F hF; rw [hsz]; omega, hw.outer,
    hw.capsLe.of_ctx rfl rfl, ?_, fun ws h x j hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x j hm
      exact ⟨by rw [hsz]; omega, h2, h3, h4⟩, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, ?_, ?_,
      genU_ext hw.genU hL (fun _ _ hm => hm)
        (fun j hj h => by rw [varSt_get, ite_eq_right (by omega)]; exact h)
        (fun _ _ h => h) (kind_push_ne rfl nofun)⟩,
    hw.stack.lex rfl rfl rfl rfl (Int.le_refl _) hL rfl rfl⟩
  · intro j hj; rw [hlv j (hw.pendSz j hj)]; exact hw.pendLe j hj
  · intro j hj; rw [hsz]; have := hw.pendSz j hj; omega
  · intro u F hF j hj hl
    rw [hlv j (hw.pendSz j hj)] at hl
    rw [varSt_get, ite_eq_right (by have := hw.pendSz j hj; omega)]
    exact hw.abPend u F hF j hj hl
  · intro g hg j hj; rw [hsz]; have := hw.guardIds g hg j hj; omega
  · rw [hsz]
    exact setAt_size_le _ _ _ _ _ (by have := hw.flowSz; simp at this ⊢; omega) (by omega)
  · intro j hj; rw [hsz]; have := hw.bindSz j hj; omega
  · intro j hj; rw [hlv j (hw.bindSz j hj)]; exact hw.bindLe j hj
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by rw [hsz]; omega, h2, h3, h4.of_ctx hL.size (fun _ hn => hL.getD hn)
      rfl rfl rfl (fun t ht => .inl ht) rfl⟩
  · intro q hq
    have k := hw.loanK q hq
    rw [hL.getD (lt_of_kind_loan k)]; exact k
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hlt⟩ := hw.varK q hq
      exact ⟨by rw [hL.getD hlt]; exact k, by rw [hsz]; omega⟩
    · rw [List.mem_singleton] at hq; subst hq
      refine ⟨?_, by rw [hsz]; omega⟩
      show ((s.ctx.locals.push _).getD s.ctx.locals.size default).kind = _
      rw [call_getD_push, ite_eq_left rfl]

theorem shapeSt_keep (hw : WInv p s) (N : List String) : Keep N s (shapeSt p s id).2 := by
  rcases shapeSt_cases p s id with h | h <;> rw [h]
  · exact Keep.refl N s
  · exact ⟨fun j hj _ ho => by
        rw [varSt_get, ite_eq_right (by have := hw.bindSz j hj; omega)]; exact ho,
      fun _ _ hF hn => by simp_all [varSt],
      fun _ _ _ hF hF' _ _ _ _ _ _ hFi => by
        change s.aborted.lookup _ = _ at hF'; rw [hF] at hF'; cases hF'; exact hFi⟩

theorem shapeSt_stk (hw : WInv p s) : StaleK s (shapeSt p s id).2 := by
  rcases shapeSt_cases p s id with h | h <;> rw [h]
  · exact StaleK.refl _
  · intro f j hf hj hs
    have hfs : f < s.ctx.locals.size := (hw.frame f hf).1
    exact ⟨((hs.1.set (j := s.ctx.locals.size) (b := false) (by omega)).setOrig (by omega)), hs.2⟩

theorem shapeSt_frLive (hw : WInv p s) : FrLive s → FrLive (shapeSt p s id).2 := by
  rcases shapeSt_cases p s id with h | h <;> rw [h]
  · exact fun h => h
  · exact FrLive.of_eq rfl (fun fr hfr => by
      rw [varSt_get, ite_eq_right (by have := (hw.frame fr hfr).1; omega)]) rfl

/-- `Corr` across `shapeOf`: the locals only grow, ownership and existing origins are kept. -/
theorem shapeSt_corr {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size)
    (h : Corr p s s.flow G cm bs Γ mk) :
    Corr p (shapeSt p s id).2 (shapeSt p s id).2.flow G cm bs Γ mk := by
  rcases shapeSt_cases p s id with e | e <;> rw [e]
  · exact h
  · exact Corr.push_ext h varSt_locExt rfl rfl (fun j y hj hy => by rw [varSt_ofix.2 j hj]; exact hy)
      (fun j hj => by rw [varSt_get, ite_eq_right (by omega)]) hbs

/-- The variant node `shapeOf` returns is a `.variant` local, given every recorded one is. -/
theorem shapeSt_nodes {v : Nat}
    (hk : ∀ q ∈ s.ctx.variants, (s.ctx.locals.getD q.2 default).kind = .variant ∧
      q.2 < s.ctx.locals.size)
    (hv : v ∈ (shapeSt p s id).1) :
    v < (shapeSt p s id).2.ctx.locals.size ∧
      ((shapeSt p s id).2.ctx.locals.getD v default).kind = .variant := by
  unfold shapeSt at hv ⊢
  split at hv
  · rename_i hs
    rw [ite_eq_left hs]
    split at hv
    · rename_i w hl
      simp only [List.mem_singleton] at hv; subst hv
      have hm := unit_mem_of_lookup hl
      exact ⟨(hk _ hm).2, (hk _ hm).1⟩
    · rename_i hl
      simp only [List.mem_singleton] at hv; subst hv
      refine ⟨by simp [varSt], ?_⟩
      show ((s.ctx.locals.push _).getD s.ctx.locals.size default).kind = _
      rw [call_getD_push, ite_eq_left rfl]
  · simp at hv

end

end KW.Refine
