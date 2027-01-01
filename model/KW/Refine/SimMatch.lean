/-
`match x { pats => bodies }` by value: weir's `chkMatch` checks the scrutinee, then each arm from
the flow after it, its binders declared in one scope (`matchBinders`), as `let`s are, and ended
with its body, and joins the arms' flows and types; `check₂` checks each arm in the scrutinee's
outcome (`W2.armOuts`) and joins them (`W2.joinArms`). Its simulation, frame and site cases.
-/
module

public import KW.Refine.SimSeqOps
public import KW.Refine.SimSeqIf
public import KW.Refine.Units
public import KW.Refine.FrBase

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

/-- `joinArms` is a left fold: appending an arm extends the accumulated join by one `joinOut`. -/
theorem joinArms_snoc {p : Program} : ∀ (os : List W2.Out) (o o' : W2.Out),
    W2.joinArms p o (os ++ [o']) = (W2.joinArms p o os).bind fun j => W2.joinOut p j o'
  | [], o, o' => by
    cases hj : W2.joinOut p o o' <;> simp [W2.joinArms, hj]
  | o1 :: os, o, o' => by
    cases hj : W2.joinOut p o o1 with
    | none => simp [W2.joinArms, hj]
    | some j => simp [W2.joinArms, hj, joinArms_snoc (p := p) os j o']

/-- The flow after `endScope` ends the entries `ys` in order: each local is marked not owned. -/
def endStep (f : Check.Flow) (e : String × Check.Binding) : Check.Flow :=
  match e.2 with
  | .loc id => f.set id false
  | .cap _ => f

def endFlow (f : Check.Flow) (ys : List (String × Check.Binding)) : Check.Flow :=
  ys.foldl endStep f

theorem endFlow_snoc (f : Check.Flow) (ys : List (String × Check.Binding))
    (a : String × Check.Binding) : endFlow f (ys ++ [a]) = endStep (endFlow f ys) a := by
  unfold endFlow; rw [List.foldl_append]; rfl

/-- `s` with its scopes replaced: `binds` is the only relation that reads the scopes. -/
def withScopes (s : St) (sc : List (List (String × KW.Check.Binding))) : St :=
  { s with ctx := { s.ctx with scopes := sc } }

theorem nameLv_withScopes {s : St} {sc : List (List (String × KW.Check.Binding))} {n : String}
    {t : Int} (hb : binds (withScopes s sc).ctx = binds s.ctx)
    (h : NameLv (withScopes s sc) n t) : NameLv s n t := by
  unfold NameLv at h ⊢
  rw [hb] at h
  exact h

theorem escLv_ws {s : St} {sc : List (List (String × KW.Check.Binding))} {n : String}
    {O : List String} {t : Int} {fs : Check.Fact} (hb : binds (withScopes s sc).ctx = binds s.ctx) :
    EscLv (withScopes s sc) n O t fs ↔ EscLv s n O t fs := by
  unfold EscLv
  rw [hb]

theorem aLv_ws {s : St} {sc : List (List (String × KW.Check.Binding))} {n : String}
    {O : List String} {t : Int} (hb : binds (withScopes s sc).ctx = binds s.ctx) :
    ALv (withScopes s sc) n O t ↔ ALv s n O t :=
  ALv.of_eq hb rfl

theorem winv_withScopes {p : Program} {s : St} {sc : List (List (String × KW.Check.Binding))}
    (hb : binds (withScopes s sc).ctx = binds s.ctx) (hw : WInv p s)
    (hst : GStack p (withScopes s sc)) : WInv p (withScopes s sc) where
  prog := hw.prog
  mute := hw.mute
  abKeys := hw.abKeys
  withsLt := hw.withsLt
  pendLe := hw.pendLe
  pendSz := hw.pendSz
  pendFresh := fun id h hin => hw.pendFresh id h (by rw [hb] at hin; exact hin)
  pendNG := hw.pendNG
  abPend := hw.abPend
  guardIds := hw.guardIds
  flowSz := hw.flowSz
  bindSz := fun id hid => hw.bindSz id (by rw [hb] at hid; exact hid)
  bindLe := fun id hid => hw.bindLe id (by rw [hb] at hid; exact hid)
  guardLe := hw.guardLe
  abSz := hw.abSz
  outer := hw.outer
  capsLe := by
    intro x ci h
    rw [hb] at h
    exact hw.capsLe x ci h
  frame := fun f hf => by
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    exact ⟨h1, by rw [hb]; exact h2, h3, h4⟩
  selfIds := fun ws h x id hm => by
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws h x id hm
    exact ⟨h1, by rw [hb]; exact h2, h3, h4⟩
  ownW := hw.ownW
  mutFree := MutFree.of_ctx hw.mutFree
  kb := hw.kb
  loanK := hw.loanK
  varK := hw.varK
  genU := fun j hj hk => let ⟨k1, k2, k3⟩ := hw.genU j hj hk; ⟨by rw [hb]; exact k1, k2, k3⟩
  stack := hst

theorem inv_withScopes {p : Program} {C : W2.Cert} {s : St}
    {sc : List (List (String × KW.Check.Binding))} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (hb : binds (withScopes s sc).ctx = binds s.ctx) (hi : Inv p C s Γ cm mk)
    (hst : GStack p (withScopes s sc)) : Inv p C (withScopes s sc) Γ cm mk where
  prog := hi.prog
  mute := hi.mute
  corr := by
    rw [hb]
    exact CorrN.X_mono (X := DeadH p s s.flow) (fun _ hd => hd.of_locals fun _ hj => ⟨hj, rfl⟩)
      (corr_ctx (s := s) (s' := withScopes s sc) rfl rfl rfl hi.corr)
  live := hi.live
  lvl := hi.lvl
  noself := by rw [hb]; exact hi.noself
  nodup := by rw [hb]; exact hi.nodup
  pendK := hi.pendK
  self := hi.self
  selfF := hi.selfF
  clFr := clFr_mono hi.clFr rfl rfl fun _ _ id hid => .inl (by rw [hb] at hid; exact hid)
  known := hi.known
  winv := winv_withScopes hb hi.winv hst
  frag := hi.frag
  decl := hi.decl
  cont := hi.cont
  cert := hi.cert
  kinds := hi.kinds
  selfOut := hi.selfOut
  guardLv := fun g hg id hid hin => hi.guardLv g hg id hid (by rw [hb] at hin; exact hin)
  effs := hi.effs
  capLow := fun c t hn ht id hid =>
    hi.capLow c t (nameLv_withScopes hb hn) ht id (by rw [hb] at hid; exact hid)
  capLv := fun c t hn ht => hi.capLv c t (nameLv_withScopes hb hn) ht
  escLow := fun c O t fs hn ht id hid =>
    hi.escLow c O t fs ((escLv_ws hb).1 hn) ht id (by rw [hb] at hid; exact hid)
  escLv := fun c O t fs hn ht => hi.escLv c O t fs ((escLv_ws hb).1 hn) ht
  outLow := ⟨hi.outLow.1, fun id hid => hi.outLow.2 id (by rw [hb] at hid; exact hid)⟩
  hnames := hi.hnames
  answers := hi.answers
  syn := hi.syn
  ops := hi.ops
  capsU := hi.capsU
  withLow := hi.withLow.of_eq hb rfl fun _ _ => rfl
  noHeld := hi.noHeld
  frLive := hi.frLive

theorem binds_of_scopes {c c' : Check.Ctx} (h : c.scopes = c'.scopes) : binds c = binds c' := by
  unfold binds
  rw [h]

theorem binds_withScopes_eq (s s' : St) (sc : List (List (String × KW.Check.Binding))) :
    binds (withScopes s sc).ctx = binds (withScopes s' sc).ctx := rfl

theorem nameLv_ws {s : St} {sc : List (List (String × KW.Check.Binding))} {n : String}
    {t : Int} (hb : binds (withScopes s sc).ctx = binds s.ctx) :
    NameLv (withScopes s sc) n t ↔ NameLv s n t := by
  unfold NameLv
  rw [hb]
  exact Iff.rfl

theorem post_withScopes {p : Program} {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {o : W2.Out} {i : Check.Info} (sc : List (List (String × KW.Check.Binding)))
    (hP : Post p C s Γ cm mk o i s') (hb : binds (withScopes s sc).ctx = binds s.ctx)
    (hst : GStack p (withScopes s' sc))
    (hT : ∀ g ∈ (withScopes s sc).ctx.guards, ∀ s0 s1 Γ0 cm0 mk0 H,
      GInst p C g (withScopes s sc) Γ mk s0 s1 Γ0 cm0 mk0 H → GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) :
    Post p C (withScopes s sc) Γ cm mk o i (withScopes s' sc) := by
  have hb' : binds (withScopes s' sc).ctx = binds s'.ctx := by
    rw [binds_withScopes_eq s' s sc, hb]
    exact binds_of_scopes hP.ctl.scopes.symm
  have hctl : Ctl p (withScopes s sc) (withScopes s' sc) :=
    ⟨⟨hP.ctl.keeps.diags, hP.ctl.keeps.uid, hP.ctl.keeps.mute, hP.ctl.keeps.prog,
      hP.ctl.keeps.known, hP.ctl.keeps.diverging, hP.ctl.keeps.reached⟩, rfl, hP.ctl.level,
      hP.ctl.withs, hP.ctl.guards, hP.ctl.pending, hP.ctl.clause, ⟨hP.ctl.locals.size, hP.ctl.locals.same⟩, hP.ctl.pend,
      hP.ctl.ab, hP.ctl.frame, hP.ctl.resumeTy, fun fr id hf hid hu ho =>
        hP.ctl.forig fr id hf hid (by unfold Unbound at hu ⊢; rw [← hb]; exact hu) ho, hP.ctl.hdr⟩
  refine ⟨hctl, winv_withScopes hb' hP.winv hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ho
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP.ok ho
    refine ⟨?_, h2, h3, h4, ?_⟩
    · rw [hb]
      exact CorrN.X_mono (X := fun i => Ex [] s' s'.flow i ∨ DeadH p s' s'.flow i)
        (fun _ hd => hd.imp (fun e => by simp [Ex] at e) fun d => d.of_locals fun _ hj => ⟨hj, rfl⟩)
        (corr_ctx (s := s') (s' := withScopes s' sc) rfl rfl rfl h1)
    · rw [hb]
      exact h5.of_ctx rfl rfl
  · intro r hr
    obtain ⟨t, ht, hi⟩ := hP.eff r hr
    exact ⟨t, (nameLv_ws hb).2 ht, hi⟩
  · intro r hr t hn ht hG
    obtain ⟨F, hF, hd, hc⟩ := hP.ab r hr t ((aLv_ws hb).1 hn) ht hG
    refine ⟨F, hF, hd, ?_⟩
    rw [hb]
    exact RecRel.of_ctx (s := s') (s' := withScopes s' sc) rfl rfl rfl hc
  · intro r hr t hn id hid hlt hget
    exact hP.pend r hr t ((aLv_ws hb).1 hn) id hid hlt hget
  · intro r hr t hn
    exact (hP.crossOk r hr t ((aLv_ws hb).1 hn)).back (s2 := s) rfl hT
  · intro r hr h
    exact hP.selfOk r hr h
  · intro r hr ci h sg hsg
    rw [hb] at h
    exact hP.cause r hr ci h sg hsg
  · intro r hr t fs hn
    exact hP.escEff r hr t fs ((escLv_ws hb).1 hn)
  · intro r hr hns t hn id hid
    rw [hb] at hid
    exact hP.afT r hr hns t ((aLv_ws hb).1 hn) id hid
  · intro r hr t hn ht
    exact (CrossAb.ext (a := s') (b := withScopes s' sc) (AbExt.of_eq rfl) ⟨Nat.le_refl _, fun _ _ h => h⟩
      rfl rfl (hP.abX r hr t ((aLv_ws hb).1 hn) ht)).back (s2 := s) rfl hT

/-! ## The pieces of the arm loop, as quiet specs -/

section pieces

theorem qs_matchScrut {chk : Expr → Check.M Check.Info} {x : Expr} {s : St}
    {P : CTy × Check.Eff × List Nat × Check.Owner × Bool → St → Prop}
    (hum : Check.usesMut s.prog = false) (hfr : Fr (chk x))
    (h : QS (chk x) s fun si s' => P (si.ty, si.eff, si.origins, si.owner, false) s') :
    QS (Check.matchScrut chk none x) s P := by
  unfold Check.matchScrut
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
  refine qs_bind' hfr (fun _ => by fr_tac) (qs_mono h fun si s' hp _ hk => ?_)
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.noteScrut_free (hk.prog ▸ hum), pure_bind]
  exact qs_pure hp

/-- The variant an arm names: of the scrutinee's enum, else of any enum. -/
def armVd (p : Program) (en? : Option EnumDecl) (pat : Pat) : Option VariantDecl :=
  match en? with
  | some en => en.variants.find? fun (v : VariantDecl) => v.name == pat.variant
  | none => (Check.variantDecl p pat.variant).map fun (x : EnumDecl × VariantDecl) => x.2

set_option maxHeartbeats 2000000 in
theorem qs_matchArmPat {sty : CTy} {en? : Option EnumDecl} {nu : Bool} {pat : Pat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchArmPat sty en? none nu pat) s fun vd? s' => s' = s ∧
      vd? = armVd s.prog en? pat ∧ ((en?.isSome = true ∨ sty = .never) → vd?.isSome = true) ∧
      ∀ vd, vd? = some vd → pat.binders.length = vd.payload.length := by
  unfold Check.matchArmPat
  qs_bindc; apply qs_prog; intro _ _
  rcases en? with _ | en
  · simp only [armVd, Option.isSome_none, Option.isNone_none, Bool.false_and, Bool.false_eq_true,
      ite_false, ite_true, Bool.false_or, false_or]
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
        refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
        refine qs_pure ⟨rfl, rfl, fun _ => rfl, fun v h => ?_⟩
        cases h
        simpa using ha
  · simp only [armVd, Option.isSome_some, Option.isNone_none, 
      ite_true, Bool.true_or, true_or, forall_const]
    cases hv : List.find? (fun (v : VariantDecl) => v.name == pat.variant) en.variants with
    | none =>
      simp only [Option.isNone_none, Bool.and_true, ite_true]
      exact qs_err_bind hm (fun _ => by fr_tac)
    | some vd =>
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false]
      split
      · exact qs_err_bind hm (fun _ => by fr_tac)
      · rename_i ha
        refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
        refine qs_pure ⟨rfl, rfl, rfl, fun v h => ?_⟩
        cases h
        simpa using ha

theorem qs_coverLoops {l : Nat} {pats : List Pat} {en? : Option EnumDecl} {s : St}
    (hm : s.mute = 0) :
    QS (do
      let mut seen : List String := []
      for pat in pats do
        if seen.contains pat.variant then Check.err "W-Match" pat.line
        seen := seen ++ [pat.variant]
      if let some en := en? then
        for vd in en.variants do
          if !seen.contains vd.name then Check.err "W-Match" l
      return en? : Check.M (Option EnumDecl)) s fun r s' =>
      r = en? ∧ s' = s ∧ (pats.map (·.variant)).Nodup ∧
      ∀ en, en? = some en → ∀ v ∈ en.variants, ∃ pat ∈ pats, pat.variant = v.name := by
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn pats (fun done seen st => seen = done.map (·.variant) ∧
      (done.map (·.variant)).Nodup ∧ st = s) (fun _ _ => by fr_tac) ?_ pats [] rfl [] s
      ⟨rfl, List.nodup_nil, rfl⟩) fun seen s1 ⟨hseen, hnd, hs1⟩ _ _ => ?_)
  · intro done a rest b st _ ⟨hb, hnd, hst⟩
    subst hb; subst st
    dsimp only
    split
    · exact qs_err_bind hm (fun _ => by fr_tac)
    · rename_i hc
      refine qs_pure ⟨_, rfl, by simp, ?_, rfl⟩
      rw [List.map_append, List.nodup_append]
      refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; rintro rfl
      exact hc (by simpa using ha)
  · subst hseen; subst s1
    cases en? with
    | none => exact qs_pure ⟨rfl, rfl, hnd, fun _ h => nomatch h⟩
    | some en =>
      dsimp only
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (unit_qs_forIn en.variants (fun done _ st => st = s ∧
          ∀ v ∈ done, (pats.map (·.variant)).contains v.name = true) (fun _ _ => by fr_tac) ?_
          en.variants [] rfl PUnit.unit s ⟨rfl, fun _ h => nomatch h⟩) fun _ s2 ⟨hs2, hall⟩ _ _ => ?_)
      · intro done a rest b st _ ⟨hst, hv⟩
        subst st
        split
        · exact qs_err_bind hm (fun _ => by fr_tac)
        · rename_i hc
          refine qs_pure ⟨_, rfl, rfl, fun v hv' => ?_⟩
          rcases List.mem_append.mp hv' with hv' | hv'
          · exact hv v hv'
          · simp only [List.mem_singleton] at hv'; subst hv'; simpa using hc
      · subst s2
        refine qs_pure ⟨rfl, rfl, hnd, fun e he v hv => ?_⟩
        cases he
        have := hall v hv
        simp only [List.contains_iff_mem, List.mem_map] at this
        exact this

theorem qs_matchCover {l : Nat} {x : Expr} {sty : CTy} {pats : List Pat} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchCover l x sty pats) s fun en? s' =>
      s' = (if (sty == .never) = true then seqDead s else s) ∧ (pats.map (·.variant)).Nodup ∧
      ((sty == .never) = true → en? = none) ∧
      (∀ n, sty = .enum n → ∃ en, Check.enumDecl s.prog n = some en ∧ en? = some en ∧
        ∀ v ∈ en.variants, ∃ pat ∈ pats, pat.variant = v.name) ∧
      ((sty == .never) = false → (sty == .err) = false → ∃ n, sty = .enum n) := by
  unfold Check.matchCover
  qs_bindc; apply qs_prog; intro _ _
  dsimp only
  split
  · rename_i hn
    qs_bindc; refine qs_noop (noop_pathDiesOwed _ _) ?_; intro _ _
    qs_bindc; apply qs_modifyFlow; intro _ _
    cases sty <;> simp at hn
    simp (config := { decide := true }) only [Option.isNone_none, Bool.true_and, 
      ite_false]
    exact qs_mono (qs_coverLoops (l := l) (pats := pats) (en? := none) hm)
      fun r s' ⟨h1, h2, h3, _⟩ => by
        subst r s'
        exact ⟨rfl, h3, fun _ => rfl, (fun _ h => by cases h), fun h => False.elim h⟩
  · rename_i hn
    cases sty
    case enum e =>
      cases he : Check.enumDecl s.prog e with
      | none =>
        simp (config := { decide := true }) only [he, Option.isNone_none, Bool.true_and]
        exact qs_err_bind hm (fun _ => by fr_tac)
      | some en =>
        simp (config := { decide := true }) only [he, Option.isNone_some, Bool.false_and,
          Bool.false_eq_true, ite_false]
        exact qs_mono (qs_coverLoops (l := l) (pats := pats) (en? := some en) hm)
          fun r s' ⟨h1, h2, h3, h4⟩ => by
            subst r s'
            exact ⟨by simp, h3, fun h => by simp at h, fun n hn => by
              cases hn; exact ⟨en, he, rfl, h4 en rfl⟩, fun _ _ => ⟨e, rfl⟩⟩
    case err =>
      simp (config := { decide := true }) only [Option.isNone_none, Bool.true_and,
        ite_false]
      exact qs_mono (qs_coverLoops (l := l) (pats := pats) (en? := none) hm)
        fun r s' ⟨h1, h2, h3, _⟩ => by
          subst r s'
          exact ⟨by simp, h3, fun _ => rfl, (fun _ h => by cases h), fun _ h => False.elim h⟩
    all_goals first
      | (simp at hn; done)
      | (simp (config := { decide := true }) only [Option.isNone_none, Bool.true_and,
          ite_true]
         exact qs_err_bind hm (fun _ => by fr_tac))

/-! ### Binders: `matchBinders` declares them as `let`s do, in one scope -/

/-- A declaration of `matchBinders`: name, type, line, origins. -/
abbrev MDecl := String × CTy × Nat × List Nat

/-- The type `matchBinders` gives a by-value binder at payload index `j`. -/
def mbTy (vd? : Option VariantDecl) (j : Nat) : CTy :=
  ((vd?.bind (·.payload[j]?)).map CTy.of).getD .err

/-- The binders `matchBinders` declares from payload index `j`: those not `_`. -/
def mbDecls (p : Program) (vd? : Option VariantDecl) (sOs : List Nat) :
    Nat → List (String × Nat) → List MDecl
  | _, [] => []
  | j, (b, bl) :: bs =>
    (if b != "_" then
      [(b, mbTy vd? j, bl, if Check.carriesBorrow p (mbTy vd? j) then sOs else [])] else []) ++
    mbDecls p vd? sOs (j + 1) bs

/-- The state after the declarations `ds`, each a `let`'s (`seqDecl`). -/
def declsSt (o : Check.Owner) (ds : List MDecl) (s : St) : St :=
  ds.foldl (fun s d => seqDecl s d.1 d.2.1 d.2.2.1 d.2.2.2 o) s

/-- The scope entries of the declarations `ds` from local `n` on. -/
def declsPs : Nat → List MDecl → List (String × Binding)
  | _, [] => []
  | n, d :: ds => (d.1, .loc n) :: declsPs (n + 1) ds

theorem mbDecls_snoc (p : Program) (vd? : Option VariantDecl) (sOs : List Nat) (b : String)
    (bl : Nat) : ∀ (j : Nat) (bs : List (String × Nat)),
    mbDecls p vd? sOs j (bs ++ [(b, bl)]) = mbDecls p vd? sOs j bs ++
      (if b != "_" then [(b, mbTy vd? (j + bs.length), bl,
        if Check.carriesBorrow p (mbTy vd? (j + bs.length)) then sOs else [])] else [])
  | j, [] => by simp [mbDecls]
  | j, (c, cl) :: bs => by
    simp only [List.cons_append, mbDecls, mbDecls_snoc p vd? sOs b bl (j + 1) bs, List.append_assoc,
      List.length_cons]
    rw [show j + 1 + bs.length = j + (bs.length + 1) by omega]

theorem declsSt_snoc (o : Check.Owner) (ds : List MDecl) (d : MDecl) (s : St) :
    declsSt o (ds ++ [d]) s = seqDecl (declsSt o ds s) d.1 d.2.1 d.2.2.1 d.2.2.2 o := by
  simp [declsSt, List.foldl_append]

theorem declsSt_size (o : Check.Owner) : ∀ (ds : List MDecl) (s : St),
    (declsSt o ds s).ctx.locals.size = s.ctx.locals.size + ds.length
  | [], s => rfl
  | d :: ds, s => by
    show (declsSt o ds (seqDecl s d.1 d.2.1 d.2.2.1 d.2.2.2 o)).ctx.locals.size = _
    rw [declsSt_size o ds]; simp [seqDecl]; omega

theorem declsSt_keep (o : Check.Owner) : ∀ (ds : List MDecl) (s : St),
    (declsSt o ds s).mute = s.mute ∧ (declsSt o ds s).prog = s.prog
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, s => declsSt_keep o ds (seqDecl s d.1 d.2.1 d.2.2.1 d.2.2.2 o)

theorem declsPs_snoc : ∀ (n : Nat) (ds : List MDecl) (d : MDecl),
    declsPs n (ds ++ [d]) = declsPs n ds ++ [(d.1, .loc (n + ds.length))]
  | n, [], d => by simp [declsPs]
  | n, e :: ds, d => by
    simp only [List.cons_append, declsPs, declsPs_snoc (n + 1) ds d, List.length_cons]
    rw [show n + 1 + ds.length = n + (ds.length + 1) by omega]

theorem withScopes_seqDecl (X : St) (ps : List (String × Binding))
    (S : List (List (String × Binding))) (b : String) (t : CTy) (bl : Nat) (os : List Nat)
    (o : Check.Owner) :
    (let s1 := unitDecl (withScopes X (ps :: S)) b t bl ps S
     { s1 with flow := ((s1.flow.recordStores X.ctx.locals.size os bl true).setOrig
        X.ctx.locals.size os).setOwner X.ctx.locals.size o }) =
      withScopes (seqDecl X b t bl os o) ((ps ++ [(b, .loc X.ctx.locals.size)]) :: S) := rfl

set_option maxHeartbeats 4000000 in
theorem qs_matchBinders {vd? : Option VariantDecl} {sOs : List Nat} {o : Check.Owner}
    {binders : List (String × Nat)} {s : St} (hm : s.mute = 0)
    (hum : Check.usesMut s.prog = false) :
    QS (Check.matchBinders none vd? sOs o binders) s fun ids s' =>
      s' = withScopes (declsSt o (mbDecls s.prog vd? sOs 0 binders) s)
        (declsPs s.ctx.locals.size (mbDecls s.prog vd? sOs 0 binders) :: s.ctx.scopes) ∧
      ids = locIds (declsPs s.ctx.locals.size (mbDecls s.prog vd? sOs 0 binders)) ∧
      ((mbDecls s.prog vd? sOs 0 binders).map (·.1)).Nodup := by
  unfold Check.matchBinders
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_pushScope; intro _ _
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn binders (fun done (r : List Nat × List String × Nat) st =>
      st = withScopes (declsSt o (mbDecls s.prog vd? sOs 0 done) s)
        (declsPs s.ctx.locals.size (mbDecls s.prog vd? sOs 0 done) :: s.ctx.scopes) ∧
      r.1 = locIds (declsPs s.ctx.locals.size (mbDecls s.prog vd? sOs 0 done)) ∧
      r.2.1 = (mbDecls s.prog vd? sOs 0 done).map (·.1) ∧ r.2.1.Nodup ∧ r.2.2 = done.length)
      (fun _ _ => by fr_tac) ?_ binders [] rfl ([], [], 0) _ ⟨rfl, rfl, rfl, List.nodup_nil, rfl⟩)
      fun r st ⟨h1, h2, h3, h4, _⟩ _ _ => by
        simp only [Option.isNone_none, ↓reduceIte, Check.noteParts_free hum, pure_bind]
        exact qs_pure ⟨h1, h2, h3 ▸ h4⟩)
  intro done a rest r st _ ⟨hst, hids, hnames, hnd, hj⟩
  obtain ⟨ids, names, j⟩ := r
  obtain ⟨b, bl⟩ := a
  dsimp only at hids hnames hj ⊢
  subst hst hids hnames hj
  have hd := mbDecls_snoc s.prog vd? sOs b bl 0 done
  simp only [Nat.zero_add] at hd
  have hmX : (withScopes (declsSt o (mbDecls s.prog vd? sOs 0 done) s)
      (declsPs s.ctx.locals.size (mbDecls s.prog vd? sOs 0 done) :: s.ctx.scopes)).mute = 0 :=
    (declsSt_keep o _ s).1.trans hm
  split
  · rename_i hb
    have hd' : mbDecls s.prog vd? sOs 0 (done ++ [(b, bl)]) = mbDecls s.prog vd? sOs 0 done ++
        [(b, mbTy vd? done.length, bl,
          if Check.carriesBorrow s.prog (mbTy vd? done.length) then sOs else [])] := by
      rw [hd, ite_eq_left hb]
    split
    · exact qs_err_bind hmX (fun _ => by fr_tac)
    · rename_i hc
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_declare rfl fun _ _ => ?_)
      simp only [show ((none : Option Bool) == some true) = false from rfl, Bool.false_eq_true,
        ite_false]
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
    have hd' : mbDecls s.prog vd? sOs 0 (done ++ [(b, bl)]) = mbDecls s.prog vd? sOs 0 done := by
      rw [hd, ite_eq_right hb, List.append_nil]
    exact qs_pure ⟨_, rfl, by rw [hd'], by rw [hd'], by rw [hd'], hnd, by simp⟩

/-! ### The end of an arm's scope -/

theorem endFlow_dead : ∀ (f : Flow) (ys : List (String × Binding)), (endFlow f ys).dead = f.dead
  | _, [] => rfl
  | f, (x, b) :: ys => by
    show (endFlow (endStep f (x, b)) ys).dead = _
    rw [endFlow_dead]; cases b <;> rfl

theorem endFlow_get (id : Nat) : ∀ (f : Flow) (ys : List (String × Binding)), id ∉ locIds ys →
    (endFlow f ys).get id = f.get id
  | _, [], _ => rfl
  | f, (x, b) :: ys, h => by
    show (endFlow (endStep f (x, b)) ys).get id = _
    cases b with
    | loc j =>
      simp only [locIds, List.mem_cons, not_or] at h
      rw [endFlow_get id _ ys h.2]
      show (f.set j false).get id = _
      rw [Flow.get_set, ite_eq_right h.1]
    | cap _ =>
      simp only [locIds] at h
      exact endFlow_get id _ ys h

set_option maxHeartbeats 4000000 in
/-- The flat `endScope` of a scope `sc :: rest`, with what its quiet run says of the locals it
ends: on a live path, one still owned needs no destruction. -/
theorem qs_endScope_md {s : St} {sc : List (String × Binding)}
    {rest : List (List (String × Binding))} (hm : s.mute = 0)
    (hsc : s.ctx.scopes = sc :: rest) (hnd : (locIds sc).Nodup) :
    QS Check.endScope s fun _ s' =>
      s' = { s with ctx := { s.ctx with scopes := rest }, flow := endFlow s.flow sc.reverse } ∧
      (s.flow.dead = false → ∀ id ∈ locIds sc, s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) := by
  have hnd' : (locIds sc.reverse).Nodup := by
    rw [unit_locIds_reverse]; exact List.pairwise_reverse.mpr (hnd.imp fun h e => h e.symm)
  unfold Check.endScope
  refine qs_bind' fr_popScope (fun _ => by fr_tac)
    (qs_mono (seq_qs_popScope hsc) fun r s1 h _ _ => ?_)
  obtain ⟨hr, hs1⟩ := h
  subst r
  subst hs1
  qs_bindc; apply qs_prog; intro _ _
  refine qs_mono (unit_qs_forIn sc.reverse
    (fun done _ st => st = { s with ctx := { s.ctx with scopes := rest }, flow := endFlow s.flow done } ∧
      (s.flow.dead = false → ∀ id ∈ locIds done, s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false))
    (fun _ _ => by fr_tac) ?_ sc.reverse [] rfl () _ ⟨rfl, fun _ _ h => nomatch h⟩)
    fun _ _ h => ⟨h.1, fun hd id hid => h.2 hd id (by rw [unit_locIds_reverse]; exact List.mem_reverse.mpr hid)⟩
  intro done a rest' _ st hL ⟨hst, hmd⟩
  obtain ⟨x, b⟩ := a
  dsimp only
  subst hst
  cases b with
  | cap ci =>
    refine qs_pure ⟨(), rfl, ?_, ?_⟩
    · rw [endFlow_snoc]; rfl
    · intro hd id hid; rw [seq_locIds_append] at hid; simp only [locIds, List.append_nil] at hid
      exact hmd hd id hid
  | loc id =>
    have hnot : id ∉ locIds done := by
      rw [← hL, seq_locIds_append] at hnd'
      simp only [locIds] at hnd'
      exact fun h => (List.nodup_append.mp hnd').2.2 id h id List.mem_cons_self rfl
    have hget : (endFlow s.flow done).get id = s.flow.get id := endFlow_get _ _ _ hnot
    have hdead : (endFlow s.flow done).dead = s.flow.dead := endFlow_dead _ _
    have hext : (s.flow.dead = false → s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) →
        s.flow.dead = false → ∀ j ∈ locIds (done ++ [(x, .loc id)]), s.flow.get j = true →
          Check.mustDestroy s.prog (s.ctx.locals.getD j default).ty = false := by
      intro hm1 hd j hj
      rw [seq_locIds_append] at hj
      simp only [locIds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with hj | rfl
      · exact hmd hd j hj
      · exact hm1 hd
    qs_tac
    all_goals refine ⟨(), trivial, by rw [endFlow_snoc]; rfl, fun hd => hext ?_ hd⟩
    all_goals intro hd ho
    all_goals first
      | (exfalso; simp_all; done)
      | exact Bool.eq_false_iff.mpr ‹_›

/-- `matchArmEnd`, quiet, with its R-Escape checks (S1b): the value borrows no binder, and no
local in scope but a binder holds one. With no `&mut` parameter in force (`muts`), no referent is
judged (decision 3664). -/
theorem qs_matchArmEnd_ok {ids : List Nat} {bi : Check.Info} {line : Nat} {s : St}
    {sc : List (String × Binding)} {rest : List (List (String × Binding))} (hm : s.mute = 0)
    (hmf : s.ctx.muts = []) (hsc : s.ctx.scopes = sc :: rest) (hnd : (locIds sc).Nodup) :
    QS (Check.matchArmEnd ids bi line) s fun os s' => os = bi.origins ∧
      s' = { s with ctx := { s.ctx with scopes := rest }, flow := endFlow s.flow sc.reverse } ∧
      (s.flow.dead = false → ∀ id ∈ locIds sc, s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) ∧
      bi.origins.any ids.contains = false ∧
      ∀ h ∈ scopeIds s.ctx, ids.contains h = false → ∀ b ∈ ids, b ∉ s.flow.orig h := by
  unfold Check.matchArmEnd
  dsimp only
  split
  · exact qs_err_bind hm (fun _ => by fr_tac)
  · rename_i hc
    have hc' : bi.origins.any ids.contains = false := by simpa using hc
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (by no_tac) fun _ _ => ?_)
    rw [show (StateT.run Check.inScope s).fst = scopeIds s.ctx from rfl]
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (scopeIds s.ctx)
        (fun done _ st => st = s ∧ ∀ h ∈ done, ids.contains h = false → ∀ b ∈ ids, b ∉ s.flow.orig h)
        (fun _ _ => by fr_tac) ?_ (scopeIds s.ctx) [] rfl () s ⟨rfl, fun _ h => nomatch h⟩)
        fun _ s1 ⟨hs1, hI⟩ _ _ => ?_)
    · intro done a rest' b st _ ⟨hst, hI⟩
      subst st
      have hnew : (ids.contains a = false → ∀ b ∈ ids, b ∉ s.flow.orig a) →
          ∀ h ∈ done ++ [a], ids.contains h = false → ∀ b ∈ ids, b ∉ s.flow.orig h := by
        intro ha h hh hc b hb hbo
        rcases List.mem_append.mp hh with hh | hh
        · exact hI h hh hc b hb hbo
        · simp only [List.mem_singleton] at hh; subst hh; exact ha hc b hb hbo
      split
      · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_origins fun _ _ => ?_)
        split
        · exact qs_bind' (by fr_tac) (fun _ => by fr_tac)
            (qs_getFlow fun _ _ => qs_err_bind hm fun _ => by fr_tac)
        · rename_i hmin
          refine qs_pure ⟨_, rfl, rfl, hnew fun _ b hb hbo => ?_⟩
          cases hm' : (List.filter (s.flow.orig a).contains ids).min? with
          | some c => exact hmin c hm'
          | none =>
            rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm'
            exact hm' b hb (by simpa using hbo)
      · rename_i hn
        exact qs_pure ⟨_, rfl, rfl, hnew fun hc => (hn (by rw [hc]; rfl)).elim⟩
    · subst s1
      qs_bindc; apply qs_getCtx; intro _ _
      qs_bindc; apply qs_getFlow; intro _ _
      rw [hmf]
      qs_bindc
      refine qs_referentEnd_nil ?_
      intro _ _
      qs_bindc; apply qs_modifyCtx; intro _ _
      rw [List.append_nil]
      change QS _ s _
      refine qs_bind' fr_endScope (fun _ => by fr_tac)
        (qs_mono (qs_endScope_md hm hsc hnd) fun _ s' h _ _ =>
          qs_pure ⟨rfl, by rw [h.1]; dsimp only; rw [hmf], h.2, hc', hI⟩)

/-- `matchArmEnd`, quiet: it ends the arm's scope and returns the body's origins (decision 2482). -/
theorem qs_matchArmEnd {ids : List Nat} {bi : Check.Info} {line : Nat} {s : St}
    {sc : List (String × Binding)} {rest : List (List (String × Binding))} (hm : s.mute = 0)
    (hmf : s.ctx.muts = []) (hsc : s.ctx.scopes = sc :: rest) (hnd : (locIds sc).Nodup) :
    QS (Check.matchArmEnd ids bi line) s fun os s' => os = bi.origins ∧
      s' = { s with ctx := { s.ctx with scopes := rest }, flow := endFlow s.flow sc.reverse } ∧
      (s.flow.dead = false → ∀ id ∈ locIds sc, s.flow.get id = true →
        Check.mustDestroy s.prog (s.ctx.locals.getD id default).ty = false) :=
  qs_mono (qs_matchArmEnd_ok hm hmf hsc hnd) fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem qs_matchFlow_none {l : Nat} {af : Flow} {s : St} {P : Option Flow → St → Prop}
    (h : P (some af) s) : QS (Check.matchFlow l none af) s P := by
  unfold Check.matchFlow; exact qs_pure h

theorem qs_matchFlow_some {l : Nat} {prev af : Flow} {s : St} (hm : s.mute = 0) :
    QS (Check.matchFlow l (some prev) af) s fun r s' => s' = s ∧ ∃ j, r = some j ∧ SeqMerge s prev af j := by
  unfold Check.matchFlow
  refine qs_bind' (fr_mergePaths _ _ _) (fun _ => by fr_tac)
    (qs_mono (seq_qs_merge hm) fun j s' ⟨hs, hj⟩ _ _ => qs_pure ⟨hs, j, rfl, hs ▸ hj⟩)

/-- The type `matchJoin` joins for an arm ending in flow `f` with value `t`: `!` on a dead path
(`leave_block`). -/
theorem armTy_hasErr {f : Flow} {t : CTy} (h : t.hasErr = false) :
    (if f.dead then CTy.never else t).hasErr = false := by
  split
  · rfl
  · exact h

theorem armTy_live {f : Flow} {t : CTy} (h : f.dead = false) :
    (if f.dead then CTy.never else t) = t := by simp [h]

theorem armTy_never {f : Flow} {t : CTy} (h : (if f.dead then CTy.never else t) = .never) :
    f.dead = true ∨ t = .never := by
  by_cases hd : f.dead <;> simp_all

/-- A `Post` keeps holding with the value typed `!` where the path is dead: its type is read only
on a live path. -/
theorem Post.deadTy {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {o : W2.Out} {i : Check.Info} (hp : Post p C s Γ cm mk o i s') :
    Post p C s Γ cm mk o { i with ty := if s'.flow.dead then CTy.never else i.ty } s' :=
  hp.retype rfl rfl (fun hn => by
    obtain ⟨-, h2, h3, h4, h5⟩ := hp.ok hn
    exact ⟨hn, by rw [armTy_live h2]; exact h3, h4, h5⟩) (EffLe.refl _)

theorem qs_matchJoin_none {l : Nat} {bi : Check.Info} {s : St}
    {P : Option (CTy × Check.Owner) → St → Prop}
    (h : P (some (if s.flow.dead then CTy.never else bi.ty, bi.owner)) s) :
    QS (Check.matchJoin l none bi) s P := by
  unfold Check.matchJoin
  qs_bindc; apply qs_getFlow; intro _ _
  exact qs_pure h

theorem qs_matchJoin_some {l : Nat} {pt : CTy} {po : Check.Owner} {bi : Check.Info} {s : St}
    (hm : s.mute = 0) :
    QS (Check.matchJoin l (some (pt, po)) bi) s fun r s' => s' = s ∧
      ∃ t ow, pt.join (if s.flow.dead then CTy.never else bi.ty) = some t ∧ r = some (t, ow) := by
  unfold Check.matchJoin
  qs_bindc; apply qs_getFlow; intro _ _
  dsimp only
  split
  · rename_i t ht
    exact qs_pure ⟨rfl, t, _, ht, rfl⟩
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => by fr_tac)
      (qs_of fun hm1 _ => qs_err_bind (hm1.trans hm) fun _ => by fr_tac)

end pieces

/-! ## The declarations of an arm, one `let` at a time -/

section decls
variable {p : Program} {C : W2.Cert}

/-- The flow after the scope of `k` declarations from local `n` ends, innermost first. -/
def endFl (f : Flow) : Nat → Nat → Flow
  | _, 0 => f
  | n, k + 1 => (endFl f (n + 1) k).set n false

/-- The state after the scope of `k` declarations made from `a` ends, from `s7`. -/
def endSt (a : St) (k : Nat) (s7 : St) : St :=
  seqReset (withScopes s7 a.ctx.scopes) (endFl s7.flow a.ctx.locals.size k)

theorem endFl_dead (f : Flow) : ∀ (n k : Nat), (endFl f n k).dead = f.dead
  | _, 0 => rfl
  | n, k + 1 => endFl_dead f (n + 1) k

/-- Ending declarations' scopes (unowning them) keeps a dead holder dead (G2 (c)). -/
theorem deadH_endFl {s : St} {f : Flow} {id : Nat} (h : DeadH p s f id) :
    ∀ (n k : Nat), DeadH p s (endFl f n k) id
  | _, 0 => h
  | n, k + 1 => (deadH_endFl h (n + 1) k).set_false n

theorem endFlow_declsPs (f : Flow) : ∀ (n : Nat) (ds : List MDecl),
    endFlow f (declsPs n ds).reverse = endFl f n ds.length
  | _, [] => rfl
  | n, d :: ds => by
    simp only [declsPs, List.reverse_cons, List.length_cons, endFl]
    rw [endFlow_snoc, endFlow_declsPs f (n + 1) ds]; rfl

theorem seqDecl_size (s : St) (x : String) (t : CTy) (l : Nat) (os : List Nat) (o : Check.Owner) :
    (seqDecl s x t l os o).ctx.locals.size = s.ctx.locals.size + 1 := by
  simp [seqDecl]

theorem endSt_cons (a : St) (x : String) (t : CTy) (l : Nat) (os : List Nat) (o : Check.Owner)
    (k : Nat) (s7 : St) :
    seqEnd (endSt (seqDecl a x t l os o) k s7) a.ctx.scopes a.ctx.locals.size = endSt a (k + 1) s7 := by
  simp only [endSt, seqEnd, seqReset, withScopes, endFl, seqDecl_size]

theorem withScopes_of {s : St} {sc : List (List (String × Binding))} (h : s.ctx.scopes = sc) :
    withScopes s sc = s := by
  obtain ⟨_, _, _, _, _, ⟨_, scopes, _⟩, _⟩ := s
  dsimp only at h
  subst h
  rfl

theorem seqDead_of {s : St} (h : s.flow.dead = true) : seqDead s = s := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, dead, _⟩, _⟩ := s
  dsimp only at h
  subst h
  rfl

/-- The bindings `ds` add. -/
theorem declsSt_binds (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    binds (declsSt o ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx
  | [], _ => rfl
  | d :: ds, a => by
    show binds (declsSt o ds (seqDecl a d.1 d.2.1 d.2.2.1 d.2.2.2 o)).ctx = _
    rw [declsSt_binds o ds, seqDecl_binds, seqDecl_size]
    simp [declsPs]

/-- Names a list of declarations filters out of `N`, innermost first. -/
def filtN (N : List String) (ds : List MDecl) : List String :=
  ds.foldr (fun d N => N.filter (· != d.1)) N

theorem mem_filtN {N : List String} {y : String} : ∀ {ds : List MDecl}, y ∈ filtN N ds →
    y ∈ N ∧ ∀ d ∈ ds, y ≠ d.1
  | [], h => ⟨h, fun _ h => nomatch h⟩
  | d :: ds, h => by
    simp only [filtN, List.foldr_cons, List.mem_filter, bne_iff_ne] at h
    obtain ⟨h1, h2⟩ := mem_filtN (ds := ds) h.1
    refine ⟨h1, fun d' hd' => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact h.2
    · exact h2 d' hd'

/-- The frame of an arm's declarations and the end of their scope. -/
theorem decls_frame (o : Check.Owner) {N : List String} : ∀ (ds : List MDecl) (a s7 : St),
    WInv p a → Ctl p (declsSt o ds a) s7 → WInv p s7 → Keep N (declsSt o ds a) s7 →
    Ctl p a (endSt a ds.length s7) ∧ WInv p (endSt a ds.length s7) ∧
      Keep (filtN N ds) a (endSt a ds.length s7)
  | [], a, s7, _, hc, hw, hk => by
    have he : endSt a 0 s7 = s7 := withScopes_of hc.scopes
    rw [List.length_nil, he]
    exact ⟨hc, hw, hk⟩
  | d :: ds, a, s7, hwa, hc, hw, hk => by
    obtain ⟨x, t, l, os⟩ := d
    obtain ⟨hc1, hw1, hk1⟩ := decls_frame o ds (seqDecl a x t l os o) s7 (seqDecl_winv hwa) hc hw hk
    have h2 := seq_let_ctl (o := o) hwa hc1 (Or.inl rfl)
    have h3 := seq_let_winv (o := o) hwa hc1 hw1 (Or.inl rfl)
    have h4 := seq_let_keep (o := o) hwa hc1 hk1 (Or.inl rfl)
    rw [endSt_cons] at h2 h3 h4
    exact ⟨h2, h3, h4⟩

/-- The relation of `matchBinders`' declarations to `armBinds`' binders. -/
def DRel (d : MDecl) (b : String × Ty) : Prop := d.1 = b.1 ∧ d.2.1 = CTy.of b.2 ∧ W2.tyW2 b.2 = true

theorem replicate_cons (k : Nat) (mk : List Bool) :
    List.replicate (k + 1) false ++ mk = List.replicate k false ++ false :: mk := by
  rw [List.replicate_succ', List.append_assoc]; rfl

/-- The simulation invariant after an arm's declarations. -/
theorem decls_inv (o : Check.Owner) {cm : Int} {ds : List MDecl} {bs : List (String × Ty)}
    (hr : UnitF2 DRel ds bs) : ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool), (∀ d ∈ ds, d.1 ≠ "self") →
    Inv p C a Γ cm mk →
    Inv p C (declsSt o ds a) (W2.pushBinds bs Γ) cm (List.replicate bs.length false ++ mk) := by
  induction hr with
  | nil => intro _ _ _ _ hi; exact hi
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk hx hi
    obtain ⟨x, t, l, os⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3⟩ := hd
    dsimp only at h1 h2 h3
    subst h1 h2
    have hi1 : Inv p C (seqDecl a x (CTy.of u) l os o) ((x, .loc u true) :: Γ) cm (false :: mk) :=
      seqDecl_inv hi (hx _ List.mem_cons_self) h3
    have := ih _ _ _ (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hi1
    rw [List.length_cons, replicate_cons]
    exact this

/-- The site-lemma facts after an arm's declarations. -/
theorem decls_good (o : Check.Owner) : ∀ (ds : List MDecl) (a : St) (sc : W2.Scope),
    (∀ d ∈ ds, d.1 ≠ "self") → (∀ d ∈ ds, d.2.1.hasErr = false) →
    WInv p a → Glob p C a → CapScope p a sc → BindTy a →
    ∃ sc', WInv p (declsSt o ds a) ∧ Glob p C (declsSt o ds a) ∧
      CapScope p (declsSt o ds a) sc' ∧ BindTy (declsSt o ds a)
  | [], _, sc, _, _, hw, hg, hcs, hbt => ⟨sc, hw, hg, hcs, hbt⟩
  | _ :: ds, _, _, hx, ht, hw, hg, hcs, hbt =>
    decls_good o ds _ _ (fun d hd => hx d (List.mem_cons_of_mem _ hd))
      (fun d hd => ht d (List.mem_cons_of_mem _ hd)) (seqDecl_winv hw) (seqDecl_glob hg)
      (seqDecl_capScope hcs (hx _ List.mem_cons_self))
      (seqDecl_bindTy hbt (ht _ List.mem_cons_self) hw)

theorem popBinds_append (t : Ty) : ∀ (L1 L2 : List (String × Ty)) (Δ : W2.Ctx),
    W2.popBinds p t (L1 ++ L2) Δ = (W2.popBinds p t L1 Δ).bind (W2.popBinds p t L2)
  | [], _, _ => rfl
  | (y, u) :: L1, L2, Δ => by
    cases Δ with
    | nil => rfl
    | cons e Δ =>
      obtain ⟨z, e⟩ := e
      cases e with
      | loc v own =>
        simp only [List.cons_append, W2.popBinds]
        split
        · exact popBinds_append t L1 L2 Δ
        · rfl
      | _ => rfl

/-- An abort point of an arm, its binders dropped (as `W2.armOuts` drops them). -/
def adrop (k : Nat) (r : W2.Arr) : W2.Arr := { r with ctx := r.ctx.drop k }

theorem armDrop_tail (k : Nat) (r : W2.Arr) :
    W2.Arr.tail (adrop k r) = adrop (k + 1) r := by
  simp [W2.Arr.tail, adrop, List.tail_drop]

theorem armDrop_zero (r : W2.Arr) : adrop 0 r = r := by
  simp [adrop]

/-- The borrows of `Γ` name, by level, only levels below `L` (S1b: none holds a local whose scope
ends at `L`). -/
abbrev RefsBelow (L : Nat) (Γ : W2.Ctx) : Prop :=
  ∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ k, LvIn k r.os → k < L

/-- An arm's body outcome, its binders popped: the outcome of the arm from before the
declarations, up to the end of their scope; weir's origins are the body's (decision 2482). No
borrow left, and not the value, names a binder's level (the arm end's R-Escape, S1b); an abort
record keeps its level map (`RecRel`, slice G). -/
theorem decls_pop (o : Check.Owner) {cm : Int} {ie : Check.Eff} {ds : List MDecl}
    {bs : List (String × Ty)} {bos : List W2.Node} (hr : UnitF2 DRel ds bs) :
    ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool) (Γ' : W2.Ctx) (ob : W2.Out) (bi : Check.Info)
      (s7 : St), (∀ d ∈ ds, d.1 ≠ "self") → Inv p C a Γ cm mk →
      Post p C (declsSt o ds a) (W2.pushBinds bs Γ) cm (List.replicate bs.length false ++ mk) ob bi s7 →
      (bi.ty = .never → s7.flow.dead = true) →
      W2.popBinds p ob.ty bs.reverse ob.ctx = some Γ' →
      Soundness.ArrsGLe p ob.arr (W2.pushBinds bs Γ) → EffLe bi.eff ie → (∀ n ∈ bos, n ∈ ob.os) →
      (ob.ty ≠ .never → RefsBelow Γ'.length Γ') →
      (ob.ty ≠ .never → ∀ k, LvIn k bos → k < Γ'.length) →
      Post p C a Γ cm mk ⟨ob.ty, Γ', ob.arr.map (adrop bs.length), bos⟩
        ⟨if s7.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩ (endSt a ds.length s7) := by
  induction hr with
  | nil =>
    intro a Γ mk Γ' ob bi s7 _ _ hpb hdead hpop _ he hbos _ _
    simp only [List.reverse_nil, W2.popBinds, Option.some.injEq] at hpop
    subst hpop
    have hs : endSt a 0 s7 = s7 := withScopes_of hpb.ctl.scopes
    show Post p C a Γ cm mk _ _ (endSt a 0 s7)
    rw [hs]
    refine hpb.retype rfl (by
        show List.map (adrop 0) ob.arr = ob.arr
        rw [show adrop 0 = id from funext armDrop_zero, List.map_id])
      (fun hn => ?_) he
    obtain ⟨-, h2, h3, h4⟩ := hpb.ok hn
    exact ⟨hn, by simp [h2, h3], ⟨h4.1.1, fun n hn => h4.1.2 n (hbos n hn)⟩, h4.2.of_sub hbos⟩
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk Γ' ob bi s7 hx hi hpb hdead hpop hgl he hbos hrb hbb
    obtain ⟨x, t, l, os⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3⟩ := hd
    dsimp only at h1 h2 h3
    subst h1 h2
    have hxs : x ≠ "self" := hx _ List.mem_cons_self
    have hi1 : Inv p C (seqDecl a x (CTy.of u) l os o) ((x, .loc u true) :: Γ) cm (false :: mk) :=
      seqDecl_inv hi hxs h3
    rw [List.length_cons, replicate_cons] at hpb
    rw [List.reverse_cons, popBinds_append] at hpop
    cases hp1 : W2.popBinds p ob.ty bs.reverse ob.ctx with
    | none => rw [hp1] at hpop; cases hpop
    | some Γ1 =>
      rw [hp1] at hpop
      simp only [Option.bind_some] at hpop
      obtain ⟨own, hctx⟩ : ∃ own, Γ1 = (x, .loc u own) :: Γ' := by
        cases Γ1 with
        | nil => simp [W2.popBinds] at hpop
        | cons e Γ1 =>
          obtain ⟨z, e⟩ := e
          cases e with
          | loc v own =>
            simp only [W2.popBinds] at hpop
            split at hpop
            · rename_i hc
              obtain ⟨rfl, rfl, -⟩ := hc
              simp only [Option.some.injEq] at hpop
              exact ⟨own, by rw [hpop]⟩
            · cases hpop
          | _ => simp [W2.popBinds] at hpop
      have hpi := ih (seqDecl a x (CTy.of u) l os o) ((x, .loc u true) :: Γ) (false :: mk) Γ1 ob bi s7
        (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hi1 hpb hdead hp1 hgl he hbos
        (fun hn e he r hr k hk => by
          rw [hctx] at he ⊢
          rcases List.mem_cons.mp he with rfl | he
          · simp at hr
          · exact Nat.lt_succ_of_lt (hrb hn e he r hr k hk))
        (fun hn k hk => by rw [hctx]; exact Nat.lt_succ_of_lt (hbb hn k hk))
      have hgl' : Soundness.ArrsGLe p (ob.arr.map (adrop bs.length))
          ((x, .loc u true) :: Γ) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact Soundness.Ctx.GLe.drop_pushBinds (hgl r' hr')
      have hd8 : (endSt (seqDecl a x (CTy.of u) l os o) ds.length s7).flow.dead = s7.flow.dead :=
        endFl_dead _ _ _
      have hs8 : ((if s7.flow.dead = true then CTy.never else bi.ty) = .never ∧
          endSt (seqDecl a x (CTy.of u) l os o) ds.length s7 =
            seqDead (endSt (seqDecl a x (CTy.of u) l os o) ds.length s7)) ∨
          ((if s7.flow.dead = true then CTy.never else bi.ty) ≠ .never ∧
          endSt (seqDecl a x (CTy.of u) l os o) ds.length s7 =
            endSt (seqDecl a x (CTy.of u) l os o) ds.length s7) := by
        cases h7 : s7.flow.dead
        · refine Or.inr ⟨?_, rfl⟩
          simp only [Bool.false_eq_true, ite_false]
          intro hn; have := hdead hn; rw [h7] at this; cases this
        · exact Or.inl ⟨by simp, (seqDead_of (by rw [hd8, h7])).symm⟩
      have hpop' := seq_let_pop (ie := ie) (bos := bos) hi hxs hpi hs8 hctx hgl'
        (EffLe.refl _) (fun _ h => h) (.inl ⟨_, _, rfl⟩) hrb hbb
      rw [endSt_cons, hd8] at hpop'
      simp only [List.map_map, List.length_cons] at hpop' ⊢
      have hf : (W2.Arr.tail ∘ adrop bs.length) = adrop (bs.length + 1) :=
        funext (armDrop_tail bs.length)
      rw [hf] at hpop'
      refine hpop'.retype rfl rfl (fun hn => ?_) (EffLe.refl _)
      obtain ⟨-, h2, h3, h4⟩ := hpop'.ok hn
      refine ⟨hn, ?_, h4⟩
      rw [← h3]
      cases s7.flow.dead <;> rfl

/-- `pop_ok` over any level map and exemption (the tail of a `CorrN` keeps the whole's). -/
theorem pop_okN {t : Ty} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {R : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) →
    (t ≠ .never → CorrN p s f G X ν cm (B ++ R) Δ (List.replicate L.length false ++ mk) ∧
      ∀ id ∈ locIds B, f.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) →
    W2.popBinds p t L Δ = some (Δ.drop L.length)
  | [], _, Δ, _, _, _ => rfl
  | (y, u) :: L, [], _, hl, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, H => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, he, hg⟩ := hg
    cases e with
    | loc v own =>
      simp only [Soundness.Entry.GLe] at he
      obtain ⟨rfl, -⟩ := he
      have hrest : t ≠ .never → CorrN p s f G X ν cm (B ++ R) Δ (List.replicate L.length false ++ mk) ∧
          ∀ id ∈ locIds B, f.get id = true →
            Check.mustDestroy p (s.ctx.locals.getD id default).ty = false := by
        intro ht
        obtain ⟨hc, hmd⟩ := H ht
        simp only [List.cons_append, List.length_cons, List.replicate_succ] at hc
        cases hc with
        | loc _ _ _ _ _ hr =>
          refine ⟨hr, fun id hid => hmd id ?_⟩
          simp only [locIds, List.mem_cons]; exact Or.inr hid
      have hcond : t = .never ∨ (own && W2.md p v) = false := by
        by_cases ht : t = .never
        · exact Or.inl ht
        · right
          obtain ⟨hc, hmd⟩ := H ht
          simp only [List.cons_append, List.length_cons, List.replicate_succ] at hc
          cases hc with
          | @loc _ _ id _ _ _ _ _ hlo _ ho _ _ _ =>
            cases own
            · rfl
            · cases hm : W2.md p v
              · rfl
              · have hf := ho.2 hm rfl
                have h1 := hmd id (by simp [locIds]) hf
                obtain ⟨l, hl0, -, hlt, htw⟩ := hlo
                rw [Array.getD_eq_getD_getElem?, hl0, Option.getD_some, hlt, ← md_of p v htw, hm] at h1
                cases h1
      simp only [W2.popBinds, true_and, hcond, ite_true, List.length_cons, List.drop_succ_cons]
      exact pop_okN L B Δ (by simpa using hl) hg hrest
    | _ => simp [Soundness.Entry.GLe] at he

/-- `popBinds` succeeds on an arm body's outcome: its binders' entries are where `pushBinds` put
them, and one owned on a live outcome needs no destruction (weir's `endScope` is quiet). -/
theorem pop_ok {t : Ty} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {R : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) →
    (t ≠ .never → Corr p s f G cm (B ++ R) Δ (List.replicate L.length false ++ mk) ∧
      ∀ id ∈ locIds B, f.get id = true → Check.mustDestroy p (s.ctx.locals.getD id default).ty = false) →
    W2.popBinds p t L Δ = some (Δ.drop L.length) :=
  fun L B Δ hl hg H => pop_okN L B Δ hl hg H

/-- Below an arm's binders, the alignment relates the context before them (S1b): the level map
stays the whole's. -/
theorem pop_corrN {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {R : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) →
    CorrN p s f G X ν cm (B ++ R) Δ (List.replicate L.length false ++ mk) →
    CorrN p s f G X ν cm R (Δ.drop L.length) mk
  | [], [], _, _, _, h => h
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, H => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, he, hg⟩ := hg
    cases e with
    | loc v own =>
      simp only [List.cons_append, List.length_cons, List.replicate_succ] at H
      cases H with
      | loc _ _ _ _ _ hr =>
        simpa only [List.length_cons, List.drop_succ_cons] using
          pop_corrN L B Δ (by simpa using hl) hg hr
    | _ => simp [Soundness.Entry.GLe] at he

/-- The level map of an arm's alignment sends a binder's level to the binder's local. -/
theorem nuOf_pop {R : List (String × Binding)} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) →
    (∀ b ∈ L, b.1 ≠ "self") → (∀ b ∈ B, ∃ id, b.2 = .loc id) →
    ∀ k j, nuOf (B ++ R) Δ k = some j → (Δ.drop L.length).length ≤ k → j ∈ locIds B
  | [], [], _, _, _, _, _, k, j, hj, hk => by
    have := nuOf_lt hj; simp at hk; omega
  | [], _ :: _, _, hl, _, _, _, _, _, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _, _, _, _, _, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, hns, hB, k, j, hj, hk => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, -, hg⟩ := hg
    have hy : z ≠ "self" := hns _ List.mem_cons_self
    obtain ⟨id, rfl⟩ := hB _ List.mem_cons_self
    simp only [List.cons_append, nuOf, hy, ite_false] at hj
    simp only [locIds, List.mem_cons]
    split at hj
    · cases hj; exact .inl rfl
    · refine .inr (nuOf_pop L B Δ (by simpa using hl) hg (fun b hb => hns b (List.mem_cons_of_mem _ hb))
        (fun b hb => hB b (List.mem_cons_of_mem _ hb)) k j hj ?_)
      simpa only [List.length_cons, List.drop_succ_cons] using hk

/-- A borrow of a `CorrN` context: its origins are `LocNode`s, a `.loc` one through `ν` among
the origins of the weir local some binding of the alignment names. -/
theorem CorrN.refHolds {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : ∀ e ∈ Γ, ∀ r, e.2 = .ref r → ∀ o ∈ r.os, LocNode o ∧
      ∀ k, (o = .loc k ∨ o = .variant k none) → ∃ id ∈ locIds bs, ∃ j, ν k = some j ∧ j ∈ f.orig id := by
  induction h with
  | nil => intro e he; cases he
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih =>
    intro e he r hr o ho
    rcases List.mem_cons.mp he with rfl | he
    · simp at hr
    · obtain ⟨h1, h2⟩ := ih e he r hr o ho
      exact ⟨h1, fun k hk => let ⟨id, hid, j, hj⟩ := h2 k hk
        ⟨id, by simp only [locIds, List.mem_cons]; exact .inr hid, j, hj⟩⟩
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih =>
    intro e he r hr o ho
    rcases List.mem_cons.mp he with rfl | he
    · simp at hr
    · obtain ⟨h1, h2⟩ := ih e he r hr o ho
      exact ⟨h1, fun k hk => let ⟨id, hid, j, hj⟩ := h2 k hk
        ⟨id, by simpa only [locIds] using hid, j, hj⟩⟩
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    intro e he r hr o ho
    rcases List.mem_cons.mp he with rfl | he
    · simp at hr
    · exact ih e he r hr o ho
  | ref _ _ h3 hφ _ ih =>
    intro e he r hr o ho
    rcases List.mem_cons.mp he with rfl | he
    · simp only [W2.Entry.ref.injEq] at hr
      subst hr
      refine ⟨h3.1 o ho, fun k hk => ?_⟩
      obtain ⟨j, hj, hjo⟩ := hφ.2.2.1 k (by rcases hk with rfl | rfl <;> simp [LvIn, ho])
      exact ⟨_, by simp [locIds], j, hj, hjo⟩
    · obtain ⟨h1, h2⟩ := ih e he r hr o ho
      exact ⟨h1, fun k hk => let ⟨id, hid, j, hj⟩ := h2 k hk
        ⟨id, by simp only [locIds, List.mem_cons]; exact .inr hid, j, hj⟩⟩

/-- An outcome that does not return realises any context (`ok` reads it only on a value). -/
theorem post_ctx_never {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o o' : W2.Out}
    {i : Check.Info} (hp : Post p C s Γ cm mk o i s') (hty : o'.ty = o.ty) (harr : o'.arr = o.arr)
    (hn : o.ty = .never) : Post p C s Γ cm mk o' i s' := by
  refine { ctl := hp.ctl, winv := hp.winv, ok := fun h => absurd (hty.trans hn) h,
           eff := fun r hr => ?_, ab := fun r hr => ?_, pend := fun r hr => ?_,
           crossOk := fun r hr => ?_, selfOk := fun r hr => ?_, cause := fun r hr => ?_,
           escEff := fun r hr => ?_, afT := fun r hr => ?_, abX := fun r hr => ?_ }
  all_goals rw [harr] at hr
  · exact hp.eff r hr
  · exact hp.ab r hr
  · exact hp.pend r hr
  · exact hp.crossOk r hr
  · exact hp.selfOk r hr
  · exact hp.cause r hr
  · exact hp.escEff r hr
  · exact hp.afT r hr
  · exact hp.abX r hr

/-- An outcome whose context `prune` leaves alone on a value realises its pruned context. -/
theorem post_prune {s s' : St} {Γ Γ' : W2.Ctx} {cm : Int} {mk : List Bool} {t : Ty}
    {arr : List W2.Arr} {os : List W2.Node} {i : Check.Info}
    (hp : Post p C s Γ cm mk ⟨t, Γ', arr, os⟩ i s') (h : t ≠ .never → Γ'.prune = Γ') :
    Post p C s Γ cm mk ⟨t, Γ'.prune, arr, os⟩ i s' := by
  by_cases hn : t = .never
  · exact post_ctx_never hp rfl rfl hn
  · rw [h hn]; exact hp

/-! ### One arm of `W2.armOuts` -/

/-- One arm of `W2.armOuts`. -/
def armOut (p : Program) (C : W2.Cert) (Γ : W2.Ctx) (en : EnumDecl) (pat : Pat) (body : Expr) :
    Option W2.Out :=
  match W2.armBinds en pat with
  | none => none
  | some bs =>
    match W2.chk p C (W2.pushBinds bs Γ) body with
    | none => none
    | some ob =>
      match W2.popBinds p ob.ty bs.reverse ob.ctx with
      | none => none
      | some Γ' =>
        if W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os) then none
        else some ⟨ob.ty, W2.Ctx.prune Γ', ob.arr.map (adrop bs.length), W2.tyOs ob.ty ob.os⟩

theorem armOuts_cons {Γ : W2.Ctx} {en : EnumDecl} {pat : Pat} {body : Expr} {pats : List Pat}
    {bodies : List Expr} :
    W2.armOuts p C Γ en (pat :: pats) (body :: bodies) =
      (armOut p C Γ en pat body).bind fun o => (W2.armOuts p C Γ en pats bodies).map (o :: ·) := by
  simp only [W2.armOuts, armOut]
  cases W2.armBinds en pat with
  | none => rfl
  | some bs =>
    simp only
    cases W2.chk p C (W2.pushBinds bs Γ) body with
    | none => rfl
    | some ob =>
      simp only
      cases W2.popBinds p ob.ty bs.reverse ob.ctx with
      | none => rfl
      | some Γ' =>
        simp only
        cases hc : W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os)
        · simp only [Bool.false_eq_true, ite_false, Option.bind_some]
          cases W2.armOuts p C Γ en pats bodies <;> rfl
        · rfl

theorem armOuts_snoc {Γ : W2.Ctx} {en : EnumDecl} {pat : Pat} {body : Expr} :
    ∀ (pats : List Pat) (bodies : List Expr), pats.length = bodies.length →
    W2.armOuts p C Γ en (pats ++ [pat]) (bodies ++ [body]) =
      (W2.armOuts p C Γ en pats bodies).bind fun os => (armOut p C Γ en pat body).map (os ++ [·])
  | [], [], _ => by
    simp only [List.nil_append, armOuts_cons]
    simp only [W2.armOuts, Option.map_some, Option.bind_some]
    cases armOut p C Γ en pat body <;> rfl
  | q :: pats, b :: bodies, h => by
    simp only [List.cons_append, armOuts_cons]
    rw [armOuts_snoc pats bodies (by simpa using h)]
    cases armOut p C Γ en q b with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases W2.armOuts p C Γ en pats bodies with
      | none => rfl
      | some os =>
        simp only [Option.bind_some, Option.map_some]
        cases armOut p C Γ en pat body <;> rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- `armBinds` of an arm `matchArmPat` accepted. -/
theorem armBinds_of {en : EnumDecl} {pat : Pat} {vd : VariantDecl}
    (hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd)
    (hl : pat.binders.length = vd.payload.length)
    (hnd : ((pat.binders.map (·.1)).filter (· != "_")).Nodup) :
    W2.armBinds en pat = some ((pat.binders.zip vd.payload).filterMap fun ((b, _), t) =>
      if b = "_" then none else some (b, t)) := by
  simp [W2.armBinds, hf, hl, hnd]

theorem mbDecls_rel (p : Program) (vd : VariantDecl) (sOs : List Nat)
    (hty : ∀ t ∈ vd.payload, W2.tyW2 t = true) :
    ∀ (bs : List (String × Nat)) (j : Nat), j + bs.length = vd.payload.length →
    UnitF2 DRel (mbDecls p (some vd) sOs j bs) ((bs.zip (vd.payload.drop j)).filterMap
      fun ((b, _), t) => if b = "_" then none else some (b, t)) ∧
    (mbDecls p (some vd) sOs j bs).map (·.1) = (bs.map (·.1)).filter (· != "_")
  | [], j, _ => by simp [mbDecls, UnitF2.nil]
  | (b, bl) :: bs, j, h => by
    simp only [List.length_cons] at h
    have hj : j < vd.payload.length := by omega
    obtain ⟨ih1, ih2⟩ := mbDecls_rel p vd sOs hty bs (j + 1) (by omega)
    rw [List.drop_eq_getElem_cons hj, List.zip_cons_cons, List.filterMap_cons]
    have hmb : mbTy (some vd) j = CTy.of vd.payload[j] := by
      simp [mbTy, List.getElem?_eq_getElem hj]
    by_cases hb : b = "_"
    · subst hb
      simp only [mbDecls, bne_self_eq_false, Bool.false_eq_true, ite_false, List.nil_append,
        ite_true, List.map_cons, List.filter_cons]
      exact ⟨ih1, ih2⟩
    · have hb' : (b != "_") = true := by simpa using hb
      simp only [mbDecls, hb', ite_true, ite_eq_right hb, List.singleton_append, List.map_cons,
        List.filter_cons]
      refine ⟨.cons ⟨rfl, hmb, hty _ (List.getElem_mem hj)⟩ ih1, ?_⟩
      simp [ih2]

theorem declsPs_ids : ∀ (n : Nat) (ds : List MDecl),
    (locIds (declsPs n ds)).Nodup ∧ ∀ id ∈ locIds (declsPs n ds), n ≤ id ∧ id < n + ds.length
  | _, [] => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | n, d :: ds => by
    obtain ⟨h1, h2⟩ := declsPs_ids (n + 1) ds
    simp only [declsPs, locIds, List.nodup_cons, List.mem_cons, List.length_cons]
    refine ⟨⟨fun h => by have := h2 n h; omega, h1⟩, fun id hid => ?_⟩
    rcases hid with rfl | hid
    · omega
    · have := h2 id hid; omega

theorem declsPs_length : ∀ (n : Nat) (ds : List MDecl), (declsPs n ds).length = ds.length
  | _, [] => rfl
  | n, _ :: ds => by simp [declsPs, declsPs_length (n + 1) ds]

theorem declsPs_mem : ∀ (n : Nat) (ds : List MDecl) (e : String × Binding), e ∈ declsPs n ds →
    (∃ d ∈ ds, e.1 = d.1) ∧ ∃ id, e.2 = .loc id
  | _, [], _, h => nomatch h
  | n, d :: ds, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨d, List.mem_cons_self, rfl⟩, n, rfl⟩
    · obtain ⟨⟨d', hd', he⟩, hid⟩ := declsPs_mem (n + 1) ds e h
      exact ⟨⟨d', List.mem_cons_of_mem _ hd', he⟩, hid⟩

theorem declsPs_name : ∀ (n : Nat) (ds : List MDecl) (d : MDecl), d ∈ ds →
    ∃ id, (d.1, Binding.loc id) ∈ declsPs n ds
  | _, [], _, h => nomatch h
  | n, d' :: ds, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨id, hid⟩ := declsPs_name (n + 1) ds d h
      exact ⟨id, List.mem_cons_of_mem _ hid⟩

theorem declsSt_same (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    (declsSt o ds a).ctx.withs = a.ctx.withs ∧ (declsSt o ds a).ctx.clause = a.ctx.clause ∧
    (declsSt o ds a).ctx.level = a.ctx.level
  | [], _ => ⟨rfl, rfl, rfl⟩
  | _ :: ds, _ => declsSt_same o ds _

/-- The bindings of `c` outside the declarations, when they do not bind it. -/
theorem find_decls {a X : St} {ds : List MDecl}
    (hb : binds X.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)
    {c : String} (hc : ∀ d ∈ ds, c ≠ d.1) :
    (binds X.ctx).find? (·.1 == c) = (binds a.ctx).find? (·.1 == c) := by
  rw [hb, List.find?_append]
  have : ((declsPs a.ctx.locals.size ds).reverse.find? (·.1 == c)) = none := by
    rw [List.find?_eq_none]
    intro e he hec
    obtain ⟨⟨d, hd, he1⟩, -⟩ := declsPs_mem _ _ e (List.mem_reverse.mp he)
    exact hc d hd (by simp at hec; rw [← hec, he1])
  rw [this]; rfl

/-- A name the declarations do not bind denotes in their scope what it denotes outside. -/
theorem nameLv_decls {a X : St} {ds : List MDecl}
    (hb : binds X.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)
    (hcl : X.ctx.clause = a.ctx.clause) {c : String} {t : Int} (hc : ∀ d ∈ ds, c ≠ d.1) :
    NameLv X c t ↔ NameLv a c t := by
  unfold NameLv; rw [find_decls hb hc, hcl]

theorem escLv_decls {a X : St} {ds : List MDecl}
    (hb : binds X.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)
    {c : String} {O : List String} {t : Int} {fs : Check.Fact} (hc : ∀ d ∈ ds, c ≠ d.1) :
    EscLv X c O t fs ↔ EscLv a c O t fs := by
  unfold EscLv; rw [find_decls hb hc]

theorem aLv_decls {a X : St} {ds : List MDecl}
    (hb : binds X.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)
    (hcl : X.ctx.clause = a.ctx.clause) {c : String} {O : List String} {t : Int}
    (hc : ∀ d ∈ ds, c ≠ d.1) : ALv X c O t ↔ ALv a c O t := by
  unfold ALv; rw [nameLv_decls hb hcl hc]
  exact or_congr Iff.rfl (exists_congr fun _ => escLv_decls hb hc)

/-- A name an arm's body aborts through is none of its binders. -/
theorem nameLv_not_decl {a X : St} {ds : List MDecl}
    (hb : binds X.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)
    (hx : ∀ d ∈ ds, d.1 ≠ "self") {c : String} {t : Int} (h : NameLv X c t) :
    ∀ d ∈ ds, c ≠ d.1 := by
  intro d hd hcd
  subst hcd
  rcases h with ⟨ci, hci, -⟩ | ⟨hs, -⟩
  · obtain ⟨id, hid⟩ := declsPs_name a.ctx.locals.size ds d hd
    rw [hb, List.find?_append] at hci
    cases hfd : (declsPs a.ctx.locals.size ds).reverse.find? (·.1 == d.1) with
    | none =>
      rw [List.find?_eq_none] at hfd
      exact hfd _ (List.mem_reverse.mpr hid) (by simp)
    | some e =>
      rw [hfd] at hci
      obtain ⟨-, id', he⟩ := declsPs_mem _ _ e (List.mem_reverse.mp (List.mem_of_find?_eq_some hfd))
      simp [he] at hci
  · exact hx d hd hs

/-- The binders are visible in an arm body; other names as outside. -/
theorem vis_push {Γ : W2.Ctx} {mk : List Bool} {bs : List (String × Ty)} {e : Expr}
    (hbt : ∀ b ∈ bs, W2.tyW2 b.2 = true)
    (h : ∀ x ∈ W2.fv e, x ∈ bs.map (·.1) ∨
      (maskOf Γ mk x = false ∧ (∀ t, W2.Ctx.find Γ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Γ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames e → ∀ r, W2.Ctx.find Γ x = some (.ref r) → r.mu = false))) :
    Vis (W2.pushBinds bs Γ) (List.replicate bs.length false ++ mk) e := by
  rw [Soundness.pushBinds_eq]
  have gen : ∀ (L : List (String × Ty)), (∀ b ∈ L, W2.tyW2 b.2 = true) → ∀ (x : String),
      x ∈ L.map (·.1) ∨ (maskOf Γ mk x = false ∧ (∀ t, W2.Ctx.find Γ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Γ x ≠ some (.loc (.cont T kd) o))) →
      maskOf (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ)
        (List.replicate L.length false ++ mk) x = false ∧
      (∀ t, W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) x ≠ some (.held t)) ∧
      (∀ T kd o, W2.Ctx.find (L.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Γ) x ≠
        some (.loc (.cont T kd) o)) := by
    intro L
    induction L with
    | nil =>
      intro _ x hx
      rcases hx with hx | hx
      · simp at hx
      · simpa using hx
    | cons b L ih =>
      intro hL x hx
      simp only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        maskOf, W2.Ctx.find]
      by_cases hb : b.1 = x
      · have hbw := hL b List.mem_cons_self
        refine ⟨by simp [hb], by simp [hb], fun T kd o he => ?_⟩
        simp only [hb, beq_self_eq_true, ite_true, Option.some.injEq, W2.Entry.loc.injEq] at he
        rw [he.1] at hbw; simp [W2.tyW2] at hbw
      · have hb' : (b.1 == x) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false]
        refine ih (fun b' hb'' => hL b' (List.mem_cons_of_mem _ hb'')) x ?_
        rcases hx with hx | hx
        · left; simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with hx | hx
          · exact absurd hx.symm hb
          · exact hx
        · exact Or.inr hx
  intro x hx
  have := gen bs.reverse (fun b hb => hbt b (List.mem_reverse.mp hb)) x (by
    rcases h x hx with h | h
    · left; simpa using h
    · exact Or.inr ⟨h.1, h.2.1, h.2.2.1⟩)
  refine ⟨by simpa using this.1, by simpa using this.2.1, by simpa using this.2.2, fun hd r hf => ?_⟩
  rcases find_append_ref _ hf with hy | ⟨hn, hf'⟩
  · simp at hy
  · rcases h x hx with hb | ⟨-, -, -, h4⟩
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      exact absurd rfl (hn (b.1, .loc b.2 true) (List.mem_map.mpr ⟨b, List.mem_reverse.mpr hb', rfl⟩))
    · exact h4 hd r hf'

end decls

/-- `CorrX` under no exemption (`Ex []`) is `Corr`: only the dead holders stay exempt. -/
theorem corrX_exNil {p : Program} {s s' : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s' f') cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) h

/-! ## One arm, simulated -/

section arm
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem UnitF2.length {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, UnitF2 R as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [UnitF2.length h]

theorem DRel.names : ∀ {ds : List MDecl} {bs : List (String × Ty)}, UnitF2 DRel ds bs →
    ds.map (·.1) = bs.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons h hr => by simp [h.1, DRel.names hr]

theorem abortFree_drop : ∀ (k : Nat) (Γ : W2.Ctx), W2.Ctx.abortFree p Γ = true →
    W2.Ctx.abortFree p (Γ.drop k) = true
  | 0, _, h => h
  | _ + 1, [], h => h
  | k + 1, e :: Γ, h => abortFree_drop k Γ (seq_abortFree_tail (Γ := e :: Γ) h)

theorem binds_withScopes_cons (X : St) (ps : List (String × Binding))
    (S : List (List (String × Binding))) :
    binds (withScopes X (ps :: S)).ctx = ps.reverse ++ S.flatMap List.reverse := rfl

theorem pushBinds_eq : ∀ (bs : List (String × Ty)) (Γ : W2.Ctx),
    W2.pushBinds bs Γ = (bs.map fun b => (b.1, W2.Entry.loc b.2 true)).reverse ++ Γ
  | [], _ => rfl
  | b :: bs, Γ => by
    show W2.pushBinds bs ((b.1, W2.Entry.loc b.2 true) :: Γ) = _
    rw [pushBinds_eq bs]; simp

theorem declsSt_misc (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    LocExt a (declsSt o ds a) ∧ (declsSt o ds a).ctx.pending = a.ctx.pending ∧
      (declsSt o ds a).ctx.frame = a.ctx.frame ∧ (declsSt o ds a).known = a.known ∧
      (declsSt o ds a).ctx.guards = a.ctx.guards
  | [], _ => ⟨⟨Nat.le_refl _, fun _ _ h => h⟩, rfl, rfl, rfl, rfl⟩
  | d :: ds, a =>
    let ⟨h1, h2, h3, h4, h5⟩ := declsSt_misc o ds (seqDecl a d.1 d.2.1 d.2.2.1 d.2.2.2 o)
    ⟨seqDecl_locExt.trans h1, h2, h3, h4, h5⟩

theorem declsSt_scopes (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    ∃ P, (declsSt o ds a).ctx.scopes = P ++ a.ctx.scopes
  | [], _ => ⟨[], rfl⟩
  | d :: ds, a => by
    obtain ⟨P, hP⟩ := declsSt_scopes o ds (seqDecl a d.1 d.2.1 d.2.2.1 d.2.2.2 o)
    exact ⟨P ++ [[(d.1, .loc a.ctx.locals.size)]], by rw [List.append_assoc]; exact hP⟩

/-- An arm's body keeps the guard stack: its binders' scope on top (`GH.extend`). -/
theorem GH.arm {a : St} {Δ : W2.Ctx} {mk : List Bool} {ng ng' : Bool} {gf gf' : Nat}
    (h : GH p C a Δ mk ng gf) (o : Check.Owner) (ds : List MDecl) (bs : List (String × Ty))
    (hlen : ds.length = bs.length) (hns : ∀ b ∈ bs, b.1 ≠ "self") (hf : gf ≤ gf')
    (hn : ng = true → ng' = true) :
    GH p C (withScopes (declsSt o ds a) (declsPs a.ctx.locals.size ds :: a.ctx.scopes))
      (W2.pushBinds bs Δ) (List.replicate bs.length false ++ mk) ng' gf' := by
  obtain ⟨hl, hpe, hfr, hk, hgd⟩ := declsSt_misc o ds a
  obtain ⟨hsw, hscl, hlv⟩ := declsSt_same o ds a
  rw [pushBinds_eq]
  exact h.extend (s' := withScopes (declsSt o ds a) (declsPs a.ctx.locals.size ds :: a.ctx.scopes))
    (xs := [declsPs a.ctx.locals.size ds]) (ws := []) (ps := []) rfl
    (by simp [withScopes, hsw]) (fun _ _ _ h => nomatch h) (by simp [withScopes, hpe])
    (by simp [withScopes, hlv]) ⟨hl.1, hl.2⟩ hfr hscl hk hgd
    (by simp [declsPs_length, hlen]) (by simp)
    (fun e he => by
      simp only [List.mem_reverse, List.mem_map] at he
      obtain ⟨b, hb, rfl⟩ := he; exact hns b hb) hf hn

/-- A match arm's scope pushed over `a` keeps the stack (`GH.arm`'s weir side). -/
theorem GStack.arm {a : St} (h : GStack p a) (o : Check.Owner) (ds : List MDecl) :
    GStack p (withScopes (declsSt o ds a) (declsPs a.ctx.locals.size ds :: a.ctx.scopes)) := by
  obtain ⟨hl, hpe, hfr, -, hgd⟩ := declsSt_misc o ds a
  obtain ⟨hsw, hscl, hlv⟩ := declsSt_same o ds a
  exact h.extend (s' := withScopes (declsSt o ds a) (declsPs a.ctx.locals.size ds :: a.ctx.scopes))
    (xs := [declsPs a.ctx.locals.size ds]) (ws := []) (ps := []) hgd rfl
    (by simp [withScopes, hsw]) (fun _ _ _ h => nomatch h) (by simp [withScopes, hpe]) (fun _ h => nomatch h)
    (by simp [withScopes, hlv]) ⟨hl.1, hl.2⟩ hfr hscl

/-- Back to `X`'s scopes after checking from `X` with scopes `sc` pushed. -/
theorem GStack.back {X Y : St} {sc : List (List (String × Binding))} (h : GStack p X)
    (hc : Ctl p (withScopes X sc) Y) : GStack p (withScopes Y X.ctx.scopes) :=
  h.lex hc.guards rfl hc.withs hc.pending (Int.le_of_eq hc.level.symm) ⟨hc.locals.1, hc.locals.2⟩
    hc.frame hc.clause

/-- By-value binders (no borrow) keep the mask closure (`MaskCl.push`, G2 (a)). -/
theorem maskCl_pushBinds : ∀ (bs : List (String × Ty)) {Γ : W2.Ctx} {mk : List Bool},
    MaskCl Γ mk → mk.length = Γ.length →
    MaskCl (W2.pushBinds bs Γ) (List.replicate bs.length false ++ mk)
  | [], _, _, h, _ => by simpa [W2.pushBinds] using h
  | b :: bs, Γ, mk, h, hl => by
    have := maskCl_pushBinds bs (MaskCl.push (y := b.1) (e := .loc b.2 true) h hl
      (fun r hr => by cases hr)) (by simp [hl])
    simp only [W2.pushBinds, List.foldl_cons, List.length_cons, List.replicate_succ',
      List.append_assoc, List.singleton_append] at this ⊢
    exact this

set_option maxHeartbeats 4000000 in
/-- One arm of a `match` on an enum, after `matchArmPat` accepted it: its binders, its body
and the end of their scope simulate `armOut` from the arm's start. -/
theorem arm_sim (hB : SimB p C n) (hGB : GoodB p C n) {cm : Int} {mk : List Bool} {Δ : W2.Ctx}
    {en : EnumDecl} {pat : Pat} {body : Expr} {vd : VariantDecl} {sOs : List Nat}
    {sOwner : Check.Owner} {a : St} {β : Type} {K : Check.Info → List Nat → Check.M β}
    {P : β → St → Prop} (hK : ∀ bi os, Fr (K bi os))
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body)
    (hgi : GImm a Δ mk (hasGuard body) (bfree body) (Check.takesPayload body))
    (hi : Inv p C a Δ cm mk) {ng : Bool} {gf : Nat} (hgh : GH p C a Δ mk ng gf)
    (hgf : gf ≤ n - 1 - 3 * wd body) (hngB : ng = true → noGuard body = true)
    (hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd)
    (hl : pat.binders.length = vd.payload.length)
    (hty : ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hcont : ∀ bi os sE o', os = bi.origins → armOut p C Δ en pat body = some o' →
      Post p C a Δ cm mk o' bi sE →
      bi.ty.hasErr = false → (noGuard body = true → SeqArrOk p a o'.arr) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders none (some vd) sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hi.mute
  obtain ⟨hrel, hnames⟩ := mbDecls_rel a.prog vd sOs hty pat.binders 0 (by simpa using hl)
  simp only [List.drop_zero] at hrel
  have hlen := UnitF2.length hrel
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_matchBinders hm (hi.winv.prog ▸ hi.winv.mutFree.prog)) fun ids s1 ⟨hs1, hids, hnd⟩ hm1 _ => ?_)
  generalize hds : mbDecls a.prog (some vd) sOs 0 pat.binders = ds at *
  generalize hbs : (pat.binders.zip vd.payload).filterMap
    (fun ((b, _), t) => if b = "_" then none else some (b, t)) = bs at *
  have hbs' : W2.armBinds en pat = some bs := by
    rw [← hbs]; exact armBinds_of hf hl (hnames ▸ hnd)
  have hx : ∀ d ∈ ds, d.1 ≠ "self" := by
    intro d hd
    have : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
    rw [hnames] at this
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    rw [← he]; exact hself b hb
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  obtain ⟨hsw, hscl, -⟩ := declsSt_same sOwner ds a
  have hiD := decls_inv sOwner hrel a Δ mk hx hi
  have hi1 : Inv p C s1 (W2.pushBinds bs Δ) cm (List.replicate bs.length false ++ mk) := by
    rw [hs1]; exact inv_withScopes (by rw [← hs1, hb1]) hiD (GStack.arm hi.winv.stack sOwner ds)
  have hw1 : s1.ctx.withs = a.ctx.withs := by rw [hs1]; exact hsw
  have hbt : ∀ b ∈ bs, W2.tyW2 b.2 = true := by
    rw [← hbs]; intro b hb
    obtain ⟨⟨⟨y, l'⟩, t⟩, hm, he⟩ := List.mem_filterMap.mp hb
    by_cases hy : y = "_"
    · simp [hy] at he
    · simp only [hy, ite_false, Option.some.injEq] at he
      subst he; exact hty t (List.of_mem_zip hm).2
  have hvis1 : Vis (W2.pushBinds bs Δ) (List.replicate bs.length false ++ mk) body := by
    refine vis_push hbt fun x hx' => ?_
    rcases hvis x hx' with ⟨h1, h2⟩ | h
    · left
      have : x ∈ ds.map (·.1) := by rw [hnames]; exact List.mem_filter.mpr ⟨h1, by simpa using h2⟩
      rwa [DRel.names hrel] at this
    · exact Or.inr h
  have hm1' : s1.mute = 0 := hi1.mute
  have hg1 : s1.ctx.guards = a.ctx.guards := by rw [hs1]; exact (declsSt_misc sOwner ds a).2.2.2.2
  have hcl1 : s1.ctx.clause = a.ctx.clause := by rw [hs1]; exact hscl
  have hgi1 : GImm s1 (W2.pushBinds bs Δ) (List.replicate bs.length false ++ mk) (hasGuard body) (bfree body) (Check.takesPayload body) := by
    -- G2 (a): the binders are pushed unmasked (`MaskCl.push`, their origins none)
    refine ⟨maskCl_pushBinds bs hgi.1 (CorrN.len hi.corr), fun ⟨h, hc⟩ => ?_,
      fun g => hgi.2.2.1 (by rw [hg1] at g; exact g),
      fun h => NoSelfFin.pushBinds bs (hgi.2.2.2 (by rw [hg1] at h; exact h))⟩
    rw [hg1, hcl1] at *
    obtain ⟨hbf, himm⟩ := hgi.2.1 ⟨h, hc⟩
    exact ⟨hbf, ImmCtxP.pushBinds bs himm⟩
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hB body hkb s1 _ cm _ hwb hsynb habb hvis1
        (AsgOK.pushBinds bs hi.corr.bnd hasg) hgi1
        hi1
        (by
          rw [hs1]
          refine hgh.arm sOwner ds bs (UnitF2.length hrel) (fun b hb => ?_) hgf hngB
          have : b.1 ∈ ds.map (·.1) := by rw [DRel.names hrel]; exact List.mem_map_of_mem hb
          obtain ⟨d, hd, he⟩ := List.mem_map.mp this
          rw [← he]; exact hx d hd))
      (hGB body hkb s1 _ hwb hsynb hi1.winv ⟨hsynb, by
        rw [hg1]
        exact hgh.nest.imp id hngB⟩ hi1.glob hi1.capScope hi1.bindTy))
      fun bi s7 ⟨⟨ob, hob, hpb, hab⟩, hnt⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hpb.ctl.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd_ok (hm7.trans hm1') hpb.winv.mutFree.muts hsc7 hndps)
      fun os sE ⟨hos, hsE, hmd, hval, hesc⟩ _ _ => ?_)
  -- the body's outcome, from the state of the declarations as `let`s
  have hpD : Post p C (declsSt sOwner ds a) (W2.pushBinds bs Δ) cm
      (List.replicate bs.length false ++ mk) ob bi
      (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    have := post_withScopes (declsSt sOwner ds a).ctx.scopes hpb (by
      show binds (declsSt sOwner ds a).ctx = binds s1.ctx; exact hb1.symm)
      (GStack.back (sc := declsPs a.ctx.locals.size ds :: a.ctx.scopes) hiD.winv.stack
        (by rw [← hs1]; exact hpb.ctl))
      (fun g hg s0 s1' Γ0 cm0 mk0 H hgi => by
        obtain ⟨P, hP⟩ := declsSt_scopes sOwner ds a
        have hsc1 : s1.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by rw [hs1]; rfl
        have hga : g ∈ a.ctx.guards := by
          rw [← (declsSt_misc sOwner ds a).2.2.2.2]; rw [hs1] at hg; exact hg
        obtain ⟨_, _, _, _, _, _, hia⟩ := hgh.stack g hga
        refine hgi.rescope (xs := P) (ys := [declsPs a.ctx.locals.size ds]) (R := a.ctx.scopes)
          hP hsc1 ?_ hia.at_.depth_le rfl rfl rfl rfl rfl rfl rfl
        have e : (P.flatMap List.reverse ++ binds a.ctx).length =
            ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx).length := by
          rw [← hbD]; unfold binds; rw [hP, List.flatMap_append]
        simp only [List.length_append, List.length_reverse, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at e ⊢
        omega)
    rw [hs1] at this
    exact this
  have hp7 : s7.prog = p := hpb.winv.prog
  obtain ⟨hgo, hga⟩ := Soundness.chk_gle' (p := p) (C := C) body hob
  have hpop : W2.popBinds p ob.ty bs.reverse ob.ctx = some (ob.ctx.drop bs.reverse.length) := by
    refine pop_ok (s := withScopes s7 (declsSt sOwner ds a).ctx.scopes) (f := s7.flow)
      (G := Guarded (withScopes s7 (declsSt sOwner ds a).ctx.scopes)) (cm := cm) (R := binds a.ctx)
      (mk := mk) bs.reverse (declsPs a.ctx.locals.size ds).reverse ob.ctx
      (by simp [declsPs_length, hlen]) (by rw [← Soundness.pushBinds_eq]; exact hgo) fun hn => ?_
    obtain ⟨c1, c2, -, -, -⟩ := hpD.ok hn
    rw [hbD] at c1
    refine ⟨by rw [List.length_reverse]; exact corrX_exNil c1, fun id hid ho => ?_⟩
    rw [unit_locIds_reverse] at hid
    have := hmd c2 id (List.mem_reverse.mp hid) ho
    rwa [hp7] at this
  rw [List.length_reverse] at hpop
  have htos : ∀ {n : W2.Node}, n ∈ W2.tyOs ob.ty ob.os → n ∈ ob.os :=
    fun {n} hn => by unfold W2.tyOs at hn; split at hn <;> simp_all
  -- the arm end's R-Escape (S1b): no borrow left, and not the value, names a binder's level
  have hgo' : Soundness.Ctx.GLe p ob.ctx
      (bs.reverse.map (fun b => (b.1, W2.Entry.loc b.2 true)) ++ Δ) := by
    rw [← Soundness.pushBinds_eq]; exact hgo
  have hlenB : ((declsPs a.ctx.locals.size ds).reverse).length = bs.reverse.length := by
    simp [declsPs_length, hlen]
  have hnsB : ∀ b ∈ bs.reverse, b.1 ≠ "self" := fun b hb => by
    have : b.1 ∈ ds.map (·.1) := by
      rw [DRel.names hrel]; exact List.mem_map_of_mem (List.mem_reverse.mp hb)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp this
    rw [← he]; exact hx d hd
  have hlocB : ∀ b ∈ (declsPs a.ctx.locals.size ds).reverse, ∃ id, b.2 = .loc id := by
    have : ∀ (n : Nat) (ds : List MDecl), ∀ b ∈ declsPs n ds, ∃ id, b.2 = .loc id := by
      intro n ds
      induction ds generalizing n with
      | nil => intro b hb; cases hb
      | cons d ds ih =>
        intro b hb
        simp only [declsPs, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨n, rfl⟩
        · exact ih _ b hb
    exact fun b hb => this _ _ b (List.mem_reverse.mp hb)
  have hidsB : ∀ j, j ∈ locIds (declsPs a.ctx.locals.size ds).reverse → j ∈ ids := fun j hj => by
    rw [unit_locIds_reverse] at hj; rw [hids]; exact List.mem_reverse.mp hj
  have hbB : binds s7.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    (binds_of_scopes hpb.ctl.scopes).trans (hb1.trans hbD)
  have hnd1 : (locIds ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx)).Nodup := by
    have := hi1.nodup; rwa [hb1, hbD] at this
  have hval' : ∀ j ∈ bi.origins, j ∉ ids := fun j hj hji => by
    have := List.any_eq_false.mp hval j hj
    simp [hji] at this
  have htail : ob.ty ≠ .never → ∃ G X, CorrN p (withScopes s7 (declsSt sOwner ds a).ctx.scopes)
      s7.flow G X (nuOf ((declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx) ob.ctx) cm
      (binds a.ctx) (ob.ctx.drop bs.length) mk := fun hn => by
    obtain ⟨c1, -⟩ := hpD.ok hn
    rw [hbD] at c1
    have c1' := pop_corrN bs.reverse _ ob.ctx hlenB hgo' (by rw [List.length_reverse]; exact c1)
    rw [List.length_reverse] at c1'
    exact ⟨_, _, c1'⟩
  have hrb : ob.ty ≠ .never → RefsBelow (ob.ctx.drop bs.length).length (ob.ctx.drop bs.length) := by
    intro hn e he r hr k hk
    obtain ⟨G, X, ht⟩ := htail hn
    obtain ⟨o, ho, hok⟩ : ∃ o ∈ r.os, o = .loc k ∨ o = .variant k none := by
      rcases hk with hk | hk
      · exact ⟨_, hk, .inl rfl⟩
      · exact ⟨_, hk, .inr rfl⟩
    obtain ⟨id, hid, j, hj, hjo⟩ := (ht.refHolds e he r hr o ho).2 k hok
    refine Nat.lt_of_not_le fun hge => ?_
    have hjB := nuOf_pop bs.reverse _ ob.ctx hlenB hgo' hnsB hlocB k j hj
      (by rw [List.length_reverse]; exact hge)
    have hidS : id ∈ scopeIds s7.ctx :=
      locIds_scopeIds (by rw [hbB, locIds_append]; exact List.mem_append_right _ hid)
    have hidn : ids.contains id = false := by
      cases hc : ids.contains id
      · rfl
      · exfalso
        rw [locIds_append, List.nodup_append] at hnd1
        have : id ∈ locIds (declsPs a.ctx.locals.size ds).reverse := by
          rw [unit_locIds_reverse, ← hids]; exact List.mem_reverse.mpr (by simpa using hc)
        exact hnd1.2.2 id this id hid rfl
    exact hesc id hidS hidn j (hidsB j hjB) hjo
  have hbb : ob.ty ≠ .never → ∀ k, LvIn k (W2.tyOs ob.ty ob.os) →
      k < (ob.ctx.drop bs.length).length := by
    intro hn k hk
    obtain ⟨-, -, -, -, c5⟩ := hpD.ok hn
    rw [hbD] at c5
    obtain ⟨j, hj, hjo⟩ := c5.2.2.1 k hk
    exact Nat.lt_of_not_le fun hge => hval' j hjo (hidsB j (nuOf_pop bs.reverse _ ob.ctx hlenB hgo'
      hnsB hlocB k j hj (by rw [List.length_reverse]; exact hge)))
  have hbnd : ob.ty ≠ .never → KW.Soundness.Ctx.Bnd (ob.ctx.drop bs.length) := fun hn => by
    obtain ⟨G, X, ht⟩ := htail hn
    refine ⟨fun m r hm o ho l hl => ?_, ht.instBnd⟩
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hm
    obtain ⟨hloc, -⟩ := ht.refHolds _ hy r rfl o ho
    cases o with
    | loc k =>
      simp only [W2.Node.lvl, Option.some.injEq] at hl
      subst hl; exact hrb hn _ hy r rfl _ (.inl ho)
    | variant k v =>
      cases v with
      | none =>
        simp only [W2.Node.lvl, Option.some.injEq] at hl
        subst hl; exact hrb hn _ hy r rfl _ (.inr ho)
      | some _ => simp [LocNode] at hloc
    | _ => first | (simp [W2.Node.lvl] at hl; done) | (simp [LocNode] at hloc; done)
  have hosb : ob.ty ≠ .never →
      KW.Soundness.OsBnd (ob.ctx.drop bs.length).length (W2.tyOs ob.ty ob.os) := fun hn o ho l hl => by
    obtain ⟨-, -, -, c4, -⟩ := hpD.ok hn
    have hv := c4.2 o (htos ho)
    cases o with
    | loc k =>
      simp only [W2.Node.lvl, Option.some.injEq] at hl
      subst hl; exact hbb hn _ (.inl ho)
    | variant k v =>
      cases v with
      | none =>
        simp only [W2.Node.lvl, Option.some.injEq] at hl
        subst hl; exact hbb hn _ (.inr ho)
      | some _ => simp [ValNode] at hv
    | _ => first | (simp [W2.Node.lvl] at hl; done) | (simp [ValNode] at hv; done)
  have hreach : W2.Ctx.reachesFrom (ob.ctx.drop bs.length) (ob.ctx.drop bs.length).length
      (W2.tyOs ob.ty ob.os) = false := by
    unfold W2.Ctx.reachesFrom
    rw [List.any_eq_false]
    intro o ho
    by_cases hn : ob.ty = .never
    · have h0 : W2.tyOs ob.ty ob.os = [] := by simp [W2.tyOs, W2.isRefTy, hn]
      rw [h0] at ho
      exact (KW.Soundness.Ctx.reachF_ind (fun _ => False) (fun _ _ h => h.elim) _ []
        (fun _ h => absurd h List.not_mem_nil) o ho).elim
    · have hb := KW.Soundness.OsBnd.reach (hbnd hn) (hosb hn) o ho
      cases hl' : o.lvl with
      | none => simp
      | some m =>
        have := hb m hl'
        simp at this ⊢
        omega
  have hao : armOut p C Δ en pat body =
      some ⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length), ob.arr.map (adrop bs.length),
        W2.tyOs ob.ty ob.os⟩ := by
    simp only [armOut, hbs', hob, hpop, hreach, Bool.false_eq_true, ite_false]
  -- a type for the body that is `!` exactly on a dead path, for `decls_pop`; weir's origins are
  -- the body's (decision 2482)
  let i0 : Check.Info := ⟨if s7.flow.dead = true then .never else
    if ob.ty = .never then .unit else CTy.of ob.ty, bi.eff, bi.origins, bi.owner⟩
  have hp0 : Post p C (declsSt sOwner ds a) (W2.pushBinds bs Δ) cm
      (List.replicate bs.length false ++ mk) ob i0 (withScopes s7 (declsSt sOwner ds a).ctx.scopes) :=
    hpD.retype rfl rfl (fun hn => by
      obtain ⟨-, c2, -, c4, c5⟩ := hpD.ok hn
      refine ⟨hn, ?_, c4, c5⟩
      show (if s7.flow.dead = true then _ else _) = _
      rw [show s7.flow.dead = false from c2]; simp [hn]) (EffLe.refl _)
  have hd0 : i0.ty = .never → (withScopes s7 (declsSt sOwner ds a).ctx.scopes).flow.dead = true := by
    show (if s7.flow.dead = true then _ else _) = _ → s7.flow.dead = true
    cases s7.flow.dead
    · intro h
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · rename_i hn; exact absurd (seq_of_never h) hn
    · intro _; rfl
  have hP := decls_pop sOwner (ie := bi.eff) (bos := W2.tyOs ob.ty ob.os) hrel a Δ mk _ ob
    i0 _ hx hi hp0 hd0 hpop hga (EffLe.refl _) (fun _ hn => htos hn) hrb hbb
  have hsE' : sE = endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endSt, ← endFlow_declsPs]; rfl
  rw [← hsE'] at hP
  have hP' := post_prune hP fun hn => prune_bnd (hbnd hn)
  refine hcont bi os sE _ hos hao (hP'.retype rfl rfl (fun hn => ?_) (EffLe.refl _))
    hnt fun hg r hr t ht hwt => ?_
  · obtain ⟨-, -, c3, c4, -⟩ := hpb.ok hn
    exact ⟨hn, c3, ⟨c4.1, fun n hn => c4.2 n (htos hn)⟩, (hP'.ok hn).2.2.2.2⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hb1' : binds s1.ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx := hb1.trans hbD
    obtain ⟨t', ht', -⟩ := hpb.eff r' hr'
    have hnot := nameLv_not_decl hb1' hx ht'
    exact abortFree_drop _ _ (hab hg r' hr' t ((aLv_decls hb1' hcl1 hnot).2 ht)
      (by rw [hw1]; exact hwt))



theorem mbDecls_names (p : Program) (vd? : Option VariantDecl) (sOs : List Nat) :
    ∀ (bs : List (String × Nat)) (j : Nat),
    (mbDecls p vd? sOs j bs).map (·.1) = (bs.map (·.1)).filter (· != "_")
  | [], _ => rfl
  | (b, bl) :: bs, j => by
    simp only [mbDecls, List.map_append, mbDecls_names p vd? sOs bs (j + 1), List.map_cons,
      List.filter_cons]
    split <;> simp_all

theorem ctl_withScopes {X Y : St} (hc : Ctl p X Y) (sc : List (List (String × Binding)))
    (hb : binds (withScopes X sc).ctx = binds X.ctx) :
    Ctl p (withScopes X sc) (withScopes Y sc) :=
  ⟨⟨hc.keeps.diags, hc.keeps.uid, hc.keeps.mute, hc.keeps.prog, hc.keeps.known,
    hc.keeps.diverging, hc.keeps.reached⟩, rfl, hc.level, hc.withs, hc.guards, hc.pending,
    hc.clause, ⟨hc.locals.size, hc.locals.same⟩, hc.pend, hc.ab, hc.frame, hc.resumeTy,
    fun fr id hf hid hu ho => hc.forig fr id hf hid (by unfold Unbound at hu ⊢; rw [← hb]; exact hu) ho,
    hc.hdr⟩

theorem keep_withScopes {N : List String} {X Y : St} (hk : Keep N X Y)
    (sc sc' : List (List (String × Binding))) (hb : binds (withScopes X sc).ctx = binds X.ctx)
    (hx : ∀ u id, Crossed X.ctx u id → Crossed (withScopes X sc).ctx u id) :
    Keep N (withScopes X sc) (withScopes Y sc') := by
  refine ⟨fun id hid hu ho => ?_, fun u F hF hn id hid hl hu hc ho => ?_,
    fun u F F' hF hF' id hid hl hu hc ho hF0 => ?_⟩
  · rw [hb] at hid
    exact hk.flow id hid (fun x hx => by have := hu x hx; unfold Unnamed at *; rwa [hb] at this) ho
  · rw [hb] at hid
    exact hk.paths u F hF hn id hid hl (fun x hx => by have := hu x hx; rwa [hb] at this)
      (fun h => hc (hx u id h)) ho
  · rw [hb] at hid
    exact hk.old u F F' hF hF' id hid hl (fun x hx => by have := hu x hx; rwa [hb] at this)
      (fun h => hc (hx u id h)) ho hF0

theorem declsSt_winv (o : Check.Owner) : ∀ (ds : List MDecl) (a : St), WInv p a →
    WInv p (declsSt o ds a)
  | [], _, h => h
  | _ :: ds, _, h => declsSt_winv o ds _ (seqDecl_winv h)

theorem declsSt_gw (o : Check.Owner) : ∀ (ds : List MDecl) (a : St),
    (declsSt o ds a).ctx.guards = a.ctx.guards ∧ (declsSt o ds a).ctx.withs = a.ctx.withs
  | [], _ => ⟨rfl, rfl⟩
  | _ :: ds, a => declsSt_gw o ds (seqDecl a _ _ _ _ o)

/-- What `matchBinders` of one arm leaves from `a`, in any binder mode: the declarations `ds`, each
a `let`'s, in one scope (`qs_matchBinders` by value, `qs_matchBindersR` by borrow). -/
abbrev MbSpec (bw : Option Bool) (vd? : Option VariantDecl) (sOs : List Nat) (sOwner : Check.Owner)
    (binders : List (String × Nat)) (ds : List MDecl) (a : St) : Prop :=
  QS (Check.matchBinders bw vd? sOs sOwner binders) a fun ids s' =>
    s' = withScopes (declsSt sOwner ds a) (declsPs a.ctx.locals.size ds :: a.ctx.scopes) ∧
    ids = locIds (declsPs a.ctx.locals.size ds) ∧ (ds.map (·.1)).Nodup

set_option maxHeartbeats 4000000 in
/-- One arm as a frame, whatever its scrutinee and binder mode: its binders `ds`, its body and the end of their
scope keep the frame invariant; with the site lemma's facts, its value has no error type. -/
theorem arm_frameB (hCB : CtlB p n) {bw : Option Bool} {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St} {N : List String}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    {ds : List MDecl} (hmb : MbSpec bw vd? sOs sOwner pat.binders ds a)
    (hnames : ds.map (·.1) = (pat.binders.map (·.1)).filter (· != "_"))
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hwa : WInv p a) (hgb : GSyn a body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hcont : ∀ bi os sE, Ctl p a sE → WInv p sE → Keep N a sE →
      ((codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧ (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∀ d ∈ ds, d.2.1.hasErr = false) →
        bi.ty.hasErr = false) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨hs1, hids, hnd⟩ hm1 _ => ?_)
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsSt_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.arm hwa.stack sOwner ds)
  have hgood : QS (Check.chkBlock n body) s1 fun bi _ =>
      (codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧ (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∀ d ∈ ds, d.2.1.hasErr = false) → bi.ty.hasErr = false := by
    by_cases hH : codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
        (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧ ∀ d ∈ ds, d.2.1.hasErr = false
    · obtain ⟨hwb2, hGB, hkb, hsynb, hself, hg, ⟨sc, hcs⟩, hbt, hte⟩ := hH
      have hx : ∀ d ∈ ds, d.1 ≠ "self" := by
        intro d hd
        have : d.1 ∈ ds.map (·.1) := List.mem_map_of_mem hd
        rw [hnames] at this
        obtain ⟨b, hb, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
        rw [← he]; exact hself b hb
      obtain ⟨sc', -, hgD, hcsD, hbtD⟩ := decls_good (C := C) sOwner ds a sc hx hte hwa hg hcs hbt
      have hg1 : Glob p C s1 := by rw [hs1]; exact { hgD with }
      have hcs1 : CapScope p s1 sc' := by
        intro x hx'; rw [hb1]; exact hcsD x hx'
      have hbt1 : BindTy s1 := by
        intro id hid; rw [hb1] at hid; rw [hs1]; exact hbtD id hid
      exact qs_mono (hGB body hkb s1 sc' hwb2 hsynb hw1 (hgb.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1))
        hg1 hcs1 hbt1) fun _ _ h _ => h
    · exact qs_of fun h => absurd h hH
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hCB body s1 hwb hw1 hgb1) hgood) fun bi s7 ⟨⟨hc7, hw7, hk7, _⟩, hgd⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hsE' : sE = endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endSt, ← endFlow_declsPs]; rfl
  have hbs1 : binds (withScopes s1 (declsSt sOwner ds a).ctx.scopes).ctx = binds s1.ctx := hb1.symm
  have hcD : Ctl p (declsSt sOwner ds a) (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    have := ctl_withScopes hc7 (declsSt sOwner ds a).ctx.scopes hbs1
    rw [hs1] at this; exact this
  have hwD7 : WInv p (withScopes s7 (declsSt sOwner ds a).ctx.scopes) :=
    winv_withScopes (by rw [binds_withScopes_eq s7 s1, hbs1]; exact (seq_ctl_binds hc7).symm) hw7
      (GStack.back (sc := declsPs a.ctx.locals.size ds :: a.ctx.scopes) hwD.stack (by rw [← hs1]; exact hc7))
  have hkD : Keep (W2.fv body) (declsSt sOwner ds a) (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    have hx : ∀ u id, Crossed s1.ctx u id →
        Crossed (withScopes s1 (declsSt sOwner ds a).ctx.scopes).ctx u id := by
      obtain ⟨P', hP'⟩ := declsSt_scopes sOwner ds a
      have hg1 : s1.ctx.guards = a.ctx.guards := by
        rw [hs1]; exact (declsSt_misc sOwner ds a).2.2.2.2
      have hfl : (P' ++ a.ctx.scopes).flatMap List.reverse =
          ([declsPs a.ctx.locals.size ds] ++ a.ctx.scopes).flatMap List.reverse := by
        rw [← hP']; exact hbs1.trans (by rw [hs1]; rfl)
      rw [List.flatMap_append, List.flatMap_append] at hfl
      intro u id h
      exact (Crossed.of_binds (c := s1.ctx) (c' := (withScopes s1 (declsSt sOwner ds a).ctx.scopes).ctx)
        (P := [declsPs a.ctx.locals.size ds]) (P' := P') (A := a.ctx.scopes) rfl
        (by rw [hs1]; rfl) hP' (by rw [hg1]; exact hwa.depthLe) (List.append_cancel_right hfl)).mpr h
    have := keep_withScopes hk7 (declsSt sOwner ds a).ctx.scopes (declsSt sOwner ds a).ctx.scopes hbs1 hx
    rw [hs1] at this; exact this
  obtain ⟨hcE, hwE, hkE⟩ := decls_frame sOwner ds a _ hwa hcD hwD7 hkD
  rw [← hsE'] at hcE hwE hkE
  refine hcont bi os sE hcE hwE (hkE.mono fun y hy => ?_) hgd
  · obtain ⟨hy1, hy2⟩ := mem_filtN hy
    refine hN y hy1 fun b hb hb_ e => ?_
    have : b.1 ∈ ds.map (·.1) := by
      rw [hnames]; exact List.mem_filter.mpr ⟨List.mem_map_of_mem hb, by simpa using hb_⟩
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp this
    exact hy2 d hd (e.trans hde.symm)

/-- One arm as a frame, whatever its scrutinee: its binders, its body and the end of their
scope keep the frame invariant; with the site lemma's facts, its value has no error type. -/
theorem arm_frame (hCB : CtlB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St} {N : List String}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hwa : WInv p a) (hgb : GSyn a body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hcont : ∀ bi os sE, Ctl p a sE → WInv p sE → Keep N a sE →
      ((codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧ (∀ b ∈ pat.binders, b.1 ≠ "self") ∧
        Glob p C a ∧ (∃ sc, CapScope p a sc) ∧ BindTy a ∧
        ∀ d ∈ mbDecls a.prog vd? sOs 0 pat.binders, d.2.1.hasErr = false) →
        bi.ty.hasErr = false) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P :=
  arm_frameB hCB (qs_matchBinders hwa.mute (hwa.prog ▸ hwa.mutFree.prog)) (mbDecls_names _ _ _ _ 0) hK hwb hwa hgb hN hcont


theorem mbDecls_ty (p : Program) (vd : VariantDecl) (sOs : List Nat) :
    ∀ (bs : List (String × Nat)) (j : Nat), j + bs.length = vd.payload.length →
    ∀ d ∈ mbDecls p (some vd) sOs j bs, d.2.1.hasErr = false
  | [], _, _, _, h => nomatch h
  | (b, bl) :: bs, j, hl, d, hd => by
    simp only [List.length_cons] at hl
    simp only [mbDecls, List.mem_append] at hd
    rcases hd with hd | hd
    · split at hd
      · simp only [List.mem_singleton] at hd
        subst hd
        have hj : j < vd.payload.length := by omega
        simp [mbTy, List.getElem?_eq_getElem hj, CTy.of_hasErr]
      · cases hd
    · exact mbDecls_ty p vd sOs bs (j + 1) (by omega) d hd

/-- One arm's `matchArmPat` and `matchBinders` in a binder mode `bw`, its declarations `D vd? a`
from the arm's start `a`: what the arm-loop lemmas read of them. -/
structure ArmB (sty : CTy) (en? : Option EnumDecl) (bw : Option Bool) (nu : Bool) (sOs : List Nat)
    (sOwner : Check.Owner) (pat : Pat) (D : Option VariantDecl → St → List MDecl) : Prop where
  armPat : ∀ s, s.mute = 0 → QS (Check.matchArmPat sty en? bw nu pat) s fun vd? s' => s' = s ∧
    vd? = armVd s.prog en? pat ∧ ((en?.isSome = true ∨ sty = .never) → vd?.isSome = true) ∧
    ∀ vd, vd? = some vd → pat.binders.length = vd.payload.length
  binders : ∀ vd? a, a.mute = 0 → Check.usesMut a.prog = false → MbSpec bw vd? sOs sOwner pat.binders (D vd? a) a
  names : ∀ vd? a, (D vd? a).map (·.1) = (pat.binders.map (·.1)).filter (· != "_")
  ty : ∀ vd a, pat.binders.length = vd.payload.length → ∀ d ∈ D (some vd) a, d.2.1.hasErr = false

/-- A by-value arm (`qs_matchArmPat`, `qs_matchBinders`). -/
theorem armB_none {sty : CTy} {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat} :
    ArmB sty en? none nu sOs sOwner pat fun vd? a => mbDecls a.prog vd? sOs 0 pat.binders where
  armPat _ hm := qs_matchArmPat hm
  binders _ _ hm hum := qs_matchBinders hm hum
  names _ a := mbDecls_names a.prog _ sOs pat.binders 0
  ty vd a hl := mbDecls_ty a.prog vd sOs pat.binders 0 (by rw [Nat.zero_add]; exact hl)

/-- The arm loop's frame invariant from `s2`, after the scrutinee: before the first arm,
nothing; after, the joined flow `jf` from `s2` keeps the frame, and with the site lemma's facts
(`G`) the joined type has no error type. -/
def LoopF (p : Program) (N : List String) (G : Prop) (s2 : St) (e0 : Check.Eff)
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) (st : St) : Prop :=
  EffLe e0 r.1 ∧ ((r.2.2.1 = none ∧ r.2.1 = none ∧ st = s2) ∨
  (∃ jf, r.2.2.1 = some jf ∧ Ctl p s2 (seqReset st jf) ∧ WInv p (seqReset st jf) ∧
    Keep N s2 (seqReset st jf) ∧ (G → ∃ t ow, r.2.1 = some (t, ow) ∧ t.hasErr = false)))

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop as a frame, whatever its binder mode (`ArmB`). -/
theorem step_frameB (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {bw : Option Bool} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    {D : Option VariantDecl → St → List MDecl} (hA : ArmB sty en? bw nu sOs sOwner pat D)
    (hw2 : WInv p s2) (hwb : codeT body = true) (hgb : GSyn s2 body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hG : G → (codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
      (∀ b ∈ pat.binders, b.1 ≠ "self")) ∧
      Glob p C s2 ∧ (∃ sc, CapScope p s2 sc) ∧ BindTy s2 ∧ (en?.isSome = true ∨ sty = .never))
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? bw nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopF p N G s2 e0 b' st' := by
  obtain ⟨he0, hI⟩ := hI
  -- the frame from `s2` to the arm's start
  have hpre : st.mute = 0 ∧ Ctl p s2 (seqReset st s2.flow) ∧ WInv p (seqReset st s2.flow) ∧
      Keep N s2 (seqReset st s2.flow) := by
    rcases hI with ⟨-, -, rfl⟩ | ⟨jf, -, hc, hw, hk, -⟩
    · exact ⟨hw2.mute, Ctl.refl p _, hw2, Keep.refl N _⟩
    · exact ⟨hw.mute, seq_reset_ctl (s4 := seqReset st jf) hc,
        seq_reset_winv (s4 := seqReset st jf) hw2 hc hw, seq_reset_keep (s4 := seqReset st jf) hk⟩
  obtain ⟨hmst, hca, hwa, hka⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (hA.armPat _ hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_frameB (C := C) (a := seqReset st s2.flow) (N := N) hCB (hA.binders _ _ hwa.mute (hwa.prog ▸ hwa.mutFree.prog))
    (hA.names _ _) (fun _ _ => by fr_tac) hwb hwa
    (hgb.mv hca.guards) hN
    fun bi os sE hcE hwE hkE hgood => ?_
  have hc2E : Ctl p s2 sE := hca.trans hcE
  have hk2E : Keep N s2 sE := hka.trans hkE hca hw2
  have hbt : G → bi.ty.hasErr = false := by
    intro g
    obtain ⟨⟨hwb2, hGB, hkb, hsynb, hself⟩, hg, ⟨sc, hcs⟩, hbt, hso⟩ := hG g
    obtain ⟨hg', hcs', hbt'⟩ := seq_good_pre hw2 hg hcs hbt hca
    obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome hso)
    refine hgood ⟨hwb2, hGB, hkb, hsynb, hself, hg', ⟨sc, hcs'⟩, hbt', ?_⟩
    rw [hvd']
    exact hA.ty vd _ (hlen vd hvd')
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
    refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _), Or.inr ⟨sE.flow, rfl, hc2E, hwE, hk2E, fun g => ⟨_, _, rfl, armTy_hasErr (hbt g)⟩⟩⟩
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
      refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _), Or.inr ⟨j, rfl, hc6, hw6, hk6, fun g => ⟨_, _, rfl, armTy_hasErr (hbt g)⟩⟩⟩
    | some tw =>
      obtain ⟨t, ow⟩ := tw
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
        (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
      subst sE' hr
      refine qs_pure ⟨_, rfl, he0.trans (effLe_join_left _ _), Or.inr ⟨j, rfl, hc6, hw6, hk6, fun g => ⟨t', ow', rfl, ?_⟩⟩⟩
      obtain ⟨t0, ow0, h0, h1⟩ := hgj g
      cases h0
      have := CTy.join_hasErr _ _ h1 (armTy_hasErr (f := sE.flow) (hbt g))
      rw [ht'] at this
      exact this

/-- One step of the arm loop as a frame. -/
theorem step_frame (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {N : List String} {G : Prop} {e0 : Check.Eff} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeT body = true) (hgb : GSyn s2 body)
    (hN : ∀ y ∈ W2.fv body, (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ N)
    (hG : G → (codeS1 body = true ∧ GoodB p C n ∧ 3 * wd body + 1 < n ∧ synOK body = true ∧
      (∀ b ∈ pat.binders, b.1 ≠ "self")) ∧
      Glob p C s2 ∧ (∃ sc, CapScope p s2 sc) ∧ BindTy s2 ∧ (en?.isSome = true ∨ sty = .never))
    (hI : LoopF p N G s2 e0 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? none nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopF p N G s2 e0 b' st' :=
  step_frameB hCB armB_none hw2 hwb hgb hN hG hI


/-- What one step of the arm loop reads of the state before it: no arm yet, or the arms' joined
flow `jf` from `s2` keeping the frame invariant (decision 2482). -/
def ArmPre (p : Program) (s2 : St) (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat)
    (st : St) : Prop :=
  (r.2.2.1 = none ∧ r.2.1 = none ∧ st = s2) ∨
    ∃ jf, r.2.2.1 = some jf ∧ Ctl p s2 (seqReset st jf) ∧ WInv p (seqReset st jf)

/-- `ArmPre` of the frame loop's invariant (decision 2482). -/
theorem LoopF.pre {N : List String} {G : Prop} {s2 : St} {e0 : Check.Eff}
    {r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat} {st : St}
    (h : LoopF p N G s2 e0 r st) : ArmPre p s2 r st := by
  rcases h.2 with h | ⟨jf, h1, h2, h3, -⟩
  · exact .inl h
  · exact .inr ⟨jf, h1, h2, h3⟩

/-- A match arm's declarations add fresh locals (decision 2482). -/
theorem FrLive.declsSt (o : Check.Owner) : ∀ (ds : List MDecl) (a : St), WInv p a → FrLive a →
    FrLive (declsSt o ds a)
  | [], _, _, h => h
  | _ :: ds, _, hw, h => FrLive.declsSt o ds _ (seqDecl_winv hw) (FrLive.seqDecl hw h)

/-- A local an arm declares is no older than the arm's start (decision 2482). -/
theorem declsPs_rev_ge {n : Nat} {ds : List MDecl} {id : Nat}
    (h : id ∈ locIds (declsPs n ds).reverse) : n ≤ id := by
  obtain ⟨x, hx⟩ := mem_locIds h
  exact ((declsPs_ids n ds).2 id (locIds_of_mem (List.mem_reverse.mp hx))).1

set_option maxHeartbeats 4000000 in
/-- One arm, whatever its binder mode: its binders `ds`, its body and the end of their scope keep the frame node owned
(decision 2482). -/
theorem arm_frB (hCB : CtlB p n) (hFB : FrB p n) {bw : Option Bool} {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    {ds : List MDecl} (hmb : MbSpec bw vd? sOs sOwner pat.binders ds a)
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeS1 body = true) (hwa : WInv p a)
    (hgb : GSyn a body)
    (hcont : ∀ bi os sE, sE.mute = 0 → sE.ctx.frame = a.ctx.frame → (FrLive a → FrLive sE) →
      QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨hs1, hids, hnd⟩ hm1 _ => ?_)
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsSt_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.arm hwa.stack sOwner ds)
  have hfD : (declsSt sOwner ds a).ctx.frame = a.ctx.frame := (declsSt_misc sOwner ds a).2.2.1
  have hf1 : FrLive a → FrLive s1 := fun h => by
    rw [hs1]; exact FrLive.ctx (s := declsSt sOwner ds a) rfl rfl rfl (FrLive.declsSt sOwner ds a hwa h)
  have hfr1 : s1.ctx.frame = a.ctx.frame := by rw [hs1]; exact hfD
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hCB body s1 (w2T hwb) hw1 hgb1) (hFB body s1 hwb hw1 hgb1))
      fun bi s7 ⟨⟨hc7, hw7, _⟩, hf7⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hfrE : sE.ctx.frame = a.ctx.frame := by rw [hsE]; exact hc7.frame.trans hfr1
  refine hcont bi os sE (by rw [hsE]; exact hm7.trans hw1.mute) hfrE fun h => ?_
  have h7 := hf7 (hf1 h)
  rw [hsE]
  refine FrLive.of_eq (hc7.frame.symm ▸ rfl) (fun fr hfr => endFlow_get fr _ _ fun hm' => ?_) rfl h7
  have hlt := frame_lt hwa (hfr1.symm.trans (hc7.frame.symm.trans hfr))
  have := declsPs_rev_ge hm'
  omega

/-- One arm: its binders, its body and the end of their scope keep the frame node owned
(decision 2482). -/
theorem arm_fr (hCB : CtlB p n) (hFB : FrB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeS1 body = true) (hwa : WInv p a)
    (hgb : GSyn a body)
    (hcont : ∀ bi os sE, sE.mute = 0 → sE.ctx.frame = a.ctx.frame → (FrLive a → FrLive sE) →
      QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P :=
  arm_frB hCB hFB (qs_matchBinders hwa.mute (hwa.prog ▸ hwa.mutFree.prog)) hK hwb hwa hgb hcont

/-- The arm loop's frame-ownership invariant from `s2`, after the scrutinee: before the first
arm, nothing; after, the joined flow `jf` from `s2` keeps the frame node owned (decision 2482). -/
def LoopFr (s2 : St) (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat)
    (st : St) : Prop :=
  ∀ jf, r.2.2.1 = some jf → FrLive s2 → FrLive (seqReset st jf)

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop keeps the frame node owned, whatever its binder mode (decision 2482). -/
theorem step_frB (hCB : CtlB p n) (hFB : FrB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {bw : Option Bool} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    {D : Option VariantDecl → St → List MDecl} (hA : ArmB sty en? bw nu sOs sOwner pat D)
    (hw2 : WInv p s2) (hwb : codeS1 body = true) (hgb : GSyn s2 body)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hF : LoopFr s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? bw nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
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
    (qs_mono (hA.armPat _ hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_frB (a := seqReset st s2.flow) hCB hFB (hA.binders _ _ hwa.mute (hwa.prog ▸ hwa.mutFree.prog)) (fun _ _ => by fr_tac) hwb hwa
    (hgb.mv hca.guards) fun bi os sE hmE hfrE hfE => ?_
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
    exact qs_pure ⟨_, rfl, fun jf hjf h => by cases hjf; exact FrLive.ctx (s := sE) rfl rfl rfl (h2E h)⟩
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

/-- One step of the arm loop keeps the frame node owned (decision 2482). -/
theorem step_fr (hCB : CtlB p n) (hFB : FrB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeS1 body = true) (hgb : GSyn s2 body)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hF : LoopFr s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? none nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopFr s2 b' st' :=
  step_frB hCB hFB armB_none hw2 hwb hgb hI hF

/-! ### The dead frame node across the arms (decision 1722) -/

/-- `endFl` only disowns. -/
theorem endFl_lose (f : Flow) : ∀ (n k j : Nat), (endFl f n k).get j = true → f.get j = true
  | _, 0, _, h => h
  | n, k + 1, j, h => by
    change ((endFl f (n + 1) k).set n false).get j = true at h
    rw [Flow.get_set] at h
    split at h
    · cases h
    · exact endFl_lose f (n + 1) k j h

theorem endFl_get_lt (f : Flow) : ∀ (n k j : Nat), j < n → (endFl f n k).get j = f.get j
  | _, 0, _, _ => rfl
  | n, k + 1, j, h => by
    show ((endFl f (n + 1) k).set n false).get j = _
    rw [Flow.get_set, ite_eq_right (by omega), endFl_get_lt f (n + 1) k j (by omega)]

theorem endFl_orig (f : Flow) : ∀ (n k j : Nat), (endFl f n k).orig j = f.orig j
  | _, 0, _ => rfl
  | n, k + 1, j => endFl_orig f (n + 1) k j

/-- The end of an arm's scope keeps an older local's dead frame node. -/
theorem endSt_stale {a s7 : St} {k f id : Nat} (hf : f < a.ctx.locals.size)
    (h : StaleAll s7 f id) : StaleAll (endSt a k s7) f id :=
  ⟨⟨by show (endFl s7.flow a.ctx.locals.size k).get f = false
       rw [endFl_get_lt _ _ _ _ hf]; exact h.1.1,
    by show f ∈ (endFl s7.flow a.ctx.locals.size k).orig id
       rw [endFl_orig]; exact h.1.2⟩, h.2⟩

/-- An arm's declarations keep the dead frame node (fresh locals). -/
theorem declsSt_stk (o : Check.Owner) : ∀ (ds : List MDecl) (a : St), WInv p a →
    StaleK a (declsSt o ds a)
  | [], _, _ => StaleK.refl _
  | d :: ds, a, hw => fun f id hf hid h =>
    declsSt_stk o ds _ (seqDecl_winv hw) f id hf (by rw [seqDecl_size]; omega)
      (seqDecl_stale (x := d.1) (t := d.2.1) (l := d.2.2.1) (os := d.2.2.2) (o := o) hw hf hid h)

/-- Back to the flow a branch started from keeps the dead frame node. -/
theorem reset_stk {s3 s4 : St} (h : StaleK s3 s4) : StaleK s3 (seqReset s4 s3.flow) :=
  fun f id hf hid hs => ⟨hs.1, (h f id hf hid hs).2⟩

set_option maxHeartbeats 4000000 in
/-- One arm assigning nothing, whatever its binder mode: its binders `ds`, its body and the end of their scope keep the dead
frame node (decision 1722). -/
theorem arm_stkB (hCB : CtlB p n) {bw : Option Bool} {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    {ds : List MDecl} (hmb : MbSpec bw vd? sOs sOwner pat.binders ds a)
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hab : asgs body = []) (hwa : WInv p a)
    (hgb : GSyn a body) (hq : GuardsQ a)
    (hcont : ∀ bi os sE, sE.mute = 0 → StaleK a sE → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hwa.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono hmb fun ids s1 ⟨hs1, hids, hnd⟩ hm1 _ => ?_)
  have hbD : binds (declsSt sOwner ds a).ctx = (declsPs a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    declsSt_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsSt sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  have hwD := declsSt_winv sOwner ds a hwa
  have hw1 : WInv p s1 := by
    rw [hs1]; exact winv_withScopes (by rw [← hs1, hb1]) hwD (GStack.arm hwa.stack sOwner ds)
  have hfD : (declsSt sOwner ds a).ctx.frame = a.ctx.frame := (declsSt_misc sOwner ds a).2.2.1
  have hlD : a.ctx.locals.size ≤ (declsSt sOwner ds a).ctx.locals.size :=
    (declsSt_misc sOwner ds a).1.1
  have hst1 : StaleK a s1 := by rw [hs1]; exact declsSt_stk sOwner ds a hwa
  have hgb1 : GSyn s1 body := hgb.mv (by rw [hs1]; exact (declsSt_gw sOwner ds a).1)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (hCB body s1 hwb hw1 hgb1) fun bi s7 ⟨hc7, hw7, _, hst7⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPs a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hc7.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPs_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd (hm7.trans hw1.mute) hw7.mutFree.muts hsc7 hndps) fun os sE ⟨_, hsE, _⟩ _ _ => ?_)
  have hsE' : sE = endSt a ds.length (withScopes s7 (declsSt sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endSt, ← endFlow_declsPs]; rfl
  refine hcont bi os sE (by rw [hsE]; exact hm7.trans hw1.mute) fun f id hf hid h => ?_
  have h1 := hst1 f id hf hid h
  have hq1 : GuardsQ s1 := fun g hg => hq g (by
    rw [hs1] at hg; rw [← (declsSt_misc sOwner ds a).2.2.2.2]; exact hg)
  have h7 := hst7 hab hq1 f id (by rw [hs1]; exact hfD.trans hf)
    (by rw [hs1]; exact Nat.lt_of_lt_of_le hid hlD) h1
  rw [hsE']
  exact endSt_stale (hwa.frame f hf).1 h7

/-- One arm assigning nothing: its binders, its body and the end of their scope keep the dead
frame node (decision 1722). -/
theorem arm_stk (hCB : CtlB p n) {vd? : Option VariantDecl}
    {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {a : St}
    {β : Type} {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop}
    (hK : ∀ bi os, Fr (K bi os)) (hwb : codeT body = true) (hab : asgs body = []) (hwa : WInv p a)
    (hgb : GSyn a body) (hq : GuardsQ a)
    (hcont : ∀ bi os sE, sE.mute = 0 → StaleK a sE → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P :=
  arm_stkB hCB (qs_matchBinders hwa.mute (hwa.prog ▸ hwa.mutFree.prog)) hK hwb hab hwa hgb hq hcont

/-- The arm loop's dead-frame invariant from `s2`, after the scrutinee: after an arm, the joined
flow `jf` from `s2` keeps the dead frame node (decision 1722). -/
def LoopK (s2 : St) (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat)
    (st : St) : Prop :=
  ∀ jf, r.2.2.1 = some jf → StaleK s2 (seqReset st jf)

set_option maxHeartbeats 4000000 in
/-- One step of the arm loop over an arm assigning nothing keeps the dead frame node, whatever
its binder mode (decision 1722). -/
theorem step_stkB (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {bw : Option Bool} {nu : Bool} {sOs : List Nat}
    {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    {D : Option VariantDecl → St → List MDecl} (hA : ArmB sty en? bw nu sOs sOwner pat D)
    (hw2 : WInv p s2) (hwb : codeT body = true) (hab : asgs body = []) (hgb : GSyn s2 body)
    (hq : GuardsQ s2)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? bw nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders bw vd? sOs sOwner pat.binders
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
    (qs_mono (hA.armPat _ hmst) fun vd? st1 ⟨hst1, _⟩ _ _ => ?_)
  subst st1
  qs_bindc; apply qs_modifyFlow; intro _ _
  refine arm_stkB (a := seqReset st s2.flow) hCB (hA.binders _ _ hwa.mute (hwa.prog ▸ hwa.mutFree.prog)) (fun _ _ => by fr_tac) hwb hab hwa
    (hgb.mv hca.guards) (hq.ctl hca) fun bi os sE hmE hsE => ?_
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

/-- One step of the arm loop over an arm assigning nothing keeps the dead frame node
(decision 1722). -/
theorem step_stk (hCB : CtlB p n) {l : Nat} {sty : CTy}
    {en? : Option EnumDecl} {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat}
    {body : Expr} {s2 : St} {eff : Check.Eff}
    {joined : Option (CTy × Check.Owner)} {jflow : Option Flow} {jos : List Nat} {st : St}
    (hw2 : WInv p s2) (hwb : codeT body = true) (hab : asgs body = []) (hgb : GSyn s2 body)
    (hq : GuardsQ s2)
    (hI : ArmPre p s2 (eff, joined, jflow, jos) st)
    (hK : LoopK s2 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty en? none nu pat
      Check.modifyFlow fun _ => s2.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopK s2 b' st' :=
  step_stkB hCB armB_none hw2 hwb hab hgb hq hI hK

/-- Joining contexts keeps the names. -/
theorem ctx_join_names {p : Program} : ∀ {Γ Δ J : W2.Ctx}, W2.Ctx.join p Γ Δ = some J →
    J.map (·.1) = Γ.map (·.1)
  | [], [], J, h => by simp only [W2.Ctx.join, Option.some.injEq] at h; subst h; rfl
  | (x, a) :: Γ, (y, b) :: Δ, J, h => by
    simp only [W2.Ctx.join] at h
    split at h
    · split at h
      · rename_i e r _ hr
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.map_cons, ctx_join_names hr]
      · cases h
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [W2.Ctx.join] at h

/-- Joining one more arm, as `seq_if_live` joins the second branch of an `if`; weir's origins are
both sides' (decision 2482). -/
theorem join_step {s3 s4 s5 : St} {j : Flow} {Δ : W2.Ctx} {cm : Int} {mk : List Bool}
    {ot oe : W2.Out} {ti fi : Check.Info} {ty : CTy}
    (hpt : Post p C s3 Δ cm mk ot ti s4) (hpe : Post p C (seqReset s4 s3.flow) Δ cm mk oe fi s5)
    (hj : SeqMerge s5 s4.flow s5.flow j) (hgt : Soundness.Ctx.GLe p ot.ctx Δ)
    (hge : Soundness.Ctx.GLe p oe.ctx Δ) (hnt : ti.ty ≠ .err) (hnf : fi.ty ≠ .err)
    (hjt : ti.ty.join fi.ty = some ty) (hnm : NoMdFields p) :
    ∃ o, W2.joinOut p ot oe = some o ∧ o.arr = ot.arr ++ oe.arr ∧
      (o.ty ≠ .never → Corr p (seqReset s5 j) j (Guarded (seqReset s5 j)) cm (binds s3.ctx) o.ctx mk ∧
        j.dead = false ∧ ty = CTy.of o.ty ∧ (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
        PhiVal (seqReset s5 j) (nuOf (binds s3.ctx) o.ctx) (ti.origins ++ fi.origins) o.ty o.os) := by
  have hc4 := hpt.ctl
  have hc4' := seq_reset_ctl hc4
  have hc5 := hpe.ctl
  have hp5 : s5.prog = p := hpe.winv.prog
  have hb4 := seq_ctl_binds hc4'
  have hmv5 : ∀ {F : Flow} {Γ : W2.Ctx}, Corr p s5 F (Guarded s5) cm (binds s3.ctx) Γ mk →
      Corr p (seqReset s5 j) F (Guarded (seqReset s5 j)) cm (binds s3.ctx) Γ mk :=
    fun h => corr_G (G := Guarded s5) (fun _ h' => h')
      (CorrN.X_mono (X := DeadH p s5 _) (fun _ hd => hd.of_locals fun _ hj => ⟨hj, rfl⟩)
        (corr_ctx (s := s5) (s' := seqReset s5 j) rfl rfl rfl h))
  have hmv4 : ∀ {F : Flow} {Γ : W2.Ctx}, Corr p s4 F (Guarded s4) cm (binds s3.ctx) Γ mk →
      Corr p s5 F (Guarded s5) cm (binds s3.ctx) Γ mk := fun h => by
    obtain ⟨hcl, hccl, hcg, -⟩ := seq_reset_back hc4 hc5
    refine corr_G (fun id h' => ?_) (corr_ext hcl hccl hc5.frame h (fun _ _ h => by
      rw [seq_ctl_binds hc5]; exact h) hc5.hdr)
    unfold Guarded at h' ⊢; rw [← hcg]; exact h'
  by_cases hnt' : ot.ty = .never
  · refine ⟨⟨oe.ty, oe.ctx, ot.arr ++ oe.arr, oe.os⟩, by simp [W2.joinOut, hnt'], rfl, fun hn => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := hpe.ok hn
    obtain ⟨hd, h1, h2⟩ := hj.right c2 hp5
    rw [hb4] at c1 c5
    exact ⟨hmv5 (seq_corr_flow (corrX_exNil c1) h1 h2 fun id _ _ ho => hj.orig_r c2 id _ ho), hd,
      seq_join_of c4.1 hnt (Or.inl (c3 ▸ hjt)), c4,
      (c5.mono fun _ h => List.mem_append_right _ h).of_ctx rfl rfl⟩
  by_cases hne' : oe.ty = .never
  · refine ⟨⟨ot.ty, ot.ctx, ot.arr ++ oe.arr, ot.os⟩, by simp [W2.joinOut, hnt', hne'], rfl, fun hn => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := hpt.ok hn
    obtain ⟨hd, h1, h2⟩ := hj.left c2 hp5
    exact ⟨hmv5 (seq_corr_flow (hmv4 (corrX_exNil c1)) h1 h2 fun id _ _ ho => hj.orig_l c2 id _ ho), hd,
      seq_join_of c4.1 hnf (Or.inr (c3 ▸ hjt)), c4,
      (c5.mono fun _ h => List.mem_append_left _ h).of_ctx hc5.clause hc5.frame⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := hpt.ok hnt'
  obtain ⟨d1, d2, d3, d4, d5⟩ := hpe.ok hne'
  have hty1 : ty = CTy.of oe.ty := seq_join_of d4.1 hnt (Or.inl (d3 ▸ hjt))
  have hty2 : ty = CTy.of ot.ty := seq_join_of c4.1 hnf (Or.inr (c3 ▸ hjt))
  have heq : ot.ty = oe.ty := seq_of_inj (hty2.symm.trans hty1)
  rcases hj with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hjd, hjg, hag, -, hjo⟩
  · rw [c2] at h; cases h
  · rw [d2] at h; cases h
  rw [hb4] at d1 d5
  obtain ⟨J, hJ, hcJ⟩ := seq_corr_join (s := seqReset s5 j) (fun id l hl hm => hag id l hl
      (by rw [hp5]; exact hm)) hjg hjo hnm ot.ctx oe.ctx Δ _ _ cm cm (hmv5 (hmv4 (corrX_exNil c1)))
      (hmv5 (corrX_exNil d1)) hgt hge
  refine ⟨⟨ot.ty, J, ot.arr ++ oe.arr, ot.os ++ oe.os⟩, by simp [W2.joinOut, hne', heq, hJ], rfl, fun _ => ?_⟩
  have hmx : max cm cm = cm := by omega
  rw [hmx] at hcJ
  refine ⟨hcJ, hjd, hty2, ⟨c4.1, fun n hn => (List.mem_append.mp hn).elim (c4.2 n) (d4.2 n)⟩, ?_⟩
  have hnt : ot.ctx.map (·.1) = Δ.map (·.1) := Soundness.Ctx.GLe.names hgt
  have hne : oe.ctx.map (·.1) = Δ.map (·.1) := Soundness.Ctx.GLe.names hge
  have hnJ : J.map (·.1) = ot.ctx.map (·.1) := ctx_join_names hJ
  rw [nuOf_names _ hnt] at c5
  rw [nuOf_names _ hne] at d5
  show PhiVal _ (nuOf (binds s3.ctx) J) _ _ _
  rw [nuOf_names _ (hnJ.trans hnt)]
  exact (c5.of_ctx hc5.clause hc5.frame).app (heq ▸ d5) fun x hx =>
    hx.elim (List.mem_append_left _) (List.mem_append_right _)

/-- The arm loop's simulation invariant, from the state `s1` after the scrutinee, in its
outcome's context `Δ`: before the first arm nothing; after, `W2.armOuts` of the arms done joins
(`W2.joinArms`) to an outcome weir's joined flow `jf`, type `t` and gathered origins realise
(decision 2482). -/
def LoopS (p : Program) (C : W2.Cert) (en : EnumDecl) (Δ : W2.Ctx) (cm : Int) (mk : List Bool)
    (s1 : St) (e0 : Check.Eff) (ng : Prop) (done : List (Pat × Expr))
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) (st : St) : Prop :=
  ∃ os, W2.armOuts p C Δ en (done.map (·.1)) (done.map (·.2)) = some os ∧ EffLe e0 r.1 ∧
    ((os = [] ∧ r.2.2.1 = none ∧ r.2.1 = none ∧ st = s1) ∨
     (∃ o os' J t ow jf, os = o :: os' ∧ W2.joinArms p o os' = some J ∧ r.2.1 = some (t, ow) ∧
       r.2.2.1 = some jf ∧ t.hasErr = false ∧
       Post p C s1 Δ cm mk J ⟨t, r.1, r.2.2.2, ow⟩ (seqReset st jf) ∧ (ng → SeqArrOk p s1 J.arr)))

/-- `ArmPre` of the simulation loop's invariant (decision 2482). -/
theorem LoopS.pre {en : EnumDecl} {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {s1 : St}
    {e0 : Check.Eff} {ng : Prop} {done : List (Pat × Expr)}
    {r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat} {st : St}
    (h : LoopS p C en Δ cm mk s1 e0 ng done r st) : ArmPre p s1 r st := by
  obtain ⟨_, _, _, h⟩ := h
  rcases h with ⟨-, h1, h2, h3⟩ | ⟨_, _, _, _, _, jf, -, -, -, hjf, -, hpJ, -⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨jf, hjf, hpJ.ctl, hpJ.winv⟩

set_option maxHeartbeats 8000000 in
/-- One step of the arm loop, simulated. -/
theorem step_sim (hB : SimB p C n) (hGB : GoodB p C n) {l : Nat} {sty : CTy} {en : EnumDecl}
    {nu : Bool} {sOs : List Nat} {sOwner : Check.Owner} {pat : Pat} {body : Expr} {s1 : St}
    {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {e0 : Check.Eff} {ng : Prop}
    {done : List (Pat × Expr)} {eff : Check.Eff} {joined : Option (CTy × Check.Owner)}
    {jflow : Option Flow} {jos : List Nat} {st : St}
    (hi1 : Inv p C s1 Δ cm mk) {ng0 : Bool} {gf : Nat} (hgh : GH p C s1 Δ mk ng0 gf)
    (hgf : gf ≤ n - 1 - 3 * wd body) (hngB : ng0 = true → noGuard body = true)
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hngg : ng → noGuard body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body)
    (hgi : GImm s1 Δ mk (hasGuard body) (bfree body) (Check.takesPayload body))
    (hty : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.tyW2 t = true)
    (hI : LoopS p C en Δ cm mk s1 e0 ng done (eff, joined, jflow, jos) st)
    (hF : LoopFr s1 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty (some en) none nu pat
      Check.modifyFlow fun _ => s1.flow
      let ids ← Check.matchBinders none vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧ LoopS p C en Δ cm mk s1 e0 ng (done ++ [(pat, body)]) b' st' := by
  obtain ⟨os0, hos0, he0, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Inv p C (seqReset st s1.flow) Δ cm mk ∧ Ctl p s1 (seqReset st s1.flow) := by
    rcases hI with ⟨-, -, -, rfl⟩ | ⟨o, os', J, t, ow, jf, -, -, -, hjf, -, hpJ, -⟩
    · exact ⟨hi1.mute, hi1, Ctl.refl p _⟩
    · exact ⟨hpJ.winv.mute, seq_inv_reset (s4 := seqReset st jf) hi1 hpJ.ctl hpJ.winv
          fun h => FrLive.reset (s4 := seqReset st jf) hpJ.ctl.frame h (hF jf hjf h),
        seq_reset_ctl (s4 := seqReset st jf) hpJ.ctl⟩
  obtain ⟨hmst, hia, hca⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome (Or.inl rfl))
  subst hvd'
  have hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd := hvd.symm
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hdone : (done ++ [(pat, body)]).map (·.1) = done.map (·.1) ++ [pat] ∧
      (done ++ [(pat, body)]).map (·.2) = done.map (·.2) ++ [body] := by simp
  refine arm_sim (a := seqReset st s1.flow) (Δ := Δ) hB hGB (fun _ _ => by fr_tac) hkb hwb hsynb habb
    hself hvis hasg (hgi.st hca.guards hca.clause) hia
    (hgh.ctlS hca (Nat.le_refl _) id) hgf hngB hf
    (hlen vd rfl)
    (hty vd (List.mem_of_find?_eq_some hf)) fun bi os sE o' hos hao hpa hnt harr => ?_
  subst hos
  have hos1 : W2.armOuts p C Δ en ((done ++ [(pat, body)]).map (·.1))
      ((done ++ [(pat, body)]).map (·.2)) = some (os0 ++ [o']) := by
    rw [hdone.1, hdone.2, armOuts_snoc _ _ (by simp), hos0, Option.bind_some, hao]; rfl
  have hharr : ng → SeqArrOk p (seqReset st s1.flow) o'.arr := fun h => harr (hngg h)
  qs_bindc; apply qs_getFlow; intro _ _
  rcases hI with ⟨rfl, rfl, rfl, rfl⟩ | ⟨o, os', J, t, ow, jf, rfl, hJ, rfl, rfl, ht, hpJ, hJarr⟩
  · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchFlow_none fun _ _ => ?_)
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_matchJoin_none fun _ _ => ?_)
    refine qs_pure ⟨_, rfl, _, hos1, he0.trans (effLe_join_left _ _), Or.inr
      ⟨o', [], o', _, bi.owner, sE.flow, rfl, rfl, rfl, rfl, armTy_hasErr hnt, ?_, hharr⟩⟩
    exact hpa.retype rfl rfl (fun hn => ⟨hn, by rw [armTy_live (hpa.ok hn).2.1]; exact (hpa.ok hn).2.2.1,
      (hpa.ok hn).2.2.2.1, (hpa.ok hn).2.2.2.2.mono fun _ h => List.mem_append_right _ h⟩)
      (effLe_join_right _ _)
  · have hmE : sE.mute = 0 := hpa.winv.mute
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchFlow_some hmE) fun r sE' ⟨hsE', j, hr, hj⟩ _ _ => ?_)
    subst sE' hr
    refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
      (qs_mono (qs_matchJoin_some hmE) fun r sE' ⟨hsE', t', ow', ht', hr⟩ _ _ => ?_)
    subst sE' hr
    have hgall := Soundness.armOuts_gle' (p := p) (C := C) _ _ hos1
    have hgJ' := Soundness.joinArms_gle (p := p) hJ fun x hx => hgall x (List.mem_append_left _ hx)
    have hgJ : Soundness.Ctx.GLe p J.ctx Δ := hgJ'.1
    have hgo : Soundness.Ctx.GLe p o'.ctx Δ := (hgall o' (by simp)).1
    obtain ⟨J', hJ', harr', hok⟩ := join_step (s4 := seqReset st jf) hpJ hpa.deadTy hj hgJ hgo
      (CTy.ne_err_of_hasErr ht) (CTy.ne_err_of_hasErr (armTy_hasErr hnt)) ht' hi1.decl.fieldsMd
    have hpJ' := seq_if_post (i := ⟨t', eff.join bi.eff, jos ++ bi.origins, ow'⟩) hi1.winv hpJ hpa.deadTy hj
      harr' hok
      (effLe_join_left _ _) (effLe_join_right _ _)
    refine qs_pure ⟨_, rfl, o :: (os' ++ [o']), by rw [hos1]; rfl,
      he0.trans (effLe_join_left _ _), Or.inr
      ⟨o, os' ++ [o'], J', t', ow', j, rfl, by rw [joinArms_snoc, hJ, Option.bind_some, hJ'], rfl, rfl,
        ?_, hpJ', fun h => ?_⟩⟩
    · have := CTy.join_hasErr _ _ ht (armTy_hasErr (f := sE.flow) hnt)
      rw [ht'] at this; exact this
    · rw [harr']
      exact seq_arrOk_cat (hJarr h) hca (hharr h)

end arm

/-! ## `match x { pats => bodies }` by value -/

section top
variable {p : Program} {C : W2.Cert} {n : Nat}

theorem exprsInW2_mem : ∀ {es : List Expr}, codesS1 es = true → ∀ e ∈ es, codeS1 e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [codesS1, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact exprsInW2_mem h.2 e' he

theorem exprsT_mem : ∀ {es : List Expr}, codesT es = true → ∀ e ∈ es, codeT e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [codesT, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact exprsT_mem h.2 e' he

/-- A name an arm's body uses free that none of its binders (`_` binds nothing) binds is free in
the `match`. -/
theorem armsFv_mem : ∀ {pats : List Pat} {bodies : List Expr} {pat : Pat} {body : Expr} {y : String},
    (pat, body) ∈ pats.zip bodies → y ∈ W2.fv body →
    (∀ b ∈ pat.binders, b.1 ≠ "_" → y ≠ b.1) → y ∈ W2.armsFv pats bodies
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _ => by simp at h
  | q :: pats, b :: bodies, pat, body, y, h, hy, hb => by
    simp only [W2.armsFv, List.mem_append, List.mem_filter]
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left
      refine ⟨hy, ?_⟩
      by_cases hy_ : y = "_"
      · simp [hy_]
      · simp only [Bool.or_eq_true, beq_iff_eq, hy_, false_or, Bool.not_eq_true',
          List.any_eq_false, beq_iff_eq]
        intro c hc e
        exact hb c hc (by rw [e]; exact hy_) e.symm
    · exact Or.inr (armsFv_mem h hy hb)

theorem match_frame_pre {s1 s2 : St} {N : List String} {c : Bool} (hw : WInv p s1)
    (h : s2 = if c = true then seqDead s1 else s1) :
    Ctl p s1 s2 ∧ WInv p s2 ∧ Keep N s1 s2 := by
  subst h
  split
  · exact ⟨seq_ctl_dead p _, seq_winv_dead hw, seq_keep_dead N _⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl N _⟩

/-- `match_frame_pre`'s dead frame node. -/
theorem match_stk_pre {s1 s2 : St} {c : Bool} (h : s2 = if c = true then seqDead s1 else s1) :
    StaleK s1 s2 := by
  subst h
  split
  · exact seq_stk_dead _
  · exact StaleK.refl _

/-- An operand of a list assigning nothing assigns nothing. -/
theorem match_asgs_mem : ∀ {es : List Expr}, asgsL es = [] → ∀ e ∈ es, asgs e = []
  | [], _, _, h => nomatch h
  | b :: bs, h, a, ha => by
    simp only [asgsL, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact match_asgs_mem h.2 a ha

/-- An arm's body keeps `GSyn` from where the `match` started. -/
theorem match_gsyn_body {s s2 : St} {l : Nat} {b : Option Bool} {x body : Expr} {pats : List Pat}
    {bodies : List Expr} (hgs : GSyn s (.match_ l b x pats bodies)) (hc : Ctl p s s2)
    (hb : body ∈ bodies) : GSyn s2 body :=
  hgs.sub hc.guards
    (fun h => synOKL_mem (by simp only [synOK, Bool.and_eq_true] at h; exact h.1.2) body hb)
    (fun h => by
      cases b with
      | none => simp only [noGuard, Bool.and_eq_true] at h; exact noGuardL_mem h.2 body hb
      | some _ => simp only [noGuard, Bool.and_eq_true] at h; exact noGuardL_mem h.2 body hb)

set_option maxHeartbeats 8000000 in
theorem ctlK_match (hCE : CtlE p n) (hCB : CtlB p n) : ∀ (l : Nat) (x : Expr) (pats : List Pat)
    (bodies : List Expr), CtlAt p (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro l x pats bodies s hw hwi hgs
  have hm := hwi.mute
  simp only [codeT, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨hlen, hwx⟩, hwbs⟩ := hw
  have hfx : ∀ y ∈ W2.fv x, y ∈ W2.fv (.match_ l none x pats bodies) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hwi.prog ▸ hwi.mutFree.prog) (fr_chkExpr' n x) (qs_mono (hCE x s (w2T hwx) hwi (hgs.sub rfl (by gpart) (by gpart)))
      fun ix s1 ⟨hc1, hw1, hk1, hst1⟩ => ?_))
  intro hm1 _
  dsimp only
  have hasg : asgs (.match_ l none x pats bodies) = [] → asgs x = [] ∧ asgsL bodies = [] :=
    fun h => by simpa only [asgs, List.append_eq_nil_iff] using h
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, _, _, _⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, hk2⟩ := match_frame_pre (N := W2.fv (.match_ l none x pats bodies)) hw1 hs2
  have hk12 := (hk1.mono hfx).trans hk2 hc1 hwi
  have hc12 := hc1.trans hc2
  have hst12 : asgs (.match_ l none x pats bodies) = [] → GuardsQ s → StaleK s s2 := fun h hq =>
    (hst1 (hasg h).1 hq).trans hc1 (match_stk_pre hs2)
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure ⟨hc12.trans (seq_ctl_dead p _), seq_winv_dead hw2,
      hk12.trans (seq_keep_dead _ _) hc12 hwi, fun h hq => (hst12 h hq).trans hc12 (seq_stk_dead _)⟩
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st ∧
          (asgsL bodies = [] → GuardsQ s2 → LoopK s2 r st))
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2
          ⟨⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩, fun _ _ _ h => nomatch h⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL ⟨hI, hK⟩
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      have hgb := match_gsyn_body hgs hc12 hbm
      refine qs_mono (qs_and (step_frame (C := {}) hCB hw2 (exprsT_mem hwbs body hbm) hgb
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun h => h.elim) hI)
        (Q := fun r st' => asgsL bodies = [] → GuardsQ s2 → ∃ b', r = .yield b' ∧ LoopK s2 b' st')
        (fun hq hn hg => step_stk hCB hw2 (exprsT_mem hwbs body hbm) (match_asgs_mem hn body hbm) hgb
          hg hI.pre (hK hn hg) hq))
        fun r st' ⟨⟨b', hr, hI'⟩, h2⟩ => ⟨b', hr, hI', fun hn hg => by
          obtain ⟨b'', hr', hK'⟩ := h2 hn hg
          subst hr; cases hr'; exact hK'⟩
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      obtain ⟨hI, hK⟩ := hI
      rcases hI with ⟨-, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, hc3, hw3, hk3, -⟩⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure ⟨hc12, hw2, hk12, hst12⟩
      · dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure ⟨hc12.trans hc3, hw3, hk12.trans hk3 hc12 hwi,
          fun h hq => (hst12 h hq).trans hc12 (hK (hasg h).2 (hq.ctl hc12) jf rfl)⟩

theorem wd_match_body {l : Nat} {x : Expr} {pats : List Pat} {bodies : List Expr} {body : Expr}
    (hb : body ∈ bodies) (hk : 3 * wd (.match_ l none x pats bodies) < n + 2) :
    3 * wd body + 1 < n := by
  have := wd_le_wdL bodies hb
  simp only [wd] at hk
  have := Nat.le_max_right (wd x) (wdL bodies)
  omega

/-- A scrutinee type `matchCover` accepts quietly without an error type: `!` or an enum it
found. -/
theorem cover_some {sty : CTy} {en? : Option EnumDecl} {s1 : St} {pats : List Pat}
    (hne : sty.hasErr = false) (hnev : (sty == .never) = true → en? = none)
    (henum : ∀ n, sty = .enum n → ∃ en, Check.enumDecl s1.prog n = some en ∧ en? = some en ∧
      ∀ v ∈ en.variants, ∃ pat ∈ pats, pat.variant = v.name)
    (hnon : (sty == .never) = false → (sty == .err) = false → ∃ n, sty = .enum n) :
    en?.isSome = true ∨ sty = .never := by
  cases sty
  case never => exact Or.inr rfl
  case err => simp [CTy.hasErr] at hne
  case enum m =>
    obtain ⟨en, -, h, -⟩ := henum m rfl
    exact Or.inl (by simp [h])
  all_goals
    obtain ⟨m, hm⟩ := hnon rfl rfl
    cases hm

set_option maxHeartbeats 8000000 in
theorem goodK_match (hCE : CtlE p n) (hGE : GoodE p C n) (hCB : CtlB p n) (hGB : GoodB p C n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l none x pats bodies) < n + 2 →
      GoodAt p C (Check.chkKind (n + 1)) (.match_ l none x pats bodies) := by
  intro l x pats bodies hk s sc hw hsyn hwi hgs hg hcs hbt
  have hm := hwi.mute
  have hkx : 3 * wd x < n := by
    simp only [wd] at hk; have := Nat.le_max_left (wd x) (wdL bodies); omega
  simp only [codeS1, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hlen, hwx⟩, hwbs⟩, -⟩ := hw
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn
  obtain ⟨⟨hsynx, hsynbs⟩, hself⟩ := hsyn
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hwi.prog ▸ hwi.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (hCE x s (w2T hwx) hwi
        (hgs.sub rfl (by gpart) (by gpart)))
      (hGE x hkx s sc hwx hsynx hwi (hgs.sub rfl (by gpart) (by gpart)) hg hcs hbt))
      fun ix s1 ⟨⟨hc1, hw1, _, _⟩, hnx⟩ => ?_))
  intro hm1 _
  dsimp only
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, _, hnev, henum, hnon⟩ hm2 _ => ?_)
  obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
  have hc12 := hc1.trans hc2
  obtain ⟨hg2, hcs2, hbt2⟩ := seq_good_pre hwi hg hcs hbt hc12
  have hso := cover_some hnx hnev henum hnon
  split
  · qs_bindc; apply qs_modifyFlow; intro _ _
    exact qs_pure rfl
  · qs_bindc; apply qs_getFlow; intro _ _
    refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
      (qs_mono (unit_qs_forIn (pats.zip bodies)
        (fun _ r st => LoopF p (W2.fv (.match_ l none x pats bodies)) True s2 ix.eff r st)
        (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2 ⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        fun r st hI _ _ => ?_)
    · intro done a rest r st hL hI
      obtain ⟨pat, body⟩ := a
      obtain ⟨eff, joined, jflow, jos⟩ := r
      have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
      have hbm := (List.of_mem_zip hmem).2
      exact step_frame (C := C) hCB hw2 (w2T (exprsInW2_mem hwbs body hbm)) (match_gsyn_body hgs hc12 hbm)
        (fun y hy hb => by
          simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
        (fun _ => ⟨⟨exprsInW2_mem hwbs body hbm, hGB, wd_match_body hbm hk, synOKL_mem hsynbs body hbm,
          fun b hb => hself pat (List.of_mem_zip hmem).1 b hb⟩, hg2, ⟨sc, hcs2⟩, hbt2, hso⟩) hI
    · obtain ⟨eff, joined, jflow, jos⟩ := r
      rcases hI with ⟨-, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, -, -, -, hgj⟩⟩
      · dsimp only
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure (by split <;> rfl)
      · obtain ⟨t, ow, rfl, ht⟩ := hgj trivial
        dsimp only
        qs_bindc; apply qs_modifyFlow; intro _ _
        qs_bindc; apply qs_getFlow; intro _ _
        exact qs_pure (by split; rfl; exact ht)

theorem of_enum : ∀ {t : Ty} {n : String}, W4.tyW4 t = true → CTy.of t = .enum n → t = .enum n := by
  intro t n ht h
  cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2]

theorem of_ne_never : ∀ {t : Ty}, W4.tyW4 t = true → (CTy.of t == .never) = false := by
  intro t ht; cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2] <;> rfl

theorem of_ne_err : ∀ {t : Ty}, W4.tyW4 t = true → (CTy.of t == .err) = false := by
  intro t ht; cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2] <;> rfl

theorem payload_tyW2 {en : EnumDecl} {nm : String} (hw : FragW4R p)
    (he : Check.enumDecl p nm = some en) : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.tyW2 t = true := by
  intro vd hvd t ht
  have := (fragR_enum hw en (List.mem_of_find?_eq_some he)).2 vd hvd t ht
  cases t <;> simp_all [W2.payloadW2, W2.tyW2]

/-- An operand's assigned names are among its list's. -/
theorem asgsL_mem_sub : ∀ {es : List Expr} {e : Expr}, e ∈ es → ∀ y ∈ asgs e, y ∈ asgsL es
  | [], _, h, _, _ => nomatch h
  | b :: bs, e, h, y, hy => by
    simp only [asgsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hy
    · exact .inr (asgsL_mem_sub h y hy)

theorem disj_sub {A A' B : List String} (h : disj A B = true) (hs : ∀ y ∈ A', y ∈ A) :
    disj A' B = true := by
  simp only [disj, List.all_eq_true] at h ⊢; exact fun y hy => h y (hs y hy)

theorem bfreeL_mem : ∀ {es : List Expr}, bfreeL es = true → ∀ e ∈ es, bfree e = true
  | [], _, _, h => nomatch h
  | e :: es, h, e', he => by
    simp only [bfreeL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact bfreeL_mem h.2 e' he

theorem hasGuardL_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → hasGuard e = true →
    hasGuardL es = true
  | [], _, h, _ => nomatch h
  | b :: bs, e, h, hg => by
    simp only [hasGuardL, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hg
    · exact .inr (hasGuardL_mem h hg)

set_option maxHeartbeats 16000000 in
theorem simK_match (hE : SimE p C n) (hB : SimB p C n) (hCB : CtlB p n) (hGB : GoodB p C n)
    (hFE : FrE p n) (hFB : FrB p n) :
    ∀ (l : Nat) (x : Expr) (pats : List Pat) (bodies : List Expr),
      3 * wd (.match_ l none x pats bodies) < n + 2 →
      SimAt p C (Check.chkKind (n + 1)) (.match_ l none x pats bodies) (n + 1 + 1 - 3 * wd (.match_ l none x pats bodies)) := by
  intro l x pats bodies hk s Γ cm mk hw hsyn hai hv hasg hgi hi hgh
  simp only [W4.argsIn, Bool.and_eq_true] at hai
  show QS _ s (SeqSimPost p C s Γ cm mk (.match_ l none x pats bodies))
  have hm := hi.mute
  have hkx : 3 * wd x < n := by
    simp only [wd] at hk; have := Nat.le_max_left (wd x) (wdL bodies); omega
  simp only [codeS1, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hlen, hwx⟩, hwbs⟩, hdisj⟩ := hw
  have hsyn' := hsyn
  simp only [synOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsyn'
  obtain ⟨⟨hsynx, hsynbs⟩, hself⟩ := hsyn'
  have hngm : noGuard (.match_ l none x pats bodies) = true →
      noGuard x = true ∧ noGuardL bodies = true := fun h => by
    simp only [noGuard, Bool.and_eq_true] at h; exact h
  have hfx : ∀ y ∈ W2.fv x, y ∈ W2.fv (.match_ l none x pats bodies) := fun y hy => by
    simp only [W2.fv, List.mem_append]; exact Or.inl hy
  simp only [Check.chkKind]
  refine qs_bind' (by fr_tac) (fun _ => fr_chkMatch _ _ (fr_chkExpr' n) (fr_chkBlock n) _ _ _ _ _)
    (qs_prog fun _ _ => ?_)
  unfold Check.chkMatch
  refine qs_bind' (fr_matchScrut _ (fr_chkExpr' n) _ _) (fun _ => by fr_tac)
    (qs_matchScrut (hi.winv.prog ▸ hi.winv.mutFree.prog) (fr_chkExpr' n x) (qs_mono (qs_and (hE x hkx s Γ cm mk hwx hsynx hai.1
      (hv.sub hfx) (hasg.sub fun y hy => by simp only [asgs, List.mem_append]; exact .inl hy)
      (hgi.sub (fun h => by simp [hasGuard, h])
        (fun h => by simp only [bfree, Bool.and_eq_true] at h; exact h.1)
        (fun h => by simp_all [Check.takesPayload, Check.takesPayload.go]))
      hi
      (hgh.mono (by gfuel)))
      (hFE x s hwx hi.winv (GSyn.mk' rfl hsynx hgh.nt)))
      fun ix s1 ⟨⟨ox, hox, hpx, hax⟩, hfx1⟩ => ?_))
  intro hm1 _
  dsimp only
  have hw1 := hpx.winv
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchCover hw1.mute) fun en? s2 ⟨hs2, hnd, hnev, henum, hnon⟩ hm2 _ => ?_)
  have hax' : noGuard (.match_ l none x pats bodies) = true → SeqArrOk p s ox.arr :=
    fun h => hax (hngm h).1
  by_cases hnv : ox.ty = .never
  · -- a scrutinee `!`: `chk` stops; weir's arms are a frame
    have hoN : W2.chk p C Γ (.match_ l none x pats bodies) = some ⟨.never, ox.ctx, ox.arr, []⟩ := by
      simp [W2.chk, hox, hnv]
    obtain ⟨hc2, hw2, -⟩ := match_frame_pre (N := []) hw1 hs2
    split
    · qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨_, hoN, PostE.first hpx (hc2.trans (seq_ctl_dead p _)) (seq_winv_dead hw2) rfl rfl
        (EffLe.refl _), hax'⟩
    · qs_bindc; apply qs_getFlow; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (unit_qs_forIn (pats.zip bodies)
          (fun _ r st => LoopF p (W2.fv (.match_ l none x pats bodies)) False s2 ix.eff r st)
          (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s2 ⟨EffLe.refl _, Or.inl ⟨rfl, rfl, rfl⟩⟩)
          fun r st hI _ _ => ?_)
      · intro done a rest r st hL hI
        obtain ⟨pat, body⟩ := a
        obtain ⟨eff, joined, jflow, jos⟩ := r
        have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
        exact step_frame (C := C) hCB hw2 (w2T (exprsInW2_mem hwbs body (List.of_mem_zip hmem).2))
          (match_gsyn_body ⟨hsyn, hgh.nest⟩ (hpx.ctl.trans hc2) (List.of_mem_zip hmem).2)
          (fun y hy hb => by
            simp only [W2.fv, List.mem_append]; exact Or.inr (armsFv_mem hmem hy hb))
          (fun h => h.elim) hI
      · obtain ⟨eff, joined, jflow, jos⟩ := r
        rcases hI with ⟨he, ⟨rfl, rfl, rfl⟩ | ⟨jf, rfl, hc3, hw3, -, -⟩⟩
        · dsimp only
          qs_bindc; apply qs_getFlow; intro _ _
          exact qs_pure ⟨_, hoN, PostE.first hpx hc2 hw2 rfl rfl he, hax'⟩
        · dsimp only
          qs_bindc; apply qs_modifyFlow; intro _ _
          qs_bindc; apply qs_getFlow; intro _ _
          exact qs_pure ⟨_, hoN, PostE.first hpx (hc2.trans hc3) hw3 rfl rfl he, hax'⟩
  · -- a scrutinee of an enum: the arms simulated and joined
    obtain ⟨-, -, hty, ⟨htw, -⟩, -⟩ := hpx.ok hnv
    rw [hty] at hs2 hnev henum hnon
    rw [of_ne_never htw] at hs2
    simp only [Bool.false_eq_true, ite_false] at hs2
    subst s2
    obtain ⟨nm, hnm⟩ := hnon (of_ne_never htw) (of_ne_err htw)
    have hoty : ox.ty = .enum nm := of_enum htw hnm
    obtain ⟨en, hen, rfl, hcov⟩ := henum nm hnm
    have hp1 : s1.prog = p := hw1.prog
    rw [hp1] at hen
    have hcovOK : W2.coverOK en pats = true := by
      simp only [W2.coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        beq_iff_eq]
      exact ⟨hnd, hcov⟩
    have hgle : Soundness.Ctx.GLe p ox.ctx Γ := Soundness.chk_gle (p := p) (C := C) x hox
    have hi3 := seq_inv_post hi hpx hnv hgle hfx1
    have htyp := payload_tyW2 hi.frag hen
    split
    · rename_i hemp
      have hp0 : pats = [] := List.isEmpty_iff.mp hemp
      subst hp0
      have hb0 : bodies = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hb0
      have hoN : W2.chk p C Γ (.match_ l none x [] []) = some ⟨.never, ox.ctx, ox.arr, []⟩ := by
        simp [W2.chk, hox, hoty, hen, hcovOK, W2.armOuts]
      qs_bindc; apply qs_modifyFlow; intro _ _
      exact qs_pure ⟨_, hoN, PostE.first hpx (seq_ctl_dead p _) (seq_winv_dead hw1) rfl rfl
        (EffLe.refl _), hax'⟩
    · rename_i hemp
      qs_bindc; apply qs_getFlow; intro _ _
      refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
        (qs_mono (unit_qs_forIn (pats.zip bodies)
          (fun done r st => LoopS p C en ox.ctx cm mk s1 ix.eff
            (noGuard (.match_ l none x pats bodies) = true) done r st ∧ LoopFr s1 r st)
          (fun _ _ => by fr_tac) ?_ (pats.zip bodies) [] rfl _ s1
          ⟨⟨[], by simp [W2.armOuts], EffLe.refl _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, fun _ h => nomatch h⟩)
          fun r st hI _ _ => ?_)
      · intro done a rest r st hL ⟨hI, hF⟩
        obtain ⟨pat, body⟩ := a
        obtain ⟨eff, joined, jflow, jos⟩ := r
        have hmem : (pat, body) ∈ pats.zip bodies := by rw [← hL]; simp
        have hbm := (List.of_mem_zip hmem).2
        have hpm := (List.of_mem_zip hmem).1
        have hgb : GSyn s1 body := match_gsyn_body ⟨hsyn, hgh.nest⟩ hpx.ctl hbm
        refine qs_mono (qs_and (step_sim hB hGB hi3 (hgh.ctl hpx.ctl hgle (Nat.le_refl _) id)
          (by have := wd_le_wdL bodies hbm; simp only [wd]; omega)
          (fun h => noGuardL_mem (hngm h).2 body hbm) (wd_match_body hbm hk)
          (exprsInW2_mem hwbs body hbm)
          (synOKL_mem hsynbs body hbm) (argsIns_mem hai.2 body hbm)
          (fun h => noGuardL_mem (hngm h).2 body hbm) (fun b hb => hself pat hpm b hb) ?_
          (AsgOK.later hi.frag.frag hox hwx hai.1 hi.corr.bnd (disj_sub hdisj (asgsL_mem_sub hbm))
            (hasg.sub fun y hy => by
              simp only [asgs, List.mem_append]; exact .inr (asgsL_mem_sub hbm y hy)))
          (GImm.next hi hgi hpx.ctl.guards hpx.ctl.clause hwx (hv.sub hfx) hox
            (fun h => by simp [hasGuard, hasGuardL_mem hbm h])
            (fun h => by
              simp only [bfree, Bool.and_eq_true] at h; exact ⟨h.1, bfreeL_mem h.2 body hbm⟩)
            (fun h => by
              simp only [Check.takesPayload, Check.takesPayload.go, takesPayload_goList,
                Bool.or_eq_false_iff, List.any_eq_false] at h
              simpa [Check.takesPayload] using h.2 body hbm))
          htyp hI hF)
          (step_fr hCB hFB hw1 (exprsInW2_mem hwbs body hbm) hgb hI.pre hF))
          fun r st' ⟨⟨b', hr, hI'⟩, ⟨b'', hr', hF'⟩⟩ => ⟨b', hr, hI', by subst hr; cases hr'; exact hF'⟩
        intro y hy
        by_cases hyb : y ∈ pat.binders.map (·.1) ∧ y ≠ "_"
        · exact Or.inl hyb
        · right
          have hyf : y ∈ W2.fv (.match_ l none x pats bodies) := by
            simp only [W2.fv, List.mem_append]
            refine Or.inr (armsFv_mem hmem hy fun b hb hb_ e => hyb ⟨?_, ?_⟩)
            · rw [e]; exact List.mem_map_of_mem hb
            · rw [e]; exact hb_
          obtain ⟨h1, h2, h3, h4⟩ := hv y hyf
          refine ⟨by rw [seq_maskOf_gle mk y hgle]; exact h1, fun t h => h2 t (seq_held_find_gle hgle h),
            fun T kd o h => let ⟨o', h'⟩ := seq_loc_find_gle hgle h; h3 T kd o' h', fun hd r h => ?_⟩
          obtain ⟨r', h', hm⟩ := ref_find_gle_mu hgle h
          rw [← hm]
          exact h4 (by simp only [Check.nonDerefNames]; exact List.mem_append_right _ (nd_mem hbm y hd))
            r' h'
      · obtain ⟨eff, joined, jflow, jos⟩ := r
        obtain ⟨⟨os, hos, he, hI⟩, -⟩ := hI
        rw [List.map_fst_zip (Nat.le_of_eq hlen), List.map_snd_zip (Nat.le_of_eq hlen.symm)] at hos
        rcases hI with ⟨rfl, -, -, -⟩ | ⟨o, os', J, t, ow, jf, rfl, hJ, rfl, rfl, ht, hpJ, hJarr⟩
        · exfalso
          cases pats with
          | nil => exact hemp rfl
          | cons q pats =>
            cases bodies with
            | nil => simp at hlen
            | cons b bodies =>
              rw [armOuts_cons] at hos
              cases h1 : armOut p C ox.ctx en q b with
              | none => rw [h1] at hos; cases hos
              | some o1 =>
                rw [h1, Option.bind_some] at hos
                cases h2 : W2.armOuts p C ox.ctx en pats bodies <;> rw [h2] at hos <;> cases hos
        · have hoS : W2.chk p C Γ (.match_ l none x pats bodies) =
              some ⟨J.ty, J.ctx, ox.arr ++ J.arr, J.os⟩ := by
            simp [W2.chk, hox, hoty, hen, hcovOK, hos, hJ]
          dsimp only
          qs_bindc; apply qs_modifyFlow; intro _ _
          qs_bindc; apply qs_getFlow; intro _ _
          refine qs_pure ⟨_, hoS, ?_, fun h => seq_arrOk_cat (hax' h) hpx.ctl (hJarr h)⟩
          have hpJ' := hpJ.retype (o' := J) (i' := ⟨if jf.dead = true then .never else t, eff,
            Check.uniq jos, ow⟩) rfl rfl (fun hn => by
              obtain ⟨-, c2, c3, c4⟩ := hpJ.ok hn
              refine ⟨hn, ?_, c4.1, c4.2.mono fun _ h => List.mem_eraseDups.mpr h⟩
              simp only at c2 c3 ⊢
              rw [c2]; exact c3) (EffLe.refl _)
          exact PostE.cat hi hpx (SeqEq.refl s1) hpJ' hgle rfl rfl
            (fun hn => ⟨hn, (hpJ'.ok hn).2.2.1, (hpJ'.ok hn).2.2.2.1, by
              have h5 := (hpJ'.ok hn).2.2.2.2
              rw [seq_ctl_binds hpx.ctl] at h5
              exact h5⟩) he (EffLe.refl _)

end top

end KW.Refine
