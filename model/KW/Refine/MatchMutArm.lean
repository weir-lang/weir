/-
One arm of `match &mut x` (S2b, decision 3522): weir's `matchBinders (some true)` declares each
binder a `.refMut` of its payload borrowing what the scrutinee does, followed (when it takes one)
by its binder loan (`declsStL`), which `check₂`'s `W2.pushRefs true sos` realises as `Corr.ref`
entries with the `mu` bit (`RefLocM`'s mu case); a binder loan local has no `check₂` entry (an
`Inv`-keeping `pushLoan`). The end of their scope pops them (`W2.popRefs`) as `seq_let_pop` pops a
borrow `let`. The `match &x` arm machinery (`SimMatchRefArm.lean`) over these items.
-/
module

public import KW.Refine.MatchMutSpec
public import KW.Refine.SimMatchRefArm

@[expose] public section

namespace KW.Refine
open KW.Check (St CTy Binding Flow Local)

/-! ## `matchBinders (some true)`, by payload index -/

section binders
variable {p : Program} {C : W2.Cert}

/-- The non-`_` binders from payload index `j`, with their index. -/
def mbIdx : Nat → List (String × Nat) → List (String × Nat)
  | _, [] => []
  | j, (b, _) :: bs => (if b != "_" then [(b, j)] else []) ++ mbIdx (j + 1) bs

theorem mbIdx_snoc (b : String) (bl : Nat) : ∀ (j : Nat) (bs : List (String × Nat)),
    mbIdx j (bs ++ [(b, bl)]) = mbIdx j bs ++ (if b != "_" then [(b, j + bs.length)] else [])
  | j, [] => by simp [mbIdx]
  | j, (c, cl) :: bs => by
    simp only [List.cons_append, mbIdx, mbIdx_snoc b bl (j + 1) bs, List.append_assoc,
      List.length_cons]
    rw [show j + 1 + bs.length = j + (bs.length + 1) by omega]

/-- A `match &mut` item and its binder at payload index `j`: a `.refMut` of the payload, borrowing
(at least) what the scrutinee does. -/
def MJ (vd? : Option VariantDecl) (sOs : List Nat) (it : MItem) (bj : String × Nat) : Prop :=
  it.1.1 = bj.1 ∧ it.1.2.1 = .refMut (mbTy vd? bj.2) ∧ ∀ x ∈ sOs, x ∈ it.1.2.2.2

/-- A `match &mut` item and its `armBinds` binder: a `.refMut` of a fragment payload (S2b). -/
def MDRel (sOs : List Nat) (it : MItem) (b : String × Ty) : Prop :=
  it.1.1 = b.1 ∧ it.1.2.1 = .refMut (CTy.of b.2) ∧ (∀ x ∈ sOs, x ∈ it.1.2.2.2) ∧
    W2.payloadW2 b.2 = true

theorem MDRel.names {sOs : List Nat} : ∀ {ds : List MItem} {bs : List (String × Ty)},
    UnitF2 (MDRel sOs) ds bs → ds.map (·.1.1) = bs.map (·.1)
  | _, _, .nil => rfl
  | _, _, .cons h hr => by simp [h.1, MDRel.names hr]

theorem UnitF2.snoc {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {a : α} {b : β}, UnitF2 R as bs → R a b →
      UnitF2 R (as ++ [a]) (bs ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h1 h2, h => .cons h1 (UnitF2.snoc h2 h)

/-- The items of a known variant relate to `armBinds`' binders. -/
theorem mbIdx_rel (vd : VariantDecl) (sOs : List Nat)
    (hty : ∀ t ∈ vd.payload, W2.payloadW2 t = true) :
    ∀ (bs : List (String × Nat)) (j : Nat) (ds : List MItem), j + bs.length = vd.payload.length →
    UnitF2 (MJ (some vd) sOs) ds (mbIdx j bs) →
    UnitF2 (MDRel sOs) ds ((bs.zip (vd.payload.drop j)).filterMap
      fun ((b, _), t) => if b = "_" then none else some (b, t))
  | [], j, ds, _, h => by
    simp only [mbIdx] at h
    cases h
    simp [UnitF2.nil]
  | (b, bl) :: bs, j, ds, hl, h => by
    simp only [List.length_cons] at hl
    have hj : j < vd.payload.length := by omega
    rw [List.drop_eq_getElem_cons hj, List.zip_cons_cons, List.filterMap_cons]
    by_cases hb : b = "_"
    · subst hb
      simp only [mbIdx, bne_self_eq_false, Bool.false_eq_true, ite_false, List.nil_append] at h
      simp only [ite_true]
      exact mbIdx_rel vd sOs hty bs (j + 1) ds (by omega) h
    · have hb' : (b != "_") = true := by simpa using hb
      simp only [mbIdx, hb', ite_true, List.singleton_append] at h
      simp only [ite_eq_right hb]
      cases h with
      | cons h1 h2 =>
        refine .cons ⟨h1.1, ?_, h1.2.2, hty _ (List.getElem_mem hj)⟩
          (mbIdx_rel vd sOs hty bs (j + 1) _ (by omega) h2)
        rw [h1.2.1]
        simp [mbTy, List.getElem?_eq_getElem hj]

set_option maxHeartbeats 4000000 in
/-- `matchBinders` of `match &mut x` (S2b), its items by payload index (`qs_matchBindersM` with
each item's type and origins). -/
theorem qs_matchBindersMR {vd? : Option VariantDecl} {sOs : List Nat} {o : Check.Owner}
    {binders : List (String × Nat)} {s : St} (hm : s.mute = 0) :
    QS (Check.matchBinders (some true) vd? sOs o binders) s fun ids s' => ∃ ds : List MItem,
      s' = withScopes (declsStL o ds s) (declsPsL s.ctx.locals.size ds :: s.ctx.scopes) ∧
      ids = locIds (declsPsL s.ctx.locals.size ds) ∧
      ds.map (·.1.1) = (binders.map (·.1)).filter (· != "_") ∧ (ds.map (·.1.1)).Nodup ∧
      UnitF2 (MJ vd? sOs) ds (mbIdx 0 binders) := by
  unfold Check.matchBinders
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_pushScope; intro _ _
  refine qs_bind' (fr_forIn fun _ _ => by fr_tac) (fun _ => by fr_tac)
    (qs_mono (unit_qs_forIn binders (fun done (r : List Nat × List String × Nat) st =>
      ∃ ds : List MItem,
        st = withScopes (declsStL o ds s) (declsPsL s.ctx.locals.size ds :: s.ctx.scopes) ∧
        r.1 = locIds (declsPsL s.ctx.locals.size ds) ∧ r.2.1 = ds.map (·.1.1) ∧
        r.2.1 = (done.map (·.1)).filter (· != "_") ∧ r.2.1.Nodup ∧ r.2.2 = done.length ∧
        UnitF2 (MJ vd? sOs) ds (mbIdx 0 done))
      (fun _ _ => by fr_tac) ?_ binders [] rfl ([], [], 0) _
      ⟨[], rfl, rfl, rfl, rfl, List.nodup_nil, rfl, .nil⟩)
      fun r st ⟨ds, h1, h2, h3, h4, h5, _, h7⟩ _ _ => by
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        exact qs_pure ⟨ds, h1, h2, h3 ▸ h4, h3 ▸ h5, h7⟩)
  intro done a rest r st _ ⟨ds, hst, hids, hnm, hnames, hnd, hj, hrel⟩
  obtain ⟨ids, names, j⟩ := r
  obtain ⟨b, bl⟩ := a
  dsimp only at hids hnm hnames hj ⊢
  subst hst hids hnm hj
  have hmX : (withScopes (declsStL o ds s) (declsPsL s.ctx.locals.size ds :: s.ctx.scopes)).mute = 0 :=
    (declsStL_keep o _ s).1.trans hm
  have hX : s.ctx.locals.size + mWs ds = (declsStL o ds s).ctx.locals.size :=
    (declsStL_size o ds s).symm
  have hidx := mbIdx_snoc b bl 0 done
  simp only [Nat.zero_add] at hidx
  split
  · rename_i hb
    have hnames' : List.filter (fun x => x != "_") (List.map (fun x => x.1) (done ++ [(b, bl)])) =
        List.map (fun x => x.1.1) ds ++ [b] := by
      rw [List.map_append, List.filter_append, ← hnames]; simp [hb]
    have hrel' : ∀ it : MItem, MJ vd? sOs it (b, done.length) →
        UnitF2 (MJ vd? sOs) (ds ++ [it]) (mbIdx 0 (done ++ [(b, bl)])) := fun it hit => by
      rw [hidx, ite_eq_left hb]; exact hrel.snoc hit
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
            src))], ?_, ?_, ?_, hnames'.symm,
          hnd', by simp, hrel' _ ⟨rfl, rfl, fun x hx => ?_⟩⟩
        · rw [declsStL_snoc, declsPsL_snoc, hX]
          have hL := withScopes_seqDeclL (declsStL o ds s) (declsPsL s.ctx.locals.size ds)
            s.ctx.scopes b (.refMut (mbTy vd? done.length)) bl
            (Check.uniq (sOs ++ [(declsStL o ds s).ctx.locals.size + 1])) o
            (binderLoan (((declsStL o ds s).ctx.loans.lookup src).getD default) vd done.length src)
          simp only [unitDecl, unitPush, withScopes, Array.size_push] at hL ⊢
          exact hL
        · rw [declsPsL_snoc, hX, seq_locIds_append]; rfl
        · simp
        · simp only [Check.uniq, List.mem_eraseDups, List.mem_append]; exact .inl hx
      · qs_bindc; apply qs_modifyFlow; intro _ _
        refine qs_pure ⟨_, rfl, ds ++ [((b, .refMut (mbTy vd? done.length), bl, sOs), none)], ?_, ?_,
          ?_, hnames'.symm, hnd', by simp, hrel' _ ⟨rfl, rfl, fun x hx => hx⟩⟩
        · rw [declsStL_snoc, declsPsL_snoc, hX]
          exact withScopes_seqDecl _ _ _ _ _ _ _ _
        · rw [declsPsL_snoc, hX, seq_locIds_append]; rfl
        · simp
  · rename_i hb
    refine qs_pure ⟨_, rfl, ds, rfl, rfl, rfl, ?_, hnd, by simp, ?_⟩
    · rw [List.map_append, List.filter_append, ← hnames]; simp at hb; simp [hb]
    · rw [hidx, ite_eq_right hb, List.append_nil]; exact hrel

end binders

/-! ## The declarations of an arm, `&mut` binders -/

section decls
variable {p : Program} {C : W2.Cert}

theorem effLe_empty (e : Check.Eff) : EffLe ({} : Check.Eff) e := fun _ _ h => by
  simp [Check.Eff.abortsWhy, Check.uniq] at h

theorem pushLoan_binds (s : St) (L : Check.Loan) (l : Nat) :
    binds (pushLoan s L l).ctx = binds s.ctx := rfl

/-- `Corr` across a pushed loan local (`loanSt_corr` for any loan). -/
theorem pushLoan_corr {s : St} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} {L : Check.Loan} {l : Nat}
    (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size) (h : Corr p s s.flow G cm bs Γ mk) :
    Corr p (pushLoan s L l) (pushLoan s L l).flow G cm bs Γ mk := by
  exact Corr.push_ext h (pushLoan_locExt s _ l) rfl rfl (pushLoan_oKeep s _ l)
    (fun j hj => by rw [pushLoan_get, ite_eq_right (by omega)]) hbs

/-- A pushed loan local (a binder loan) as a step: the context unchanged, since a loan local has
no `check₂` entry. -/
theorem loan_post {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk)
    (L : Check.Loan) (l : Nat) :
    Post p C s Γ cm mk ⟨.unit, Γ, [], []⟩ ⟨.unit, {}, [], .foreign⟩ (pushLoan s L l) := by
  refine ⟨pushLoan_ctl L l hi.winv, pushLoan_winv L l hi.winv,
    fun _ => ⟨?_, hi.live, rfl, ⟨rfl, fun _ h => nomatch h⟩, PhiVal.nil⟩,
    fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
    fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
    fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
  exact CorrN.X_mono (fun _ h => Or.inr h) (corr_G (fun _ h => h)
    (pushLoan_corr (fun j hj => hi.winv.bindSz j hj) hi.corr))

/-- The invariant across a pushed loan local. -/
theorem inv_pushLoan {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk)
    (L : Check.Loan) (l : Nat) : Inv p C (pushLoan s L l) Γ cm mk :=
  seq_inv_post hi (loan_post hi L l) (by simp) (Soundness.Ctx.GLe.refl Γ)
    (pushLoan_frLive L l hi.winv)

/-- The invariant once a `match &mut` binder is declared: a `.refMut` of a fragment payload `u`,
holding (at least) the scrutinee's origins `sOs`, realises a `mu` borrow over `sos`. -/
theorem seqDecl_invM {s : St} {x : String} {l : Nat} {os : List Nat} {o : Check.Owner}
    {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {u : Ty} {sOs : List Nat} {sos : List W2.Node}
    (hi : Inv p C s Γ cm mk) (hx : x ≠ "self") (hu : W2.payloadW2 u = true)
    (hso : SosOK s Γ sOs sos) (hsub : ∀ j ∈ sOs, j ∈ os) :
    Inv p C (seqDecl s x (.refMut (CTy.of u)) l os o) ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ)
      cm (false :: mk) := by
  have hw := hi.winv
  have hb := seqDecl_binds (s := s) (x := x) (t := .refMut (CTy.of u)) (l := l) (os := os) (o := o)
  have hne : ∀ j ∈ locIds (binds s.ctx), j ≠ s.ctx.locals.size := fun j hj e => by
    have := hw.bindSz j hj; omega
  have htail : CorrN p (seqDecl s x (.refMut (CTy.of u)) l os o)
      (seqDecl s x (.refMut (CTy.of u)) l os o).flow (Guarded (seqDecl s x (.refMut (CTy.of u)) l os o))
      (DeadH p (seqDecl s x (.refMut (CTy.of u)) l os o) (seqDecl s x (.refMut (CTy.of u)) l os o).flow)
      (nuOf ((x, .loc s.ctx.locals.size) :: binds s.ctx)
        ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ)) cm (binds s.ctx) Γ mk :=
    CorrN.push_nu (corr_ext seqDecl_locExt rfl rfl
      (CorrN.X_mono_on (fun i hi' hd => DeadH.seqDeclF (hw.bindSz i hi') hd)
      (corr_flow_other (f' := (seqDecl s x (.refMut (CTy.of u)) l os o).flow) hi.corr (fun j hj => by
      rw [seqDecl_get, ite_eq_right (hne j hj)]) (fun _ j hj ho => by rw [seqDecl_orig hj]; exact ho)
      fun _ _ h => h.flow (FieldOwnKeep.of_lt fun j hj => by rw [seqDecl_get, ite_eq_right (Nat.ne_of_lt hj)])))
      (fun j hj hn => by
        rw [hb]; simp only [locIds, List.mem_cons, not_or]; exact ⟨Nat.ne_of_lt hj, hn⟩)) hx
  have htw : W4.tyW4 (.ref u) = true := by
    simpa [W4.tyW4] using W4.tyW4_of_tyW2 (tyW2_of_payload hu)
  refine { prog := hi.prog, mute := hi.mute, winv := seqDecl_winv hw, frag := hi.frag, cont := hi.cont,
           decl := hi.decl, cert := hi.cert, kinds := hi.kinds, effs := hi.effs, hnames := hi.hnames,
           known := hi.known, answers := hi.answers, live := hi.live,
           syn := hi.syn, ops := hi.ops,
           capsU := capsU_cons_other hi.capsU rfl,
           lvl := hi.lvl, selfOut := hi.selfOut, corr := ?_, noself := ?_, nodup := ?_, pendK := ?_,
           self := ?_, selfF := fun cl hcl => by
             obtain ⟨h1, h2⟩ := hi.selfF cl hcl
             exact ⟨h1, fun hne => by simpa [W2.Ctx.find, beq_false_of_ne hx] using h2 hne⟩,
           guardLv := ?_, capLow := ?_, capLv := ?_, escLow := ?_, escLv := ?_,
           outLow := ⟨hi.outLow.1, ?_⟩,
           clFr := clFr_mono hi.clFr rfl rfl fun f hf id hid => by
             rw [hb] at hid; simp only [locIds, List.mem_cons] at hid
             rcases hid with rfl | hid
             · exact .inr (hw.frame f hf).1
             · exact .inl hid,
           withLow := hi.withLow.push (xs := [(x, .loc s.ctx.locals.size)]) hb (by simp) rfl
             fun j hj => seqDecl_lvlOf_old (hw.bindSz j hj),
           noHeld := fun h0 => (hi.noHeld h0).cons fun _ h => (nomatch h),
           frLive := FrLive.clause (s := s) (s' := seqDecl s x (.refMut (CTy.of u)) l os o) rfl
             (FrLive.seqDecl (x := x) (t := .refMut (CTy.of u)) (l := l) (os := os) (o := o) hw)
             hi.frLive }
  · rw [hb]
    refine .ref ⟨fun h => by simp at h, fun _ => ⟨_, u, by rw [seqDecl_getElem?, ite_eq_left rfl], rfl, rfl,
        rfl, htw, hu⟩⟩
      (by rw [seqDecl_lvlOf_new]; exact hi.lvl)
      ⟨fun n hn => seq_valNode_loc (hso.1 n hn), rfl⟩
      ⟨fun hm => absurd hm hso.2.1, fun hm => absurd hm hso.2.2.1,
        fun n hn => let ⟨j, hj, ho⟩ := hso.2.2.2.1 n hn
          ⟨j, by rw [nuOf_cons_lt hx (nuOf_lt hj)]; exact hj, by rw [seqDecl_orig_new]; exact hsub j ho⟩,
        fun _ hs => absurd (hso.1 _ hs) (by simp [ValNode]),
        fun hm => let ⟨cl, h1, h2⟩ := hso.2.2.2.2 hm; ⟨cl, h1, h2⟩⟩ htail
  · rw [hb]; intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hx
    · exact hi.noself b hb'
  · rw [hb]; simp only [locIds, List.nodup_cons]
    exact ⟨fun h => hne _ h rfl, hi.nodup⟩
  · intro j hj
    obtain ⟨l', hl, hk⟩ := hi.pendK j hj
    exact ⟨l', seqDecl_locExt.same j l' hl, hk⟩
  · intro cl hcl hk
    have := hi.self cl hcl hk
    simpa [W2.Ctx.find, beq_false_of_ne hx] using this
  · intro g hg j hj hjb
    rw [hb] at hjb
    simp only [locIds, List.mem_cons] at hjb
    rcases hjb with rfl | hjb
    · have := hw.guardIds g hg _ hj; omega
    · rw [seqDecl_lvlOf_old (hw.bindSz j hjb)]; exact hi.guardLv g hg j hj hjb
  · intro c u' hn hwn j hj
    have hn' := (seqDecl_nameLv hx hn).1
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.capLv c u' hn' hwn
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.capLow c u' hn' hwn j hj
  · intro c u' hn hwn
    exact hi.capLv c u' (seqDecl_nameLv hx hn).1 hwn
  · intro c O u' fs hn hwn j hj
    have hn' := (seqDecl_escLv hn).1
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.escLv c O u' fs hn' hwn
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.escLow c O u' fs hn' hwn j hj
  · intro c O u' fs hn hwn
    exact hi.escLv c O u' fs (seqDecl_escLv hn).1 hwn
  · intro j hj
    rw [hb] at hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · rw [seqDecl_lvlOf_new]; exact hi.outLow.1
    · rw [seqDecl_lvlOf_old (hw.bindSz j hj)]; exact hi.outLow.2 j hj

theorem pushRefs_consM (mt : Bool) (os : List W2.Node) (b : String × Ty) (bs : List (String × Ty))
    (Γ : W2.Ctx) : W2.pushRefs mt os (b :: bs) Γ =
      W2.pushRefs mt os bs ((b.1, .ref ⟨.ref b.2, os, mt, false⟩) :: Γ) := rfl

theorem declsStL_cons (o : Check.Owner) (it : MItem) (ds : List MItem) (a : St) :
    declsStL o (it :: ds) a = declsStL o ds (mItem o a it) := rfl

/-- The invariant after one `match &mut` binder and its binder loan, if any. -/
theorem mItem_inv (o : Check.Owner) {a : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {x : String}
    {t : CTy} {l : Nat} {os : List Nat} {L? : Option Check.Loan} {u : Ty} {sOs : List Nat}
    {sos : List W2.Node} (hi : Inv p C a Γ cm mk) (hx : x ≠ "self") (ht : t = .refMut (CTy.of u))
    (hu : W2.payloadW2 u = true) (hs : SosOK a Γ sOs sos) (hsub : ∀ j ∈ sOs, j ∈ os) :
    Inv p C (mItem o a ((x, t, l, os), L?)) ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ) cm
        (false :: mk) ∧
      SosOK (mItem o a ((x, t, l, os), L?)) ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ) sOs sos := by
  subst ht
  have hi1 := seqDecl_invM (l := l) (o := o) hi hx hu hs hsub
  have hs1 := hs.decl (t := .refMut (CTy.of u)) (l := l) (os := os) (o := o)
    (E := .ref ⟨.ref u, sos, true, false⟩) hx
  cases L? with
  | none => exact ⟨hi1, hs1⟩
  | some L => exact ⟨inv_pushLoan hi1 L l, hs1.binds rfl rfl⟩

/-- The simulation invariant after an arm's `&mut` binders and their binder loans. -/
theorem declsM_inv (o : Check.Owner) {cm : Int} {sOs : List Nat} {sos : List W2.Node}
    {ds : List MItem} {bs : List (String × Ty)} (hr : UnitF2 (MDRel sOs) ds bs) :
    ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool), (∀ d ∈ ds, d.1.1 ≠ "self") →
    Inv p C a Γ cm mk → SosOK a Γ sOs sos →
    Inv p C (declsStL o ds a) (W2.pushRefs true sos bs Γ) cm (List.replicate bs.length false ++ mk) ∧
      SosOK (declsStL o ds a) (W2.pushRefs true sos bs Γ) sOs sos := by
  induction hr with
  | nil => intro _ _ _ _ hi hs; exact ⟨hi, hs⟩
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk hx hi hs
    obtain ⟨⟨x, t, l, os⟩, L?⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hd
    dsimp only at h1 h2 h3 h4
    subst h1
    have hxs : x ≠ "self" := hx _ List.mem_cons_self
    obtain ⟨hiM, hsM⟩ := mItem_inv o (L? := L?) hi hxs h2 h4 hs h3
    have := ih _ _ _ (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hiM hsM
    rw [declsStL_cons, List.length_cons, replicate_cons, pushRefs_consM]
    exact this

/-- `seq_let_popE` for a `let` of any weir type `ct` (a `match &mut` binder's `.refMut`). -/
theorem seq_let_popEG {s3 s7 s8 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {x : String}
    {ct : CTy} {l : Nat} {os : List Nat} {o : Check.Owner} {ob : W2.Out} {bi : Check.Info}
    {ie : Check.Eff} {rest Γo : W2.Ctx} {E e' : W2.Entry} {bos : List W2.Node} {E0 E1 : List Nat}
    (hi : Inv p C s3 Γ cm mk) (hx : x ≠ "self")
    (hpb : PostE p C (seqDecl s3 x ct l os o) ((x, E) :: Γ) cm (false :: mk) E0 ob bi s7)
    (hs8 : (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7))
    (hctx : ob.ctx = (x, e') :: rest)
    (hgl : Soundness.ArrsGLe p ob.arr ((x, E) :: Γ))
    (he : EffLe bi.eff ie) (hbos : ob.ty ≠ .never → ∀ n ∈ bos, n ∈ ob.os)
    (hE : (∃ t o, E = .loc t o) ∨ ∃ r, E = .ref r)
    (hok : ob.ty ≠ .never →
      CorrX p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
        (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow
        (Guarded (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size))
        (Ex E1 (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size)
          (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).flow) cm (binds s3.ctx) Γo mk ∧
      PhiVal (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) (nuOf (binds s3.ctx) Γo) bi.origins
        ob.ty bos) :
    PostE p C s3 Γ cm mk E1 ⟨ob.ty, Γo, ob.arr.map W2.Arr.tail, bos⟩
      ⟨if s8.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) := by
  have hw3 := hi.winv
  have hs8' : s8 = s7 ∨ s8 = seqDead s7 := by
    rcases hs8 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hbD : binds (seqDecl s3 x ct l os o).ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx :=
    seqDecl_binds
  have hb7 : binds s7.ctx = (x, .loc s3.ctx.locals.size) :: binds s3.ctx :=
    (seq_ctl_binds hpb.ctl).trans hbD
  have hab : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).aborted = s7.aborted := by
    rcases hs8' with rfl | rfl <;> rfl
  have hloc : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.locals = s7.ctx.locals := by
    rcases hs8' with rfl | rfl <;> rfl
  have hcl : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.clause = s7.ctx.clause := by
    rcases hs8' with rfl | rfl <;> rfl
  have hfr : (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx.frame = s7.ctx.frame := by
    rcases hs8' with rfl | rfl <;> rfl
  have hhd : HdrEq s7.ctx (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size).ctx := by
    rcases hs8' with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hcapne : ∀ r ∈ ob.arr, r.cap ≠ x := fun r hr => by
    obtain ⟨t, h1, _⟩ := hpb.eff r hr; exact (seqDecl_nameLv hx h1).2
  have hnl : ∀ r ∈ ob.arr, ∀ t, ALv s3 r.cap r.ops t → ALv (seqDecl s3 x ct l os o) r.cap r.ops t :=
    fun r hr t ht => seqDecl_aLv' (hcapne r hr) ht
  refine { ctl := seq_let_ctl hw3 hpb.ctl hs8', winv := seq_let_winv hw3 hpb.ctl hpb.winv hs8',
           ok := fun hn => ?_, eff := fun r hr => ?_, ab := fun r hr t ht hwt hG => ?_,
           pend := fun r hr t ht j hj hl ho => ?_, crossOk := fun r hr t ht => ?_,
           selfOk := fun r hr hs => ?_, cause := fun r hr ci hci sg hsg => ?_,
           escEff := fun r hr t fs ht => ?_, afT := fun r hr hns t ht j hj => ?_,
           abX := fun r hr t ht hwt => ?_ }
  · obtain ⟨hco, hφo⟩ := hok hn
    obtain ⟨-, c2, c3, c4, -⟩ := hpb.ok hn
    have hbn : bi.ty ≠ .never := fun h => hn (seq_of_never (c3.symm.trans h))
    obtain ⟨-, rfl⟩ := hs8.resolve_left fun h => hbn h.1
    exact ⟨hco, c2, by simp [c2, c3], ⟨c4.1, fun n hn' => c4.2 n (hbos hn n hn')⟩, hφo⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, h1, h2⟩ := hpb.eff r' hr'
    exact ⟨t, (seqDecl_nameLv hx h1).1, he.level h2⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨F, hF, hd, ν, hν, hcF, hRD⟩ := hpb.ab r' hr' t (hnl r' hr' t ht) hwt hG
    have hg := hgl r' hr'
    refine ⟨F, by rw [hab]; exact hF, hd, ?_⟩
    simp only [W2.Arr.tail]
    generalize r'.ctx = R at hg hcF hν hRD
    rcases R with _ | ⟨⟨y, e⟩, Γr⟩
    · exact absurd hg id
    · obtain ⟨rfl, -, -⟩ := hg
      rw [hbD] at hcF hν hRD
      simp only [List.tail_cons]
      -- the popped state reads the locals of `s7`
      have eL : ∀ k, lvlOf (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) k = lvlOf s7 k := fun k => by
        unfold lvlOf; rw [hloc]
      have eD : ∀ k, DeadF p (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) F k = DeadF p s7 F k :=
        fun k => by unfold DeadF; rw [hloc]
      -- the popped level maps to the `let`'s local, above the `with`'s level `t`
      have hszD : s3.ctx.locals.size < (seqDecl s3 y ct l os o).ctx.locals.size := by
        simp [seqDecl]
      have hsz7 : s3.ctx.locals.size < s7.ctx.locals.size :=
        Nat.lt_of_lt_of_le hszD hpb.ctl.locals.size
      have hl7 : lvlOf s7 s3.ctx.locals.size = s3.ctx.level :=
        (LocExt.lvl hpb.ctl.locals hszD).trans seqDecl_lvlOf_new
      have ht3 : t < s3.ctx.level := hw3.withsLt t hwt
      refine ⟨ν, fun n hn => ?_, CorrN.X_mono
        (fun _ hd => (hd.of_locals (fun _ hj => by rw [hloc]; exact ⟨hj, rfl⟩)
          fun _ _ hj => seqEnd_unbound hb7 hj).bs fun j hj => by
            simp only [locIds]; exact List.mem_cons_of_mem _ hj)
        (corr_ctx hloc hcl hfr (seq_corr_head hcF hx).1 hhd), fun n j hn hj => ?_,
        fun m r he k hk hlk n hn j hj htj => ?_⟩
      · rw [hν n (by simp only [List.length_cons]; omega), nuOf_cons_lt hx hn]
      · rw [eL, hloc]
        rcases Nat.lt_or_eq_of_le hn with hn | rfl
        · exact hRD.1 n j (by simp only [List.length_cons]; omega) hj
        · rw [hν _ (by simp), nuOf_top hx] at hj
          cases hj
          exact ⟨hsz7, by rw [hl7]; exact ht3,
            by rw [LocExt.getD hpb.ctl.locals hszD, seqDecl_getD_new]⟩
      · have hm := ent_lt he
        rw [eL] at hlk htj
        rw [hloc, eD]
        exact hRD.2 m r (by rw [ent_cons_lt hm]; exact he) k (by rw [nuOf_cons_lt hx hm]; exact hk)
          hlk n hn j hj htj
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hsz := hw3.pendSz j hj
    have := hpb.pend r' hr' t (hnl r' hr' t ht) j hj (by rw [seqDecl_lvlOf_old hsz]; exact hl)
      (by rw [seqDecl_get, ite_eq_right (by omega)]; exact ho)
    rwa [seqDecl_getD_old hsz] at this
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact ((hpb.crossOk r' hr' t (hnl r' hr' t ht)).top (L' := r'.ctx.tail) CrossAb.tail).back
      (by rfl) fun _ _ _ _ _ _ _ _ hg => hg.decl hx
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact hpb.selfOk r' hr' hs
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hxr : (x == r'.cap) = false := by simpa using fun h => hcapne r' hr' h.symm
    have hxr' : (r'.cap == x) = false := by simpa using hcapne r' hr'
    exact (hpb.cause r' hr' ci
      (by rw [hbD]; simpa [W2.Arr.tail, List.find?_cons, hxr] using hci) sg
      (by simpa [W2.Arr.tail, W2.Ctx.find, hxr, hxr'] using hsg)).mono (he _)
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := hpb.escEff r' hr' t fs (seqDecl_escLv' (hcapne r' hr') ht)
    exact ⟨he.level h1, fun c hc => he t c (h2 c hc)⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hsz := hw3.bindSz j (mdOwnIds_locIds hj)
    rw [← seqDecl_lvlOf_old hsz]
    refine hpb.afT r' hr' hns t (hnl r' hr' t ht) j ?_
    have hg := hgl r' hr'
    simp only [W2.Arr.tail] at hj
    rw [hbD]
    generalize r'.ctx = R at hg hj ⊢
    rcases R with _ | ⟨⟨y, e⟩, Γr⟩
    · exact absurd hg id
    · obtain ⟨-, he, -⟩ := hg
      exact mdOwnIds_tail (fun h => by
        subst h; rcases hE with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd he id) hj (fun _ _ h => by
        subst h; rcases hE with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd he id)
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have h1 := (hpb.abX r' hr' t (hnl r' hr' t ht) hwt).top (L' := r'.ctx.tail) CrossAb.tail
    have h2 : CrossAb p C (seqDecl s3 x ct l os o) ((x, E) :: Γ) (false :: mk)
        (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) t r'.cap r'.ctx.tail :=
      h1.ext (AbExt.of_eq hab) ⟨by rw [hloc]; exact Nat.le_refl _, fun _ _ h => by rw [hloc]; exact h⟩ hcl hfr
        (fun _ _ hj => seqEnd_unbound hb7 hj) hhd
    exact h2.back (by rfl) fun _ _ _ _ _ _ _ _ hg => hg.decl hx

/-- `seq_let_pop` for a `let` of any weir type `ct`, at type `!` (only the abort points). -/
theorem seq_let_popG {s3 s7 s8 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {x : String}
    {ct : CTy} {l : Nat} {os : List Nat} {o : Check.Owner} {ob : W2.Out} {bi : Check.Info}
    {ie : Check.Eff} {rest : W2.Ctx} {E e' : W2.Entry} {bos : List W2.Node}
    (hi : Inv p C s3 Γ cm mk) (hx : x ≠ "self")
    (hpb : Post p C (seqDecl s3 x ct l os o) ((x, E) :: Γ) cm (false :: mk) ob bi s7)
    (hs8 : (bi.ty = .never ∧ s8 = seqDead s7) ∨ (bi.ty ≠ .never ∧ s8 = s7))
    (hctx : ob.ctx = (x, e') :: rest)
    (hgl : Soundness.ArrsGLe p ob.arr ((x, E) :: Γ))
    (he : EffLe bi.eff ie) (hE : (∃ t o, E = .loc t o) ∨ ∃ r, E = .ref r)
    (hnv : ob.ty = .never) :
    Post p C s3 Γ cm mk ⟨ob.ty, rest, ob.arr.map W2.Arr.tail, bos⟩
      ⟨if s8.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
      (seqEnd s8 s3.ctx.scopes s3.ctx.locals.size) :=
  seq_let_popEG (bos := bos) hi hx hpb hs8 hctx hgl he (fun h => absurd hnv h) hE
    (fun hn => absurd hnv hn)


/-- `endFlL` only disowns. -/
theorem endFlL_lose (f : Flow) : ∀ (n : Nat) (ds : List MItem) (j : Nat),
    (endFlL f n ds).get j = true → f.get j = true
  | _, [], _, h => h
  | n, d :: ds, j, h => by
    change ((endFlL f (n + mW d) ds).set n false).get j = true at h
    rw [Flow.get_set] at h
    split at h
    · cases h
    · exact endFlL_lose f (n + mW d) ds j h

theorem endFlL_dead (f : Flow) : ∀ (n : Nat) (ds : List MItem), (endFlL f n ds).dead = f.dead
  | _, [] => rfl
  | n, d :: ds => endFlL_dead f (n + mW d) ds

/-- Ending the binders' scopes (unowning them) keeps a dead holder dead (`deadH_endFl`). -/
theorem deadH_endFlL {s : St} {f : Flow} {id : Nat} (h : DeadH p s f id) :
    ∀ (n : Nat) (ds : List MItem), DeadH p s (endFlL f n ds) id
  | _, [] => h
  | n, d :: ds => (deadH_endFlL h (n + mW d) ds).set_false n

/-- An arm's body outcome of type `!`, its `&mut` binders popped one at a time (`seq_let_popG`),
each binder loan crossed back (`loan_post`): the outcome of the arm from before the declarations,
up to the end of their scope (`declsR_popN`). -/
theorem declsM_popN (o : Check.Owner) {cm : Int} {ie : Check.Eff} {sOs : List Nat}
    {sos : List W2.Node} {ds : List MItem} {bs : List (String × Ty)} {bos : List W2.Node}
    (hr : UnitF2 (MDRel sOs) ds bs) :
    ∀ (a : St) (Γ : W2.Ctx) (mk : List Bool) (Γ' : W2.Ctx) (ob : W2.Out) (bi : Check.Info)
      (s7 : St), (∀ d ∈ ds, d.1.1 ≠ "self") → Inv p C a Γ cm mk → SosOK a Γ sOs sos →
      Post p C (declsStL o ds a) (W2.pushRefs true sos bs Γ) cm
        (List.replicate bs.length false ++ mk) ob bi s7 → ob.ty = .never →
      (bi.ty = .never → s7.flow.dead = true) →
      W2.popRefs bs.reverse ob.ctx = some Γ' →
      Soundness.ArrsGLe p ob.arr (W2.pushRefs true sos bs Γ) → EffLe bi.eff ie →
      Post p C a Γ cm mk ⟨ob.ty, Γ', ob.arr.map (adrop bs.length), bos⟩
        ⟨if s7.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
        (endStL a ds s7) := by
  induction hr with
  | nil =>
    intro a Γ mk Γ' ob bi s7 _ _ _ hpb hnv hdead hpop _ he
    simp only [List.reverse_nil, W2.popRefs, Option.some.injEq] at hpop
    subst hpop
    have hs : endStL a [] s7 = s7 := withScopes_of hpb.ctl.scopes
    rw [hs]
    refine hpb.retype rfl (by
        show List.map (adrop 0) ob.arr = ob.arr
        rw [show adrop 0 = id from funext armDrop_zero, List.map_id])
      (fun hn => absurd hnv hn) he
  | @cons d b ds bs hd _ ih =>
    intro a Γ mk Γ' ob bi s7 hx hi hs hpb hnv hdead hpop hgl he
    obtain ⟨⟨x, t, l, os⟩, L?⟩ := d
    obtain ⟨y, u⟩ := b
    obtain ⟨h1, h2, h3, h4⟩ := hd
    dsimp only at h1 h2 h3 h4
    subst h1 h2
    have hxs : x ≠ "self" := hx _ List.mem_cons_self
    have hi1 := seqDecl_invM (l := l) (o := o) hi hxs h4 hs h3
    obtain ⟨hiM, hsM⟩ := mItem_inv o (L? := L?) hi hxs rfl h4 hs h3
    rw [declsStL_cons, List.length_cons, replicate_cons] at hpb
    rw [pushRefs_consM] at hpb hgl
    rw [List.reverse_cons, popRefs_append] at hpop
    cases hp1 : W2.popRefs bs.reverse ob.ctx with
    | none => rw [hp1] at hpop; cases hpop
    | some Γ1 =>
      rw [hp1] at hpop
      simp only [Option.bind_some] at hpop
      obtain ⟨r, hctx⟩ : ∃ r, Γ1 = (x, .ref r) :: Γ' := by
        cases Γ1 with
        | nil => simp [W2.popRefs] at hpop
        | cons e Γ1 =>
          obtain ⟨z, e⟩ := e
          cases e with
          | ref r =>
            simp only [W2.popRefs] at hpop
            split at hpop
            · rename_i hc
              obtain ⟨rfl, -⟩ := hc
              simp only [Option.some.injEq] at hpop
              exact ⟨r, by rw [hpop]⟩
            · cases hpop
          | _ => simp [W2.popRefs] at hpop
      have hpi := ih (mItem o a ((x, .refMut (CTy.of u), l, os), L?))
        ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ) (false :: mk) Γ1 ob bi s7
        (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hiM hsM hpb hnv hdead hp1 hgl he
      -- from the declaration itself, across its binder loan
      have hpD : Post p C (seqDecl a x (.refMut (CTy.of u)) l os o)
          ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ) cm (false :: mk)
          ⟨ob.ty, Γ1, ob.arr.map (adrop bs.length), bos⟩
          ⟨if s7.flow.dead = true then .never else bi.ty, ie, bi.origins, bi.owner⟩
          (endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7) := by
        cases L? with
        | none => exact hpi
        | some L =>
          exact PostE.cat hi1 (loan_post hi1 L l) (SeqEq.refl _) hpi (Soundness.Ctx.GLe.refl _) rfl
            (List.nil_append _).symm (fun hn => absurd hnv hn) (effLe_empty _) (EffLe.refl _)
      have hgl' : Soundness.ArrsGLe p (ob.arr.map (adrop bs.length))
          ((x, .ref ⟨.ref u, sos, true, false⟩) :: Γ) := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact Soundness.Ctx.GLe.drop_pushRefs (hgl r' hr')
      have hd8 : (endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7).flow.dead =
          s7.flow.dead := endFlL_dead _ _ _
      have hs8 : ((if s7.flow.dead = true then CTy.never else bi.ty) = .never ∧
          endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7 =
            seqDead (endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7)) ∨
          ((if s7.flow.dead = true then CTy.never else bi.ty) ≠ .never ∧
          endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7 =
            endStL (mItem o a ((x, .refMut (CTy.of u), l, os), L?)) ds s7) := by
        cases h7 : s7.flow.dead
        · refine Or.inr ⟨?_, rfl⟩
          simp only [Bool.false_eq_true, ite_false]
          intro hn; have := hdead hn; rw [h7] at this; cases this
        · exact Or.inl ⟨by simp, (seqDead_of (by rw [hd8, h7])).symm⟩
      have hpop' := seq_let_popG (ie := ie) (bos := bos) hi hxs hpD hs8 hctx hgl' (EffLe.refl _)
        (.inr ⟨_, rfl⟩) hnv
      rw [endStL_cons, hd8] at hpop'
      simp only [List.map_map, List.length_cons] at hpop' ⊢
      have hf : (W2.Arr.tail ∘ adrop bs.length) = adrop (bs.length + 1) :=
        funext (armDrop_tail bs.length)
      rw [hf] at hpop'
      exact hpop'.retype rfl rfl (fun hn => absurd hnv hn) (EffLe.refl _)

/-! ### Popping `mu` binders (`popR_*` over the `mu` bit) -/

theorem popRM_ok {mt : Bool} {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (Δ : W2.Ctx),
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) →
    W2.popRefs L Δ = some (Δ.drop L.length)
  | [], Δ, _ => rfl
  | (y, u) :: L, [], hg => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (z, e) :: Δ, hg => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, he, hg⟩ := hg
    cases e with
    | ref r =>
      simp only [Soundness.Entry.GLe, Soundness.Entry.RefGLe] at he
      simp only [W2.popRefs, he.1, true_and, ite_true, List.length_cons, List.drop_succ_cons]
      exact popRM_ok L Δ hg
    | _ => simp [Soundness.Entry.GLe] at he

theorem popRM_corrN {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {R : List (String × Binding)} {mt : Bool} {sos : List W2.Node} {Γ : W2.Ctx} {mk : List Bool} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) →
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
    | ref r =>
      simp only [List.cons_append, List.length_cons, List.replicate_succ] at H
      cases H with
      | ref _ _ _ _ hr =>
        simpa only [List.length_cons, List.drop_succ_cons] using
          popRM_corrN L B Δ (by simpa using hl) hg hr
    | _ => simp [Soundness.Entry.GLe] at he

theorem nuOf_popRM {R : List (String × Binding)} {mt : Bool} {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) →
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
    · refine .inr (nuOf_popRM L B Δ (by simpa using hl) hg
        (fun b hb => hns b (List.mem_cons_of_mem _ hb))
        (fun b hb => hB b (List.mem_cons_of_mem _ hb)) k j hj ?_)
      simpa only [List.length_cons, List.drop_succ_cons] using hk

theorem nuOf_popRM_lt {R : List (String × Binding)} {mt : Bool} {sos : List W2.Node} {Γ : W2.Ctx} :
    ∀ (L : List (String × Ty)) (B : List (String × Binding)) (Δ : W2.Ctx),
    B.length = L.length →
    Soundness.Ctx.GLe p Δ (L.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, mt, false⟩)) ++ Γ) →
    (∀ b ∈ L, b.1 ≠ "self") →
    ∀ k < (Δ.drop L.length).length, nuOf (B ++ R) Δ k = nuOf R (Δ.drop L.length) k
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | (y, u) :: L, [], _, hl, _, _, _, _ => by simp at hl
  | (y, u) :: L, (x, b) :: B, [], _, hg, _, _, _ => by simp [Soundness.Ctx.GLe] at hg
  | (y, u) :: L, (x, b) :: B, (z, e) :: Δ, hl, hg, hns, k, hk => by
    simp only [List.map_cons, List.cons_append, Soundness.Ctx.GLe] at hg
    obtain ⟨rfl, -, hg⟩ := hg
    have hy : z ≠ "self" := hns _ List.mem_cons_self
    simp only [List.length_cons, List.drop_succ_cons] at hk ⊢
    have hk' : k < Δ.length := Nat.lt_of_lt_of_le hk (by simp)
    rw [List.cons_append, nuOf_cons_lt hy hk']
    exact nuOf_popRM_lt L B Δ (by simpa using hl) hg
      (fun b hb => hns b (List.mem_cons_of_mem _ hb)) k hk

/-- `AsgOK.pushRefs` over the `mu` bit. -/
theorem AsgOK.pushRefsM (mt : Bool) {sos : List W2.Node} (bs : List (String × Ty)) {Γ : W2.Ctx}
    {e : Expr} (hb : Soundness.Ctx.Bnd Γ) (hsb : Soundness.OsBnd Γ.length sos)
    (hx : ∀ x ∈ asgs e, OsNoX Γ x sos) (h : AsgOK Γ e) : AsgOK (W2.pushRefs mt sos bs Γ) e :=
  fun x hx' => ⟨NoMv.pushRefs mt sos bs (h x hx').1,
    (NoBr.pushRefs mt bs hb (h x hx').2 (hx x hx') hsb).2⟩

/-- One arm of `W2.armRefs` (`armRef` over the `mu` bit). -/
def armRefT (p : Program) (C : W2.Cert) (Γ : W2.Ctx) (en : EnumDecl) (mt : Bool)
    (sos : List W2.Node) (pat : Pat) (body : Expr) : Option W2.Out :=
  match W2.armBinds en pat with
  | none => none
  | some bs =>
    match W2.chk p C (W2.pushRefs mt sos bs Γ) body with
    | none => none
    | some ob =>
      match W2.popRefs bs.reverse ob.ctx with
      | none => none
      | some Γ' =>
        if W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os) then none
        else some ⟨ob.ty, W2.Ctx.prune Γ', ob.arr.map (adrop bs.length), W2.tyOs ob.ty ob.os⟩

theorem armRefsT_cons {Γ : W2.Ctx} {en : EnumDecl} {mt : Bool} {sos : List W2.Node} {pat : Pat}
    {body : Expr} {pats : List Pat} {bodies : List Expr} :
    W2.armRefs p C Γ en mt sos (pat :: pats) (body :: bodies) =
      (armRefT p C Γ en mt sos pat body).bind fun o =>
        (W2.armRefs p C Γ en mt sos pats bodies).map (o :: ·) := by
  simp only [W2.armRefs, armRefT]
  cases W2.armBinds en pat with
  | none => rfl
  | some bs =>
    simp only
    cases W2.chk p C (W2.pushRefs mt sos bs Γ) body with
    | none => rfl
    | some ob =>
      simp only
      cases W2.popRefs bs.reverse ob.ctx with
      | none => rfl
      | some Γ' =>
        simp only
        cases hc : W2.Ctx.reachesFrom Γ' Γ'.length (W2.tyOs ob.ty ob.os)
        · simp only [Bool.false_eq_true, ite_false, Option.bind_some]
          cases W2.armRefs p C Γ en mt sos pats bodies <;> rfl
        · rfl

theorem armRefsT_snoc {Γ : W2.Ctx} {en : EnumDecl} {mt : Bool} {sos : List W2.Node} {pat : Pat}
    {body : Expr} : ∀ (pats : List Pat) (bodies : List Expr), pats.length = bodies.length →
    W2.armRefs p C Γ en mt sos (pats ++ [pat]) (bodies ++ [body]) =
      (W2.armRefs p C Γ en mt sos pats bodies).bind fun os =>
        (armRefT p C Γ en mt sos pat body).map (os ++ [·])
  | [], [], _ => by
    simp only [List.nil_append, armRefsT_cons]
    simp only [W2.armRefs, Option.map_some, Option.bind_some]
    cases armRefT p C Γ en mt sos pat body <;> rfl
  | q :: pats, b :: bodies, h => by
    simp only [List.cons_append, armRefsT_cons]
    rw [armRefsT_snoc pats bodies (by simpa using h)]
    cases armRefT p C Γ en mt sos q b with
    | none => rfl
    | some o =>
      simp only [Option.bind_some]
      cases W2.armRefs p C Γ en mt sos pats bodies with
      | none => rfl
      | some os =>
        simp only [Option.bind_some, Option.map_some]
        cases armRefT p C Γ en mt sos pat body <;> rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-! ### Names an arm's binders do not bind -/

theorem find_pre {a X : St} {P : List (String × Binding)} (hb : binds X.ctx = P ++ binds a.ctx)
    {c : String} (hc : ∀ e ∈ P, c ≠ e.1) :
    (binds X.ctx).find? (·.1 == c) = (binds a.ctx).find? (·.1 == c) := by
  rw [hb, List.find?_append]
  have : P.find? (·.1 == c) = none := by
    rw [List.find?_eq_none]
    intro e he hec
    exact hc e he (beq_iff_eq.mp hec).symm
  rw [this]; rfl

theorem nameLv_pre {a X : St} {P : List (String × Binding)} (hb : binds X.ctx = P ++ binds a.ctx)
    (hcl : X.ctx.clause = a.ctx.clause) {c : String} {t : Int} (hc : ∀ e ∈ P, c ≠ e.1) :
    NameLv X c t ↔ NameLv a c t := by
  unfold NameLv; rw [find_pre hb hc, hcl]

theorem escLv_pre {a X : St} {P : List (String × Binding)} (hb : binds X.ctx = P ++ binds a.ctx)
    {c : String} {O : List String} {t : Int} {fs : Check.Fact} (hc : ∀ e ∈ P, c ≠ e.1) :
    EscLv X c O t fs ↔ EscLv a c O t fs := by
  unfold EscLv; rw [find_pre hb hc]

theorem aLv_pre {a X : St} {P : List (String × Binding)} (hb : binds X.ctx = P ++ binds a.ctx)
    (hcl : X.ctx.clause = a.ctx.clause) {c : String} {O : List String} {t : Int}
    (hc : ∀ e ∈ P, c ≠ e.1) : ALv X c O t ↔ ALv a c O t := by
  unfold ALv; rw [nameLv_pre hb hcl hc]
  exact or_congr Iff.rfl (exists_congr fun _ => escLv_pre hb hc)

/-- A name an arm's body aborts through is none of its binders (locals, not capabilities). -/
theorem nameLv_not_pre {a X : St} {P : List (String × Binding)}
    (hb : binds X.ctx = P ++ binds a.ctx) (hP : ∀ e ∈ P, ∃ id, e.2 = .loc id)
    (hx : ∀ e ∈ P, e.1 ≠ "self") {c : String} {t : Int} (h : NameLv X c t) :
    ∀ e ∈ P, c ≠ e.1 := by
  intro e he hce
  subst hce
  rcases h with ⟨ci, hci, -⟩ | ⟨hs, -⟩
  · rw [hb, List.find?_append] at hci
    cases hfd : P.find? (·.1 == e.1) with
    | none =>
      rw [List.find?_eq_none] at hfd
      exact hfd _ he (by simp)
    | some e' =>
      rw [hfd] at hci
      obtain ⟨id', he'⟩ := hP e' (List.mem_of_find?_eq_some hfd)
      simp [he'] at hci
  · exact hx e he hs

end decls

/-! ## One arm, simulated -/

section arm
variable {p : Program} {C : W2.Cert} {n : Nat}

set_option maxHeartbeats 8000000 in
/-- One arm of `match &mut x` after `matchArmPat` accepted it, with no guard in force outside any
clause: its `&mut` binders and their binder loans, its body (which uses no binder whole, `hmw`)
and the end of their scope simulate `armRefT … true` from the arm's start (`armR_sim`). -/
theorem armM_sim (hB : SimB p C n) (hGB : GoodB p C n) {cm : Int} {mk : List Bool} {Δ : W2.Ctx}
    {en : EnumDecl} {pat : Pat} {body : Expr} {vd : VariantDecl} {sOs : List Nat}
    {sos : List W2.Node} {sOwner : Check.Owner} {a : St} {β : Type}
    {K : Check.Info → List Nat → Check.M β} {P : β → St → Prop} (hK : ∀ bi os, Fr (K bi os))
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hmw : ∀ b ∈ pat.binders, b.1 ∉ Check.nonDerefNames body)
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body) (hox : ∀ y ∈ asgs body, OsNoX Δ y sos)
    (hgd : a.ctx.guards = []) (hmc : MaskCl Δ mk) (hvs : ValCl mk sos)
    (hcl : hasGuard body = true → a.ctx.clause = none)
    (hi : Inv p C a Δ cm mk) (hso : SosOK a Δ sOs sos)
    (hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd)
    (hl : pat.binders.length = vd.payload.length)
    (hty : ∀ t ∈ vd.payload, W2.payloadW2 t = true)
    (hcont : ∀ bi os sE o', os = bi.origins → armRefT p C Δ en true sos pat body = some o' →
      Post p C a Δ cm mk o' bi sE → bi.ty.hasErr = false →
      (noGuard body = true → SeqArrOk p a o'.arr) → QS (K bi os) sE P) :
    QS (do
      let ids ← Check.matchBinders (some true) (some vd) sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      K bi os) a P := by
  have hm := hi.mute
  refine qs_bind' (by fr_tac)
    (fun _ => fr_bind (fr_chkBlock _ _) fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_matchBindersMR hm) fun ids s1 ⟨ds, hs1, hids, hnames, hnd, hrelJ⟩ hm1 _ => ?_)
  have hrel := mbIdx_rel vd sOs hty pat.binders 0 ds (by simpa using hl) hrelJ
  simp only [List.drop_zero] at hrel
  have hlen := UnitF2.length hrel
  generalize hbs : (pat.binders.zip vd.payload).filterMap
    (fun ((b, _), t) => if b = "_" then none else some (b, t)) = bs at *
  have hnamesB : bs.map (·.1) = (pat.binders.map (·.1)).filter (· != "_") := by
    rw [← MDRel.names hrel]; exact hnames
  have hbs' : W2.armBinds en pat = some bs := by
    rw [← hbs]; exact armBinds_of hf hl (hnames ▸ hnd)
  have hx : ∀ d ∈ ds, d.1.1 ≠ "self" := by
    intro d hd
    have : d.1.1 ∈ ds.map (·.1.1) := List.mem_map_of_mem hd
    rw [hnames] at this
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (List.mem_filter.mp this).1
    rw [← he]; exact hself b hb
  have hbD : binds (declsStL sOwner ds a).ctx =
      (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := declsStL_binds sOwner ds a
  have hb1 : binds s1.ctx = binds (declsStL sOwner ds a).ctx := by
    rw [hs1, binds_withScopes_cons, hbD]; rfl
  obtain ⟨hsw, hscl, -⟩ := declsStL_same sOwner ds a
  obtain ⟨hiD, -⟩ := declsM_inv sOwner hrel a Δ mk hx hi hso
  have hi1 : Inv p C s1 (W2.pushRefs true sos bs Δ) cm (List.replicate bs.length false ++ mk) := by
    rw [hs1]; exact inv_withScopes (by rw [← hs1, hb1]) hiD (GStack.armL hi.winv.stack sOwner ds)
  have hvis1 : Vis (W2.pushRefs true sos bs Δ) (List.replicate bs.length false ++ mk) body := by
    refine vis_pushR (fun _ x hx' => ?_) fun x hx' => ?_
    · rw [hnamesB] at hx'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx').1
      exact hmw b hb
    · rcases hvis x hx' with ⟨h1, h2⟩ | h
      · left; rw [hnamesB]; exact List.mem_filter.mpr ⟨h1, by simpa using h2⟩
      · exact Or.inr h
  have hm1' : s1.mute = 0 := hi1.mute
  have hg1 : s1.ctx.guards = [] := by
    rw [hs1]; exact (declsStL_misc sOwner ds a).2.2.2.2.trans hgd
  have hgi1 : GImm s1 (W2.pushRefs true sos bs Δ) (List.replicate bs.length false ++ mk)
      (hasGuard body) (bfree body) (Check.takesPayload body) := by
    refine ⟨maskCl_pushRefs bs hmc (CorrN.len hi.corr) hvs, fun ⟨h, hc⟩ => ?_, fun h => absurd hg1 h,
      fun h => NoSelfFin.pushRefs bs (hi.corr.noSelfFin (hcl (h.resolve_right fun h' => h' hg1)))⟩
    exfalso
    rcases h with h | h
    · exact hc (by rw [hs1]; exact hscl.trans (hcl h))
    · exact h hg1
  have hsb := hso.bnd
  refine qs_bind' (fr_chkBlock _ _) (fun _ => fr_bind (by fr_tac) fun _ => hK _ _)
    (qs_mono (qs_and (hB body hkb s1 _ cm _ hwb hsynb habb hvis1
        (AsgOK.pushRefsM true bs hi.corr.bnd hsb hox hasg) hgi1 hi1 (GH.nil hg1))
      (hGB body hkb s1 _ hwb hsynb hi1.winv ⟨hsynb, .inl hg1⟩ hi1.glob hi1.capScope hi1.bindTy))
      fun bi s7 ⟨⟨ob, hob, hpb, hab⟩, hnt⟩ hm7 _ => ?_)
  have hsc7 : s7.ctx.scopes = declsPsL a.ctx.locals.size ds :: a.ctx.scopes := by
    rw [hpb.ctl.scopes, hs1]; rfl
  obtain ⟨hndps, -⟩ := declsPsL_ids a.ctx.locals.size ds
  refine qs_bind' (by fr_tac) (fun _ => hK _ _)
    (qs_mono (qs_matchArmEnd_ok (hm7.trans hm1') hpb.winv.mutFree.muts hsc7 hndps)
      fun os sE ⟨hos, hsE, _, hval, hesc⟩ _ _ => ?_)
  -- the body's outcome, from the state of the declarations as `let`s
  have hpD : Post p C (declsStL sOwner ds a) (W2.pushRefs true sos bs Δ) cm
      (List.replicate bs.length false ++ mk) ob bi
      (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    have := post_withScopes (declsStL sOwner ds a).ctx.scopes hpb (by
      show binds (declsStL sOwner ds a).ctx = binds s1.ctx; exact hb1.symm)
      (GStack.back (sc := declsPsL a.ctx.locals.size ds :: a.ctx.scopes) hiD.winv.stack
        (by rw [← hs1]; exact hpb.ctl))
      (fun g hg => absurd (show g ∈ s1.ctx.guards from hg) (by rw [hg1]; simp))
    rw [hs1] at this
    exact this
  obtain ⟨hgo, hga⟩ := Soundness.chk_gle' (p := p) (C := C) body hob
  have hgo' : Soundness.Ctx.GLe p ob.ctx
      (bs.reverse.map (fun b => (b.1, W2.Entry.ref ⟨.ref b.2, sos, true, false⟩)) ++ Δ) := by
    rw [← Soundness.pushRefs_eq]; exact hgo
  have hpop : W2.popRefs bs.reverse ob.ctx = some (ob.ctx.drop bs.length) := by
    have := popRM_ok bs.reverse ob.ctx hgo'; rwa [List.length_reverse] at this
  have htos : ∀ {n : W2.Node}, n ∈ W2.tyOs ob.ty ob.os → n ∈ ob.os :=
    fun {n} hn => by unfold W2.tyOs at hn; split at hn <;> simp_all
  have hlenB : ((declsPsL a.ctx.locals.size ds).reverse).length = bs.reverse.length := by
    simp [declsPsL_length, hlen]
  have hnsB : ∀ b ∈ bs.reverse, b.1 ≠ "self" := fun b hb => by
    have : b.1 ∈ ds.map (·.1.1) := by
      rw [MDRel.names hrel]; exact List.mem_map_of_mem (List.mem_reverse.mp hb)
    obtain ⟨d, hd, he⟩ := List.mem_map.mp this
    rw [← he]; exact hx d hd
  have hlocB : ∀ b ∈ (declsPsL a.ctx.locals.size ds).reverse, ∃ id, b.2 = .loc id :=
    fun b hb => (declsPsL_mem _ _ b (List.mem_reverse.mp hb)).2
  have hselfB : ∀ b ∈ (declsPsL a.ctx.locals.size ds).reverse, b.1 ≠ "self" := fun b hb => by
    obtain ⟨⟨d, hd, he⟩, -⟩ := declsPsL_mem _ _ b (List.mem_reverse.mp hb)
    rw [he]; exact hx d hd
  have hidsB : ∀ j, j ∈ locIds (declsPsL a.ctx.locals.size ds).reverse → j ∈ ids := fun j hj => by
    rw [unit_locIds_reverse] at hj; rw [hids]; exact List.mem_reverse.mp hj
  have hbB : binds s7.ctx = (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx :=
    (binds_of_scopes hpb.ctl.scopes).trans (hb1.trans hbD)
  have hnd1 : (locIds ((declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx)).Nodup := by
    have := hi1.nodup; rwa [hb1, hbD] at this
  have hval' : ∀ j ∈ bi.origins, j ∉ ids := fun j hj hji => by
    have := List.any_eq_false.mp hval j hj
    simp [hji] at this
  have htail : ob.ty ≠ .never → ∃ G X, CorrN p (withScopes s7 (declsStL sOwner ds a).ctx.scopes)
      s7.flow G X (nuOf ((declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx) ob.ctx) cm
      (binds a.ctx) (ob.ctx.drop bs.length) mk := fun hn => by
    obtain ⟨c1, -⟩ := hpD.ok hn
    rw [hbD] at c1
    have c1' := popRM_corrN bs.reverse _ ob.ctx hlenB hgo' (by rw [List.length_reverse]; exact c1)
    rw [List.length_reverse] at c1'
    exact ⟨_, _, c1'⟩
  -- the arm end's R-Escape (S1b): no borrow left, and not the value, names a binder's level
  have hrb : ob.ty ≠ .never → RefsBelow (ob.ctx.drop bs.length).length (ob.ctx.drop bs.length) := by
    intro hn e he r hr k hk
    obtain ⟨G, X, ht⟩ := htail hn
    obtain ⟨o, ho, hok⟩ : ∃ o ∈ r.os, o = .loc k ∨ o = .variant k none := by
      rcases hk with hk | hk
      · exact ⟨_, hk, .inl rfl⟩
      · exact ⟨_, hk, .inr rfl⟩
    obtain ⟨id, hid, j, hj, hjo⟩ := (ht.refHolds e he r hr o ho).2 k hok
    refine Nat.lt_of_not_le fun hge => ?_
    have hjB := nuOf_popRM bs.reverse _ ob.ctx hlenB hgo' hnsB hlocB k j hj
      (by rw [List.length_reverse]; exact hge)
    have hidS : id ∈ scopeIds s7.ctx :=
      locIds_scopeIds (by rw [hbB, locIds_append]; exact List.mem_append_right _ hid)
    have hidn : ids.contains id = false := by
      cases hc : ids.contains id
      · rfl
      · exfalso
        rw [locIds_append, List.nodup_append] at hnd1
        have : id ∈ locIds (declsPsL a.ctx.locals.size ds).reverse := by
          rw [unit_locIds_reverse, ← hids]; exact List.mem_reverse.mpr (by simpa using hc)
        exact hnd1.2.2 id this id hid rfl
    exact hesc id hidS hidn j (hidsB j hjB) hjo
  have hbb : ob.ty ≠ .never → ∀ k, LvIn k (W2.tyOs ob.ty ob.os) →
      k < (ob.ctx.drop bs.length).length := by
    intro hn k hk
    obtain ⟨-, -, -, -, c5⟩ := hpD.ok hn
    rw [hbD] at c5
    obtain ⟨j, hj, hjo⟩ := c5.2.2.1 k hk
    exact Nat.lt_of_not_le fun hge => hval' j hjo (hidsB j (nuOf_popRM bs.reverse _ ob.ctx hlenB hgo'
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
  have hao : armRefT p C Δ en true sos pat body =
      some ⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length), ob.arr.map (adrop bs.length),
        W2.tyOs ob.ty ob.os⟩ := by
    simp only [armRefT, hbs', hob, hpop, hreach, Bool.false_eq_true, ite_false]
  -- the abort points through the declarations popped one at a time, at type `!`; the value
  -- and the final context related directly
  let i0 : Check.Info := ⟨if s7.flow.dead = true then .never else
    if ob.ty = .never then .unit else CTy.of ob.ty, bi.eff, bi.origins, bi.owner⟩
  have hp0 : Post p C (declsStL sOwner ds a) (W2.pushRefs true sos bs Δ) cm
      (List.replicate bs.length false ++ mk) ⟨.never, ob.ctx, ob.arr, ob.os⟩ i0
      (withScopes s7 (declsStL sOwner ds a).ctx.scopes) :=
    hpD.retype rfl rfl (fun h => absurd rfl h) (EffLe.refl _)
  have hd0 : i0.ty = .never → (withScopes s7 (declsStL sOwner ds a).ctx.scopes).flow.dead = true := by
    show (if s7.flow.dead = true then _ else _) = _ → s7.flow.dead = true
    cases s7.flow.dead
    · intro h
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
      · rename_i hn; exact absurd (seq_of_never h) hn
    · intro _; rfl
  have hP0 := declsM_popN sOwner (ie := bi.eff) (bos := W2.tyOs ob.ty ob.os) hrel a Δ mk _
    ⟨.never, ob.ctx, ob.arr, ob.os⟩ i0 _ hx hi hso hp0 rfl hd0 hpop hga (EffLe.refl _)
  have hsE' : sE = endStL a ds (withScopes s7 (declsStL sOwner ds a).ctx.scopes) := by
    rw [hsE]; simp only [endStL, ← endFlow_declsPsL]; rfl
  rw [← hsE'] at hP0
  have hP := hP0.setOk (o' := ⟨ob.ty, W2.Ctx.prune (ob.ctx.drop bs.length),
      ob.arr.map (adrop bs.length), W2.tyOs ob.ty ob.os⟩) rfl (fun hn => by
    have hn' : ob.ty ≠ .never := hn
    obtain ⟨c1, c2, -, c4, c5⟩ := hpD.ok hn'
    rw [hbD] at c1 c5
    have hag : ∀ k < (ob.ctx.drop bs.length).length, nuOf (binds a.ctx) (ob.ctx.drop bs.length) k =
        nuOf ((declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx) ob.ctx k := fun k hk => by
      have := nuOf_popRM_lt (R := binds a.ctx) bs.reverse _ ob.ctx hlenB hgo' hnsB k
        (by rw [List.length_reverse]; exact hk)
      rw [List.length_reverse] at this; exact this.symm
    have hc : CorrN p (withScopes s7 (declsStL sOwner ds a).ctx.scopes) s7.flow
        (Guarded (withScopes s7 (declsStL sOwner ds a).ctx.scopes))
        (DeadH p (withScopes s7 (declsStL sOwner ds a).ctx.scopes) s7.flow)
        (nuOf (binds a.ctx) (ob.ctx.drop bs.length)) cm (binds a.ctx) (ob.ctx.drop bs.length) mk := by
      have c1' := popRM_corrN bs.reverse _ ob.ctx hlenB hgo' (by rw [List.length_reverse]; exact c1)
      rw [List.length_reverse] at c1'
      exact CorrN.X_mono (fun _ h => h.elim (fun e => by simp [Ex] at e) id) (c1'.narrow (hrb hn') hag)
    have hdE : sE.flow.dead = s7.flow.dead := by rw [hsE']; exact endFlL_dead _ _ _
    show CorrX p sE sE.flow (Guarded sE) (Ex [] sE sE.flow) cm (binds a.ctx)
        (W2.Ctx.prune (ob.ctx.drop bs.length)) mk ∧ sE.flow.dead = false ∧ _ ∧ _ ∧
      PhiVal sE (nuOf (binds a.ctx) (W2.Ctx.prune (ob.ctx.drop bs.length))) bi.origins ob.ty
        (W2.tyOs ob.ty ob.os)
    rw [prune_bnd (hbnd hn')]
    refine ⟨?_, by rw [hdE]; exact c2, ?_, ⟨c4.1, fun m hm => c4.2 m (htos hm)⟩, ?_⟩
    · rw [hsE']
      have h2 := corr_ctx (s := withScopes s7 (declsStL sOwner ds a).ctx.scopes)
        (s' := endStL a ds (withScopes s7 (declsStL sOwner ds a).ctx.scopes)) rfl rfl rfl hc
      have h3 := corr_flow_other h2
        (f' := (endStL a ds (withScopes s7 (declsStL sOwner ds a).ctx.scopes)).flow)
        (fun j hj => endFlL_get_lt _ _ _ _ (hi.winv.bindSz j hj))
        (fun j m _ h => by
          rw [show (endStL a ds _).flow = endFlL _ _ _ from rfl, endFlL_orig]; exact h)
        (fun _ _ h => h.lose (endFlL_lose _ _ _))
      exact CorrN.X_mono (X := DeadH p (withScopes s7 (declsStL sOwner ds a).ctx.scopes) s7.flow)
        (fun _ h => Or.inr (DeadH.of_locals (s := withScopes s7 (declsStL sOwner ds a).ctx.scopes)
          (deadH_endFlL h _ _) (fun _ hj => ⟨hj, rfl⟩) fun _ _ hj hj' => hj (by
            change _ ∈ locIds (binds (declsStL sOwner ds a).ctx)
            rw [hbD, locIds_append]; exact List.mem_append_right _ hj')))
        (corr_G (G := Guarded (withScopes s7 (declsStL sOwner ds a).ctx.scopes)) (fun _ h => h) h3)
    · have c2' : s7.flow.dead = false := c2
      have c2'' : (withScopes s7 (declsStL sOwner ds a).ctx.scopes).flow.dead = false := c2
      simp [i0, hn', c2', c2'']
    · rw [hsE']
      exact (((c5.of_sub fun _ h => htos h).nu fun k hk =>
        hag k (hbb hn' k (hk.sub fun _ h => tyOs_sub h))).of_ctx rfl rfl))
  refine hcont bi os sE _ hos hao (hP.retype rfl rfl (fun hn => ?_) (EffLe.refl _)) hnt
    fun hg r hr t ht hwt => ?_
  · obtain ⟨-, -, c3, c4, -⟩ := hpb.ok hn
    exact ⟨hn, c3, ⟨c4.1, fun n hn => c4.2 n (htos hn)⟩, (hP.ok hn).2.2.2.2⟩
  · -- the arm's abort points, through the binders popped (as a by-value arm's)
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hb1' : binds s1.ctx = (declsPsL a.ctx.locals.size ds).reverse ++ binds a.ctx := hb1.trans hbD
    have hcl1 : s1.ctx.clause = a.ctx.clause := by rw [hs1]; exact hscl
    have hw1 : s1.ctx.withs = a.ctx.withs := by rw [hs1]; exact hsw
    obtain ⟨t', ht', -⟩ := hpb.eff r' hr'
    have hnot := nameLv_not_pre hb1' hlocB hselfB ht'
    exact abortFree_drop _ _ (hab hg r' hr' t ((aLv_pre hb1' hcl1 hnot).2 ht)
      (by rw [hw1]; exact hwt))

/-- `match &mut x`'s arm loop simulation invariant (`LoopSR` over `armRefs … true`). -/
def LoopSM (p : Program) (C : W2.Cert) (en : EnumDecl) (Δ : W2.Ctx) (sos : List W2.Node) (cm : Int)
    (mk : List Bool) (s1 : St) (e0 : Check.Eff) (ng : Prop) (done : List (Pat × Expr))
    (r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat) (st : St) : Prop :=
  ∃ os, W2.armRefs p C Δ en true sos (done.map (·.1)) (done.map (·.2)) = some os ∧ EffLe e0 r.1 ∧
    ((os = [] ∧ r.2.2.1 = none ∧ r.2.1 = none ∧ st = s1) ∨
     (∃ o os' J t ow jf, os = o :: os' ∧ W2.joinArms p o os' = some J ∧ r.2.1 = some (t, ow) ∧
       r.2.2.1 = some jf ∧ t.hasErr = false ∧
       Post p C s1 Δ cm mk J ⟨t, r.1, r.2.2.2, ow⟩ (seqReset st jf) ∧ (ng → SeqArrOk p s1 J.arr)))

theorem LoopSM.pre {en : EnumDecl} {Δ : W2.Ctx} {sos : List W2.Node} {cm : Int} {mk : List Bool}
    {s1 : St} {e0 : Check.Eff} {ng : Prop} {done : List (Pat × Expr)}
    {r : Check.Eff × Option (CTy × Check.Owner) × Option Flow × List Nat} {st : St}
    (h : LoopSM p C en Δ sos cm mk s1 e0 ng done r st) : ArmPre p s1 r st := by
  obtain ⟨_, _, _, h⟩ := h
  rcases h with ⟨-, h1, h2, h3⟩ | ⟨_, _, _, _, _, jf, -, -, -, hjf, -, hpJ, -⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨jf, hjf, hpJ.ctl, hpJ.winv⟩

set_option maxHeartbeats 8000000 in
/-- One step of `match &mut x`'s arm loop, simulated (`stepR_sim`). -/
theorem stepM_sim (hB : SimB p C n) (hGB : GoodB p C n) {l : Nat} {sty : CTy} {en : EnumDecl}
    {sOs : List Nat} {sos : List W2.Node} {sOwner : Check.Owner} {pat : Pat} {body : Expr}
    {s1 : St} {Δ : W2.Ctx} {cm : Int} {mk : List Bool} {e0 : Check.Eff} {ng : Prop}
    {done : List (Pat × Expr)} {eff : Check.Eff} {joined : Option (CTy × Check.Owner)}
    {jflow : Option Flow} {jos : List Nat} {st : St}
    (hi1 : Inv p C s1 Δ cm mk) (hso : SosOK s1 Δ sOs sos)
    (hgd : s1.ctx.guards = []) (hmc : MaskCl Δ mk) (hvs : ValCl mk sos)
    (hcl : hasGuard body = true → s1.ctx.clause = none)
    (hngg : ng → noGuard body = true)
    (hkb : 3 * wd body + 1 < n) (hwb : codeS1 body = true) (hsynb : synOK body = true)
    (habb : W4.argsIn (W4.sigOf p) body = true)
    (hself : ∀ b ∈ pat.binders, b.1 ≠ "self")
    (hmw : ∀ b ∈ pat.binders, b.1 ∉ Check.nonDerefNames body)
    (hvis : ∀ x ∈ W2.fv body, (x ∈ pat.binders.map (·.1) ∧ x ≠ "_") ∨
      (maskOf Δ mk x = false ∧ (∀ t, W2.Ctx.find Δ x ≠ some (.held t)) ∧
        (∀ T kd o, W2.Ctx.find Δ x ≠ some (.loc (.cont T kd) o)) ∧
        (x ∈ Check.nonDerefNames body → ∀ r, W2.Ctx.find Δ x = some (.ref r) → r.mu = false)))
    (hasg : AsgOK Δ body) (hox : ∀ y ∈ asgs body, OsNoX Δ y sos)
    (hty : ∀ vd ∈ en.variants, ∀ t ∈ vd.payload, W2.payloadW2 t = true)
    (hI : LoopSM p C en Δ sos cm mk s1 e0 ng done (eff, joined, jflow, jos) st)
    (hF : LoopFr s1 (eff, joined, jflow, jos) st) :
    QS (do
      let vd? ← Check.matchArmPat sty (some en) (some true) false pat
      Check.modifyFlow fun _ => s1.flow
      let ids ← Check.matchBinders (some true) vd? sOs sOwner pat.binders
      let bi ← Check.chkBlock n body
      let os ← Check.matchArmEnd ids bi body.line
      let fl ← Check.getFlow
      let jflow' ← Check.matchFlow l jflow fl
      let joined' ← Check.matchJoin l joined bi
      pure (ForInStep.yield (eff.join bi.eff, joined', jflow', jos ++ os))) st
      fun r st' => ∃ b', r = .yield b' ∧
        LoopSM p C en Δ sos cm mk s1 e0 ng (done ++ [(pat, body)]) b' st' := by
  obtain ⟨os0, hos0, he0, hI⟩ := hI
  have hpre : st.mute = 0 ∧ Inv p C (seqReset st s1.flow) Δ cm mk ∧ Ctl p s1 (seqReset st s1.flow) := by
    rcases hI with ⟨-, -, -, rfl⟩ | ⟨o, os', J, t, ow, jf, -, -, -, hjf, -, hpJ, -⟩
    · exact ⟨hi1.mute, hi1, Ctl.refl p _⟩
    · exact ⟨hpJ.winv.mute, seq_inv_reset (s4 := seqReset st jf) hi1 hpJ.ctl hpJ.winv
          fun h => FrLive.reset (s4 := seqReset st jf) hpJ.ctl.frame h (hF jf hjf h),
        seq_reset_ctl (s4 := seqReset st jf) hpJ.ctl⟩
  obtain ⟨hmst, hia, hca⟩ := hpre
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (qs_matchArmPat_mut hmst) fun vd? st1 ⟨hst1, hvd, hsome, hlen⟩ _ _ => ?_)
  subst st1
  obtain ⟨vd, hvd'⟩ := Option.isSome_iff_exists.mp (hsome (Or.inl rfl))
  subst hvd'
  have hf : en.variants.find? (fun (v : VariantDecl) => v.name == pat.variant) = some vd := hvd.symm
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hdone : (done ++ [(pat, body)]).map (·.1) = done.map (·.1) ++ [pat] ∧
      (done ++ [(pat, body)]).map (·.2) = done.map (·.2) ++ [body] := by simp
  refine armM_sim (a := seqReset st s1.flow) (Δ := Δ) hB hGB (fun _ _ => by fr_tac) hkb hwb hsynb
    habb hself hmw hvis hasg hox (hca.guards.trans hgd)
    hmc hvs (fun h => hca.clause.trans (hcl h)) hia (hso.binds (seq_ctl_binds hca) hca.clause) hf (hlen vd rfl)
    (hty vd (List.mem_of_find?_eq_some hf)) fun bi os sE o' hos hao hpa hnt harr => ?_
  subst hos
  have hos1 : W2.armRefs p C Δ en true sos ((done ++ [(pat, body)]).map (·.1))
      ((done ++ [(pat, body)]).map (·.2)) = some (os0 ++ [o']) := by
    rw [hdone.1, hdone.2, armRefsT_snoc _ _ (by simp), hos0, Option.bind_some, hao]; rfl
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
    have hgall := Soundness.armRefs_gle' (p := p) (C := C) _ _ hos1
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

/-! ## The scrutinee's state -/

section scrut
variable {p : Program}

theorem shapeSt_dead (s : St) (id : Nat) : (shapeSt p s id).2.flow.dead = s.flow.dead := by
  unfold shapeSt
  split
  · split
    · rfl
    · simp [varSt, Flow.set, Flow.setOrig]
  · rfl

end scrut

end KW.Refine
