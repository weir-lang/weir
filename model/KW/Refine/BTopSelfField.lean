/-
The leaf `self.f` (slice B, round 3715): weir's `chkKind` of `.read l (.selfField f)` against
`check₂`'s (`chk_selfField`). Weir types the field from the unit header (`placeTy`: `selfTy`, else
the clause's fields), reports a field local `finally` no longer owns (W-Move), and moves a non-copy
field out of `self` (`takeSelfField`: unowns its field local; a clause owns no field local and
reports), ending the loans of its place first as a write does (a renewal, `RenewSt`; decision
15421). The read has no abort point and changes nothing else.
-/
module

public import KW.Refine.SimRead
public import KW.Refine.ReentrySim
public import KW.Refine.SimResume
public import KW.Refine.SimWithCtl

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- The type weir's `placeTy` gives `self.f` without reporting: a field of drop glue's struct
(`selfTy`) read at its holder's home in the ambient region (`CTy.atHome`, S6 R6), else of the
clause context's fields. -/
def SelfFieldTy (s : St) (f : String) (t : CTy) : Prop :=
  (∃ ty st ft amb, s.ctx.selfTy = some ty ∧ Check.derefStruct s.prog ty = some st ∧
      Check.fieldTy s.prog st f = some ft ∧ t = ft.atHome amb ((Check.derefHome ty).getD "home")) ∨
    (s.ctx.selfTy = none ∧ ∃ cl fp, s.ctx.clause = some cl ∧ cl.fields.find? (·.name == f) = some fp ∧
      t = CTy.of fp.ty)

/-- What a quiet `self.f` read leaves: the state, or a renewal of it (the loans of the field's
place ended) with the field local unowned (a non-copy field `finally` owned). -/
def SelfFieldPost (s : St) (f : String) (t : CTy) (i : Check.Info) (s' : St) : Prop :=
  SelfFieldTy s f t ∧ i.ty = t ∧ i.origins = s'.ctx.selfDeps.toList ∧
    (∀ id, (s.ctx.selfFields.getD []).lookup f = some id → s.flow.get id = true) ∧
    ((Check.isCopy s.prog t = true ∧ s' = s) ∨
     (Check.isCopy s.prog t = false ∧ ∃ ws, s.ctx.selfFields = some ws ∧
       ((∃ id s1, ws.lookup f = some id ∧ RenewSt s s1 ∧
          s' = { s1 with flow := s1.flow.set id false }) ∨
        (ws.lookup f = none ∧ s' = s))))

theorem noop_ownedPlace' (q : Place) : NoOp (Check.ownedPlace q) := by
  induction q with
  | deref r ih => unfold Check.ownedPlace; no_tac
  | field r f ih => unfold Check.ownedPlace; no_tac
  | _ => unfold Check.ownedPlace; no_tac <;> simp_all

theorem noop_placeOwner' (q : Place) : NoOp (Check.placeOwner q) := by
  have := noop_ownedPlace' q
  unfold Check.placeOwner; no_tac

theorem qs_readOrigins_selfField {f : String} {s : St} {P : List Nat → St → Prop}
    (h : P s.ctx.selfDeps.toList s) : QS (Check.readOrigins (.selfField f)) s P := fun _ => h

theorem qs_placeOwner_any {q : Place} {s : St} {P : Check.Owner → St → Prop} (h : ∀ o, P o s) :
    QS (Check.placeOwner q) s P := qs_noop (noop_placeOwner' q) (h _)

theorem qs_ambientId_any {s : St} {P : String → St → Prop} (h : ∀ a, P a s) :
    QS Check.ambientId s P := qs_noop noop_ambientId (h _)

/-- A use of `self` only reports (`selfHeld`, `noop_selfHeld`). -/
theorem qs_selfHeld_any {l : Nat} {s : St} {P : Unit → St → Prop} (h : ∀ a, P a s) :
    QS (Check.selfHeld l) s P := qs_noop (noop_selfHeld l) (h _)

qs_register qs_readOrigins_selfField
qs_register qs_placeOwner_any
qs_register qs_ambientId_any
qs_register qs_selfHeld_any

/-- `qs_tac` without `qs_noopc`: walks every step, reads included. -/
macro "qs_walk" : tactic => `(tactic| repeat' (first | qs_bindc | with_reducible (first | atom qs | qs_atom) | (with_reducible apply qs_pure) | (with_reducible intro _) | split | (dsimp only) | (simp only [])))

set_option maxHeartbeats 4000000 in
/-- Weir's `placeTy` of `self.f`, quiet: the header's field type, the field local (if any) owned. -/
theorem qs_placeTy_selfField {l : Nat} {f : String} {s : St} {P : CTy × Bool → St → Prop}
    (hm : s.mute = 0)
    (h : ∀ t b, SelfFieldTy s f t →
      (∀ id, (s.ctx.selfFields.getD []).lookup f = some id → s.flow.get id = true) → P (t, b) s) :
    QS (Check.placeTy (.selfField f) l) s P := by
  simp only [Check.placeTy]
  qs_walk
  all_goals first
    | exact h _ _ (.inl ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, rfl⟩) (fun id hid => by simp_all)
    | exact h _ _ (.inr ⟨‹_›, _, _, ‹_›, ‹_›, rfl⟩) (fun id hid => by simp_all)

set_option maxHeartbeats 4000000 in
/-- Weir's `self.f` read, quiet. -/
theorem qs_readSelfField {n l : Nat} {f : String} {s : St} (hm : s.mute = 0)
    (hprog : Check.usesMut s.prog = false)
    (hk : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan) :
    QS (Check.chkKind (n + 1) (.read l (.selfField f))) s fun i s' =>
      ∃ t, SelfFieldPost s f t i s' := by
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.noteMutRead_free hprog, hprog, Bool.false_eq_true, ↓reduceIte]
  qs_bindc
  refine qs_placeTy_selfField hm fun t b hty hown => ?_
  intro _ _
  unfold Check.takeSelfField
  qs_walk
  -- the move: the loans of the field's place end, a renewal
  all_goals try (refine qs_mono (qs_endLoans_renew hk) fun _ s1 hr _ _ => ?_; qs_walk)
  all_goals refine ⟨t, hty, rfl, rfl, hown, ?_⟩
  all_goals first
    | exact .inl ⟨by simpa using ‹¬(!Check.isCopy s.prog (t, b).fst) = true›, rfl⟩
    | exact .inr ⟨by simpa using ‹(!Check.isCopy s.prog (t, b).fst) = true›, _, ‹_›,
        .inl ⟨_, _, ‹_›, ‹RenewSt s _›, rfl⟩⟩
    | exact .inr ⟨by simpa using ‹(!Check.isCopy s.prog (t, b).fst) = true›, _, ‹_›,
        .inr ⟨Option.eq_none_iff_forall_ne_some.mpr fun n hn => by simp_all, rfl⟩⟩

/-! ## The field locals -/

/-- Weir's field locals are fresh: below the locals' size, bound by no name, no pending operand,
not the clause's frame node (`WInv0.selfIds`). -/
def SelfIds (s : St) : Prop :=
  ∀ ws, s.ctx.selfFields = some ws → ∀ x id, (x, id) ∈ ws → id < s.ctx.locals.size ∧
    id ∉ locIds (binds s.ctx) ∧ id ∉ s.ctx.pending ∧ s.ctx.frame ≠ some id

theorem lookup_mem {x : String} {id : Nat} : ∀ {ws : List (String × Nat)},
    ws.lookup x = some id → (x, id) ∈ ws
  | [], h => by simp at h
  | (y, j) :: ws, h => by
    by_cases hx : x = y
    · subst hx
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hb : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- What a quiet `self.f` read leaves of weir's frame facts (`CtlAt`), its field locals fresh. -/
theorem selfField_ctl {p : Program} {s s' : St} {t : CTy} {x : String} {i : Check.Info}
    (hw : WInv p s) (hids : SelfIds s) (h : SelfFieldPost s x t i s') :
    Ctl p s s' ∧ WInv p s' ∧ Keep ["self"] s s' ∧ StaleK s s' := by
  obtain ⟨-, -, -, -, hc⟩ := h
  rcases hc with ⟨-, rfl⟩ | ⟨-, ws, hws, ⟨id, s1, hid, hr, rfl⟩ | ⟨-, rfl⟩⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl _ _, StaleK.refl _⟩
  · obtain ⟨hsz, hb, hp, -⟩ := hids ws hws x id (lookup_mem hid)
    obtain ⟨L, G, E, R, f1, rfl⟩ := hr.st
    have hc1 := hr.ctl hw
    exact ⟨hc1.trans (Ctl.setFree hp), with_winv_setFree (hr.winv hw) hp
      (Nat.lt_of_lt_of_le hsz hr.ext.size),
      Keep.trans (hr.keep hw) (Keep.mono (Keep.setFree hb) (fun _ h => nomatch h)) hc1 hw,
      StaleK.trans (hr.stk hw) hc1 (StaleK.setFree _ id)⟩
  · exact ⟨Ctl.refl p _, hw, Keep.refl _ _, StaleK.refl _⟩

/-- A quiet `self.f` read keeps the frame node owned, its field locals fresh. -/
theorem selfField_fr {p : Program} {s s' : St} {t : CTy} {x : String} {i : Check.Info}
    (hw : WInv p s) (hids : SelfIds s) (h : SelfFieldPost s x t i s') : FrLive s → FrLive s' := by
  obtain ⟨-, -, -, -, hc⟩ := h
  rcases hc with ⟨-, rfl⟩ | ⟨-, ws, hws, ⟨id, s1, hid, hr, rfl⟩ | ⟨-, rfl⟩⟩
  · exact id
  · obtain ⟨-, -, -, hfr⟩ := hids ws hws x id (lookup_mem hid)
    obtain ⟨L, G, E, R, f1, rfl⟩ := hr.st
    exact fun h0 => FrLive.set (fun fr hf e => hfr (e ▸ hf)) (hr.frLive hw h0)
  · exact id

/-- Reading a field type at a home adds no error type (`CTy.atHome` only renames regions). -/
theorem atHome_hasErr (a h : String) {t : CTy} (ht : t.hasErr = false) :
    (t.atHome a h).hasErr = false := by
  induction t <;> simp only [CTy.atHome, CTy.hasErr] at ht ⊢ <;> (repeat' split) <;>
    simp_all only [CTy.hasErr]

/-- The type of a quiet `self.f` read has no error type in it. -/
theorem selfFieldTy_hasErr {s : St} {f : String} {t : CTy} (h : SelfFieldTy s f t) :
    t.hasErr = false := by
  rcases h with ⟨ty, st, ft, amb, -, -, h, rfl⟩ | ⟨-, cl, fp, -, -, rfl⟩
  · simp only [Check.fieldTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, q, -, rfl⟩ := h
    exact atHome_hasErr _ _ (CTy.of_hasErr _)
  · exact CTy.of_hasErr _

theorem fv_selfField (l : Nat) (f : String) : W2.fv (.read l (.selfField f)) = ["self"] := by
  simp [W2.fv, W2.placeName]

section
variable {p : Program} {n : Nat}

theorem ctlK_selfField' (l : Nat) (f : String) (s : St) (hw : WInv p s) (hids : SelfIds s) :
    QS (Check.chkKind (n + 1) (.read l (.selfField f))) s fun _ s' => Ctl p s s' ∧ WInv p s' ∧
      Keep (W2.fv (.read l (.selfField f))) s s' ∧
      (asgs (.read l (.selfField f)) = [] → GuardsQ s → StaleK s s') :=
  qs_mono (qs_readSelfField hw.mute (hw.prog ▸ hw.mutFree.prog) hw.loanK) fun _ _ ⟨_, h⟩ =>
    let ⟨h1, h2, h3, h4⟩ := selfField_ctl hw hids h
    ⟨h1, h2, by rw [fv_selfField]; exact h3, fun _ _ => h4⟩

theorem frK_selfField' (l : Nat) (f : String) (s : St) (hw : WInv p s) (hids : SelfIds s) :
    QS (Check.chkKind (n + 1) (.read l (.selfField f))) s fun _ s' => FrLive s → FrLive s' :=
  qs_mono (qs_readSelfField hw.mute (hw.prog ▸ hw.mutFree.prog) hw.loanK) fun _ _ ⟨_, h⟩ =>
    selfField_fr hw hids h

theorem goodK_selfField {C : W2.Cert} (l : Nat) (f : String) :
    GoodAt p C (Check.chkKind (n + 1)) (.read l (.selfField f)) := by
  intro s _ _ _ hw _ _ _ _
  exact qs_mono (qs_readSelfField hw.mute (hw.prog ▸ hw.mutFree.prog) hw.loanK) fun i _ ⟨t, hty, hi, _⟩ => by
    rw [hi]; exact selfFieldTy_hasErr hty

theorem nstK_selfField (l : Nat) (f : String) :
    NStAt p (Check.chkKind (n + 1)) (.read l (.selfField f)) := by
  intro s _ _ _ _ _ _ _
  rw [fv_selfField]
  intro x hx id fr hd
  simp only [List.mem_singleton] at hx
  exact hd.1 hx

end

/-! ## The relation across the read -/

/-- check₂'s move of field `x` (`Ctx.setField x false`) against weir's unowned field local, the
field names distinct. -/
theorem FieldsRel.setFalse {p : Program} {s : St} {F : Flow} {hn x : String} :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s F hn fs ws →
      (fs.map (·.1)).Nodup → (∀ id, ws.lookup x = some id → F.get id = false) →
      FieldsRel p s F hn (fs.map fun (g, o) => if g == x then (g, false) else (g, o)) ws
  | [], [], _, _, _ => trivial
  | a :: fs, w :: ws, ⟨he, hl, hr⟩, hnd, hF => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨w1, w2⟩ := w
    simp only at he
    subst he
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    by_cases hx : a1 = x
    · subst hx
      have hg : F.get w2 = false := hF w2 (by simp)
      have hrest : (fs.map fun (g, o) => if g == a1 then (g, false) else (g, o)) = fs := by
        conv => rhs; rw [← List.map_id fs]
        refine List.map_congr_left fun q hq => ?_
        obtain ⟨g, o⟩ := q
        have : (g == a1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          exact fun e => hnd.1 ⟨(g, o), hq, e⟩
        simp [this]
      obtain ⟨t, l, h1, h2, h3, h4, h5, h6, -⟩ := hl
      simp only [List.map_cons, beq_self_eq_true, ite_true, hrest]
      exact ⟨rfl, ⟨t, l, h1, h2, h3, h4, h5, h6, (fun hw => by rw [hg] at hw; cases hw),
        (fun hm _ => by rw [h3] at hm; cases hm)⟩, hr⟩
    · have hb : (a1 == x) = false := by simpa using hx
      have hb' : (x == a1) = false := by simpa using Ne.symm hx
      simp only [List.map_cons, hb]
      exact ⟨rfl, hl, FieldsRel.setFalse hr hnd.2 fun id h => hF id (by simp [List.lookup_cons, hb', h])⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- `Ctx.setField` keeps the entries' names. -/
theorem setField_names (Γ : W2.Ctx) (x : String) (b : Bool) :
    (W2.Ctx.setField Γ x b).map (·.1) = Γ.map (·.1) := by
  simp only [W2.Ctx.setField, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  obtain ⟨y, e⟩ := q
  simp only [Function.comp]
  split <;> rfl

/-- `Corr` across check₂'s move of field `x` where weir unowned its field local (every `.selfS`
entry's names distinct). -/
theorem CorrN.setField {p : Program} {s : St} {F : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String}
    (hF : ∀ ws, s.ctx.selfFields = some ws → ∀ id, ws.lookup x = some id → F.get id = false)
    (h : CorrN p s F G X ν cm bs Γ mk) : CorrN p s F G X ν cm bs (W2.Ctx.setField Γ x false) mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc h1 h2 h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked h1 h2 ih
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 (instReach_names (setField_names _ _ _) h5)
      (h6.names (setField_names _ _ _)) ih
  | self h1 h2 _ ih => exact .self h1 h2 ih
  | @selfS _ _ _ own _ _ _ h1 h2 h3 _ ih =>
    cases own with
    | none => exact .selfS h1 h2 h3 ih
    | some fs =>
      obtain ⟨ha, hb, ws, hws, hre, hfr, hn, hc⟩ := h3
      have hm : (fs.map fun (g, o) => if g == x then (g, false) else (g, o)).map (·.1) =
          fs.map (·.1) := by
        simp only [List.map_map]
        refine List.map_congr_left fun q _ => ?_
        obtain ⟨g, o⟩ := q
        simp only [Function.comp]
        split <;> rfl
      exact .selfS h1 h2 ⟨ha, hb, ws, hws, hre, FieldsRel.setFalse hfr hn (hF ws hws),
        hm ▸ hn, fun y t h1 h2 => hm ▸ hc y t h1 h2⟩ ih
  | ref h1 h2 h3 h4 _ ih => exact .ref h1 h2 h3 h4 ih

/-- The `self` check₂ finds is a `.selfS` entry `Corr` relates (`SelfRel`): no weir binding is
named `self`. -/
theorem CorrN.find_selfS {p : Program} {s : St} {F : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s F G X ν cm bs Γ mk) :
    (∀ b ∈ bs, b.1 ≠ "self") → ∀ {hn own}, W2.Ctx.find Γ "self" = some (.selfS hn own) →
      SelfRel p s F hn own := by
  induction h with
  | nil => intro _ _ _ hf; simp [W2.Ctx.find] at hf
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih
  | inst _ _ _ _ _ _ _ ih | ref _ _ _ _ _ ih =>
    intro hns _ _ hf
    have hx := hns _ List.mem_cons_self
    simp only [W2.Ctx.find, beq_iff_eq, hx, ite_false] at hf
    exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) hf
  | self _ _ _ _ => intro _ _ _ hf; simp [W2.Ctx.find] at hf
  | selfS _ _ h3 _ _ =>
    intro _ _ _ hf
    simp only [W2.Ctx.find] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact h3

/-- What slice B's invariants give the `self.f` leaf: the header (`Inv.selfF`), fresh field locals
(`WInv0.selfIds`), and every `finally` ownership list naming each non-copy field once (`SelfOwn`). -/
structure SelfFacts (p : Program) (s : St) (Γ : W2.Ctx) : Prop where
  selfF : ∀ cl, s.ctx.clause = some cl → s.ctx.selfTy = none ∧
    (cl.fields ≠ [] → ∃ hn own, W2.Ctx.find Γ "self" = some (.selfS hn own))
  ids : SelfIds s
  fo : ∀ hn fs F, SelfRel p s F hn (some fs) → (fs.map (·.1)).Nodup ∧
    ∀ x t, W2.fieldTy p hn x = some t → W2.copyTy p t = false → x ∈ fs.map (·.1)

set_option maxHeartbeats 4000000 in
/-- The simulation of a `self.f` read (slice B): check₂ reads a copy field in place and moves a
non-copy one `finally` owns out, as weir does. -/
theorem sim_selfField {p : Program} {C : W2.Cert} {n l : Nat} {x : String} {s : St} {Γ : W2.Ctx}
    {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) (hsf : SelfFacts p s Γ) :
    QS (Check.chkKind (n + 1) (.read l (.selfField x))) s fun i s' =>
      ∃ o, W2.chk p C Γ (.read l (.selfField x)) = some o ∧ Post p C s Γ cm mk o i s' := by
  refine qs_mono (qs_readSelfField hi.mute (hi.winv.prog ▸ hi.winv.mutFree.prog) hi.winv.loanK)
    fun i s' ⟨t, hty, hity, _, hown, hc⟩ => ?_
  rcases hty with ⟨ty, st, ft, amb, -, -, hft, -⟩ | ⟨-, cl, fp, hcl, hfp, rfl⟩
  · -- no struct declares fields (`DeclW3.bare`)
    exfalso
    simp only [Check.fieldTy, Check.structDecl, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hft
    obtain ⟨sd, hsd, q, hq, -⟩ := hft
    rw [hi.prog] at hsd
    rw [hi.decl.bare sd (List.mem_of_find?_eq_some hsd)] at hq
    simp at hq
  obtain ⟨-, hex⟩ := hsf.selfF cl hcl
  obtain ⟨hn, own, hfind⟩ := hex fun h => by simp [h] at hfp
  have hrel := hi.corr.find_selfS hi.noself hfind
  have hrel' := hrel
  obtain ⟨-, ⟨hd, cl', hhd, hcl', hfl⟩, hso⟩ := hrel
  rw [hcl] at hcl'; cases hcl'
  have hft : W2.fieldTy p hn x = some fp.ty := by
    simp [W2.fieldTy, hhd, ← hfl, hfp]
  have hmem : hd ∈ p.handlers := List.mem_of_find?_eq_some hhd
  have htw : W2.tyW2 fp.ty = true :=
    fragR_fields hi.frag hmem fp (hfl ▸ List.mem_of_find?_eq_some hfp)
  have hcopy : W2.copyTy p fp.ty = Check.isCopy s.prog (CTy.of fp.ty) := by
    rw [hi.prog]; exact copy_of p _ (.inl htw)
  -- what every case's `Post` says beside the relation (no abort point)
  have post : ∀ (Γ' : W2.Ctx) (s' : St), Ctl p s s' → WInv p s' →
      CorrX p s' s'.flow (Guarded s') (Ex [] s' s'.flow) cm (binds s.ctx) Γ' mk →
      s'.flow.dead = false →
      Post p C s Γ cm mk ⟨fp.ty, Γ', [], []⟩ i s' := fun Γ' s' h1 h2 h3 h4 =>
    ⟨h1, h2, fun _ => ⟨h3, h4, hity, ⟨W4.tyW4_of_tyW2 htw, by simp⟩, PhiVal.nil⟩,
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
  rcases hc with ⟨hcp, rfl⟩ | ⟨hcp, ws, hws, ⟨id, s1, hid, hr, rfl⟩ | ⟨hnone, -⟩⟩
  · -- a copy field, read in place
    have hc2 : W2.copyTy p fp.ty = true := by rw [hcopy]; exact hcp
    have hfo : W2.fieldOwned own x = true := by
      cases own with
      | none => rfl
      | some fs =>
        obtain ⟨ws, -, -, hfr, -⟩ := hso
        cases hl : fs.lookup x with
        | none => simp [W2.fieldOwned, hl]
        | some b =>
          obtain ⟨_, -, t', -, hft', hc', -⟩ := hfr.lookup_fs hl
          rw [hft] at hft'; cases hft'
          rw [hc2] at hc'; cases hc'
    refine ⟨⟨fp.ty, Γ, [], []⟩, by simp [W2.chk, hfind, hft, hc2, hfo], ?_⟩
    exact post Γ s' (Ctl.refl p s') hi.winv (hi.corr.X_mono fun _ d => .inr d) hi.live
  · -- a non-copy field `finally` owns: moved out
    have hc2 : W2.copyTy p fp.ty = false := by rw [hcopy]; exact hcp
    cases own with
    | none => rw [show s.ctx.selfFields = none from hso] at hws; cases hws
    | some fs =>
      obtain ⟨ws', hws', -, hfr, -⟩ := hso
      rw [hws] at hws'; cases hws'
      obtain ⟨b, hb, ⟨t', l', -, -, -, -, -, -, ho⟩⟩ := hfr.lookup_ws hid
      have hbt : b = true := ho.1 (hown id (by simp [hws, hid]))
      subst hbt
      refine ⟨⟨fp.ty, W2.Ctx.setField Γ x false, [], []⟩, by simp [W2.chk, hfind, hft, hc2, hb], ?_⟩
      obtain ⟨hsz, hbd, hp, -⟩ := hsf.ids ws hws x id (lookup_mem hid)
      -- the move's renewal first: `Corr` across it (`renew_corr`), the state's shape kept
      have hcr := renew_corr hi.winv hr (fun j hj => hi.winv.bindSz j hj) hi.corr
      have hc1 := hr.ctl hi.winv
      have hw1 := hr.winv hi.winv
      have hsf1 : s1.ctx.selfFields = s.ctx.selfFields := by rw [hr.ctx_eq]
      have hp1 : id ∉ s1.ctx.pending := by rw [hr.ctx_eq]; exact hp
      have h1 : CorrN p s1 (s1.flow.set id false) (Guarded s) (DeadH p s1 s1.flow)
          (nuOf (binds s.ctx) Γ) cm (binds s.ctx) Γ mk :=
        corr_flow_other hcr
          (fun j hj => by
            rw [Flow.get_set]
            split
            · rename_i e; subst e; exact absurd hj hbd
            · rfl)
          (fun _ _ _ h => h) (fun _ _ h => SelfRel.unset id h)
      have h2 := CorrN.setField (x := x)
        (fun ws' hw' j hj => by
          rw [hsf1, hws] at hw'; cases hw'; rw [hid] at hj; cases hj
          simp [Flow.get_set]) h1
      have h4 := corr_ctx (s := s1) (s' := { s1 with flow := s1.flow.set id false }) rfl rfl rfl
        (CorrN.X_mono (X' := fun i => Ex [] { s1 with flow := s1.flow.set id false } (s1.flow.set id false) i ∨
          DeadH p { s1 with flow := s1.flow.set id false } (s1.flow.set id false) i)
          (fun _ d => Or.inr (DeadH.set_false d id)) h2)
      rw [← nuOf_names (binds s.ctx) (setField_names Γ x false)] at h4
      have hc' := hc1.trans (Ctl.setFree hp1)
      exact post _ _ hc' (with_winv_setFree hw1 hp1 (Nat.lt_of_lt_of_le hsz hr.ext.size))
        (corr_G (fun j ⟨g, hg, h⟩ => ⟨g, by rw [hc'.guards] at hg; exact hg, h⟩) h4)
        (hr.dead.trans hi.live)
  · -- every non-copy field has a field local in `finally` (`SelfOwn`); a clause owns none
    exfalso
    cases own with
    | none => rw [show s.ctx.selfFields = none from hso] at hws; cases hws
    | some fs =>
      have hin := (hsf.fo hn fs s.flow hrel').2 x fp.ty hft (by rw [hcopy]; simpa using hcp)
      obtain ⟨ws', hws', -, hfr, -⟩ := hso
      rw [hws] at hws'; cases hws'
      obtain ⟨b, hb⟩ := lookup_of_mem hin
      obtain ⟨j, hj, -⟩ := hfr.lookup_fs hb
      rw [hnone] at hj; cases hj

/-- Weir's field locals are fresh (`WInv0.selfIds`). -/
theorem selfIds_of_winv {p : Program} {s : St} (hw : WInv p s) : SelfIds s := hw.selfIds

/-- What slice B's invariants give the `self.f` leaf. -/
theorem selfFacts_of_inv {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} (hi : Inv p C s Γ cm mk) : SelfFacts p s Γ :=
  ⟨hi.selfF, hi.winv.selfIds, fun _ _ _ ⟨_, _, _, _, _, _, hn, hc⟩ => ⟨hn, hc⟩⟩

section
variable {p : Program} {n : Nat}

theorem ctlK_selfField (l : Nat) (f : String) :
    CtlAt p (Check.chkKind (n + 1)) (.read l (.selfField f)) :=
  fun s _ hw _ => ctlK_selfField' l f s hw (selfIds_of_winv hw)

theorem frK_selfField (l : Nat) (f : String) :
    FrAt p (Check.chkKind (n + 1)) (.read l (.selfField f)) :=
  fun s _ hw _ => frK_selfField' l f s hw (selfIds_of_winv hw)

theorem simK_selfField {C : W2.Cert} (l : Nat) (f : String) (gf : Nat) :
    SimAt p C (Check.chkKind (n + 1)) (.read l (.selfField f)) gf := by
  intro s Γ cm mk _ _ _ _ _ _ hi _
  refine qs_mono (sim_selfField hi (selfFacts_of_inv hi)) fun _ _ ⟨o, h1, h2⟩ => ⟨o, h1, h2, ?_⟩
  obtain ⟨-, -, -, -, -, -, harr, -⟩ := chk_selfField h1
  intro _ r hr
  rw [harr] at hr; cases hr

end

end KW.Refine
