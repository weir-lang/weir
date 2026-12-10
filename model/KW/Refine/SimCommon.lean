/-
Lemmas every case of the expression simulation uses: `Ctl`, `LocExt` and `AbExt` compose, and
the relation survives added locals and joined abort paths.
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.FrameInst
public import KW.Refine.Inert
public import KW.Soundness.Defs
public import KW.Soundness.Static
public import KW.Refine.Imm
public import KW.Refine.W2Tys
public import KW.Refine.NoMv
public import KW.Refine.MaskCl

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem fr_chkExpr' (n : Nat) (e : Expr) : Fr (Check.chkExpr n e) := (fr_chk n).1 e
fr_register fr_chkExpr'
theorem fr_chkChain' (n : Nat) (b : List Nat) (e : Expr) : Fr (Check.chkChain n b e) := (fr_chk n).2.1 b e
fr_register fr_chkChain'
theorem fr_chkArgs' (n : Nat) (a b c d) : Fr (Check.chkArgs n a b c d) := (fr_chk n).2.2.2.1 a b c d
fr_register fr_chkArgs'
theorem fr_chkKind' (n : Nat) (e : Expr) : Fr (Check.chkKind n e) := (fr_chk n).2.2.2.2.1 e
fr_register fr_chkKind'
theorem fr_chkWith' (n : Nat) (l c h cs as b) : Fr (Check.chkWith n l c h cs as b) :=
  (fr_chk n).2.2.2.2.2.1 l c h cs as b
fr_register fr_chkWith'

theorem LocExt.refl (s : St) : LocExt s s := ⟨Nat.le_refl _, fun _ _ h => h⟩

theorem LocExt.trans {a b c : St} (h1 : LocExt a b) (h2 : LocExt b c) : LocExt a c :=
  ⟨Nat.le_trans h1.size h2.size, fun id l h => h2.same id l (h1.same id l h)⟩

/-- Pushing a local extends the locals. -/
theorem LocExt.push {s s' : St} {l : Check.Local} (h : s'.ctx.locals = s.ctx.locals.push l) :
    LocExt s s' :=
  ⟨by rw [h]; simp, fun id l' hl => by
    rw [h, Array.getElem?_push, ite_eq_right]; exact hl
    intro e; subst e; simp at hl⟩

theorem LocExt.getD {s s' : St} (he : LocExt s s') {id : Nat} (h : id < s.ctx.locals.size) :
    s'.ctx.locals.getD id default = s.ctx.locals.getD id default := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    he.same id _ (Array.getElem?_eq_getElem h), Array.getElem?_eq_getElem h]

theorem LocExt.lvl {s s' : St} (he : LocExt s s') {id : Nat} (h : id < s.ctx.locals.size) :
    lvlOf s' id = lvlOf s id := by
  unfold lvlOf; rw [he.getD h]

/-- A loan-kind local exists: the default local is a variable. -/
theorem lt_of_kind_loan {s : St} {q : Nat} (h : (s.ctx.locals.getD q default).kind = .loan) :
    q < s.ctx.locals.size := by
  refine Nat.lt_of_not_le fun hq => ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hq] at h
  cases h

/-- `WInv0.loanK` across grown locals, the loans kept. -/
theorem loanK_ext {s s' : St} (h : ∀ q ∈ s.ctx.loans, (s.ctx.locals.getD q.1 default).kind = .loan)
    (hL : LocExt s s') (hl : s'.ctx.loans = s.ctx.loans) :
    ∀ q ∈ s'.ctx.loans, (s'.ctx.locals.getD q.1 default).kind = .loan := fun q hq => by
  rw [hl] at hq
  have k := h q hq
  rw [hL.getD (lt_of_kind_loan k)]; exact k

/-- `WInv0.varK` across grown locals, the variant nodes kept. -/
theorem varK_ext {s s' : St}
    (h : ∀ q ∈ s.ctx.variants, (s.ctx.locals.getD q.2 default).kind = .variant ∧ q.2 < s.ctx.locals.size)
    (hL : LocExt s s') (hv : s'.ctx.variants = s.ctx.variants) :
    ∀ q ∈ s'.ctx.variants,
      (s'.ctx.locals.getD q.2 default).kind = .variant ∧ q.2 < s'.ctx.locals.size := fun q hq => by
  rw [hv] at hq
  obtain ⟨k, hlt⟩ := h q hq
  exact ⟨by rw [hL.getD hlt]; exact k, Nat.lt_of_lt_of_le hlt hL.size⟩

/-- `WInv0.genU` across grown locals whose new ones are no generation, bindings only of old
locals bound before, an older unowned local kept unowned, and the abort records kept. -/
theorem genU_ext {s s' : St}
    (h : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind = .generation →
      j ∉ locIds (binds s.ctx) ∧ s.flow.get j = false ∧
      ∀ u F, s.aborted.lookup u = some F → F.get j = false)
    (hL : LocExt s s')
    (hb : ∀ j < s.ctx.locals.size, j ∈ locIds (binds s'.ctx) → j ∈ locIds (binds s.ctx))
    (hf : ∀ j < s.ctx.locals.size, s.flow.get j = false → s'.flow.get j = false)
    (ha : ∀ u F, s'.aborted.lookup u = some F → s.aborted.lookup u = some F)
    (hn : ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size →
      (s'.ctx.locals.getD j default).kind ≠ .generation) :
    ∀ j < s'.ctx.locals.size, (s'.ctx.locals.getD j default).kind = .generation →
      j ∉ locIds (binds s'.ctx) ∧ s'.flow.get j = false ∧
      ∀ u F, s'.aborted.lookup u = some F → F.get j = false := fun j hj hk => by
  by_cases hlt : j < s.ctx.locals.size
  · rw [hL.getD hlt] at hk
    obtain ⟨h1, h2, h3⟩ := h j hlt hk
    exact ⟨fun hm => h1 (hb j hlt hm), hf j hlt h2, fun u F hF => h3 u F (ha u F hF)⟩
  · exact absurd hk (hn j (Nat.le_of_not_lt hlt) hj)

/-- One pushed local of a kind other than `.generation` is the only new local. -/
theorem kind_push_ne {s s' : St} {l : Local} (he : s'.ctx.locals = s.ctx.locals.push l)
    (hk : l.kind ≠ .generation) : ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size →
      (s'.ctx.locals.getD j default).kind ≠ .generation := by
  intro j h1 h2
  rw [he] at h2 ⊢
  rw [Array.size_push] at h2
  have e : j = s.ctx.locals.size := by omega
  subst e
  simpa [Array.getD_eq_getD_getElem?] using hk

/-- No new local: the old size bounds every index. -/
theorem kind_same_size {s s' : St} (he : s'.ctx.locals.size = s.ctx.locals.size) :
    ∀ j, s.ctx.locals.size ≤ j → j < s'.ctx.locals.size →
      (s'.ctx.locals.getD j default).kind ≠ .generation := fun _ h1 h2 => by omega

theorem AbExt.refl (p : Program) (s : St) : AbExt p s s :=
  fun _ F h => ⟨F, h, fun hd => ⟨hd, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ h => h⟩⟩

theorem AbExt.trans {p : Program} {a b c : St} (h1 : AbExt p a b) (h2 : AbExt p b c)
    (hl : LocExt a b) : AbExt p a c := by
  intro t F hF
  obtain ⟨F1, hF1, k1⟩ := h1 t F hF
  obtain ⟨F2, hF2, k2⟩ := h2 t F1 hF1
  refine ⟨F2, hF2, fun hd => ?_⟩
  obtain ⟨hd1, h11, h12, h13⟩ := k1 hd
  obtain ⟨hd2, h21, h22, h23⟩ := k2 hd1
  exact ⟨hd2, fun id h => h11 id (h21 id h), fun id l hl' hmd =>
    (h22 id l (hl.same id l hl') hmd).trans (h12 id l hl' hmd), fun id x h => h23 id x (h13 id x h)⟩

/-- An abort path the context does not change. -/
theorem AbExt.of_eq {p : Program} {s s' : St} (h : s'.aborted = s.aborted) : AbExt p s s' :=
  fun _ F hF => ⟨F, h ▸ hF, fun hd => ⟨hd, fun _ h => h, fun _ _ _ _ => rfl, fun _ _ h => h⟩⟩

theorem Flow.orig_set (f : Flow) (i : Nat) (b : Bool) (j : Nat) : (f.set i b).orig j = f.orig j := rfl

theorem Flow.orig_setOrig (f : Flow) (i : Nat) (o : List Nat) (j : Nat) :
    (f.setOrig i o).orig j = if j = i then o else f.orig j := getD_setAt _ _ _ _ _

/-- Setting a fresh node's origins keeps what `Corr` reads of the frame node (decision 2482). -/
theorem FrKeep.setOrig {s : St} {f : Flow} {i : Nat} {o : List Nat} (h : s.ctx.locals.size ≤ i) :
    FrKeep s f (f.setOrig i o) :=
  fun _ id _ hid ho => by rw [Flow.orig_setOrig, ite_eq_right (by omega)]; exact ho

/-- A join of origins keeps what `Corr` reads of the frame node (decision 2482). -/
theorem FrKeep.of_join {s : St} {f f' : Flow} (h : JoinF f f') : FrKeep s f f' :=
  fun _ id _ _ ho => (h.orig id).subset ho

/-- A join of origins keeps every existing local's origins (S1b). -/
theorem OKeep.of_join {s : St} {f f' : Flow} (h : JoinF f f') : OKeep s f f' :=
  fun id _ _ ho => (h.orig id).subset ho

/-- Setting another local's ownership keeps a dead frame node dead and in the origins. -/
theorem StaleF.set {F : Flow} {f id j : Nat} {b : Bool} (h : StaleF F f id) (hj : j ≠ f) :
    StaleF (F.set j b) f id :=
  ⟨by rw [Flow.get_set, ite_eq_right (Ne.symm hj)]; exact h.1, h.2⟩

/-- Setting another local's origins keeps them. -/
theorem StaleF.setOrig {F : Flow} {f id j : Nat} {o : List Nat} (h : StaleF F f id) (hj : j ≠ id) :
    StaleF (F.setOrig j o) f id :=
  ⟨h.1, by rw [Flow.orig_setOrig, ite_eq_right (Ne.symm hj)]; exact h.2⟩

/-- `StaleAll` reads only the flow and the abort records. -/
theorem StaleAll.of_eq {s s' : St} {f id : Nat} (hf : s'.flow = s.flow) (ha : s'.aborted = s.aborted)
    (h : StaleAll s f id) : StaleAll s' f id :=
  ⟨hf ▸ h.1, fun u F hF => h.2 u F (ha ▸ hF)⟩

/-- `StaleAll` reads the flow's origins by membership: an entry's join keeps it. -/
theorem StaleAll.of_join {s s' : St} {f id : Nat} (hf : JoinF s.flow s'.flow)
    (ha : s'.aborted = s.aborted) (h : StaleAll s f id) : StaleAll s' f id :=
  ⟨⟨by rw [hf.get]; exact h.1.1, hf.mem h.1.2⟩, fun u F hF => h.2 u F (ha ▸ hF)⟩

/-- A state with the same abort paths keeps a frame origin on its flow (decision 2482). -/
theorem OrigOn.of_eq {s s' : St} {fr id : Nat} (hf : fr ∈ s'.flow.orig id)
    (ha : s'.aborted = s.aborted) : OrigOn s s' fr id :=
  ⟨hf, fun u F hF hne _ => by rw [ha] at hF; exact absurd hF hne⟩

/-- Frame origins across two runs: a path live at the middle state carries them on by `AbExt`
(decision 2482). -/
theorem OrigOn.trans {p : Program} {a b c : St} {fr id : Nat} (h1 : OrigOn a b fr id)
    (h2 : OrigOn b c fr id) (hab : AbExt p b c) : OrigOn a c fr id := by
  refine ⟨h2.1, fun u F hF hne hn => ?_⟩
  cases hb : b.aborted.lookup u with
  | none => exact h2.2 u F hF (by rw [hb]; simp) fun F1 h => by rw [hb] at h; cases h
  | some F1 =>
    by_cases he : F1 = F
    · subst he; exact h1.2 u F1 hb hne hn
    · cases hd1 : F1.dead
      · obtain ⟨F', hF', k⟩ := hab u F1 hb
        rw [hF] at hF'; cases hF'
        refine (k hd1).2.2.2 id fr (h1.2 u F1 hb (fun ha => ?_) hn)
        rw [hn F1 ha] at hd1; cases hd1
      · exact h2.2 u F hF (by rw [hb]; exact fun h => he (Option.some.inj h))
          fun F2 h => by rw [hb] at h; cases h; exact hd1

theorem Ctl.refl (p : Program) (s : St) : Ctl p s s :=
  ⟨Keeps.refl s, rfl, rfl, rfl, rfl, rfl, rfl, LocExt.refl s, fun _ _ => rfl, AbExt.refl p s, rfl, rfl,
    fun _ _ _ _ _ h => OrigOn.of_eq h rfl, HdrEq.refl _⟩

theorem Ctl.trans {p : Program} {a b c : St} (h1 : Ctl p a b) (h2 : Ctl p b c) : Ctl p a c :=
  ⟨h1.keeps.trans h2.keeps, h2.scopes.trans h1.scopes, h2.level.trans h1.level,
   h2.withs.trans h1.withs, h2.guards.trans h1.guards, h2.pending.trans h1.pending,
   h2.clause.trans h1.clause, h1.locals.trans h2.locals,
   fun id hid => (h2.pend id (h1.pending ▸ hid)).trans (h1.pend id hid),
   h1.ab.trans h2.ab h1.locals, h2.frame.trans h1.frame, h2.resumeTy.trans h1.resumeTy,
   fun fr id hf hid hu h => let o1 := h1.forig fr id hf hid hu h
     o1.trans (h2.forig fr id (by rw [h1.frame]; exact hf) (Nat.lt_of_lt_of_le hid h1.locals.size)
       (hu.of_scopes h1.scopes) o1.1) h2.ab, h1.hdr.trans h2.hdr⟩

theorem StaleK.refl (s : St) : StaleK s s := fun _ _ _ _ h => h

/-- `StaleK` composes along a run keeping the frame and extending the locals (decision 1722). -/
theorem StaleK.trans {p : Program} {a b c : St} (h1 : StaleK a b) (hc : Ctl p a b) (h2 : StaleK b c) :
    StaleK a c := fun f id hf hid h =>
  h2 f id (by rw [hc.frame]; exact hf) (Nat.lt_of_lt_of_le hid hc.locals.size) (h1 f id hf hid h)

theorem LocOK.ext {s s' : St} {id : Nat} {t : Ty} (h : LocOK s id t) (he : LocExt s s') :
    LocOK s' id t := by
  obtain ⟨l, hl, h2⟩ := h
  exact ⟨l, he.same id l hl, h2⟩

theorem lvlOf_ext {s s' : St} {id : Nat} {t : Ty} (h : LocOK s id t) (he : LocExt s s') :
    lvlOf s' id = lvlOf s id := by
  obtain ⟨l, hl, _⟩ := h
  unfold lvlOf
  simp [Array.getD_eq_getD_getElem?, hl, he.same id l hl]

theorem RefLocOK.ext {s s' : St} {id : Nat} {t : Ty} (h : RefLocOK s id t) (he : LocExt s s') :
    RefLocOK s' id t := by
  obtain ⟨l, hl, h2⟩ := h
  exact ⟨l, he.same id l hl, h2⟩

theorem lvlOf_ext_ref {s s' : St} {id : Nat} {t : Ty} (h : RefLocOK s id t) (he : LocExt s s') :
    lvlOf s' id = lvlOf s id := by
  obtain ⟨l, hl, _⟩ := h
  unfold lvlOf
  simp [Array.getD_eq_getD_getElem?, hl, he.same id l hl]

theorem RefLocM.ext {s s' : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r) (he : LocExt s s') :
    RefLocM s' id r :=
  h.of_locals fun l hl => he.same id l hl

theorem lvlOf_ext_refM {s s' : St} {id : Nat} {r : W2.RefE} (h : RefLocM s id r)
    (he : LocExt s s') : lvlOf s' id = lvlOf s id := by
  obtain ⟨l, hl, _⟩ := h.local
  unfold lvlOf
  simp [Array.getD_eq_getD_getElem?, hl, he.same id l hl]

/-- The relation survives added locals (the clause context, the frame node and the flow given),
at any level map and exemption. -/
theorem CorrN.ext {p : Program} {s s' : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (he : LocExt s s')
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame)
    (h : CorrN p s f G X ν cm bs Γ mk)
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    CorrN p s' f G X ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih => exact .loc (h1.ext he) (by rw [lvlOf_ext h1 he]; exact h2) h3 h4 h5 ih
  | masked h1 h2 _ ih => exact .masked (h1.ext he) (by rw [lvlOf_ext h1 he]; exact h2) ih
  | held h1 h2 h3 _ ih => exact .held (h1.ext he) (by rw [lvlOf_ext h1 he]; exact h2) h3 ih
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 ih
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 (h6.of_ctx hh) ih
  | self h1 h2 _ ih => exact .self h1 (by rw [hc]; exact h2) ih
  | selfS h1 h2 h3 _ ih =>
    exact .selfS h1 (by rw [hc]; exact h2)
      (h3.keep hh.1 hc hh.2.1 hh.2.2.1 he.same fun _ _ _ _ => rfl) ih
  | ref h1 h2 h3 h4 _ ih =>
    exact .ref (h1.ext he) (by rw [lvlOf_ext_refM h1 he]; exact h2) h3 (h4.of_ctx hc hf) ih

/-- The relation survives added locals (the clause context, the frame node and the flow given). -/
theorem corr_ext {p : Program} {s s' : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (he : LocExt s s')
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame)
    (h : Corr p s f G cm bs Γ mk)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    Corr p s' f G cm bs Γ mk := by
  exact (CorrN.ext he hc hf h hh).X_mono fun _ hd => hd.of_get he.same hb

/-- `Corr` across a step that adds locals and changes the flow only at them, keeping every
existing local's origins (`OKeep`): dead holders stay dead (G2 (c)). -/
theorem Corr.push_ext {p : Program} {s s' : St} {f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s s.flow G cm bs Γ mk) (he : LocExt s s')
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame) (hk : OKeep s s.flow f')
    (hg : ∀ j < s.ctx.locals.size, f'.get j = s.flow.get j)
    (hbs : ∀ j ∈ locIds bs, j < s.ctx.locals.size)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    Corr p s' f' G cm bs Γ mk :=
  (CorrN.ext he hc hf ((corr_flow_other h (fun j hj => hg j (hbs j hj)) hk
    fun _ _ h => h.flow (FieldOwnKeep.of_lt hg)).X_mono_lt
    fun _ hi hd => hd.okeep hi hk fun j hj h0 => by rw [hg j hj]; exact h0) hh).X_mono
    fun _ hd => hd.of_get he.same hb

/-- `corr_abort_mono` at any level map and exemption. -/
theorem CorrN.abort_mono {p : Program} {s : St} {F F' : Flow} {X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h1 : ∀ id, F'.get id = true → F.get id = true)
    (h2 : (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      F'.get id = F.get id) ∧ ∀ id x, x ∈ F.orig id → x ∈ F'.orig id)
    (h : CorrN p s F (fun _ => False) X ν cm bs Γ mk) :
    CorrN p s F' (fun _ => False) X ν cm bs Γ mk := by
  have hk : OKeep s F F' := fun id x _ h => h2.2 id x h
  induction h with
  | nil => exact .nil _
  | @loc _ _ id t o _ _ _ hl h2' ho h4 h5 _ ih =>
    refine .loc hl h2' ⟨fun hw => ho.1 (h1 id hw), fun hmd hoo => ?_⟩ h4 h5 ih
    obtain ⟨l, hl0, _, hlt, ht⟩ := hl
    rw [h2.1 id l hl0 (by rw [hlt, ← md_of p t ht]; exact hmd)]
    exact ho.2 hmd hoo
  | masked h1' h2' _ ih => exact .masked h1' h2' ih
  | @held _ _ id t _ _ _ hl h2' h3 _ ih =>
    refine .held hl h2' (fun hmd => ?_) ih
    obtain ⟨l, hl0, _, hlt, ht⟩ := hl
    rw [h2.1 id l hl0 (by rw [hlt, ← md_of p t ht]; exact hmd)]
    exact h3 hmd
  | cap h1' h2' h3 _ ih => exact .cap h1' h2' h3 ih
  | inst h1' h2' h3 h4 h5 h6 _ ih => exact .inst h1' h2' h3 h4 h5 h6 ih
  | self h1' h2' _ ih => exact .self h1' h2' ih
  | selfS h1' h2' h3 _ ih => exact .selfS h1' h2' (h3.lose h1) ih
  | ref h1' h2' h3 h4 _ ih => exact .ref h1' h2' h3 (h4.keep h1'.lt hk) ih

/-- An abort path joined with more (quiet merges, origins only grown): its relation to an arrival
context survives. -/
theorem corr_abort_mono {p : Program} {s : St} {F F' : Flow} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h1 : ∀ id, F'.get id = true → F.get id = true)
    (h2 : (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      F'.get id = F.get id) ∧ ∀ id x, x ∈ F.orig id → x ∈ F'.orig id)
    (h : Corr p s F (fun _ => False) cm bs Γ mk) : Corr p s F' (fun _ => False) cm bs Γ mk := by
  exact (CorrN.abort_mono h1 h2 h).X_mono fun _ hd => hd.keep (fun k _ j hj => h2.2 k j hj)
    fun j _ hj => Bool.eq_false_iff.mpr fun ht => by rw [h1 j ht] at hj; cases hj

/-- The level map names only bound locals (as `nuOf_mem`, for `RecRel.ext`). -/
theorem nuOf_locIds_mem : ∀ {bs : List (String × Binding)} {Γ : W2.Ctx} {n j : Nat},
    nuOf bs Γ n = some j → j ∈ locIds bs
  | _, [], _, _, h => by simp [nuOf] at h
  | bs, (y, _) :: Γ, n, j, h => by
    by_cases hy : y = "self"
    · simp only [nuOf, hy, ite_true] at h
      split at h
      · cases h
      · exact nuOf_locIds_mem h
    · cases bs with
      | nil => simp [nuOf, hy] at h
      | cons b bs =>
        rcases b with ⟨_, i | _⟩
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (nuOf_locIds_mem h)
        · simp only [nuOf, hy, ite_false] at h
          split at h
          · cases h
          · exact nuOf_locIds_mem (bs := bs) h

/-- `Corr`'s bound locals exist. -/
theorem CorrN.locIds_lt {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : ∀ j ∈ locIds bs, j < s.ctx.locals.size := by
  induction h with
  | nil => intro j hj; simp [locIds] at hj
  | loc hl _ _ _ _ _ ih | masked hl _ _ ih | held hl _ _ _ ih =>
    intro j hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · obtain ⟨l, hl0, -⟩ := hl; exact (Array.getElem?_eq_some_iff.mp hl0).1
    · exact ih j hj
  | ref hl _ _ _ _ ih =>
    intro j hj
    simp only [locIds, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact hl.lt
    · exact ih j hj
  | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih => intro j hj; exact ih j (by simpa [locIds] using hj)
  | self _ _ _ ih | selfS _ _ _ _ ih => exact ih

theorem lvlOf_ext_lt {s s' : St} {j : Nat} (he : LocExt s s') (hj : j < s.ctx.locals.size) :
    lvlOf s' j = lvlOf s j := by
  have h0 := Array.getElem?_eq_getElem hj
  simp [lvlOf, Array.getD_eq_getD_getElem?, h0, he.same j _ h0]

theorem DeadF_ext_lt {p : Program} {s s' : St} {f : Flow} {j : Nat} (he : LocExt s s')
    (hj : j < s.ctx.locals.size) : DeadF p s' f j = DeadF p s f j := by
  have h0 := Array.getElem?_eq_getElem hj
  simp [DeadF, Array.getD_eq_getD_getElem?, h0, he.same j _ h0]

/-- `corr_ext` of an abort record (`RecRel`). -/
theorem RecRel.ext {p : Program} {s s' : St} {F : Flow} {t cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (he : LocExt s s')
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame)
    (h : RecRel p s F t cm bs Γ mk)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq s.ctx s'.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    RecRel p s' F t cm bs Γ mk := by
  obtain ⟨ν, hν, h, hd1, hd2⟩ := h
  have hlt := h.locIds_lt
  refine ⟨ν, hν, (CorrN.ext he hc hf h hh).X_mono fun _ hd => hd.of_get he.same hb,
    fun n j hn hj => ?_, fun m r hm i hi hle n hn j hj hlt' => ?_⟩
  · obtain ⟨a, b, k⟩ := hd1 n j hn hj
    exact ⟨Nat.lt_of_lt_of_le a he.size, by rw [lvlOf_ext_lt he a]; exact b,
      by rw [he.getD a]; exact k⟩
  · rw [lvlOf_ext_lt he (hlt i (nuOf_locIds_mem hi))] at hle
    have hj' : j < s.ctx.locals.size := by
      rcases Nat.lt_or_ge n Γ.length with hn' | hn'
      · rw [hν n hn'] at hj; exact hlt j (nuOf_locIds_mem hj)
      · exact (hd1 n j hn' hj).1
    rw [lvlOf_ext_lt he hj'] at hlt'
    obtain ⟨a, b⟩ := hd2 m r hm i hi hle n hn j hj hlt'
    exact ⟨Nat.lt_of_lt_of_le a he.size, by rw [DeadF_ext_lt he a]; exact b⟩

/-- `corr_abort_mono` of an abort record (`RecRel`). -/
theorem RecRel.abort_mono {p : Program} {s : St} {F F' : Flow} {t cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h1 : ∀ id, F'.get id = true → F.get id = true)
    (h2 : (∀ (id : Nat) (l : Local), s.ctx.locals[id]? = some l → Check.mustDestroy p l.ty = true →
      F'.get id = F.get id) ∧ ∀ id x, x ∈ F.orig id → x ∈ F'.orig id)
    (h : RecRel p s F t cm bs Γ mk) : RecRel p s F' t cm bs Γ mk := by
  obtain ⟨ν, hν, h, hd1, hd2⟩ := h
  refine ⟨ν, hν, (CorrN.abort_mono h1 h2 h).X_mono fun _ hd => hd.keep (fun k _ j hj => h2.2 k j hj)
    fun j _ hj => Bool.eq_false_iff.mpr fun ht => (by rw [h1 j ht] at hj; cases hj), hd1,
    fun m r hm i hi hle n hn j hj hlt' => ?_⟩
  obtain ⟨a, b⟩ := hd2 m r hm i hi hle n hn j hj hlt'
  refine ⟨a, ?_⟩
  have := h1 j
  unfold DeadF at b ⊢
  cases hg : F'.get j <;> simp_all

/-- No check₂ origin, no φ obligation (decision 2482). -/
theorem PhiVal.nil {s : St} {ν : Nat → Option Nat} {os : List Nat} {t : Ty} : PhiVal s ν os t [] :=
  ⟨fun h => by simp [W2.tyOs] at h, fun h => by simp [W2.tyOs] at h,
    fun _ h => by simp [LvIn, W2.tyOs] at h, fun h => by simp [W2.tyOs] at h⟩

/-- A value of no borrow type has no φ obligation (decision 2482). -/
theorem PhiVal.of_notRef {s : St} {ν : Nat → Option Nat} {os : List Nat} {t : Ty}
    {os₂ : List W2.Node} (h : W2.isRefTy t = false) : PhiVal s ν os t os₂ :=
  ⟨fun hm => by simp [W2.tyOs, h] at hm, fun hm => by simp [W2.tyOs, h] at hm,
    fun _ hm => by simp [LvIn, W2.tyOs, h] at hm, fun hm => by simp [W2.tyOs, h] at hm⟩

/-- φ of a value reads the state only through its clause and frame node (decision 2482). -/
theorem PhiVal.of_ctx {s s' : St} {ν : Nat → Option Nat} {os : List Nat} {t : Ty}
    {os₂ : List W2.Node} (h : PhiVal s ν os t os₂)
    (hc : s'.ctx.clause = s.ctx.clause) (hf : s'.ctx.frame = s.ctx.frame) : PhiVal s' ν os t os₂ :=
  ⟨fun hm => by rw [hf]; exact h.1 hm, fun hm => by rw [hc]; exact h.2.1 hm, h.2.2.1,
    fun hm => by unfold OutK; rw [hc]; exact h.2.2.2 hm⟩

/-- More weir origins keep φ (decision 2482). -/
theorem PhiVal.mono {s : St} {ν : Nat → Option Nat} {os os' : List Nat} {t : Ty}
    {os₂ : List W2.Node} (h : PhiVal s ν os t os₂) (hs : ∀ x ∈ os, x ∈ os') : PhiVal s ν os' t os₂ :=
  ⟨fun hm => let ⟨fr, hf, ho⟩ := h.1 hm; ⟨fr, hf, hs fr ho⟩, h.2.1,
    fun n hn => let ⟨j, hj, ho⟩ := h.2.2.1 n hn; ⟨j, hj, hs j ho⟩, h.2.2.2⟩

/-- A level map agreeing on the levels the value names keeps φ (S1b). -/
theorem PhiVal.nu {s : St} {ν ν' : Nat → Option Nat} {os : List Nat} {t : Ty} {os₂ : List W2.Node}
    (h : PhiVal s ν os t os₂) (hag : ∀ n, LvIn n (W2.tyOs t os₂) → ν' n = ν n) :
    PhiVal s ν' os t os₂ :=
  ⟨h.1, h.2.1, fun n hn => by rw [hag n hn]; exact h.2.2.1 n hn, h.2.2.2⟩

/-- A borrow local's φ on the flow is φ of its value read there (decision 2482). -/
theorem PhiVal.of_phiRef {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} {id : Nat}
    {b : Bool} {t : Ty} {os₂ : List W2.Node}
    (h : PhiRef s f X ν id b os₂) : PhiVal s ν (f.orig id) t os₂ :=
  ⟨fun hm => h.1 (tyOs_sub hm), fun hm => h.2.1 (tyOs_sub hm),
    fun n hn => h.2.2.1 n (hn.sub fun _ h => tyOs_sub h), fun hm => h.2.2.2.2 (tyOs_sub hm)⟩

/-- Fewer check₂ origins keep φ (decision 2482). -/
theorem PhiVal.of_sub {s : St} {ν : Nat → Option Nat} {os : List Nat} {t : Ty}
    {os₂ os₂' : List W2.Node}
    (h : PhiVal s ν os t os₂) (hs : ∀ n ∈ os₂', n ∈ os₂) : PhiVal s ν os t os₂' :=
  have k : ∀ n, n ∈ W2.tyOs t os₂' → n ∈ W2.tyOs t os₂ := fun n hn => by
    unfold W2.tyOs at hn ⊢; split at hn
    · rw [ite_eq_left ‹_›]; exact hs n hn
    · cases hn
  ⟨fun hm => h.1 (k _ hm), fun hm => h.2.1 (k _ hm), fun n hn => h.2.2.1 n (hn.sub k),
    fun hm => h.2.2.2 (k _ hm)⟩

/-- φ of a join of two values of one type: weir's origins hold both sides' (decision 2482). -/
theorem PhiVal.app {s : St} {ν : Nat → Option Nat} {os1 os2 os : List Nat} {t : Ty}
    {a b : List W2.Node}
    (h1 : PhiVal s ν os1 t a) (h2 : PhiVal s ν os2 t b) (hs : ∀ x, x ∈ os1 ∨ x ∈ os2 → x ∈ os) :
    PhiVal s ν os t (a ++ b) := by
  have k : ∀ n, n ∈ W2.tyOs t (a ++ b) → n ∈ W2.tyOs t a ∨ n ∈ W2.tyOs t b := fun n hn => by
    unfold W2.tyOs at hn ⊢; split at hn
    · rename_i hr; rw [ite_eq_left hr, ite_eq_left hr]; exact List.mem_append.mp hn
    · cases hn
  refine ⟨fun hm => ?_, fun hm => ?_, fun n hn => ?_, fun hm => ?_⟩
  · rcases k _ hm with hm | hm
    · obtain ⟨fr, hf, ho⟩ := h1.1 hm; exact ⟨fr, hf, hs fr (.inl ho)⟩
    · obtain ⟨fr, hf, ho⟩ := h2.1 hm; exact ⟨fr, hf, hs fr (.inr ho)⟩
  · rcases k _ hm with hm | hm
    · exact h1.2.1 hm
    · exact h2.2.1 hm
  · have hn' : LvIn n (W2.tyOs t a) ∨ LvIn n (W2.tyOs t b) := by
      rcases hn with hn | hn <;> rcases k _ hn with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    rcases hn' with hn | hn
    · obtain ⟨j, hj, ho⟩ := h1.2.2.1 n hn; exact ⟨j, hj, hs j (.inl ho)⟩
    · obtain ⟨j, hj, ho⟩ := h2.2.2.1 n hn; exact ⟨j, hj, hs j (.inr ho)⟩
  · rcases k _ hm with hm | hm
    · exact h1.2.2.2 hm
    · exact h2.2.2.2 hm

/-! ## The frame invariant under small steps -/

theorem setAt_size_le {α} (a : Array α) (i : Nat) (v d : α) (n : Nat) (ha : a.size ≤ n)
    (hi : i < n) : (Check.setAt a i v d).size ≤ n := by
  unfold Check.setAt
  split
  · simp; exact ha
  · simp; omega

theorem Guarded.of_ctx {s s' : St} (h : s'.ctx = s.ctx) {id : Nat} : Guarded s' id ↔ Guarded s id := by
  unfold Guarded; rw [h]

theorem lvlOf_of_ctx {s s' : St} (h : s'.ctx = s.ctx) (id : Nat) : lvlOf s' id = lvlOf s id := by
  unfold lvlOf; rw [h]

/-- The guard's site relation reads only the context. -/
theorem GuardAt.of_ctx {s1 s s' : St} {g : Check.GuardFrame} (h : GuardAt s1 g s)
    (e : s'.ctx = s.ctx) : GuardAt s1 g s' :=
  ⟨h.level, by rw [e]; exact h.scopes, by rw [e]; exact h.withs, fun t ht => h.withsHi t (e ▸ ht),
    by rw [e]; exact h.pending, ⟨by rw [e]; exact h.locals.1, fun id l hl => by rw [e]; exact h.locals.2 id l hl⟩,
    by rw [e]; exact h.frame, by rw [e]; exact h.clause, h.depth, h.withsLen, h.pendLen,
    by rw [e]; exact h.levelLe, h.kb⟩

theorem PendHi.of_ctx {s s' : St} {g : Check.GuardFrame} (h : PendHi g s) (e : s'.ctx = s.ctx) :
    PendHi g s' := by
  unfold PendHi; rw [e]; exact h

theorem GStack.of_ctx {p : Program} {s s' : St} (h : GStack p s) (e : s'.ctx = s.ctx) :
    GStack p s' := by
  rcases h with h | ⟨g, s1, hg, hw1, hg1, hat, hsy, hex, hph⟩
  · exact .inl (by rw [e]; exact h)
  · exact .inr ⟨g, s1, by rw [e]; exact hg, hw1, hg1, hat.of_ctx e, hsy, hex, hph.of_ctx e⟩

/-- No guard in force: the stack is empty. -/
theorem GStack.nil {p : Program} {s : St} (h : s.ctx.guards = []) : GStack p s := .inl h

/-- A state that differs only by what no rule reads back, but for grown origins, keeps the frame
invariant. -/
theorem WInv.of_sameJ {p : Program} {s s' : St} (h : WInv p s) (hs : SameJ s s') : WInv p s' := by
  obtain ⟨hk, hc, hf, ha⟩ := hs
  refine ⟨⟨by rw [hk.prog]; exact h.prog, by rw [hk.mute]; exact h.mute, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    h.stack.of_ctx hc⟩
  · rw [ha, hc]; exact h.abKeys
  · rw [hc]; exact h.withsLt
  · intro id hid; rw [lvlOf_of_ctx hc, hc]; rw [hc] at hid; exact h.pendLe id hid
  · rw [hc]; exact h.pendSz
  · rw [hc]; exact h.pendFresh
  · intro id hid; rw [Guarded.of_ctx hc]; rw [hc] at hid; exact h.pendNG id hid
  · intro u F hF id hid hl; rw [ha] at hF; rw [hc] at hid; rw [lvlOf_of_ctx hc] at hl
    rw [hf.get]; exact h.abPend u F hF id hid hl
  · rw [hc]; exact h.guardIds
  · rw [hc, hf.owned]; exact h.flowSz
  · rw [hc]; exact h.bindSz
  · intro id hid; rw [lvlOf_of_ctx hc, hc]; rw [hc] at hid; exact h.bindLe id hid
  · rw [hc]; exact h.guardLe
  · rw [ha, hc]; exact h.abSz
  · rw [hc]; exact h.outer
  · unfold CapsLe; rw [hc]; exact h.capsLe
  · rw [hc]; exact h.frame
  · rw [hc]; exact h.selfIds
  · rw [hc]; exact h.ownW
  · rw [hc]; exact h.mutFree
  · rw [hc]; exact h.kb
  · rw [hc]; exact h.loanK
  · rw [hc]; exact h.varK
  · intro j hj hk; rw [hc] at hj hk ⊢; rw [hf.get, ha]; exact h.genU j hj hk

/-- A state that differs only by what no rule reads back keeps the frame invariant. -/
theorem WInv.of_same {p : Program} {s s' : St} (h : WInv p s) (hs : Same s s') : WInv p s' :=
  h.of_sameJ hs.sameJ

/-- `CapsLe` reads only the scopes and the level. -/
theorem CapsLe.of_ctx {s s' : St} (hs : s'.ctx.scopes = s.ctx.scopes)
    (hl : s'.ctx.level = s.ctx.level) (h : CapsLe s) : CapsLe s' := by
  unfold CapsLe binds; rw [hs, hl]; exact h

/-- `CapsLe` after binding one more capability at or below the level. -/
theorem CapsLe.cons {s t : St} {c : String} {ci : CapInfo} (h : CapsLe s)
    (hb : binds t.ctx = (c, .cap ci) :: binds s.ctx) (hci : ci.level ≤ t.ctx.level)
    (hl : s.ctx.level ≤ t.ctx.level) : CapsLe t := by
  intro x ci' hx
  rw [hb] at hx
  simp only [List.find?_cons] at hx
  split at hx
  · cases hx; exact hci
  · exact Int.le_trans (h x ci' hx) hl

/-- Changing the ownership of a bound local keeps the frame invariant. -/
theorem WInv.setLoc {p : Program} {s : St} {id : Nat} {b : Bool} (h : WInv p s)
    (hid : id ∈ locIds (binds s.ctx)) :
    WInv p { s with flow := s.flow.set id b } := by
  have hsz := h.bindSz id hid
  refine ⟨⟨h.prog, h.mute, h.abKeys, h.withsLt, h.pendLe, h.pendSz, h.pendFresh, h.pendNG,
    ?_, h.guardIds, ?_, h.bindSz, h.bindLe, h.guardLe, h.abSz, h.outer, h.capsLe, h.frame, h.selfIds, h.ownW,
    h.mutFree, h.kb, h.loanK, h.varK, fun j hj hk => ?_⟩,
    h.stack.of_ctx rfl⟩
  · intro u F hF id' hid' hl
    have hne : id' ≠ id := fun e => h.pendFresh id' hid' (e ▸ hid)
    change F.get id' = (s.flow.set id b).get id'
    rw [Flow.get_set, ite_eq_right hne]; exact h.abPend u F hF id' hid' hl
  · exact setAt_size_le _ _ _ _ _ h.flowSz hsz
  · obtain ⟨h1, h2, h3⟩ := h.genU j hj hk
    refine ⟨h1, ?_, h3⟩
    change (s.flow.set id b).get j = false
    rw [Flow.get_set, ite_eq_right (fun e => h1 (by rw [e]; exact hid))]; exact h2

/-- Changing the ownership of a bound local restores the context shape. -/
theorem Ctl.setLoc {p : Program} {s : St} {id : Nat} {b : Bool} (h : WInv p s)
    (hid : id ∈ locIds (binds s.ctx)) : Ctl p s { s with flow := s.flow.set id b } :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩,
    fun id' hid' => by
      have hne : id' ≠ id := fun e => h.pendFresh id' hid' (e ▸ hid)
      change (s.flow.set id b).get id' = s.flow.get id'
      rw [Flow.get_set, ite_eq_right hne],
    AbExt.of_eq rfl, rfl, rfl, fun _ _ _ _ _ h => OrigOn.of_eq h rfl, HdrEq.refl _⟩

/-- Changing the ownership of a bound local keeps the dead frame node (decision 1722). -/
theorem StaleK.setLoc {p : Program} {s : St} {id : Nat} {b : Bool} (h : WInv p s)
    (hid : id ∈ locIds (binds s.ctx)) : StaleK s { s with flow := s.flow.set id b } :=
  fun f _ hf _ hs => ⟨hs.1.set fun e => (h.frame f hf).2.1 (e ▸ hid), hs.2⟩

/-- `Ctl` across a step that changes only what no rule reads back, but for grown origins. -/
theorem Ctl.of_sameJ {p : Program} {s s' : St} (hs : SameJ s s') : Ctl p s s' := by
  obtain ⟨hk, hc, hf, ha⟩ := hs
  exact ⟨hk, by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc], by rw [hc],
    ⟨by rw [hc]; exact Nat.le_refl _, fun _ _ h => by rw [hc]; exact h⟩, fun _ _ => hf.get _,
    AbExt.of_eq ha, by rw [hc], by rw [hc], fun _ _ _ _ _ h => OrigOn.of_eq (hf.mem h) ha,
    by rw [hc]; exact HdrEq.refl _⟩

/-- `StaleK` across a step that changes only what no rule reads back, but for grown origins. -/
theorem StaleK.of_sameJ {s s' : St} (hs : SameJ s s') : StaleK s s' := by
  obtain ⟨-, -, hf, ha⟩ := hs
  exact fun _ _ _ _ h => StaleAll.of_join hf ha h

/-- `Ctl` across a step that changes only what no rule reads back. -/
theorem Ctl.of_same {p : Program} {s s' : St} (hs : Same s s') : Ctl p s s' := Ctl.of_sameJ hs.sameJ

/-- The correspondence at the current flow, across grown origins (the entry join). -/
theorem Corr.of_sameJ {p : Program} {s s' : St} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (hs : SameJ s s') (h : Corr p s s.flow (Guarded s) cm bs Γ mk) :
    Corr p s' s'.flow (Guarded s') cm bs Γ mk := by
  have hc := Ctl.of_sameJ (p := p) hs
  have hg : Guarded s' = Guarded s := by funext id; unfold Guarded; rw [hs.ctx]
  rw [hg]
  exact (CorrN.ext hc.locals hc.clause hc.frame
    (corr_flow_other h (fun id _ => hs.flow.get id) (fun _ _ _ ho => hs.flow.mem ho)
      fun _ _ h => h.flow fun id _ _ _ => hs.flow.get id) (by rw [hs.ctx]; exact HdrEq.refl _)).X_mono
    fun _ hd => (hd.keep (fun _ _ _ hj => hs.flow.mem hj) fun j _ hj => by
      rw [hs.flow.get]; exact hj).of_get hc.locals.same (by rw [hs.ctx]; exact fun _ _ h => h)

theorem Inv.glob {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (h : Inv p C s Γ cm mk) : Glob p C s :=
  ⟨h.known, h.frag, h.decl, h.cont, h.cert, h.kinds, h.effs, h.answers, h.hnames, h.syn, h.ops⟩

/-- `CapScope` for any list of bindings `Corr` aligns with a W₂ context. -/
def CapScopeB (p : Program) (bs : List (String × Binding)) (sc : W2.Scope) : Prop :=
  ∀ x, x ≠ "self" →
    match ((bs.find? (·.1 == x)).map (·.2) : Option Binding) with
    | some (.cap ci) => (∃ sg, sc.lookup x = some (some sg)) ∧ CapOK p ci.sig
    | some (.loc _) => sc.lookup x = some none
    | none => sc.lookup x = none

theorem corr_capScopeB {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : CapScopeB p bs (W2.ctxScope Γ) := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => intro x _; simp [W2.ctxScope]
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih
  | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro x hx
    by_cases hy : y = x
    · subst hy; simp [W2.ctxScope]
    · have hyx : (y == x) = false := by simpa using hy
      have hxy : (x == y) = false := by simpa using fun e => hy e.symm
      have := ih x hx
      simp only [List.find?_cons, hyx] at this ⊢
      simpa [W2.ctxScope, List.lookup, hyx, hxy] using this
  | @cap _ _ y ci _ _ _ _ _ _ hok _ ih =>
    intro x hx
    by_cases hy : y = x
    · subst hy; simp [W2.ctxScope, hok.1]
    · have hyx : (y == x) = false := by simpa using hy
      have hxy : (x == y) = false := by simpa using fun e => hy e.symm
      have := ih x hx
      simp only [List.find?_cons, hyx] at this ⊢
      simpa [W2.ctxScope, List.lookup, hyx, hxy] using this
  | @inst _ _ y ci _ _ _ _ _ _ hok _ _ _ _ ih =>
    intro x hx
    by_cases hy : y = x
    · subst hy; simp [W2.ctxScope, hok.1]
    · have hyx : (y == x) = false := by simpa using hy
      have hxy : (x == y) = false := by simpa using fun e => hy e.symm
      have := ih x hx
      simp only [List.find?_cons, hyx] at this ⊢
      simpa [W2.ctxScope, List.lookup, hyx, hxy] using this
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    intro x hx
    have hsx : ("self" == x) = false := by simp; exact fun h => hx h.symm
    have hxs : (x == "self") = false := by simpa using hx
    have := ih x hx
    simpa [W2.ctxScope, List.lookup, hsx, hxs] using this

theorem Inv.capScope {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (h : Inv p C s Γ cm mk) : CapScope p s (W2.ctxScope Γ) := corr_capScopeB h.corr

/-- `chk_imm` in the program of an invariant: no op returns a borrow where there is handler
state (`DeclW3`, decision 2483), and a certificate whose calls borrow no capability
(`CertOK.borrows`). -/
theorem Inv.chkImm {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {P : W2.Node → Prop} [ImmSide P]
    (h : Inv p C s Γ cm mk) {e : Expr} {Δ : W2.Ctx} {o : W2.Out} (hw : codeS1 e = true)
    (hbf : bfree e = true) (hΔ : ImmCtxP P Δ) (hI : InstIn p Δ) (hc : W2.chk p C Δ e = some o) :
    ImmCtxP P o.ctx ∧ (∀ n ∈ o.os, P n) ∧ ∀ r ∈ o.arr, ImmCtxP P r.ctx :=
  chk_imm h.decl.inert h.cert.borrows e hw hbf hΔ hI hc

/-- A type with no error nested in it is not the error type. -/
theorem CTy.ne_err_of_hasErr {t : CTy} (h : t.hasErr = false) : t ≠ .err := by
  rintro rfl; cases h

/-- A written type has no error in it. -/
theorem CTy.of_hasErr : ∀ t : Ty, (CTy.of t).hasErr = false
  | .unit | .int | .bool | .str | .never | .struct _ | .enum _ | .param _ | .owner _
  | .nil | .hstruct .. | .henum .. | .mem _ | .layout => rfl
  | .ref t | .refMut t | .cont t _ | .queue t _ | .box t | .rref _ t | .rbox _ t | .gen _ t
  | .tracked _ t | .pool _ t => CTy.of_hasErr t
  | .cons t ts => by simp [CTy.of, CTy.hasErr, CTy.of_hasErr t, CTy.of_hasErr ts]

/-- `CTy.of` comparisons weir accepts between W₄ local types (W₂ ones and shared borrows). -/
theorem unit_same4 {t : Ty} : ∀ {u : Ty}, W4.tyW4 t = true → W4.tyW4 u = true →
    (CTy.of u).same (CTy.of t) = true → u = t := by
  induction t with
  | ref t ih =>
    intro u ht hu h
    cases u with
    | ref u =>
      simp only [W4.tyW4] at ht hu
      simp only [CTy.of, CTy.same] at h
      rw [ih ht hu h]
    | _ => simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.same]
  | _ => intro u ht hu h; cases u <;> simp_all [W4.tyW4, W2.tyW2, CTy.of, CTy.same]

/-- Joining two types with no error in them gives one. -/
theorem CTy.join_hasErr : ∀ (a b : CTy), a.hasErr = false → b.hasErr = false →
    ((a.join b).getD a).hasErr = false := by
  intro a b ha hb
  unfold CTy.join
  split
  all_goals first | exact CTy.joinOwned_hasErr (by assumption) (by assumption) | skip
  all_goals simp_all [CTy.hasErr]
  all_goals split <;> (try split) <;>
    first | exact CTy.joinOwned_hasErr (by assumption) (by assumption) | simp_all

theorem corr_bindTy {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : ∀ id ∈ locIds bs, (s.ctx.locals.getD id default).ty.hasErr = false := by
  have hl : ∀ {id t}, LocOK s id t → (s.ctx.locals.getD id default).ty.hasErr = false := by
    intro id t hl
    obtain ⟨hty, _⟩ := LocOK.getD hl
    rw [hty]; exact CTy.of_hasErr _
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp [locIds]
  | loc h1 _ _ _ _ _ ih | masked h1 _ _ ih | held h1 _ _ _ ih =>
    intro id hid
    simp only [locIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · exact hl h1
    · exact ih id hid
  | cap _ _ _ _ ih => intro id hid; exact ih id (by simpa [locIds] using hid)
  | inst _ _ _ _ _ _ _ ih => intro id hid; exact ih id (by simpa [locIds] using hid)
  | self _ _ _ ih | selfS _ _ _ _ ih => exact ih
  | ref h1 _ _ _ _ ih =>
    intro id hid
    simp only [locIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · obtain ⟨l, hl, -, ht⟩ := h1.local
      have hg : s.ctx.locals.getD id default = l := by simp [Array.getD_eq_getD_getElem?, hl]
      rw [hg]
      rcases ht with ht | ⟨u, -, ht⟩
      · rw [ht]; exact CTy.of_hasErr _
      · rw [ht]; exact CTy.of_hasErr (.refMut u)
    · exact ih id hid

theorem Inv.bindTy {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (h : Inv p C s Γ cm mk) : BindTy s := corr_bindTy h.corr

/-- `BindTy` survives a run that restores the context shape. -/
theorem BindTy.ctl {p : Program} {s s' : St} (h : BindTy s) (hw : WInv p s) (hc : Ctl p s s') :
    BindTy s' := by
  intro id hid
  have hb : binds s'.ctx = binds s.ctx := by unfold binds; rw [hc.scopes]
  rw [hb] at hid
  have := h id hid
  have hsz : id < s.ctx.locals.size := hw.bindSz id hid
  obtain ⟨l, hl⟩ : ∃ l, s.ctx.locals[id]? = some l := ⟨_, Array.getElem?_eq_getElem hsz⟩
  have hl' := hc.locals.same id l hl
  simp only [Array.getD_eq_getD_getElem?, hl, hl', Option.getD_some] at this ⊢
  exact this

theorem CapScope.ctl {p : Program} {s s' : St} {sc : W2.Scope} (h : CapScope p s sc)
    (hc : Ctl p s s') : CapScope p s' sc := by
  have hb : binds s'.ctx = binds s.ctx := by unfold binds; rw [hc.scopes]
  unfold CapScope; rw [hb]; exact h

theorem Keep.refl (N : List String) (s : St) : Keep N s s := by
  refine ⟨fun _ _ _ h => h, ?_, ?_⟩
  · intro u F hF h0; rw [hF] at h0; cases h0
  · intro u F F' hF hF' _ _ _ _ _ _ hFo; rw [hF] at hF'; cases hF'; exact hFo

theorem Keep.of_sameJ {N : List String} {s s' : St} (h : SameJ s s') : Keep N s s' :=
  ⟨fun _ _ _ ho => by rw [h.flow.get]; exact ho, fun _ _ hF hn => by rw [h.aborted] at hF; simp_all,
   fun _ _ _ hF hF' _ _ _ _ _ _ hFi => by rw [h.aborted, hF] at hF'; cases hF'; exact hFi⟩

theorem Keep.of_same {N : List String} {s s' : St} (h : Same s s') : Keep N s s' :=
  Keep.of_sameJ h.sameJ

/-- `Crossed` reads a context's guards and scopes only. -/
theorem Crossed.of_ctx {c c' : Check.Ctx} (hg : c'.guards = c.guards) (hs : c'.scopes = c.scopes)
    {t : Int} {id : Nat} : Crossed c' t id ↔ Crossed c t id := by
  unfold Crossed innerIds siteBinds; rw [hg, hs]

/-- Scopes pushed above every guard's site, binding no `id`, change no `Crossed _ _ id`. -/
theorem Crossed.push {c c' : Check.Ctx} {sc : List (List (String × Binding))} {t : Int} {id : Nat}
    (hg : c'.guards = c.guards) (hs : c'.scopes = sc ++ c.scopes)
    (hd : ∀ g ∈ c.guards, g.depth ≤ c.scopes.length) (hn : ∀ b ∈ sc, ∀ x, (x, Binding.loc id) ∉ b) :
    Crossed c' t id ↔ Crossed c t id := by
  have key : ∀ g ∈ c.guards, (id ∈ innerIds c' g ↔ id ∈ innerIds c g) ∧
      siteBinds c' g = siteBinds c g := by
    intro g hgm
    have hk : c'.scopes.length - g.depth = sc.length + (c.scopes.length - g.depth) := by
      rw [hs, List.length_append]; have := hd g hgm; omega
    unfold innerIds siteBinds
    rw [hk, hs, List.take_append, List.drop_append, List.take_of_length_le (by omega),
      List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left, List.nil_append]
    refine ⟨?_, rfl⟩
    simp only [List.flatMap_append, List.mem_append]
    refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
    simp only [List.mem_flatMap, List.mem_filterMap, not_exists, not_and]
    intro b hb ⟨x, v⟩ hx hv
    cases v with
    | loc i => simp only [Option.some.injEq] at hv; subst hv; exact hn b hb x hx
    | cap _ => simp at hv
  unfold Crossed
  rw [hg]
  refine exists_congr fun g => and_congr_right fun hgm => and_congr_right fun _ => ?_
  rw [(key g hgm).1, (key g hgm).2]

/-- A guard in force sits at or below the current scopes (`GuardAt`). -/
theorem WInv.depthLe {p : Program} {s : St} (hw : WInv p s) :
    ∀ g ∈ s.ctx.guards, g.depth ≤ s.ctx.scopes.length := by
  intro g hg
  rcases hw.stack with h | ⟨g', s1, h, -, -, ha, -⟩
  · rw [h] at hg; cases hg
  · rw [h, List.mem_singleton] at hg; subst hg
    have h1 := congrArg List.length ha.scopes
    rw [List.length_drop, ← ha.depth] at h1
    omega

theorem mem_innerIds_iff {c : Check.Ctx} {g : Check.GuardFrame} {id : Nat} :
    id ∈ innerIds c g ↔
      ∃ x, (x, Binding.loc id) ∈ (c.scopes.take (c.scopes.length - g.depth)).flatMap List.reverse := by
  unfold innerIds
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_reverse]
  constructor
  · rintro ⟨b, hb, ⟨x, v⟩, hx, hv⟩
    cases v with
    | loc i => simp only [Option.some.injEq] at hv; subst hv; exact ⟨x, b, hb, hx⟩
    | cap _ => simp at hv
  · rintro ⟨x, b, hb, hx⟩; exact ⟨b, hb, (x, .loc id), hx, rfl⟩

/-- Two contexts over the same scopes `A` below every guard's site, whose scopes above bind the
same names, cross alike. -/
theorem Crossed.of_binds {c c' : Check.Ctx} {P P' A : List (List (String × Binding))} {t : Int}
    {id : Nat} (hg : c'.guards = c.guards) (hc : c.scopes = P ++ A) (hc' : c'.scopes = P' ++ A)
    (hd : ∀ g ∈ c.guards, g.depth ≤ A.length)
    (hb : P'.flatMap List.reverse = P.flatMap List.reverse) :
    Crossed c' t id ↔ Crossed c t id := by
  have key : ∀ (d : List (List (String × Binding))) (cc : Check.Ctx), cc.scopes = d ++ A →
      ∀ g ∈ c.guards, (id ∈ innerIds cc g ↔ ∃ x, (x, Binding.loc id) ∈
        d.flatMap List.reverse ++ (A.take (A.length - g.depth)).flatMap List.reverse) ∧
      siteBinds cc g = (A.drop (A.length - g.depth)).flatMap List.reverse := by
    intro d cc hcc g hgm
    have hk : cc.scopes.length - g.depth = d.length + (A.length - g.depth) := by
      rw [hcc, List.length_append]; have := hd g hgm; omega
    rw [mem_innerIds_iff]; unfold siteBinds
    rw [hk, hcc, List.take_append, List.drop_append, List.take_of_length_le (by omega),
      List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left, List.nil_append,
      List.flatMap_append]
    exact ⟨Iff.rfl, rfl⟩
  unfold Crossed; rw [hg]
  refine exists_congr fun g => and_congr_right fun hgm => and_congr_right fun _ => ?_
  rw [(key P' c' hc' g hgm).1, (key P c hc g hgm).1, (key P' c' hc' g hgm).2,
    (key P c hc g hgm).2, hb]

/-- `Keep` composes across runs that restore the context shape. -/
theorem Keep.trans {p : Program} {N : List String} {a b c : St} (h1 : Keep N a b) (h2 : Keep N b c)
    (hc : Ctl p a b) (hw : WInv p a) : Keep N a c := by
  have hb : binds b.ctx = binds a.ctx := by unfold binds; rw [hc.scopes]
  have hu : ∀ id, Unnamed b N id ↔ Unnamed a N id := by intro id; unfold Unnamed; rw [hb]
  have hx : ∀ u id, Crossed b.ctx u id ↔ Crossed a.ctx u id := fun _ _ =>
    Crossed.of_ctx hc.guards hc.scopes
  have hlv : ∀ id ∈ locIds (binds a.ctx), lvlOf b id = lvlOf a id := by
    intro id hid
    obtain ⟨l, hl⟩ : ∃ l, a.ctx.locals[id]? = some l :=
      ⟨_, Array.getElem?_eq_getElem (hw.bindSz id hid)⟩
    unfold lvlOf
    simp [Array.getD_eq_getD_getElem?, hl, hc.locals.same id l hl]
  refine ⟨fun id hid hn hown => ?_, fun u F hF hn id hid hle hun hcr hown => ?_,
    fun u F F' hF hF' id hid hle hun hcr hown hFi => ?_⟩
  · exact h2.flow id (hb ▸ hid) ((hu id).mpr hn) (h1.flow id hid hn hown)
  · have hown' := h1.flow id hid hun hown
    have hcr' : ¬ Crossed b.ctx u id := fun h => hcr ((hx u id).mp h)
    have hid' : id ∈ locIds (binds b.ctx) := hb ▸ hid
    have hle' : lvlOf b id ≤ u := by rw [hlv id hid]; exact hle
    cases e : b.aborted.lookup u with
    | none => exact h2.paths u F hF e id hid' hle' ((hu id).mpr hun) hcr' hown'
    | some F2 =>
      have := h1.paths u F2 e hn id hid hle hun hcr hown
      exact h2.old u F2 F e hF id hid' hle' ((hu id).mpr hun) hcr' hown' this
  · obtain ⟨F2, hF2, -⟩ := hc.ab u F hF
    have := h1.old u F F2 hF hF2 id hid hle hun hcr hown hFi
    have hcr' : ¬ Crossed b.ctx u id := fun h => hcr ((hx u id).mp h)
    have hle' : lvlOf b id ≤ u := by rw [hlv id hid]; exact hle
    exact h2.old u F2 F' hF2 hF' id (hb ▸ hid) hle' ((hu id).mpr hun) hcr'
      (h1.flow id hid hun hown) this

/-- `Keep` for fewer names. -/
theorem Keep.mono {N N' : List String} {a b : St} (h : Keep N a b) (hs : ∀ x ∈ N, x ∈ N') :
    Keep N' a b := by
  have hu : ∀ id, Unnamed a N' id → Unnamed a N id := fun id h x hx => h x (hs x hx)
  exact ⟨fun id hid hn => h.flow id hid (hu id hn), fun u F hF hn id hid hlv hun =>
    h.paths u F hF hn id hid hlv (hu id hun), fun u F F' hF hF' id hid hlv hun =>
    h.old u F F' hF hF' id hid hlv (hu id hun)⟩

/-! ## `expectTy` -/

theorem qs_expectTy {want got : CTy} {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.expectTy want got l) s fun _ s' => s' = s ∧
      (got = .never ∨ got = .fresh ∨ want.hasErr = true ∨ got.hasErr = true ∨
        want.same got = true) := by
  unfold Check.expectTy
  dsimp only
  refine qs_ite (fun _ => ?_) (fun h => ?_)
  · exact qs_bind' (fr_answerMeets _ _) (fun _ => fr_err _ _)
      (qs_of fun hm1 _ => qs_err (hm1.trans hm))
  · refine qs_pure ⟨rfl, Classical.byContradiction fun hc => h ?_⟩
    simp only [not_or] at hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    simp [h1, h2, h3, h4, h5]

theorem qs_expectTy_eq {want got : CTy} {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.expectTy want got l) s fun _ s' => s' = s :=
  qs_mono (qs_expectTy hm) fun _ _ h => h.1

theorem seq_loc_find_gle : ∀ {Δ Γ : W2.Ctx} {x : String} {t : Ty} {o : Bool}, Soundness.Ctx.GLe p Δ Γ →
    W2.Ctx.find Δ x = some (.loc t o) → ∃ o', W2.Ctx.find Γ x = some (.loc t o')
  | [], [], _, _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, t, o, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h
      cases b with
      | loc u o' => obtain ⟨rfl, -⟩ := hab; exact ⟨o', by simp_all⟩
      | _ => simp only [Soundness.Entry.GLe] at hab
    · obtain ⟨o', h'⟩ := seq_loc_find_gle hr h
      exact ⟨o', by simp_all⟩
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => absurd h id

/-- A borrow entry along the abort order keeps its `mu` bit (`Entry.RefGLe`). -/
theorem ref_find_gle_mu : ∀ {Δ Γ : W2.Ctx} {x : String} {r : W2.RefE}, Soundness.Ctx.GLe p Δ Γ →
    W2.Ctx.find Δ x = some (.ref r) → ∃ r', W2.Ctx.find Γ x = some (.ref r') ∧ r'.mu = r.mu
  | [], [], _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, r, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h
      cases b with
      | ref r' => exact ⟨r', by simp_all, hab.2.1.symm⟩
      | _ => simp only [Soundness.Entry.GLe] at hab
    · obtain ⟨r', h', hm⟩ := ref_find_gle_mu hr h
      exact ⟨r', by simp_all, hm⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- `Vis` across the abort order, of a subterm. -/
theorem vis_gle {Δ Γ : W2.Ctx} {mk : List Bool} {e e' : Expr} (hg : Soundness.Ctx.GLe p Δ Γ)
    (hmk : ∀ x, maskOf Δ mk x = maskOf Γ mk x)
    (hh : ∀ x t, W2.Ctx.find Δ x = some (.held t) → W2.Ctx.find Γ x = some (.held t))
    (hv : Vis Γ mk e) (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e)
    (hn : ∀ x ∈ Check.nonDerefNames e', x ∈ Check.nonDerefNames e) : Vis Δ mk e' := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := hv x (hs x hx)
  refine ⟨by rw [hmk]; exact h1, fun t h => h2 t (hh x t h), fun T kd o h => ?_, fun hd r h => ?_⟩
  · obtain ⟨o', h'⟩ := seq_loc_find_gle hg h; exact h3 T kd o' h'
  · obtain ⟨r', h', hm⟩ := ref_find_gle_mu hg h; rw [← hm]; exact h4 (hn x hd) r' h'

/-- A quiet `pointCheck` from a state where `finally`'s own capability writes no `self`
(`Ctx.ownWrites`): the own entry before its `edgeCheck` and the rest after it only report. -/
theorem qs_pointCheck_of {blk : Expr → Check.M Check.Info} {here : Check.Eff} {site : String} {line : Nat}
    {s : St} {P : Unit → St → Prop} (hw0 : s.ctx.ownWrites = false)
    (hfe : Fr (Check.edgeCheck blk here site line))
    (h : QS (Check.edgeCheck blk here site line) s fun _ s1 => P () s1) :
    QS (Check.pointCheck blk here site line) s P := by
  unfold Check.pointCheck
  qs_bindc
  apply qs_getCtx
  intro _ _
  simp only [hw0, Bool.false_eq_true, ↓reduceIte]
  have rest : QS (do
      Check.edgeCheck blk here site line
      let c ← Check.getCtx
      if (here.susp.isEmpty && !here.sched) = true then pure ()
        else
          match c.clause with
          | some cl =>
            if cl.shared = true then
              if here.susp.isEmpty = true then
                Check.selfConflict true [here.schedWhy] s!"a scheduling point inside {site}" line
              else Check.selfConflict true [here.suspWhy fun _ => true] s!"{site}'s S edge" line
            else if (here.susp.any fun x => decide (x.fst < cl.base)) = true then
              Check.errBlamed "R-Loan" line s!"{site}: outer S edge"
                [here.suspWhy fun x => decide (x < cl.base)]
            else pure ()
          | _ => pure ()) s P := by
    qs_bind0
    · exact hfe
    · intro _; fr_tac
    refine qs_mono h fun _ s1 hp _ _ => ?_
    qs_bindc
    apply qs_getCtx
    intro _ _
    exact qs_noop (by no_tac) hp
  split
  · qs_bind0
    · fr_tac
    · intro _; fr_tac
    exact qs_noop (by no_tac) fun _ _ => rest
  · exact rest

/-! ## The guard stack (decision 808) -/

section
open KW.Check (GuardFrame)

theorem drop_sub_append {α : Type} {l xs r : List α} {d : Nat} (h : l.drop (l.length - d) = r)
    (hd : r.length = d) : (xs ++ l).drop ((xs ++ l).length - d) = r := by
  have hle : d ≤ l.length := by
    have := congrArg List.length h; rw [List.length_drop] at this; omega
  have e : (xs ++ l).length - d = xs.length + (l.length - d) := by simp only [List.length_append]; omega
  rw [e, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]
  exact h

/-- A state inside the guarded code stays inside it where the context only grows on top:
scopes, `with`s at or above the guard's level, pending operands, the level, the locals. -/
theorem GuardAt.extend {s1 s s' : St} {g : GuardFrame} (h : GuardAt s1 g s)
    {xs : List (List (String × Check.Binding))} (hsc : s'.ctx.scopes = xs ++ s.ctx.scopes)
    {ws : List Int} (hwi : s'.ctx.withs = ws ++ s.ctx.withs) (hws : ∀ t ∈ ws, g.level ≤ t)
    {ps : List Nat} (hpe : s'.ctx.pending = ps ++ s.ctx.pending)
    (hlv : s.ctx.level ≤ s'.ctx.level) (hl : LocExt s s')
    (hf : s'.ctx.frame = s.ctx.frame) (hc : s'.ctx.clause = s.ctx.clause) : GuardAt s1 g s' := by
  refine ⟨h.level, ?_, ?_, ?_, ?_, h.locals.trans hl, hf.trans h.frame, hc.trans h.clause,
    h.depth, h.withsLen, h.pendLen, Int.le_trans h.levelLe hlv, h.kb⟩
  · rw [hsc]; exact drop_sub_append h.scopes h.depth.symm
  · rw [hwi]; exact drop_sub_append h.withs h.withsLen.symm
  · intro t ht hlt
    rw [hwi] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact absurd (hws t ht) (by omega)
    · exact h.withsHi t ht hlt
  · rw [hpe]; exact drop_sub_append h.pending h.pendLen.symm
/-- Checking an expression inside the guarded code keeps the state inside it. -/
theorem GuardAt.ctl {p : Program} {s1 s s' : St} {g : GuardFrame} (h : GuardAt s1 g s)
    (hc : Ctl p s s') : GuardAt s1 g s' :=
  ⟨h.level, by rw [hc.scopes]; exact h.scopes, by rw [hc.withs]; exact h.withs,
    fun t ht => h.withsHi t (hc.withs ▸ ht), by rw [hc.pending]; exact h.pending,
    h.locals.trans ⟨hc.locals.1, hc.locals.2⟩, hc.frame.trans h.frame, hc.clause.trans h.clause,
    h.depth, h.withsLen, h.pendLen, by rw [hc.level]; exact h.levelLe, h.kb⟩

theorem take_sub_append {α : Type} {l xs r : List α} {d : Nat} (h : l.drop (l.length - d) = r)
    (hd : r.length = d) : (xs ++ l).take ((xs ++ l).length - d) = xs ++ l.take (l.length - d) := by
  have hle : d ≤ l.length := by
    have := congrArg List.length h; rw [List.length_drop] at this; omega
  have e : (xs ++ l).length - d = xs.length + (l.length - d) := by simp only [List.length_append]; omega
  rw [e, List.take_length_add_append]
/-- The operands pushed inside the guarded code stay at or above its level where the context
only grows on top, each new one made at or above the current level. -/
theorem PendHi.extend {s1 s s' : St} {g : GuardFrame} (h : PendHi g s) (hat : GuardAt s1 g s)
    {ps : List Nat} (hpe : s'.ctx.pending = ps ++ s.ctx.pending) (hl : LocExt s s')
    (hps : ∀ id ∈ ps, ∃ l, s'.ctx.locals[id]? = some l ∧ s.ctx.level ≤ l.level) : PendHi g s' := by
  intro id hid
  rw [hpe, take_sub_append hat.pending hat.pendLen.symm] at hid
  rcases List.mem_append.mp hid with hid | hid
  · obtain ⟨l, hl', hlv⟩ := hps id hid
    exact ⟨l, hl', Int.le_trans hat.levelLe hlv⟩
  · obtain ⟨l, hl', hlv⟩ := h id hid
    exact ⟨l, hl.same id l hl', hlv⟩

/-- The stack where the context grows on top (`GuardAt.extend`), each operand pushed made at or
above the current level. -/
theorem GStack.extend {p : Program} {s s' : St} (h : GStack p s) (hg : s'.ctx.guards = s.ctx.guards)
    {xs : List (List (String × Check.Binding))} (hsc : s'.ctx.scopes = xs ++ s.ctx.scopes)
    {ws : List Int} (hwi : s'.ctx.withs = ws ++ s.ctx.withs)
    (hws : ∀ g ∈ s.ctx.guards, ∀ t ∈ ws, g.level ≤ t)
    {ps : List Nat} (hpe : s'.ctx.pending = ps ++ s.ctx.pending)
    (hps : ∀ id ∈ ps, ∃ l, s'.ctx.locals[id]? = some l ∧ s.ctx.level ≤ l.level)
    (hlv : s.ctx.level ≤ s'.ctx.level) (hl : LocExt s s')
    (hf : s'.ctx.frame = s.ctx.frame) (hc : s'.ctx.clause = s.ctx.clause) : GStack p s' := by
  rcases h with h | ⟨g, s1, hgs, hw1, hg1, hat, hsy, hex, hph⟩
  · exact .inl (hg.trans h)
  · have hgm : g ∈ s.ctx.guards := by rw [hgs]; exact List.mem_singleton_self _
    exact .inr ⟨g, s1, hg.trans hgs, hw1, hg1, hat.extend hsc hwi (hws g hgm) hpe hlv hl hf hc, hsy, hex,
      hph.extend hat hpe hl hps⟩

/-- The stack over the same lexical context, the locals grown. -/
theorem GStack.lex {p : Program} {s s' : St} (h : GStack p s) (hg : s'.ctx.guards = s.ctx.guards)
    (hsc : s'.ctx.scopes = s.ctx.scopes) (hwi : s'.ctx.withs = s.ctx.withs)
    (hpe : s'.ctx.pending = s.ctx.pending) (hlv : s.ctx.level ≤ s'.ctx.level) (hl : LocExt s s')
    (hf : s'.ctx.frame = s.ctx.frame) (hc : s'.ctx.clause = s.ctx.clause) : GStack p s' :=
  h.extend (xs := []) (ws := []) (ps := []) hg hsc hwi (fun _ _ _ h => nomatch h)
    hpe (fun _ h => nomatch h) hlv hl hf hc
theorem gle_split_app : ∀ {Γ' Γ1 A : W2.Ctx}, KW.Soundness.Ctx.GLe p Γ' (Γ1 ++ A) →
    ∃ Γ1' A', Γ' = Γ1' ++ A' ∧ KW.Soundness.Ctx.GLe p Γ1' Γ1 ∧ KW.Soundness.Ctx.GLe p A' A
  | Γ', [], _, h => ⟨[], Γ', rfl, by simp [KW.Soundness.Ctx.GLe], h⟩
  | [], _ :: _, _, h => by simp [KW.Soundness.Ctx.GLe] at h
  | (x, a) :: Γ', (y, b) :: Γ1, A, h => by
    obtain ⟨hxy, hab, hr⟩ := h
    obtain ⟨Γ1', A', rfl, h1, h2⟩ := gle_split_app hr
    exact ⟨(x, a) :: Γ1', A', rfl, ⟨hxy, hab, h1⟩, h2⟩


/-- Checking an expression keeps the stack. -/
theorem GStack.ctl {p p' : Program} {s s' : St} (h : GStack p s) (hc : Ctl p' s s') : GStack p s' :=
  h.lex hc.guards hc.scopes hc.withs hc.pending (by rw [hc.level]; exact Int.le_refl _)
    ⟨hc.locals.1, hc.locals.2⟩ hc.frame hc.clause

/-- Checking an expression inside the guarded code keeps the guard's entry: the state as `Ctl`
keeps it, the W₂ context refined (`chk_gle`). -/
theorem GInst.ctl {p : Program} {C : W2.Cert} {g : GuardFrame} {s s' s0 s1 : St} {Γ Γ' Γ0 : W2.Ctx}
    {mk mk0 : List Bool} {cm0 : Int} {H : List String}
    (hg : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) (hc : Ctl p s s') (hle : KW.Soundness.Ctx.GLe p Γ' Γ) :
    GInst p C g s' Γ' mk s0 s1 Γ0 cm0 mk0 H := by
  obtain ⟨Γ1, A, mk1, rfl, hmk, hl, hm, hns, hA⟩ := hg.split
  obtain ⟨Γ1', A', rfl, h1, h2⟩ := gle_split_app hle
  refine ⟨hg.inv0, hg.ctl1, hg.winv1, hg.guards1, hg.at_.ctl hc, hc.keeps.known.trans hg.known,
    hg.start, hg.inst, hg.args, hg.names, hg.nsf, Γ1', A', mk1, rfl, hmk, ?_, ?_, ?_, h2.trans hA⟩
  · rw [h1.length, hl, hc.scopes]
  · rw [hm, h1.length]
  · intro e he
    have : e.1 ∈ Γ1.map Prod.fst := by rw [← h1.names]; exact List.mem_map_of_mem he
    obtain ⟨e', he', heq⟩ := List.mem_map.mp this
    rw [← heq]; exact hns e' he'

/-- Entering scopes inside the guarded code keeps the guard's entry, the W₂ context and mask
grown by the entries of the bindings pushed (`GuardAt.extend` on weir's side). -/
theorem GInst.extend {p : Program} {C : W2.Cert} {g : GuardFrame} {s s' s0 s1 : St} {Γ Γ0 : W2.Ctx}
    {mk mk0 : List Bool} {cm0 : Int} {H : List String}
    (hg : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H)
    {xs : List (List (String × Check.Binding))} (hsc : s'.ctx.scopes = xs ++ s.ctx.scopes)
    {ws : List Int} (hwi : s'.ctx.withs = ws ++ s.ctx.withs) (hws : ∀ t ∈ ws, g.level ≤ t)
    {ps : List Nat} (hpe : s'.ctx.pending = ps ++ s.ctx.pending)
    (hlv : s.ctx.level ≤ s'.ctx.level) (hl : LocExt s s')
    (hf : s'.ctx.frame = s.ctx.frame) (hc : s'.ctx.clause = s.ctx.clause) (hk : s'.known = s.known)
    {Γx : W2.Ctx} {mkx : List Bool} (hlen : Γx.length = (xs.flatMap List.reverse).length)
    (hmx : mkx.length = Γx.length) (hns : ∀ e ∈ Γx, e.1 ≠ "self") :
    GInst p C g s' (Γx ++ Γ) (mkx ++ mk) s0 s1 Γ0 cm0 mk0 H := by
  obtain ⟨Γ1, A, mk1, rfl, rfl, hl1, hm1, hns1, hA⟩ := hg.split
  refine ⟨hg.inv0, hg.ctl1, hg.winv1, hg.guards1,
    hg.at_.extend hsc hwi hws hpe hlv hl hf hc, hk.trans hg.known, hg.start, hg.inst, hg.args, hg.names, hg.nsf,
    Γx ++ Γ1, A, mkx ++ mk1, by rw [List.append_assoc], by rw [List.append_assoc], ?_, ?_, ?_, hA⟩
  · rw [hsc, take_sub_append hg.at_.scopes hg.at_.depth.symm, List.flatMap_append,
      List.length_append, List.length_append, hlen, hl1]
  · simp only [List.length_append, hmx, hm1]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hns e he
    · exact hns1 e he

/-- The guarded code's scopes reach below the guard's: its depth is at most theirs. -/
theorem GuardAt.depth_le {s1 s : St} {g : GuardFrame} (h : GuardAt s1 g s) :
    g.depth ≤ s.ctx.scopes.length := by
  have := congrArg List.length h.scopes
  rw [List.length_drop, ← h.depth] at this; omega

/-- The scopes above `R` regrouped (the guard's scopes within `R`), the rest of the context the
same: the state stays inside the guarded code. -/
theorem GuardAt.rescope {s1 s s' : St} {g : GuardFrame} (h : GuardAt s1 g s)
    {xs ys R : List (List (String × Check.Binding))} (hsc : s.ctx.scopes = xs ++ R)
    (hsc' : s'.ctx.scopes = ys ++ R) (hd : g.depth ≤ R.length)
    (hwi : s'.ctx.withs = s.ctx.withs) (hpe : s'.ctx.pending = s.ctx.pending)
    (hlo : s'.ctx.locals = s.ctx.locals) (hf : s'.ctx.frame = s.ctx.frame)
    (hc : s'.ctx.clause = s.ctx.clause) (hlv : s'.ctx.level = s.ctx.level) : GuardAt s1 g s' := by
  have hR : R.drop (R.length - g.depth) = s1.ctx.scopes := by
    have e := h.scopes
    rw [hsc] at e
    have e2 : (xs ++ R).length - g.depth = xs.length + (R.length - g.depth) := by
      simp only [List.length_append]; omega
    rwa [e2, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left] at e
  refine ⟨h.level, ?_, by rw [hwi]; exact h.withs, fun t ht hlt => h.withsHi t (by rw [hwi] at ht; exact ht) hlt,
    by rw [hpe]; exact h.pending,
    ⟨by rw [hlo]; exact h.locals.1, fun id l hl => by rw [hlo]; exact h.locals.2 id l hl⟩,
    hf.trans h.frame, hc.trans h.clause, h.depth, h.withsLen, h.pendLen, by rw [hlv]; exact h.levelLe,
    h.kb⟩
  rw [hsc']; exact drop_sub_append hR h.depth.symm

/-- The scopes above `R` regrouped, the bindings as many and the rest of the context the same,
keeps the guard's entry (`GuardAt.rescope`). -/
theorem GInst.rescope {p : Program} {C : W2.Cert} {g : GuardFrame} {s s' s0 s1 : St} {Γ Γ0 : W2.Ctx}
    {mk mk0 : List Bool} {cm0 : Int} {H : List String}
    (hg : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H)
    {xs ys R : List (List (String × Check.Binding))} (hsc : s.ctx.scopes = xs ++ R)
    (hsc' : s'.ctx.scopes = ys ++ R)
    (hlen : (ys.flatMap List.reverse).length = (xs.flatMap List.reverse).length)
    (hd : g.depth ≤ R.length)
    (hwi : s'.ctx.withs = s.ctx.withs) (hpe : s'.ctx.pending = s.ctx.pending)
    (hlo : s'.ctx.locals = s.ctx.locals) (hf : s'.ctx.frame = s.ctx.frame)
    (hc : s'.ctx.clause = s.ctx.clause) (hlv : s'.ctx.level = s.ctx.level) (hk : s'.known = s.known) :
    GInst p C g s' Γ mk s0 s1 Γ0 cm0 mk0 H := by
  obtain ⟨Γ1, A, mk1, hΓ, hmk, hl1, hm1, hns1, hA⟩ := hg.split
  have ht : ∀ zs : List (List (String × Check.Binding)),
      (zs ++ R).take ((zs ++ R).length - g.depth) = zs ++ R.take (R.length - g.depth) :=
    fun _ => take_sub_append (r := R.drop (R.length - g.depth)) rfl (by rw [List.length_drop]; omega)
  refine ⟨hg.inv0, hg.ctl1, hg.winv1, hg.guards1,
    hg.at_.rescope hsc hsc' hd hwi hpe hlo hf hc hlv, hk.trans hg.known, hg.start, hg.inst, hg.args, hg.names, hg.nsf,
    Γ1, A, mk1, hΓ, hmk, ?_, hm1, hns1, hA⟩
  rw [hl1, hsc, hsc', ht, ht, List.flatMap_append, List.flatMap_append, List.length_append,
    List.length_append, hlen]


/-- A part's fuel bound from its parent's: `wd` unfolded, then arithmetic. -/
macro "gfuel" : tactic => `(tactic| ((try simp only [wd, wdL]) <;> omega))

/-- A part has no `on_abort` where its parent has none: the same code, or one conjunct. -/
macro "gng" : tactic => `(tactic|
  first
  | exact id
  | (intro h
     simp only [noGuard, noGuardL, Bool.and_eq_true, Bool.false_eq_true] at h ⊢ <;>
     first
     | exact h | exact h.1 | exact h.2 | exact h.1.1 | exact h.1.2 | exact h.2.1 | exact h.2.2
     | exact h.1.1.1 | exact h.1.1.2 | exact h.1.2.1 | exact h.1.2.2 | exact h.2.1.1
     | exact h.2.1.2 | exact h.2.2.1 | exact h.2.2.2))

/-- No guard in force: the stack is empty. -/
theorem GH.nil {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {mk : List Bool} {ng : Bool}
    {gf : Nat} (h : s.ctx.guards = []) : GH p C s Γ mk ng gf :=
  ⟨fun g hg => (by rw [h] at hg; cases hg), fun g hg => (by rw [h] at hg; cases hg), .inl h⟩

theorem GH.none {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {mk : List Bool} {ng : Bool}
    {gf : Nat} (h : ∀ g, g ∉ s.ctx.guards) : GH p C s Γ mk ng gf :=
  GH.nil (List.eq_nil_iff_forall_not_mem.mpr h)

/-- Checking a part keeps the stack: the state as `Ctl` keeps it, the W₂ context refined, at fuel
no tighter. -/
theorem GH.ctl {p : Program} {C : W2.Cert} {s s' : St} {Γ Γ' : W2.Ctx} {mk : List Bool}
    {ng ng' : Bool} {gf gf' : Nat} (h : GH p C s Γ mk ng gf) (hc : Ctl p s s')
    (hle : KW.Soundness.Ctx.GLe p Γ' Γ) (hf : gf ≤ gf')
    (hn : ng = true → ng' = true := by gng) :
    GH p C s' Γ' mk ng' gf' :=
  ⟨fun g hg => by
    have hg' := hc.guards ▸ hg
    obtain ⟨s0, s1, Γ0, cm0, mk0, H, hi⟩ := h.stack g hg'
    exact ⟨s0, s1, Γ0, cm0, mk0, H, hi.ctl hc hle⟩,
   fun g hg => Nat.lt_of_lt_of_le (h.fuel g (hc.guards ▸ hg)) hf,
   h.nest.imp (fun h0 => hc.guards.trans h0) hn⟩

/-- `GH.ctl` at the same W₂ context. -/
theorem GH.ctlS {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {mk : List Bool}
    {ng ng' : Bool} {gf gf' : Nat} (h : GH p C s Γ mk ng gf) (hc : Ctl p s s') (hf : gf ≤ gf')
    (hn : ng = true → ng' = true := by gng) : GH p C s' Γ mk ng' gf' :=
  h.ctl hc (KW.Soundness.Ctx.GLe.refl _) hf hn

/-- The same state and context at fuel no tighter. -/
theorem GH.mono {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {mk : List Bool}
    {ng ng' : Bool} {gf gf' : Nat} (h : GH p C s Γ mk ng gf) (hf : gf ≤ gf')
    (hn : ng = true → ng' = true := by gng) : GH p C s Γ mk ng' gf' :=
  ⟨h.stack, fun g hg => Nat.lt_of_lt_of_le (h.fuel g hg) hf, h.nest.imp id hn⟩

/-- `GSyn.nest` of a part from the stack's `nest`. -/
theorem GH.nt {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {mk : List Bool}
    {ng : Bool} {gf : Nat} (h : GH p C s Γ mk ng gf) {b : Bool}
    (hn : ng = true → b = true := by gng) : s.ctx.guards = [] ∨ b = true :=
  h.nest.imp id hn

/-- Entering scopes keeps the stack (`GInst.extend`). -/
theorem GH.extend {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {mk : List Bool}
    {ng ng' : Bool} {gf gf' : Nat} (h : GH p C s Γ mk ng gf)
    {xs : List (List (String × Check.Binding))} (hsc : s'.ctx.scopes = xs ++ s.ctx.scopes)
    {ws : List Int} (hwi : s'.ctx.withs = ws ++ s.ctx.withs)
    (hws : ∀ g ∈ s.ctx.guards, ∀ t ∈ ws, g.level ≤ t)
    {ps : List Nat} (hpe : s'.ctx.pending = ps ++ s.ctx.pending)
    (hlv : s.ctx.level ≤ s'.ctx.level) (hl : LocExt s s')
    (hfr : s'.ctx.frame = s.ctx.frame) (hc : s'.ctx.clause = s.ctx.clause) (hk : s'.known = s.known)
    (hg : s'.ctx.guards = s.ctx.guards)
    {Γx : W2.Ctx} {mkx : List Bool} (hlen : Γx.length = (xs.flatMap List.reverse).length)
    (hmx : mkx.length = Γx.length) (hns : ∀ e ∈ Γx, e.1 ≠ "self") (hf : gf ≤ gf')
    (hn : ng = true → ng' = true := by gng) :
    GH p C s' (Γx ++ Γ) (mkx ++ mk) ng' gf' :=
  ⟨fun g hg' => by
    obtain ⟨s0, s1, Γ0, cm0, mk0, H, hi⟩ := h.stack g (hg ▸ hg')
    exact ⟨s0, s1, Γ0, cm0, mk0, H,
      hi.extend hsc hwi (hws g (hg ▸ hg')) hpe hlv hl hfr hc hk hlen hmx hns⟩,
   fun g hg' => Nat.lt_of_lt_of_le (h.fuel g (hg ▸ hg')) hf,
   h.nest.imp (fun h0 => hg.trans h0) hn⟩

/-! ## A crossing record's description (`CrossAb`), carried -/

/-- A crossing record carried along a step that only joins records and adds locals, the clause
and the frame node kept. -/
theorem CrossRec.ext {p : Program} {C : W2.Cert} {g : GuardFrame} {s0 a b : St} {Γ0 A : W2.Ctx}
    {cm0 t : Int} {mk0 : List Bool} {c : String} (hab : AbExt p a b) (hl : LocExt a b)
    (hcl : b.ctx.clause = a.ctx.clause) (hfr : b.ctx.frame = a.ctx.frame)
    (h : CrossRec p C g s0 Γ0 cm0 mk0 a t c A)
    (hb : ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq a.ctx b.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    CrossRec p C g s0 Γ0 cm0 mk0 b t c A := by
  obtain ⟨F, hF, og, hog, hk⟩ := h
  obtain ⟨F', hF', k⟩ := hab t F hF
  refine ⟨F', hF', og, hog, fun hn => ?_⟩
  obtain ⟨hd, hc⟩ := hk hn
  obtain ⟨hd', h1, h2⟩ := k hd
  exact ⟨hd', (hc.abort_mono h1 h2).ext hl hcl hfr hb hh⟩

theorem CrossAb.ext {p : Program} {C : W2.Cert} {s a b : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (hab : AbExt p a b) (hl : LocExt a b) (hcl : b.ctx.clause = a.ctx.clause)
    (hfr : b.ctx.frame = a.ctx.frame) (h : CrossAb p C s Γ mk a t c L)
    (hb : ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq a.ctx b.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    CrossAb p C s Γ mk b t c L :=
  fun g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL hA hk =>
    (h g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL hA hk).ext hab hl hcl hfr hb hh

theorem CrossAb.ctl {p : Program} {C : W2.Cert} {s a b : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (hc : Ctl p a b) (h : CrossAb p C s Γ mk a t c L) :
    CrossAb p C s Γ mk b t c L :=
  h.ext hc.ab hc.locals hc.clause hc.frame (by unfold binds; rw [hc.scopes]; exact fun _ _ h => h)
    hc.hdr

/-- A crossing record carried to a state whose record at `t` is the same. -/
theorem CrossAb.ext_eq {p : Program} {C : W2.Cert} {s a b : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (hlk : b.aborted.lookup t = a.aborted.lookup t) (hl : LocExt a b)
    (hcl : b.ctx.clause = a.ctx.clause) (hfr : b.ctx.frame = a.ctx.frame)
    (h : CrossAb p C s Γ mk a t c L)
    (hb : ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq a.ctx b.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    CrossAb p C s Γ mk b t c L :=
  fun g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL hA hko => by
    obtain ⟨F, hF, og, hog, hk⟩ := h g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL hA hko
    refine ⟨F, by rw [hlk]; exact hF, og, hog, fun hn => ?_⟩
    obtain ⟨hd, hc⟩ := hk hn
    exact ⟨hd, hc.ext hl hcl hfr hb hh⟩

/-- A crossing record described from a later point of the same guarded code: every entry of the
guard at the start gives one there (`GInst.ctl`, `GInst.extend`), the guards the same. -/
theorem CrossAb.back {p : Program} {C : W2.Cert} {s s2 s' : St} {Γ Γ2 L : W2.Ctx}
    {mk mk2 : List Bool} {t : Int} {c : String} (hg : s2.ctx.guards = s.ctx.guards)
    (hT : ∀ g ∈ s.ctx.guards, ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
      GInst p C g s2 Γ2 mk2 s0 s1 Γ0 cm0 mk0 H)
    (h : CrossAb p C s2 Γ2 mk2 s' t c L) : CrossAb p C s Γ mk s' t c L :=
  fun g hgm hlt s0 s1 Γ0 cm0 mk0 H hi =>
    h g (hg ▸ hgm) hlt s0 s1 Γ0 cm0 mk0 H (hT g hgm s0 s1 Γ0 cm0 mk0 H hi)

/-- `CrossAb.back` across a checked part (`GInst.ctl`). -/
theorem CrossAb.back_ctl {p : Program} {C : W2.Cert} {s s2 s' : St} {Γ Γ2 L : W2.Ctx}
    {mk : List Bool} {t : Int} {c : String} (hc : Ctl p s s2) (hle : KW.Soundness.Ctx.GLe p Γ2 Γ)
    (h : CrossAb p C s2 Γ2 mk s' t c L) : CrossAb p C s Γ mk s' t c L :=
  h.back hc.guards fun _ _ _ _ _ _ _ _ hi => hi.ctl hc hle

/-- The same abort from a context with more entries on top (a scope's binders dropped from it on
the way out: `Arr.tail`, a `drop`). -/
theorem CrossAb.top {p : Program} {C : W2.Cert} {s s' : St} {Γ L L' : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (hL : ∀ Γ1 A, L' = Γ1 ++ A → ∃ Γ1', L = Γ1' ++ A)
    (h : CrossAb p C s Γ mk s' t c L) : CrossAb p C s Γ mk s' t c L' :=
  fun g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL' hA hk =>
    let ⟨Γ1', e⟩ := hL Γ1 A hL'
    h g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1' A e hA hk

theorem CrossAb.tail {L : W2.Ctx} : ∀ Γ1 A, L.tail = Γ1 ++ A → ∃ Γ1', L = Γ1' ++ A := by
  intro Γ1 A h
  cases L with
  | nil =>
    have h' : Γ1 ++ A = [] := h.symm
    rw [List.append_eq_nil_iff] at h'
    exact ⟨[], by rw [h'.2]; rfl⟩
  | cons x L => exact ⟨x :: Γ1, by simp at h; simp [h]⟩

theorem CrossAb.drop {L : W2.Ctx} (k : Nat) : ∀ Γ1 A, L.drop k = Γ1 ++ A → ∃ Γ1', L = Γ1' ++ A :=
  fun Γ1 A h => ⟨L.take k ++ Γ1, by rw [List.append_assoc, ← h, List.take_append_drop]⟩

/-- No guard in force: nothing crosses. -/
theorem CrossAb.nil {p : Program} {C : W2.Cert} {s s' : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (h : s.ctx.guards = []) : CrossAb p C s Γ mk s' t c L :=
  fun g hg => by rw [h] at hg; cases hg

/-- `CrossOk` described from a later point of the same guarded code (as `CrossAb.back`). -/
theorem CrossOk.back {p : Program} {C : W2.Cert} {s s2 : St} {Γ Γ2 L : W2.Ctx}
    {mk mk2 : List Bool} {t : Int} {c : String} (hg : s2.ctx.guards = s.ctx.guards)
    (hT : ∀ g ∈ s.ctx.guards, ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
      GInst p C g s2 Γ2 mk2 s0 s1 Γ0 cm0 mk0 H)
    (h : CrossOk p C s2 Γ2 mk2 t c L) : CrossOk p C s Γ mk t c L :=
  fun g hgm hlt s0 s1 Γ0 cm0 mk0 H hi =>
    h g (hg ▸ hgm) hlt s0 s1 Γ0 cm0 mk0 H (hT g hgm s0 s1 Γ0 cm0 mk0 H hi)

/-- `CrossOk.back` across a checked part (as `CrossAb.back_ctl`). -/
theorem CrossOk.back_ctl {p : Program} {C : W2.Cert} {s s2 : St} {Γ Γ2 L : W2.Ctx}
    {mk : List Bool} {t : Int} {c : String} (hc : Ctl p s s2) (hle : KW.Soundness.Ctx.GLe p Γ2 Γ)
    (h : CrossOk p C s2 Γ2 mk t c L) : CrossOk p C s Γ mk t c L :=
  h.back hc.guards fun _ _ _ _ _ _ _ _ hi => hi.ctl hc hle

/-- The same abort from a context with more entries on top (as `CrossAb.top`). -/
theorem CrossOk.top {p : Program} {C : W2.Cert} {s : St} {Γ L L' : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (hL : ∀ Γ1 A, L' = Γ1 ++ A → ∃ Γ1', L = Γ1' ++ A)
    (h : CrossOk p C s Γ mk t c L) : CrossOk p C s Γ mk t c L' :=
  fun g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1 A hL' hA hk =>
    let ⟨Γ1', e⟩ := hL Γ1 A hL'
    h g hg hlt s0 s1 Γ0 cm0 mk0 H hi Γ1' A e hA hk

/-- No guard in force: nothing crosses. -/
theorem CrossOk.nil {p : Program} {C : W2.Cert} {s : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (h : s.ctx.guards = []) : CrossOk p C s Γ mk t c L :=
  fun g hg => by rw [h] at hg; cases hg

/-- No guard in force above `t`: nothing crosses. -/
theorem CrossOk.le {p : Program} {C : W2.Cert} {s : St} {Γ L : W2.Ctx} {mk : List Bool}
    {t : Int} {c : String} (h : GuardsLe s t) : CrossOk p C s Γ mk t c L :=
  fun g hg hlt => absurd (h g hg) (Int.not_le.mpr hlt)

/-- `GuardsLe` read at a state with the same guards. -/
theorem GuardsLe.of {s s' : St} {t : Int} (hg : s'.ctx.guards = s.ctx.guards) (h : GuardsLe s t) :
    GuardsLe s' t := fun g hgm => h g (hg ▸ hgm)

end

/-! ## The locals an unmasked W₂ entry owns that must be destroyed (`mdOwnIds`, decision 817) -/

theorem mdOwnIds_other {p : Program} {bs : List (String × Binding)} {x : String} {Γ : W2.Ctx}
    {m : Bool} {mk : List Bool} : mdOwnIds p bs ((x, .other) :: Γ) (m :: mk) = mdOwnIds p bs Γ mk := by
  simp only [mdOwnIds]

theorem mdOwnIds_selfS {p : Program} {bs : List (String × Binding)} {x hn : String}
    {own : Option (List (String × Bool))} {Γ : W2.Ctx} {m : Bool} {mk : List Bool} :
    mdOwnIds p bs ((x, .selfS hn own) :: Γ) (m :: mk) = mdOwnIds p bs Γ mk := by
  simp only [mdOwnIds]

theorem mdOwnIds_cons_ne {p : Program} {bs : List (String × Binding)} {x : String} {e : W2.Entry}
    {Γ : W2.Ctx} {m : Bool} {mk : List Bool} (he : e ≠ .other)
    (hs : ∀ hn o, e ≠ .selfS hn o := by intro _ _ h; cases h) :
    mdOwnIds p bs ((x, e) :: Γ) (m :: mk) =
      match bs with | [] => [] | b :: bs => mdHere p b e m ++ mdOwnIds p bs Γ mk := by
  cases e <;> first | exact absurd rfl he | exact absurd rfl (hs _ _) | rfl

/-- An entry on top (a binder dropped on the way out) keeps the rest's `mdOwnIds`. -/
theorem mdOwnIds_tail {p : Program} {b : String × Binding} {bs : List (String × Binding)}
    {x : String} {e : W2.Entry} {Γ : W2.Ctx} {m : Bool} {mk : List Bool} (he : e ≠ .other)
    {id : Nat} (h : id ∈ mdOwnIds p bs Γ mk)
    (hs : ∀ hn o, e ≠ .selfS hn o := by intro _ _ h; cases h) :
    id ∈ mdOwnIds p (b :: bs) ((x, e) :: Γ) (m :: mk) := by
  rw [mdOwnIds_cons_ne he hs]; exact List.mem_append_right _ h

theorem call_corr_find_cap {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {ci : CapInfo}
    (h : Corr p s f G cm bs Γ mk) (hx : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.cap ci)) :
    ∃ sg, capSig (Γ.find x) = some sg ∧ SigRel p sg ci.sig := by
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => simp at hb
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [hy] at hb
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simpa [W2.Ctx.find, hy] using ih hb
  | @cap _ _ y ci' _ _ _ _ _ _ hok _ ih =>
    by_cases hy : (y == x) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq, Binding.cap.injEq] at hb
      subst hb; exact ⟨_, by simp [W2.Ctx.find, hy, capSig], hok⟩
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simpa [W2.Ctx.find, hy] using ih hb
  | @inst _ _ y ci' _ _ _ _ _ _ hok _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq, Binding.cap.injEq] at hb
      subst hb; exact ⟨_, by simp [W2.Ctx.find, hy, capSig], hok⟩
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      simpa [W2.Ctx.find, hy] using ih hb
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    have : ("self" == x) = false := by simp; exact fun h => hx h.symm
    simpa [W2.Ctx.find, this] using ih hb

theorem mdOwnIds_locIds {p : Program} : ∀ {Γ : W2.Ctx} {bs : List (String × Check.Binding)}
    {mk : List Bool} {id : Nat}, id ∈ mdOwnIds p bs Γ mk → id ∈ locIds bs
  | [], _, _, _, h => by simp [mdOwnIds] at h
  | _ :: _, _, [], _, h => by simp [mdOwnIds] at h
  | (x, e) :: Γ, bs, m :: mk, id, h => by
    by_cases he : e = .other
    · subst he; rw [mdOwnIds_other] at h; exact mdOwnIds_locIds h
    · by_cases hs : ∃ hn o, e = .selfS hn o
      · obtain ⟨hn, o, rfl⟩ := hs; rw [mdOwnIds_selfS] at h; exact mdOwnIds_locIds h
      rw [mdOwnIds_cons_ne he (fun hn o e => hs ⟨hn, o, e⟩)] at h
      cases bs with
      | nil => cases h
      | cons b bs =>
        obtain ⟨y, bb⟩ := b
        have ht : id ∈ locIds bs → id ∈ locIds ((y, bb) :: bs) := fun h' => by
          cases bb with
          | loc j => exact List.mem_cons_of_mem _ h'
          | cap _ => simpa [locIds] using h'
        rcases List.mem_append.mp h with h | h
        · cases bb with
          | cap _ => simp [mdHere] at h
          | loc j =>
            cases e with
            | loc T o =>
              simp only [mdHere] at h
              split at h
              · simp only [List.mem_singleton] at h; subst h; simp [locIds]
              · cases h
            | _ => simp [mdHere] at h
        · exact ht (mdOwnIds_locIds h)

/-- An unmasked W₂ entry owning a value that must be destroyed is owned on the flow `Corr`
reads. -/
theorem corr_mdOwn {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) {id : Nat} (hid : id ∈ mdOwnIds p bs Γ mk) :
    f.get id = true ∧ ∃ T, LocOK s id T ∧ W2.md p T = true := by
  revert hid
  unfold Corr at h
  generalize nuOf bs Γ = ν at h
  induction h with
  | nil => intro hid; simp [mdOwnIds] at hid
  | @loc _ _ j t o _ _ _ hl _ ho _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    rcases List.mem_append.mp hid with hid | hid
    · simp only [mdHere] at hid
      by_cases h1 : o = true
      · by_cases h2 : W2.md p t = true
        · simp [h1, h2] at hid; subst hid; exact ⟨ho.2 h2 h1, t, hl, h2⟩
        · simp [h2] at hid
      · simp [h1] at hid
    · exact ih hid
  | masked _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append] at hid
    exact ih hid
  | held _ _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih hid
  | cap _ _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih hid
  | inst _ _ _ _ _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih hid
  | self _ _ _ ih => intro hid; rw [mdOwnIds_other] at hid; exact ih hid
  | selfS _ _ _ _ ih => intro hid; rw [mdOwnIds_selfS] at hid; exact ih hid
  | ref _ _ _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih hid

theorem Entry.GLe.other_iff {a b : W2.Entry} (h : KW.Soundness.Entry.GLe p a b) :
    a = .other ↔ b = .other := by
  cases a <;> cases b <;> simp_all [KW.Soundness.Entry.GLe]

theorem Entry.GLe.selfS_iff {a b : W2.Entry} (h : KW.Soundness.Entry.GLe p a b) :
    (∃ hn o, a = .selfS hn o) ↔ ∃ hn o, b = .selfS hn o := by
  cases a <;> cases b <;> simp_all [KW.Soundness.Entry.GLe]

theorem mdHere_gle {p : Program} {b : String × Binding} {e e' : W2.Entry} {m : Bool} {id : Nat}
    (h : KW.Soundness.Entry.GLe p e e') (hid : id ∈ mdHere p b e m) : id ∈ mdHere p b e' m := by
  obtain ⟨x, bb⟩ := b
  cases bb with
  | cap _ => simp [mdHere] at hid
  | loc j =>
    cases e with
    | loc T o =>
      cases e' with
      | loc T' o' =>
        obtain ⟨rfl, ho⟩ := h
        simp only [mdHere] at hid ⊢
        split at hid
        · rename_i hc
          rw [ite_eq_left ⟨ho hc.2.2 hc.1, hc.2⟩]; exact hid
        · cases hid
      | _ => exact absurd h _root_.id
    | _ => simp [mdHere] at hid

/-- A refined context owns no more: its `mdOwnIds` are among the coarser one's. -/
theorem mdOwn_gle {p : Program} : ∀ {Δ Γ : W2.Ctx} {bs : List (String × Binding)}
    {mk : List Bool} {id : Nat}, KW.Soundness.Ctx.GLe p Δ Γ → id ∈ mdOwnIds p bs Δ mk →
    id ∈ mdOwnIds p bs Γ mk
  | [], [], _, _, _, _, h => h
  | (_, _) :: _, (_, _) :: _, _, [], _, _, h => by simp [mdOwnIds] at h
  | (x, a) :: Δ, (y, b) :: Γ, bs, m :: mk, id, hg, h => by
    obtain ⟨rfl, hab, hle⟩ := hg
    by_cases ha : a = .other
    · have hb : b = .other := (Entry.GLe.other_iff hab).1 ha
      subst ha hb
      rw [mdOwnIds_other] at h ⊢
      exact mdOwn_gle hle h
    · by_cases hs : ∃ hn o, a = .selfS hn o
      · obtain ⟨hn, o, rfl⟩ := hs
        obtain ⟨hn', o', rfl⟩ := (Entry.GLe.selfS_iff hab).1 ⟨hn, o, rfl⟩
        rw [mdOwnIds_selfS] at h ⊢
        exact mdOwn_gle hle h
      have hs' : ¬∃ hn o, b = .selfS hn o := fun e => hs ((Entry.GLe.selfS_iff hab).2 e)
      have hb : b ≠ .other := fun e => ha ((Entry.GLe.other_iff hab).2 e)
      rw [mdOwnIds_cons_ne ha (fun hn o e => hs ⟨hn, o, e⟩)] at h
      rw [mdOwnIds_cons_ne hb (fun hn o e => hs' ⟨hn, o, e⟩)]
      cases bs with
      | nil => exact h
      | cons b0 bs =>
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (mdHere_gle hab h)
        · exact List.mem_append_right _ (mdOwn_gle hle h)
  | [], _ :: _, _, _, _, hg, _ => by simp [KW.Soundness.Ctx.GLe] at hg
  | _ :: _, [], _, _, _, hg, _ => by simp [KW.Soundness.Ctx.GLe] at hg

theorem locIds_of_mem {id : Nat} {x : String} : ∀ {bs : List (String × Check.Binding)},
    (x, Check.Binding.loc id) ∈ bs → id ∈ locIds bs
  | [], h => nomatch h
  | (y, b) :: bs, h => by
    rcases List.mem_cons.mp h with e | h'
    · cases e; simp [locIds]
    · cases b with
      | loc j => exact List.mem_cons_of_mem _ (locIds_of_mem h')
      | cap _ => simp only [locIds]; exact locIds_of_mem h'

/-- `takeFooted` with no footed operand marked: `false`, the state as it was. -/
theorem run_takeFooted {s : St} (hf : s.ctx.footed = false) :
    Check.takeFooted.run s = (false, s) := by
  simp [Check.takeFooted, Check.getCtx, hf, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure]

/-- `noteHanded` with no footprint in force does nothing. -/
theorem run_noteHanded {s : St} (hf : s.ctx.foots = []) (a t os f) :
    (Check.noteHanded a t os f).run s = ((), s) := by
  simp [Check.noteHanded, Check.getCtx, Check.prog, hf, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure]

theorem qs_takeFooted {s : St} {P : Bool → St → Prop} (hf : s.ctx.footed = false) (h : P false s) :
    QS Check.takeFooted s P := fun _ => by rw [run_takeFooted hf]; exact h

theorem qs_noteHanded {s : St} {P : Unit → St → Prop} (hf : s.ctx.foots = []) {a t os f}
    (h : P () s) : QS (Check.noteHanded a t os f) s P := fun _ => by rw [run_noteHanded hf]; exact h

/-- A variable read's tail (decision 2460): with no `&mut` in force it takes no footed mark. Both
branches end in the copy's reborrow (`copyReborrow`), which reads the mark. -/
theorem qs_footTail {s : St} {g k : Bool → Check.M Check.Info} {P : Check.Info → St → Prop}
    {p : Program} (hm : MutFree p s.ctx) (hfg : ∀ d, Fr (g d)) (hfk : ∀ d, Fr (k d))
    (hg : QS (g false) s P) :
    QS (Check.takeFooted >>= fun d => if (!d) = true then g d else k d) s P := by
  refine qs_bind fr_takeFooted (fun d => fr_ite (hfg d) (hfk d)) (qs_takeFooted hm.footed fun _ => ?_)
  simpa only [Bool.not_false, ite_true] using hg

/-- `noteHanded` with no footprint in force, then a value. -/
theorem qs_noteHanded_pure {s : St} {i : Check.Info} {P : Check.Info → St → Prop}
    {p : Program} (hm : MutFree p s.ctx) {a t os f} (h : P i s) :
    QS (Check.noteHanded a t os f >>= fun _ => pure i) s P :=
  qs_bind (fr_noteHanded _ _ _ _) (fun _ => fr_pure _) (qs_noteHanded hm.foots fun _ => qs_pure h)

/-- A W₄ type is no `&mut` (decision 2460). -/
theorem of_ne_refMut {t : Ty} (h : W4.tyW4 t = true) {u : CTy} : CTy.of t ≠ .refMut u := by
  cases t <;> simp_all [CTy.of, W4.tyW4, W2.tyW2]

/-- The `.loc` (and `.variant _ none`) origins of the borrows `CorrN` relates are levels `ν` maps. -/
theorem corrN_refLoc {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) :
    ∀ y r, (y, W2.Entry.ref r) ∈ Γ → ∀ k, LvIn k r.os → ∃ j, ν k = some j := by
  induction h with
  | nil => intro y r h; cases h
  | ref _ _ _ hφ _ ih =>
    intro y r hm k hk
    rcases List.mem_cons.mp hm with he | hm
    · cases he; obtain ⟨j, hj, -⟩ := hφ.2.2.1 k hk; exact ⟨j, hj⟩
    · exact ih y r hm k hk
  | loc _ _ _ _ _ _ ih | masked _ _ _ ih | held _ _ _ _ ih | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    intro y r hm k hk
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact ih y r hm k hk

/-- A later context `Shrinks` from `Γ0`: an origin of one of its borrows is dead or one of
`Γ0`'s borrows'. -/
theorem ctxShr_ref : ∀ {Γ0 Γ : W2.Ctx}, CtxShr Γ0 Γ → ∀ y r, (y, W2.Entry.ref r) ∈ Γ →
    ∀ o ∈ r.os, o = .stale ∨ ∃ y' r0, (y', W2.Entry.ref r0) ∈ Γ0 ∧ o ∈ r0.os
  | [], [], _ => fun _ _ h => by cases h
  | (x, a) :: _, (_, b) :: _, ⟨_, hs, hr⟩ => fun y r hm o ho => by
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      rcases hs r rfl o ho with h | ⟨r0, rfl, h0⟩
      · exact .inl h
      · exact .inr ⟨x, r0, List.mem_cons_self, h0⟩
    · rcases ctxShr_ref hr y r hm o ho with h | ⟨y', r0, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨y', r0, List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- `VarOut` where no level a use entering `E` may enter is one the relation of `Γ0` maps to a
weir local: the variants in `Γ`'s borrows (shrunk from `Γ0`'s) and in `hs` are all such levels. -/
theorem varOut_of_nu {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ0 Γ : W2.Ctx} {mk : List Bool} {hs : List W2.Node}
    {E : List Nat} (h : Corr p s f G cm bs Γ0 mk) (hsh : CtxShr Γ0 Γ)
    (hh : ∀ n, LvIn n hs → ∃ j, nuOf bs Γ0 n = some j)
    (hE : ∀ m j, nuOf bs Γ0 m = some j → Γ.mayEnter E m = false) : VarOut Γ E hs := by
  intro m hm
  refine ⟨fun hv => ?_, fun y r hy hv => ?_⟩
  · obtain ⟨j, hj⟩ := hh m (.inr hv)
    rw [hE m j hj] at hm; cases hm
  · rcases ctxShr_ref hsh y r hy _ hv with h0 | ⟨y', r0, h1, h2⟩
    · cases h0
    · obtain ⟨j, hj⟩ := corrN_refLoc h y' r0 h1 m (.inr h2)
      rw [hE m j hj] at hm; cases hm

private theorem noCap_cons {bs : List (String × Binding)} {b : String × Binding} {y : String}
    {e : W2.Entry} {Γ : W2.Ctx} {l j : Nat} (hy : y ≠ "self")
    (htop : nuOf (b :: bs) ((y, e) :: Γ) Γ.length = some j → (∀ sg, e ≠ .cap sg) ∧ ∀ i, e ≠ .inst i)
    (ih : ∀ l j, nuOf bs Γ l = some j → (∀ sg, Γ.ent l ≠ some (.cap sg)) ∧ ∀ i, Γ.ent l ≠ some (.inst i))
    (hj : nuOf (b :: bs) ((y, e) :: Γ) l = some j) :
    (∀ sg, W2.Ctx.ent ((y, e) :: Γ) l ≠ some (.cap sg)) ∧ ∀ i, W2.Ctx.ent ((y, e) :: Γ) l ≠ some (.inst i) := by
  rcases Nat.lt_or_ge l Γ.length with hlt | hge
  · rw [nuOf_cons_lt hy hlt] at hj; rw [ent_cons_lt hlt]; exact ih l j hj
  · have := nuOf_lt hj; simp only [List.length_cons] at this
    obtain rfl : l = Γ.length := by omega
    rw [ent_cons_top]
    obtain ⟨h1, h2⟩ := htop hj
    exact ⟨fun sg e' => h1 sg (Option.some.inj e'), fun i e' => h2 i (Option.some.inj e')⟩

/-- A level the alignment maps to a weir local holds no capability or instance. -/
theorem CorrN.nuOf_noCap {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : (∀ b ∈ bs, b.1 ≠ "self") → ∀ l j, nuOf bs Γ l = some j →
      (∀ sg, Γ.ent l ≠ some (.cap sg)) ∧ ∀ i, Γ.ent l ≠ some (.inst i) := by
  induction h with
  | nil => intro _ l j hj; simp [nuOf] at hj
  | @loc _ y _ _ _ bs' Γ' _ _ _ _ _ _ _ ih | @masked _ y _ _ bs' Γ' _ _ _ _ ih
  | @held _ y _ _ bs' Γ' _ _ _ _ _ ih | @ref _ y _ _ _ bs' Γ' _ _ _ _ _ _ ih =>
    intro hns l j hj
    exact noCap_cons (hns _ List.mem_cons_self) (fun _ => ⟨nofun, nofun⟩)
      (ih fun b hb => hns b (List.mem_cons_of_mem _ hb)) hj
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    intro hns l j hj
    have hy := hns _ List.mem_cons_self
    exact noCap_cons hy (fun hj => by simp [nuOf, hy] at hj)
      (ih fun b hb => hns b (List.mem_cons_of_mem _ hb)) hj
  | @self _ _ bs' Γ' _ _ _ _ ih | @selfS _ _ _ _ bs' Γ' _ _ _ _ _ ih =>
    intro hns l j hj
    rcases Nat.lt_or_ge l Γ'.length with hlt | hge
    · rw [nuOf_self_lt hlt] at hj; rw [ent_cons_lt hlt]; exact ih hns l j hj
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : l = Γ'.length := by omega
      simp [nuOf] at hj

private theorem reach_cons {bs : List (String × Binding)} {b : String × Binding} {y : String}
    {e : W2.Entry} {Γ : W2.Ctx} {l m : Nat} {i : W2.InstE} (hy : y ≠ "self")
    (hbnd : KW.Soundness.Ctx.InstBnd Γ)
    (htop : e = .inst i → ∀ m ∈ i.reach.getD [], m < Γ.length ∧ nuOf bs Γ m = none)
    (ih : ∀ l i, Γ.ent l = some (.inst i) → ∀ m ∈ i.reach.getD [], nuOf bs Γ m = none)
    (he : W2.Ctx.ent ((y, e) :: Γ) l = some (.inst i)) (hm : m ∈ i.reach.getD []) :
    nuOf (b :: bs) ((y, e) :: Γ) m = none := by
  rcases Nat.lt_or_ge l Γ.length with hlt | hge
  · rw [ent_cons_lt hlt] at he
    have := hbnd l i he m hm
    rw [nuOf_cons_lt hy (by omega)]; exact ih l i he m hm
  · have := ent_lt he; simp only [List.length_cons] at this
    obtain rfl : l = Γ.length := by omega
    rw [ent_cons_top] at he
    obtain ⟨h1, h2⟩ := htop (Option.some.inj he) m hm
    rw [nuOf_cons_lt hy h1]; exact h2

/-- What an instance of the relation's context reaches is no level of a weir local
(`CorrN.inst`). -/
theorem CorrN.reach_noLoc {p : Program} {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) : (∀ b ∈ bs, b.1 ≠ "self") →
      ∀ l i, Γ.ent l = some (.inst i) → ∀ m ∈ i.reach.getD [], nuOf bs Γ m = none := by
  induction h with
  | nil => intro _ l i he; simp [W2.Ctx.ent] at he
  | @loc _ y _ _ _ bs' Γ' _ _ _ _ _ _ hr ih | @masked _ y _ _ bs' Γ' _ _ _ hr ih
  | @held _ y _ _ bs' Γ' _ _ _ _ hr ih | @ref _ y _ _ _ bs' Γ' _ _ _ _ _ hr ih
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ hr ih =>
    intro hns l i he m hm
    exact reach_cons (hns _ List.mem_cons_self) hr.instBnd (fun h => nomatch h)
      (ih fun b hb => hns b (List.mem_cons_of_mem _ hb)) he hm
  | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ h5 _ hr ih =>
    intro hns l i he m hm
    exact reach_cons (hns _ List.mem_cons_self) hr.instBnd (fun e => by cases e; exact h5)
      (ih fun b hb => hns b (List.mem_cons_of_mem _ hb)) he hm
  | @self _ _ bs' Γ' _ _ _ hr ih | @selfS _ _ _ _ bs' Γ' _ _ _ _ hr ih =>
    intro hns l i he m hm
    rcases Nat.lt_or_ge l Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at he
      have := hr.instBnd l i he m hm
      rw [nuOf_self_lt (by omega)]; exact ih hns l i he m hm
    · have := ent_lt he; simp only [List.length_cons] at this
      obtain rfl : l = Γ'.length := by omega
      rw [ent_cons_top] at he; cases he

private theorem gle_inst_back {p : Program} {Γ Γ0 : W2.Ctx} (hgle : KW.Soundness.Ctx.GLe p Γ Γ0)
    {n : Nat} {i : W2.InstE} (he : Γ.ent n = some (.inst i)) : Γ0.ent n = some (.inst i) := by
  obtain ⟨b, hb, hab⟩ := ((KW.Soundness.Ctx.GLe.toPw hgle).ent).1 _ he
  cases b <;> simp only [KW.Soundness.Entry.GLe] at hab
  subst hab; exact hb

/-- What a use entering capabilities `caps` (each finds a capability or an instance in `Γ0`)
enters is no level the relation of `Γ0` maps to a weir local: a capability's or an instance's,
or what an instance reaches (`CorrN.inst`); `Γ` follows `Γ0` (`GLe`). -/
theorem entered_noLoc {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ0 Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ0 mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hgle : KW.Soundness.Ctx.GLe p Γ Γ0) (caps : List String)
    (hcaps : ∀ c ∈ caps, ∃ sg, capSig (Γ0.find c) = some sg) :
    ∀ m ∈ Γ.entered (caps.filterMap Γ.lvl), nuOf bs Γ0 m = none := by
  intro m hmem
  cases hj : nuOf bs Γ0 m with
  | none => rfl
  | some j =>
    exfalso
    have L1 := CorrN.nuOf_noCap h hns
    have hlv : ∀ c, Γ.lvl c = Γ0.lvl c :=
      KW.Soundness.Ctx.lvl_of_names (KW.Soundness.Ctx.GLe.names hgle)
    unfold W2.Ctx.entered at hmem
    rcases List.mem_append.mp hmem with hm | hm
    · obtain ⟨c, hc, hl⟩ := List.mem_filterMap.mp hm
      obtain ⟨sg, hsg⟩ := hcaps c hc
      rw [hlv] at hl
      cases hf : Γ0.find c with
      | none => rw [hf] at hsg; cases hsg
      | some e =>
        have he := KW.Soundness.Ctx.ent_of_find_lvl hf hl
        rw [hf] at hsg
        cases e with
        | cap sg' => exact (L1 m j hj).1 sg' he
        | inst i => exact (L1 m j hj).2 i he
        | _ => cases hsg
    · obtain ⟨l, -, hm⟩ := List.mem_flatMap.mp hm
      split at hm
      · rename_i i hei
        rw [CorrN.reach_noLoc h hns l i (gle_inst_back hgle hei) m hm] at hj; cases hj
      · cases hm

/-- A use entering capabilities `caps` (each finds a capability or an instance in `Γ0`) meets no
variant node of a level it may enter (`VarOut`, S2): the variants in `Γ`'s borrows and in `hs` are
of levels the relation of `Γ0`, which `Γ` follows (`GLe`) shrinking its borrows, maps to weir
locals, and what the use may enter is none (`entered_noLoc`). -/
theorem varOut_of_corr {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ0 Γ : W2.Ctx} {mk : List Bool} {hs : List W2.Node}
    (h : Corr p s f G cm bs Γ0 mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") (hsh : CtxShr Γ0 Γ)
    (hgle : KW.Soundness.Ctx.GLe p Γ Γ0)
    (hh : ∀ n, LvIn n hs → ∃ j, nuOf bs Γ0 n = some j) (caps : List String)
    (hcaps : ∀ c ∈ caps, ∃ sg, capSig (Γ0.find c) = some sg) :
    VarOut Γ (Γ.entered (caps.filterMap Γ.lvl)) hs :=
  varOut_of_nu h hsh hh fun m j hj => by
    have hnotC : (Γ.entered (caps.filterMap Γ.lvl)).contains m = false := by
      cases hc : (Γ.entered (caps.filterMap Γ.lvl)).contains m with
      | false => rfl
      | true =>
        rw [entered_noLoc h hns hgle caps hcaps m (List.contains_iff_mem.mp hc)] at hj; cases hj
    have hnotP : Γ.param m = false := by
      unfold W2.Ctx.param
      split
      · rename_i i hei
        exact absurd (gle_inst_back hgle hei) ((CorrN.nuOf_noCap h hns m j hj).2 i)
      · rfl
    simp only [W2.Ctx.mayEnter, hnotC, hnotP, Bool.false_and, Bool.or_false]

/-- With no `&mut` parameter in force (`MutFree`), `referentEnd` judges no referent: it returns
none and changes nothing (decision 3664). -/
theorem qs_referentEnd_nil {st : Flow} {ns es : List Nat} {l : Nat} {s : St}
    {P : List (Nat × Nat) → St → Prop} (h : P [] s) :
    QS (Check.referentEnd [] st ns es l) s P := by
  unfold Check.referentEnd
  qs_bindc; apply qs_getCtx; intro _ _
  split
  · exact qs_pure h
  · simp only [List.forIn_nil, pure_bind]
    exact qs_pure h

/-- A refinement of a context keeps `SelfTgt` of what a name finds (`.selfS _ none` stays one:
`SelfGLe`). -/
theorem selfTgt_gle {p : Program} : ∀ {Δ Γ : W2.Ctx} {x : String}, Soundness.Ctx.GLe p Δ Γ →
    SelfTgt (W2.Ctx.find Γ x) → SelfTgt (W2.Ctx.find Δ x)
  | [], [], _, _, h => h
  | (y, a) :: Δ, (z, b) :: Γ, x, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases b with
      | selfS g ob =>
        cases ob with
        | some _ => simp [SelfTgt] at h
        | none =>
          cases a with
          | selfS hn' oa =>
            obtain ⟨-, hm, -⟩ := hab
            cases oa with
            | none => rename_i hyx; simp [SelfTgt, beq_iff_eq.mp hyx]
            | some _ => simp at hm
          | _ => simp [Soundness.Entry.GLe] at hab
      | other => cases a <;> simp_all [Soundness.Entry.GLe, SelfTgt]
      | _ => simp [SelfTgt] at h
    · simp_all [selfTgt_gle hr h]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id

/-- With no must-destroy field, `finally` owes no field (`selfOwes`). -/
theorem selfOwes_false {p : Program} (hmd : NoMdFields p) (hn : String) (fs : List (String × Bool)) :
    W2.selfOwes p hn fs = false := by
  unfold W2.selfOwes findHandler
  cases e : p.handlers.find? (·.name == hn) with
  | none => rfl
  | some hd =>
    simp only [Option.map_some, Option.getD_some, List.any_eq_false]
    intro q hq
    simp [hmd hd (List.mem_of_find?_eq_some e) q hq]

end KW.Refine
