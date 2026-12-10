/-
The state handler-local code (a clause or `finally`) starts from: `enterHandlerLocal`'s spec.
-/
module

public import KW.Refine.Units
public import KW.Refine.SimWithBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy Summary)

/-- A handler-local capability binding: the instance's name, at its signature, level, uid and
escapes. -/
def HLRel (q : String × CapInfo) (b : String × Binding) : Prop :=
  b.1 = q.1 ∧ ∃ ci, b.2 = .cap ci ∧ ci.sig = q.2.sig ∧ ci.level = q.2.level ∧ ci.uid = q.2.uid ∧
    ci.escapes = q.2.escapes

/-- W₂'s signatures for Δ_inst, each narrower than the capability weir binds (a handler pair's
signatures under its handler's bounds, decision 334). -/
def SigsRel (p : Program) (sigs : List W2.Sig) (inst : List CapInfo) : Prop :=
  sigs.length = inst.length ∧ ∀ (j : Nat) (sg : W2.Sig) (ci : CapInfo), sigs[j]? = some sg →
    inst[j]? = some ci → SigRel p sg ci.sig

theorem fin_f2_snoc {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {a : α} {b : β}, UnitF2 R as bs → R a b →
      UnitF2 R (as ++ [a]) (bs ++ [b])
  | _, _, _, _, .nil, h => .cons h .nil
  | _, _, _, _, .cons h1 h2, h => .cons h1 (fin_f2_snoc h2 h)

theorem fin_grow_ctx (s : St) (c : Check.Ctx) (hl : c.level = s.ctx.level) (hw : c.withs = s.ctx.withs)
    (hg : c.guards = s.ctx.guards) (hp : c.pending = s.ctx.pending) (hc : c.clause = s.ctx.clause)
    (hloc : c.locals = s.ctx.locals) (hfr : c.frame = s.ctx.frame)
    (how : c.ownWrites = s.ctx.ownWrites := by rfl)
    (hmf : ∀ p, MutFree p s.ctx → MutFree p c := by exact fun _ h => MutFree.of_ctx h)
    (hsd : c.selfDeps = s.ctx.selfDeps := by rfl) (his : c.instStates = s.ctx.instStates := by rfl)
    (hlg : c.loanGens = s.ctx.loanGens := by rfl) (hkb : c.keepBlock = s.ctx.keepBlock := by rfl)
    (hln : c.loans = s.ctx.loans := by rfl) (hvn : c.variants = s.ctx.variants := by rfl)
    (hss : c.selfState = s.ctx.selfState := by rfl) (han : c.answer = s.ctx.answer := by rfl)
    (hsty : c.selfTy = s.ctx.selfTy := by rfl) (hsfl : c.selfFields = s.ctx.selfFields := by rfl) :
    UnitGrow s { s with ctx := c } :=
  ⟨⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩, hl, hw, hg, hp,
    hc, ⟨by rw [hloc]; exact Nat.le_refl _, fun _ _ h => by
    show c.locals[_]? = _; rw [hloc]; exact h⟩, rfl, rfl, fun h => by
    show s.flow.owned.size ≤ c.locals.size; rw [hloc]; exact h, fun _ _ => rfl, hfr, how, hmf, hsd,
    his, hlg, hkb, hln, hvn, hss, han, hsty, hsfl, fun _ h1 h2 => absurd h2 (by
      show ¬ _ < c.locals.size; rw [hloc]; exact Nat.not_lt.mpr h1)⟩

/-- `UnitGrow` with the scopes unchanged. -/
def HLG (s1 st : St) : Prop := UnitGrow s1 st ∧ st.ctx.scopes = s1.ctx.scopes

theorem HLG.push {s1 st : St} (h : HLG s1 st) (l : Local) (o : Bool) (os : List Nat)
    (hk : l.kind ≠ .generation := by intro h; cases h) :
    HLG s1 (unitPush st l o os) := ⟨h.1.trans (unitGrow_push st l o os hk), h.2⟩

theorem HLG.ctx {s1 st : St} (h : HLG s1 st) (c : Check.Ctx) (hl : c.level = st.ctx.level)
    (hw : c.withs = st.ctx.withs) (hg : c.guards = st.ctx.guards) (hp : c.pending = st.ctx.pending)
    (hc : c.clause = st.ctx.clause) (hloc : c.locals = st.ctx.locals) (hs : c.scopes = st.ctx.scopes)
    (hfr : c.frame = st.ctx.frame) (how : c.ownWrites = st.ctx.ownWrites)
    (hsd : c.selfDeps = st.ctx.selfDeps) (his : c.instStates = st.ctx.instStates)
    (hlg : c.loanGens = st.ctx.loanGens)
    (hmf : ∀ p, MutFree p st.ctx → MutFree p c := by exact fun _ h => MutFree.of_ctx h)
    (hkb : c.keepBlock = st.ctx.keepBlock := by rfl) (hln : c.loans = st.ctx.loans := by rfl)
    (hvn : c.variants = st.ctx.variants := by rfl)
    (hss : c.selfState = st.ctx.selfState := by rfl) (han : c.answer = st.ctx.answer := by rfl)
    (hsty : c.selfTy = st.ctx.selfTy := by rfl) (hsfl : c.selfFields = st.ctx.selfFields := by rfl) :
    HLG s1 { st with ctx := c } :=
  ⟨h.1.trans (fin_grow_ctx st c hl hw hg hp hc hloc hfr how hmf hsd his hlg hkb hln hvn hss han
    hsty hsfl),
    hs.trans h.2⟩

/-- A `modifyCtx` of handler-local setup; `ownWrites` is read at the state it runs from (only
`finally`'s setup sets it). -/
theorem fin_qs_modifyCtx {β : Type} {f : Check.Ctx → Check.Ctx} {k : Unit → Check.M β} {s1 st : St}
    {P : β → St → Prop} (hk : ∀ a, Fr (k a))
    (hf : ∀ c, (f c).level = c.level ∧ (f c).withs = c.withs ∧ (f c).guards = c.guards ∧
      (f c).pending = c.pending ∧ (f c).clause = c.clause ∧ (f c).locals = c.locals ∧
      (f c).scopes = c.scopes ∧ (f c).frame = c.frame)
    (hg : HLG s1 st) (h : ∀ st', HLG s1 st' → QS (k ()) st' P)
    (how : (f st.ctx).ownWrites = st.ctx.ownWrites := by rfl)
    (hmf : ∀ p, MutFree p st.ctx → MutFree p (f st.ctx) := by exact fun _ h => MutFree.of_ctx h)
    (hsd : (f st.ctx).selfDeps = st.ctx.selfDeps := by rfl)
    (his : (f st.ctx).instStates = st.ctx.instStates := by rfl)
    (hlg : (f st.ctx).loanGens = st.ctx.loanGens := by rfl)
    (hkb : (f st.ctx).keepBlock = st.ctx.keepBlock := by rfl)
    (hln : (f st.ctx).loans = st.ctx.loans := by rfl)
    (hvn : (f st.ctx).variants = st.ctx.variants := by rfl)
    (hss : (f st.ctx).selfState = st.ctx.selfState := by rfl)
    (han : (f st.ctx).answer = st.ctx.answer := by rfl)
    (hsty : (f st.ctx).selfTy = st.ctx.selfTy := by rfl)
    (hsfl : (f st.ctx).selfFields = st.ctx.selfFields := by rfl) :
    QS (Check.modifyCtx f >>= k) st P := by
  refine qs_bind' (by fr_tac) hk ?_
  unfold Check.modifyCtx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf st.ctx
  exact qs_modify fun _ _ => h _ (hg.ctx _ h1 h2 h3 h4 h5 h6 h7 h8 how hsd his hlg hmf hkb hln hvn hss han
    hsty hsfl)

/-- `HLG` of the setup so far, moved to a base with the same change of the unit's `self`, Δ_inst
or answer nodes (`enterHandlerLocal`'s own `modifyCtx`s, decisions 2482, 3662). -/
theorem HLG.map {s1 st : St} (h : HLG s1 st) (F : Check.Ctx → Check.Ctx)
    (hf : ∀ c, (F c).level = c.level ∧ (F c).withs = c.withs ∧ (F c).guards = c.guards ∧
      (F c).pending = c.pending ∧ (F c).clause = c.clause ∧ (F c).locals = c.locals ∧
      (F c).scopes = c.scopes ∧ (F c).frame = c.frame ∧ (F c).ownWrites = c.ownWrites ∧
      (F c).loanGens = c.loanGens)
    (hsd : (F st.ctx).selfDeps = (F s1.ctx).selfDeps)
    (his : (F st.ctx).instStates = (F s1.ctx).instStates)
    (hss : (F st.ctx).selfState = (F s1.ctx).selfState)
    (han : (F st.ctx).answer = (F s1.ctx).answer)
    (hmf : ∀ c, (F c).muts = c.muts ∧ (F c).foots = c.foots ∧ (F c).footed = c.footed ∧
      (F c).footing = c.footing ∧ (F c).shared = c.shared ∧ (F c).clauseRefs = c.clauseRefs := by
      exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hkb : ∀ c, (F c).keepBlock = c.keepBlock := by exact fun _ => rfl)
    (hln : ∀ c, (F c).loans = c.loans := by exact fun _ => rfl)
    (hvn : ∀ c, (F c).variants = c.variants := by exact fun _ => rfl)
    (hsty : (F st.ctx).selfTy = (F s1.ctx).selfTy)
    (hsfl : (F st.ctx).selfFields = (F s1.ctx).selfFields) :
    HLG { s1 with ctx := F s1.ctx } { st with ctx := F st.ctx } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hf st.ctx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hf s1.ctx
  obtain ⟨g, hsc⟩ := h
  refine ⟨⟨⟨g.keeps.diags, g.keeps.uid, g.keeps.mute, g.keeps.prog, g.keeps.known, g.keeps.diverging,
    g.keeps.reached⟩, ?_, ?_, ?_, ?_, ?_, ⟨?_, fun id l hl => ?_⟩, g.aborted, g.dead, fun hz => ?_,
    fun id hid => g.old id (by change id < (F s1.ctx).locals.size at hid; rw [b6] at hid; exact hid),
    ?_, ?_, ?_, hsd, his, ?_, ?_, ?_, ?_, hss, han, hsty, hsfl, fun j h1 h2 => ?_⟩, ?_⟩
  · show (F st.ctx).level = (F s1.ctx).level; rw [a1, b1]; exact g.level
  · show (F st.ctx).withs = (F s1.ctx).withs; rw [a2, b2]; exact g.withs
  · show (F st.ctx).guards = (F s1.ctx).guards; rw [a3, b3]; exact g.guards
  · show (F st.ctx).pending = (F s1.ctx).pending; rw [a4, b4]; exact g.pending
  · show (F st.ctx).clause = (F s1.ctx).clause; rw [a5, b5]; exact g.clause
  · show (F s1.ctx).locals.size ≤ (F st.ctx).locals.size; rw [a6, b6]; exact g.locals.size
  · change (F s1.ctx).locals[id]? = some l at hl
    show (F st.ctx).locals[id]? = some l
    rw [b6] at hl; rw [a6]; exact g.locals.same id l hl
  · change s1.flow.owned.size ≤ (F s1.ctx).locals.size at hz
    show st.flow.owned.size ≤ (F st.ctx).locals.size
    rw [b6] at hz; rw [a6]; exact g.flowSz hz
  · show (F st.ctx).frame = (F s1.ctx).frame; rw [a8, b8]; exact g.frame
  · show (F st.ctx).ownWrites = (F s1.ctx).ownWrites; rw [a9, b9]; exact g.ownWrites
  · intro q hq
    change MutFree q (F s1.ctx) at hq
    show MutFree q (F st.ctx)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hmf s1.ctx
    exact MutFree.of_ctx (g.mutFree q (MutFree.of_ctx hq ⟨e1.symm, e2.symm, e3.symm, e4.symm,
      e5.symm, e6.symm⟩)) (hmf st.ctx)
  · show (F st.ctx).loanGens = (F s1.ctx).loanGens; rw [a10, b10]; exact g.loanGens
  · show (F st.ctx).keepBlock = (F s1.ctx).keepBlock; rw [hkb, hkb]; exact g.keepBlock
  · show (F st.ctx).loans = (F s1.ctx).loans; rw [hln, hln]; exact g.loans
  · show (F st.ctx).variants = (F s1.ctx).variants; rw [hvn, hvn]; exact g.variants
  · change (F s1.ctx).locals.size ≤ j at h1
    change j < (F st.ctx).locals.size at h2
    show ((F st.ctx).locals.getD j default).kind ≠ _
    rw [b6] at h1; rw [a6] at h2 ⊢; exact g.newK j h1 h2
  · show (F st.ctx).scopes = (F s1.ctx).scopes; rw [a7, b7]; exact hsc

/-- `fin_qs_modifyCtx` for `enterHandlerLocal`'s own `modifyCtx`s, which set the unit's `self`,
Δ_inst or answer nodes: the setup's base moves with them (decisions 2482, 3662). -/
theorem fin_qs_modifyCtx_base {β : Type} {F : Check.Ctx → Check.Ctx} {k : Unit → Check.M β}
    {s1 st : St} {P : β → St → Prop} (hk : ∀ a, Fr (k a))
    (hf : ∀ c, (F c).level = c.level ∧ (F c).withs = c.withs ∧ (F c).guards = c.guards ∧
      (F c).pending = c.pending ∧ (F c).clause = c.clause ∧ (F c).locals = c.locals ∧
      (F c).scopes = c.scopes ∧ (F c).frame = c.frame ∧ (F c).ownWrites = c.ownWrites ∧
      (F c).loanGens = c.loanGens)
    (hg : HLG s1 st) (hsd : (F st.ctx).selfDeps = (F s1.ctx).selfDeps)
    (his : (F st.ctx).instStates = (F s1.ctx).instStates)
    (hss : (F st.ctx).selfState = (F s1.ctx).selfState)
    (h : HLG { s1 with ctx := F s1.ctx } { st with ctx := F st.ctx } →
      QS (k ()) { st with ctx := F st.ctx } P)
    (han : (F st.ctx).answer = (F s1.ctx).answer := by first | rfl | exact hg.1.answer)
    (hmf : ∀ c, (F c).muts = c.muts ∧ (F c).foots = c.foots ∧ (F c).footed = c.footed ∧
      (F c).footing = c.footing ∧ (F c).shared = c.shared ∧ (F c).clauseRefs = c.clauseRefs := by
      exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hkb : ∀ c, (F c).keepBlock = c.keepBlock := by exact fun _ => rfl)
    (hln : ∀ c, (F c).loans = c.loans := by exact fun _ => rfl)
    (hvn : ∀ c, (F c).variants = c.variants := by exact fun _ => rfl)
    (hsty : (F st.ctx).selfTy = (F s1.ctx).selfTy)
    (hsfl : (F st.ctx).selfFields = (F s1.ctx).selfFields) :
    QS (Check.modifyCtx F >>= k) st P := by
  refine qs_bind' (by fr_tac) hk ?_
  unfold Check.modifyCtx
  exact qs_modify fun _ _ => h (hg.map F hf hsd his hss han hmf hkb hln hvn hsty hsfl)

/-- `enterHandlerLocal`'s `self`, Δ_inst and answer nodes come before any later local, and no loan
has ended: a frame node made after them is neither, and no loan's dead generation (decisions
2482, 3662). -/
def HLNodes (s : St) : Prop :=
  (∀ d, s.ctx.selfDeps = some d ∨ s.ctx.selfState = some d ∨ s.ctx.answer = some d →
      d < s.ctx.locals.size) ∧
    (∀ i ∈ s.ctx.instStates, i < s.ctx.locals.size) ∧ s.ctx.loanGens = []

/-- `HLNodes` across a unit's setup. -/
theorem HLNodes.grow {s s' : St} (h : HLNodes s) (g : UnitGrow s s') : HLNodes s' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun d hd => ?_, fun i hi => ?_, g.loanGens.trans h3⟩
  · rw [g.selfDeps, g.selfState, g.answer] at hd; exact Nat.lt_of_lt_of_le (h1 d hd) g.locals.size
  · rw [g.instStates] at hi; exact Nat.lt_of_lt_of_le (h2 i hi) g.locals.size

/-- The frame node `chkClause` makes right after `enterHandlerLocal` (decision 2482). -/
theorem HLNodes.frameNode {s : St} (h : HLNodes s) (hw : s.ctx.withs = []) {l : Local}
    (hk : l.kind = .frame) (hl : l.level = Check.OUTER) (own : Bool) (os : List Nat) :
    FrameNode (unitPush s l own os).ctx s.ctx.locals.size := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : (unitPush s l own os).ctx.locals.getD s.ctx.locals.size default = l := by
    simp [unitPush, Array.getD_eq_getD_getElem?]
  refine ⟨by rw [e]; exact hk, by rw [e]; exact hl, fun hd => ?_, fun hi => ?_, ?_, ?_,
    by simp [unitPush], fun d hd => h1 d (.inl hd), fun d hd => h1 d (.inr (.inl hd)),
    fun i hi => h2 i hi, fun q hq => ?_, fun d hd => h1 d (.inr (.inr hd))⟩
  · have := h1 _ (.inl hd); omega
  · have := h2 _ hi; omega
  · show (s.ctx.loanGens.find? _).map _ = none; rw [h3]; rfl
  · show ∀ t ∈ s.ctx.withs, _; rw [hw]; exact fun _ h => nomatch h
  · change q ∈ s.ctx.loanGens at hq; rw [h3] at hq; cases hq

/-- A found key's pair is in the list (`enterHandlerLocal`'s Δ_inst states, decision 2482). -/
theorem fin_lookup_mem {k v : Nat} : ∀ {l : List (Nat × Nat)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    by_cases e : k = a
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h
      exact List.mem_cons_self
    · have : (k == a) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (fin_lookup_mem h)

/-- `enterHandlerLocal`: a fresh unit at `lvl` in clause `cl`, no abort path, nothing pending,
one scope binding `inst` then `own` as capabilities at their signatures and levels. -/
theorem fin_qs_enterHL_all (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' =>
      (s'.ctx.keepBlock = false ∧ s'.ctx.loans = [] ∧ s'.ctx.variants = [] ∧
        (∀ j < s'.ctx.locals.size, (s'.ctx.locals.getD j default).kind ≠ .generation) ∧
        s'.ctx.selfTy = none ∧ s'.ctx.selfFields = none) ∧ Keeps s s' ∧ s'.ctx.level = lvl ∧ s'.ctx.clause = some cl ∧ s'.ctx.withs = [] ∧
      s'.ctx.guards = [] ∧ s'.ctx.pending = [] ∧ s'.aborted = [] ∧ s'.flow.dead = false ∧
      s'.flow.owned.size ≤ s'.ctx.locals.size ∧ s'.ctx.frame = none ∧ s'.ctx.ownWrites = false ∧
      (∀ p, Check.usesMut p = false → MutFree p s'.ctx) ∧
      HLNodes s' ∧ ∃ sc, s'.ctx.scopes = [sc] ∧ UnitF2 HLRel (inst ++ own.toList) sc := by
  unfold Check.enterHandlerLocal
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_modify fun _ hk0 => ?_)
  generalize hs1 : ({ s with ctx := _, flow := _, aborted := _ } : St) = s1 at hk0 ⊢
  have f1 : s1.ctx.level = lvl ∧ s1.ctx.clause = some cl ∧ s1.ctx.withs = [] ∧
      s1.ctx.guards = [] ∧ s1.ctx.pending = [] ∧ s1.aborted = [] ∧ s1.flow.dead = false ∧
      s1.flow.owned.size ≤ s1.ctx.locals.size ∧ s1.ctx.scopes = [] ∧ s1.ctx.frame = none ∧
      s1.ctx.ownWrites = false ∧ s1.ctx.loanGens = [] := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩
  have kb1 : s1.ctx.keepBlock = false := by subst hs1; rfl
  have ln1 : s1.ctx.loans = [] := by subst hs1; rfl
  have vn1 : s1.ctx.variants = [] := by subst hs1; rfl
  have sy1 : s1.ctx.selfTy = none ∧ s1.ctx.selfFields = none := by subst hs1; exact ⟨rfl, rfl⟩
  have an1 : s1.ctx.answer = none := by subst hs1; rfl
  have z0 : s1.ctx.locals.size = 0 := by subst hs1; rfl
  have m1 : ∀ p, Check.usesMut p = false → MutFree p s1.ctx := by
    subst hs1; exact fun _ hu => ⟨hu, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g0 : HLG s1 s1 := ⟨UnitGrow.refl s1, rfl⟩
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
  have g1 := g0.push ⟨"self", .selfState, .struct "self", Check.OUTER, 0⟩ true []
  have z1 : s1.ctx.locals.size <
      (unitPush s1 ⟨"self", .selfState, .struct "self", Check.OUTER, 0⟩ true []).ctx.locals.size := by
    simp [unitPush]
  generalize unitPush s1 _ _ _ = s2 at g1 z1 ⊢
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
  have g2 := g1.push ⟨"self", .referent, .unit, Check.OUTER, 0⟩ true []
  have z2 : s2.ctx.locals.size <
      (unitPush s2 ⟨"self", .referent, .unit, Check.OUTER, 0⟩ true []).ctx.locals.size := by
    simp [unitPush]
  generalize unitPush s2 _ _ _ = s3 at g2 z2 ⊢
  refine fin_qs_modifyCtx_base (fun _ => by fr_tac)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) g2 rfl
    (show s3.ctx.instStates = s1.ctx.instStates from g2.1.instStates) rfl (fun g3 => ?_)
    (han := g2.1.answer) (hsty := g2.1.selfTy) (hsfl := g2.1.selfFields)
  generalize hs1' : ({ s1 with ctx := _ } : St) = s1' at g3
  generalize hs4 : ({ s3 with ctx := _ } : St) = s4 at g3 ⊢
  have f1' : s1'.ctx.level = lvl ∧ s1'.ctx.clause = some cl ∧ s1'.ctx.withs = [] ∧
      s1'.ctx.guards = [] ∧ s1'.ctx.pending = [] ∧ s1'.aborted = [] ∧ s1'.flow.dead = false ∧
      s1'.flow.owned.size ≤ s1'.ctx.locals.size ∧ s1'.ctx.scopes = [] ∧ s1'.ctx.frame = none ∧
      s1'.ctx.ownWrites = false ∧ s1'.ctx.loanGens = [] := by subst hs1'; exact f1
  have kb1' : s1'.ctx.keepBlock = false := by subst hs1'; exact kb1
  have ln1' : s1'.ctx.loans = [] := by subst hs1'; exact ln1
  have vn1' : s1'.ctx.variants = [] := by subst hs1'; exact vn1
  have sy1' : s1'.ctx.selfTy = none ∧ s1'.ctx.selfFields = none := by subst hs1'; exact sy1
  have an1' : s1'.ctx.answer = none := by subst hs1'; exact an1
  have z0' : s1'.ctx.locals.size = 0 := by subst hs1'; exact z0
  have d4 : ∀ d, s1'.ctx.selfDeps = some d ∨ s1'.ctx.selfState = some d →
      d < s4.ctx.locals.size := fun d hd => by
    subst hs1' hs4
    rcases hd with hd | hd <;> cases hd
    · exact z2
    · exact Nat.lt_trans z1 z2
  have k1' : Keeps s1 s1' := by subst hs1'; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
  have m1' : ∀ p, Check.usesMut p = false → MutFree p s1'.ctx := by
    subst hs1'; exact fun q hu => MutFree.of_ctx (m1 q hu)
  clear f1 m1 kb1 ln1 vn1 sy1 an1 z0 hs1 hs4 hs1' g0 g1 g2 z1 z2
  simp only []
  refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_mono (unit_qs_forIn inst
    (fun done (b : List (Nat × Nat) × List (String × Binding)) st => HLG s1' st ∧
      UnitF2 HLRel done b.2 ∧
      (∀ d, s1'.ctx.selfDeps = some d ∨ s1'.ctx.selfState = some d → d < st.ctx.locals.size) ∧
      ∀ x ∈ b.1, x.2 < st.ctx.locals.size)
    (fun _ _ => by split <;> fr_tac) ?_ inst [] rfl ([], []) s4
    ⟨g3, .nil, d4, fun _ h => nomatch h⟩) fun b s5 h5 _ _ => ?_)
  · intro done a _ b st _ ⟨hg, hr, hd, hb⟩
    split
    · rename_i s0 hl
      refine qs_bind' (fr_pure _) (fun _ => by fr_tac) (qs_pure fun _ _ => ?_)
      have hs0 : s0 < st.ctx.locals.size := hb _ (fin_lookup_mem hl)
      split
      · exact qs_pure ⟨_, rfl, hg, fin_f2_snoc hr ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩, hd, fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hb x hx
          · simp only [List.mem_singleton] at hx; subst hx; exact hs0⟩
      · exact qs_pure ⟨_, rfl, hg, fin_f2_snoc hr ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩, hd, hb⟩
    · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      split
      · refine qs_pure ⟨_, rfl, hg.push _ _ _, fin_f2_snoc hr ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩,
          fun d h => ?_, fun x hx => ?_⟩
        · simp only [unitPush, Array.size_push]; have := hd d h; omega
        simp only [unitPush, Array.size_push]
        rcases List.mem_append.mp hx with hx | hx
        · have := hb x hx; omega
        · simp only [List.mem_singleton] at hx; subst hx; simp
      · refine qs_pure ⟨_, rfl, hg.push _ _ _, fin_f2_snoc hr ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩,
          fun d h => ?_, fun x hx => ?_⟩
        · simp only [unitPush, Array.size_push]; have := hd d h; omega
        simp only [unitPush, Array.size_push]; have := hb x hx; omega
  · obtain ⟨g5, hr5, hd5, hb5⟩ := h5
    refine fin_qs_modifyCtx_base (fun _ => by fr_tac)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) g5
      (show s5.ctx.selfDeps = s1'.ctx.selfDeps from g5.1.selfDeps) rfl
      (show s5.ctx.selfState = s1'.ctx.selfState from g5.1.selfState) (fun g6 => ?_)
      (han := g5.1.answer) (hsty := g5.1.selfTy) (hsfl := g5.1.selfFields)
    generalize hs1'' : ({ s1' with ctx := _ } : St) = s1'' at g6
    generalize hs6 : ({ s5 with ctx := _ } : St) = s6 at g6 ⊢
    have f1'' : s1''.ctx.level = lvl ∧ s1''.ctx.clause = some cl ∧ s1''.ctx.withs = [] ∧
        s1''.ctx.guards = [] ∧ s1''.ctx.pending = [] ∧ s1''.aborted = [] ∧
        s1''.flow.dead = false ∧ s1''.flow.owned.size ≤ s1''.ctx.locals.size ∧
        s1''.ctx.scopes = [] ∧ s1''.ctx.frame = none ∧ s1''.ctx.ownWrites = false := by
      subst hs1''; exact ⟨f1'.1, f1'.2.1, f1'.2.2.1, f1'.2.2.2.1, f1'.2.2.2.2.1, f1'.2.2.2.2.2.1,
        f1'.2.2.2.2.2.2.1, f1'.2.2.2.2.2.2.2.1, f1'.2.2.2.2.2.2.2.2.1, f1'.2.2.2.2.2.2.2.2.2.1,
        f1'.2.2.2.2.2.2.2.2.2.2.1⟩
    have k1'' : Keeps s1' s1'' := by subst hs1''; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
    have kb1'' : s1''.ctx.keepBlock = false := by subst hs1''; exact kb1'
    have ln1'' : s1''.ctx.loans = [] := by subst hs1''; exact ln1'
    have vn1'' : s1''.ctx.variants = [] := by subst hs1''; exact vn1'
    have sy1'' : s1''.ctx.selfTy = none ∧ s1''.ctx.selfFields = none := by subst hs1''; exact sy1'
    have z0'' : s1''.ctx.locals.size = 0 := by subst hs1''; exact z0'
    have m1'' : ∀ p, Check.usesMut p = false → MutFree p s1''.ctx := by
      subst hs1''; exact fun q hu => MutFree.of_ctx (m1' q hu)
    have n6 : HLNodes s6 := by
      have e1 : s6.ctx.locals = s5.ctx.locals := by subst hs6; rfl
      have e2 : s6.ctx.selfDeps = s1'.ctx.selfDeps := by subst hs6; exact g5.1.selfDeps
      have e2' : s6.ctx.selfState = s1'.ctx.selfState := by subst hs6; exact g5.1.selfState
      have e3 : s6.ctx.instStates = b.1.map (·.2) := by subst hs6; rfl
      have e4 : s6.ctx.loanGens = [] := by subst hs6; exact g5.1.loanGens.trans f1'.2.2.2.2.2.2.2.2.2.2.2
      have e5 : s6.ctx.answer = none := by subst hs6; exact g5.1.answer.trans an1'
      refine ⟨fun d hd => ?_, fun i hi => ?_, e4⟩
      · rcases hd with hd | hd | hd
        · rw [e2] at hd; rw [e1]; exact hd5 d (.inl hd)
        · rw [e2'] at hd; rw [e1]; exact hd5 d (.inr hd)
        · rw [e5] at hd; cases hd
      · rw [e3, List.mem_map] at hi
        obtain ⟨x, hx, rfl⟩ := hi
        rw [e1]; exact hb5 x hx
    clear hs1'' hs6
    have fin : ∀ st sc, HLG s1'' st → HLNodes st → UnitF2 HLRel (inst ++ own.toList) sc →
        QS (do
          Check.pushScope sc
          let a ← Check.newLocal ⟨"resume", .referent, cl.withTy, Check.OUTER, 0⟩ true []
          Check.modifyCtx fun c => { c with answer := some a }) st fun _ s' =>
      (s'.ctx.keepBlock = false ∧ s'.ctx.loans = [] ∧ s'.ctx.variants = [] ∧
        (∀ j < s'.ctx.locals.size, (s'.ctx.locals.getD j default).kind ≠ .generation) ∧
        s'.ctx.selfTy = none ∧ s'.ctx.selfFields = none) ∧ Keeps s s' ∧ s'.ctx.level = lvl ∧ s'.ctx.clause = some cl ∧ s'.ctx.withs = [] ∧
      s'.ctx.guards = [] ∧ s'.ctx.pending = [] ∧ s'.aborted = [] ∧ s'.flow.dead = false ∧
      s'.flow.owned.size ≤ s'.ctx.locals.size ∧ s'.ctx.frame = none ∧ s'.ctx.ownWrites = false ∧
      (∀ p, Check.usesMut p = false → MutFree p s'.ctx) ∧
      HLNodes s' ∧ ∃ sc, s'.ctx.scopes = [sc] ∧ UnitF2 HLRel (inst ++ own.toList) sc := by
      intro st sc ⟨hg, hsc⟩ hn hr
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_pushScope fun _ kP => ?_)
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ kU => ?_)
      refine qs_modifyCtx ?_
      obtain ⟨l1, c1, w1, gu1, p1, a1, d1, z1, sc1, fr1, o1⟩ := f1''
      have gU := unitGrow_push { st with ctx := { st.ctx with scopes := sc :: st.ctx.scopes } }
        ⟨"resume", .referent, cl.withTy, Check.OUTER, 0⟩ true []
      have gS := hg.trans ((unitGrow_scopes st (sc :: st.ctx.scopes)).trans gU)
      refine ⟨⟨hg.keepBlock.trans kb1'', hg.loans.trans ln1'', hg.variants.trans vn1'',
        fun j hj => gS.newK j (by rw [z0'']; exact Nat.zero_le _) hj,
        hg.selfTy.trans sy1''.1, hg.selfFields.trans sy1''.2⟩,
        hk0.trans (k1'.trans (k1''.trans (hg.keeps.trans (kP.trans (kU.trans
          ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩))))),
        hg.level.trans l1, hg.clause.trans c1,
        hg.withs.trans w1, hg.guards.trans gu1, hg.pending.trans p1, hg.aborted.trans a1,
        hg.dead.trans d1, gU.flowSz (hg.flowSz z1), hg.frame.trans fr1, hg.ownWrites.trans o1,
        fun q hu => MutFree.of_ctx (MutFree.of_ctx (hg.mutFree q (m1'' q hu))),
        ⟨fun d hd => ?_, fun i hi => ?_, hn.2.2⟩, sc, ?_, hr⟩
      · simp only [unitPush, Array.size_push]
        rcases hd with hd | hd | hd
        · have := hn.1 d (.inl hd); omega
        · have := hn.1 d (.inr (.inl hd)); omega
        · have := Option.some.inj hd; simp only at this; omega
      · have := hn.2.1 i hi; simp only [unitPush, Array.size_push]; omega
      show sc :: st.ctx.scopes = [sc]
      rw [hsc, sc1]
    rcases own with _ | ⟨n, ci⟩
    · exact fin s6 b.2 g6 (n6.grow (UnitGrow.refl _)) (by simpa using hr5)
    · simp only []
      refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (unit_qs_newLocal fun _ _ => ?_)
      exact fin _ _ (g6.push _ _ _) (n6.grow (unitGrow_push _ _ _ _))
        (fin_f2_snoc hr5 ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩)

theorem fin_qs_enterHL (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' =>
      Keeps s s' ∧ s'.ctx.level = lvl ∧ s'.ctx.clause = some cl ∧ s'.ctx.withs = [] ∧
      s'.ctx.guards = [] ∧ s'.ctx.pending = [] ∧ s'.aborted = [] ∧ s'.flow.dead = false ∧
      s'.flow.owned.size ≤ s'.ctx.locals.size ∧ s'.ctx.frame = none ∧ s'.ctx.ownWrites = false ∧
      (∀ p, Check.usesMut p = false → MutFree p s'.ctx) ∧
      HLNodes s' ∧ ∃ sc, s'.ctx.scopes = [sc] ∧ UnitF2 HLRel (inst ++ own.toList) sc :=
  qs_mono (fin_qs_enterHL_all lvl cl inst own rE s) fun _ _ h => h.2

theorem fin_qs_enterHL_kb (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' =>
      s'.ctx.keepBlock = false ∧ s'.ctx.loans = [] ∧ s'.ctx.variants = [] :=
  qs_mono (fin_qs_enterHL_all lvl cl inst own rE s) fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

/-- `enterHandlerLocal` makes no generation local (`WInv0.genU`, decision 6813): it starts from no
locals and makes only `self`'s, Δ_inst's, its own capability's and the answer's nodes. -/
theorem fin_qs_enterHL_ng (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' =>
      ∀ j < s'.ctx.locals.size, (s'.ctx.locals.getD j default).kind ≠ .generation :=
  qs_mono (fin_qs_enterHL_all lvl cl inst own rE s) fun _ _ h => h.1.2.2.2.1

/-- `enterHandlerLocal` reads `self` through the clause context and binds no field local (slice B:
`chkFinally` sets them after it). -/
theorem fin_qs_enterHL_hdr (lvl : Int) (cl : Check.ClauseCtx) (inst : List (String × CapInfo))
    (own : Option (String × CapInfo)) (rE : Check.Eff) (s : St) :
    QS (Check.enterHandlerLocal lvl cl inst own rE) s fun _ s' =>
      s'.ctx.selfTy = none ∧ s'.ctx.selfFields = none :=
  qs_mono (fin_qs_enterHL_all lvl cl inst own rE s) fun _ _ h => h.1.2.2.2.2

/-- Handler-local capability bindings against W₂ capabilities (instances where there is handler
state, decision 2483) at signatures `Ls`, each narrower than the binding's, at levels at most
`cm`. -/
theorem hl_corr_capsN {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} :
    ∀ {L : List (String × CapInfo)} {bs : List (String × Binding)} {Ls : List W2.Sig},
      UnitF2 HLRel L bs → UnitF2 (fun q sg => SigRel p sg q.2.sig ∧ q.2.level ≤ cm) L Ls →
      CorrN p s f G X ν cm bs ((L.zip Ls).map fun x => (x.1.1, capE p x.2)) (L.map fun _ => false)
  | _, _, _, .nil, .nil => .nil _
  | x :: _, (n, b) :: _, _ :: _, .cons ⟨h1, ci, h2, h3, h4, _⟩ h, .cons ⟨hr, hl⟩ hs => by
    dsimp only at h1 h2
    subst h1 h2
    simp only [List.zip_cons_cons, List.map_cons]
    rcases capE_cases p _ with he | ⟨hst, he⟩ <;> rw [he]
    · exact .cap (Int.le_refl _) (h4 ▸ hl) (h3 ▸ hr) (hl_corr_capsN h hs)
    · exact .inst (Int.le_refl _) (h4 ▸ hl) (h3 ▸ hr) hst (fun m hm => by simp at hm)
        (fun m hm => by simp at hm) (hl_corr_capsN h hs)

theorem hl_corr_caps {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {L : List (String × CapInfo)} {bs : List (String × Binding)} {Ls : List W2.Sig}
    (h : UnitF2 HLRel L bs) (hs : UnitF2 (fun q sg => SigRel p sg q.2.sig ∧ q.2.level ≤ cm) L Ls) :
    Corr p s f G cm bs ((L.zip Ls).map fun x => (x.1.1, capE p x.2)) (L.map fun _ => false) :=
  hl_corr_capsN h hs

theorem fin_f2_rev {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, UnitF2 R A B → UnitF2 R A.reverse B.reverse
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by
    simp only [List.reverse_cons]; exact fin_f2_snoc (fin_f2_rev h2) h1

theorem site_locIds_caps : ∀ {L : List (String × CapInfo)} {bs : List (String × Binding)},
    UnitF2 HLRel L bs → locIds bs = []
  | _, _, .nil => rfl
  | _, (n, b) :: _, .cons ⟨_, ci, h2, _⟩ h => by
    dsimp only at h2; subst h2; simp [locIds, site_locIds_caps h]

theorem site_f2_of_idx {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, A.length = B.length →
      (∀ (j : Nat) (a : α) (b : β), A[j]? = some a → B[j]? = some b → R a b) → UnitF2 R A B
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: A, b :: B, h, hr =>
    .cons (hr 0 a b rfl rfl) (site_f2_of_idx (by simpa using h) fun j a' b' ha hb => hr (j + 1) a' b' ha hb)

theorem site_zip_reverse {α β : Type} : ∀ {A : List α} {B : List β}, A.length = B.length →
    A.reverse.zip B.reverse = (A.zip B).reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by
    simp only [List.reverse_cons, List.zip_cons_cons]
    rw [List.zip_append (by simpa using h), site_zip_reverse (by simpa using h)]
    rfl

theorem site_zip3 {α β γ : Type} : ∀ (a : List α) (b : List β) (c : List γ), c.length ≤ b.length →
    ((a.zip b).zip c).map (fun x => (x.1.1, x.2)) = a.zip c
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | x :: a, y :: b, z :: c, h => by
    simp only [List.zip_cons_cons, List.map_cons, site_zip3 a b c (by simpa using h)]

/-- Weir's Δ_inst bindings in handler-local code against `capsCtxE` at narrower signatures
(decision 2483). -/
theorem hl_caps_corr {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {cm : Int} {h : HandlerDecl}
    {inst : List CapInfo} {sigs : List W2.Sig} {sc : List (String × Binding)}
    (hsigs : SigsRel p sigs inst) (hlen : h.caps.length = inst.length)
    (hlv : ∀ ci ∈ inst, ci.level ≤ cm) (hrel : UnitF2 HLRel ((h.caps.map (·.name)).zip inst) sc) :
    CorrN p s f G X ν cm sc.reverse (capsCtxE p h.caps sigs) ((capsCtxE p h.caps sigs).map fun _ => false) := by
  have hF2 : UnitF2 (fun q sg => SigRel p sg q.2.sig ∧ q.2.level ≤ cm) ((h.caps.map (·.name)).zip inst) sigs :=
    site_f2_of_idx (by simp [hsigs.1, hlen]) fun j q sg hq hsg => by
      obtain ⟨-, hi⟩ := List.getElem?_zip_eq_some.mp hq
      exact ⟨hsigs.2 j sg q.2 hsg hi, hlv q.2 (List.mem_of_getElem? hi)⟩
  have hc := hl_corr_capsN (s := s) (f := f) (G := G) (X := X) (ν := ν) (cm := cm) (fin_f2_rev hrel) (fin_f2_rev hF2)
  have hzip : (((h.caps.map (·.name)).zip inst).reverse.zip sigs.reverse).map
      (fun x => (x.1.1, capE p x.2)) = capsCtxE p h.caps sigs := by
    rw [site_zip_reverse (by simp [hsigs.1, hlen]), List.map_reverse]
    unfold capsCtxE
    rw [List.map_reverse]
    congr 1
    have := site_zip3 (h.caps.map (·.name)) inst sigs (by rw [hsigs.1]; exact Nat.le_refl _)
    have e1 : (((h.caps.map (·.name)).zip inst).zip sigs).map (fun x => (x.1.1, capE p x.2)) =
        ((((h.caps.map (·.name)).zip inst).zip sigs).map (fun x => (x.1.1, x.2))).map
          (fun y => (y.1, capE p y.2)) := by rw [List.map_map]; rfl
    rw [e1, this, List.zip_map_left, List.map_map]
    rfl
  have hl1 : (((h.caps.map (·.name)).zip inst).reverse.map fun _ => false) =
      ((capsCtxE p h.caps sigs).map fun _ => false) := by
    simp only [List.map_const', List.length_reverse, List.length_zip, List.length_map, capsCtxE,
      hsigs.1]
  rw [hzip, hl1] at hc
  exact hc

end KW.Refine
