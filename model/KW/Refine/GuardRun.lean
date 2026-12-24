/-
`runGuard` under quietness: the state a crossed guard's block is checked from (`cutSt`), and the
state the run leaves (`restSt`), for `unwind`'s recorded guard runs (Kernel W step 8.4).
-/
module

public import KW.Refine.SimGuardOn
public import KW.Refine.FrLive
public import KW.Refine.SimWithMainBase

@[expose] public section

namespace KW.Refine
open KW.Check (St Flow CTy Eff GuardFrame)


/-! ## The cut state's simulation invariant -/

/-- The guard's held locals given back owned (`Ctx.restore`) keep `CorrN` of a flow that owns
each held must-destroy one (`Corr.held`), where nothing counts as guarded, at any level map. -/
theorem CorrN.restoreHeld {p : Program} {s : St} {f : Flow} {X : Nat → Prop} {ν : Nat → Option Nat} :
    ∀ {cm : Int} {bs : List (String × Check.Binding)} {A : W2.Ctx} {mk : List Bool},
      CorrN p s f (fun _ => False) X ν cm bs A mk → ∀ (Γ : W2.Ctx),
      CorrN p s f (fun _ => False) X ν cm bs (W2.Ctx.restore A Γ) mk := by
  intro cm bs A mk h
  induction h with
  | nil => intro Γ; cases Γ <;> exact .nil _
  | @loc _ x id t o bs' A' mk' h1 h2 h3 h4 h5 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .loc h1 h2 h3 h4 h5 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .loc h1 h2 h3 h4 h5 (ih Γ')
  | @masked _ x id t bs' A' mk' h1 h2 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .masked h1 h2 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .masked h1 h2 (ih Γ')
  | @held _ x id t bs' A' mk' h1 h2 h3 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .held h1 h2 h3 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' =>
      show CorrN _ _ _ _ _ _ _ _ ((x, (W2.Entry.held t).restore b) :: W2.Ctx.restore A' Γ') _
      cases b with
      | loc t' o' =>
        exact .loc h1 h2 ⟨fun _ => rfl, fun hmd _ => h3 hmd⟩ (fun h => h) (fun _ => rfl) (ih Γ')
      | _ => exact .held h1 h2 h3 (ih Γ')
  | @cap _ _ x ci sg bs' A' mk' h1 h2 h3 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .cap h1 h2 h3 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .cap h1 h2 h3 (ih Γ')
  | @inst _ _ x ci i bs' A' mk' h1 h2 h3 h4 h5 h6 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .inst h1 h2 h3 h4 h5 h6 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' =>
      exact .inst h1 h2 h3 h4 (instReach_names (restore_names A' Γ') h5)
        (h6.names (restore_names A' Γ')) (ih Γ')
  | @self _ _ bs' A' mk' h1 h2 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .self h1 h2 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .self h1 h2 (ih Γ')
  | @selfS _ _ _ _ bs' A' mk' h1 h2 h3 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .selfS h1 h2 h3 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .selfS h1 h2 h3 (ih Γ')
  | @ref _ x id r _ bs' A' mk' h1 h2 h3 h4 _ ih =>
    intro Γ
    match Γ with
    | [] => exact .ref h1 h2 h3 h4 (by simpa [W2.Ctx.restore] using ih [])
    | (_, b) :: Γ' => exact .ref h1 h2 h3 h4 (ih Γ')

/-- The guard's held locals given back owned (`Ctx.restore`) keep `Corr` of a flow that owns
each held must-destroy one (`Corr.held`), where nothing counts as guarded. -/
theorem corr_restore_held {p : Program} {s : St} {f : Flow} :
    ∀ {cm : Int} {bs : List (String × Check.Binding)} {A : W2.Ctx} {mk : List Bool},
      Corr p s f (fun _ => False) cm bs A mk → ∀ (Γ : W2.Ctx),
      Corr p s f (fun _ => False) cm bs (W2.Ctx.restore A Γ) mk := by
  intro cm bs A mk h Γ
  unfold Corr
  rw [nuOf_names bs (restore_names A Γ)]
  exact h.restoreHeld Γ

/-- Below the inner part's entries, the alignment's level map is the outer part's. -/
theorem nuOf_append_low {bs1 bs0 : List (String × Check.Binding)} {Γ1 A : W2.Ctx}
    (hl : Γ1.length = bs1.length) (hns : ∀ e ∈ Γ1, e.1 ≠ "self") :
    ∀ n < A.length, nuOf (bs1 ++ bs0) (Γ1 ++ A) n = nuOf bs0 A n := by
  induction Γ1 generalizing bs1 with
  | nil =>
    cases bs1 with
    | nil => intro n _; rfl
    | cons _ _ => simp at hl
  | cons ye Γ1 ih =>
    cases bs1 with
    | nil => simp at hl
    | cons b bs1 =>
      intro n hn
      obtain ⟨y, e⟩ := ye
      obtain ⟨x, bd⟩ := b
      have hy : y ≠ "self" := hns _ List.mem_cons_self
      have hne : n ≠ (Γ1 ++ A).length := by simp; omega
      have ih' := ih (bs1 := bs1) (by simpa using hl)
        (fun e he => hns e (List.mem_cons_of_mem _ he)) n hn
      simp only [List.cons_append, nuOf, ite_eq_right hy]
      cases bd <;> simp only [ite_eq_right hne] <;> exact ih'

/-- check₂'s prune at a guard's run kills nothing on a bounded install part (`CutOK`). -/
theorem prune_of_bnd {A : W2.Ctx} (hl : ImmCtxP LocNode A) (hb : ABnd A) (Γ0 : W2.Ctx) :
    (W2.Ctx.restore A Γ0).prune = W2.Ctx.restore A Γ0 := by
  have hmem : ∀ (A Γ0 : W2.Ctx) y r, (y, W2.Entry.ref r) ∈ W2.Ctx.restore A Γ0 →
      (y, W2.Entry.ref r) ∈ A := by
    intro A
    induction A with
    | nil => intro Γ0 y r h; cases Γ0 <;> simp [W2.Ctx.restore] at h
    | cons ye A ih =>
      intro Γ0 y r h
      obtain ⟨z, a⟩ := ye
      cases Γ0 with
      | nil => simpa [W2.Ctx.restore] using h
      | cons ye0 Γ0 =>
        obtain ⟨_, b⟩ := ye0
        simp only [W2.Ctx.restore, List.mem_cons] at h
        rcases h with h | h
        · rw [List.mem_cons]; left
          obtain ⟨rfl, h⟩ := Prod.mk.inj h
          cases a <;> cases b <;> simp_all [W2.Entry.restore]
        · exact List.mem_cons_of_mem _ (ih Γ0 y r h)
  have hlen : ∀ (A Γ0 : W2.Ctx), (W2.Ctx.restore A Γ0).length = A.length := by
    intro A
    induction A with
    | nil => intro Γ0; cases Γ0 <;> rfl
    | cons ye A ih =>
      intro Γ0
      cases Γ0 with
      | nil => rfl
      | cons _ _ => simp [W2.Ctx.restore, ih]
  let Q : W2.Node → Prop := fun n => LocNode n ∧ ∀ k, n.lvl = some k → k < A.length
  have hQ : ImmCtxP Q (W2.Ctx.restore A Γ0) := by
    intro e he
    rcases hl.restore Γ0 e he with h | ⟨r, h, hr⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨r, h, fun n hn => ⟨hr n hn, fun k hk => ?_⟩⟩)
      have hm := hmem A Γ0 e.1 r (by rw [← h]; exact he)
      apply hb e.1 r hm k
      have := hr n hn
      cases n <;> simp_all [LocNode, W2.Node.lvl, LvIn]
      all_goals (rename_i o; cases o <;> simp_all)
    · exact .inr (.inr h)
  unfold W2.Ctx.prune
  conv => rhs; rw [← List.map_id (W2.Ctx.restore A Γ0)]
  refine List.map_congr_left fun ye hye => ?_
  obtain ⟨y, e⟩ := ye
  cases e with
  | ref r =>
    rcases hQ _ hye with h | ⟨r', h, hr⟩ | ⟨i, h⟩ | ⟨_, _, h⟩
    · simp [W2.Entry.old] at h
    · cases h
      have hf : (W2.Ctx.restore A Γ0).reachesFrom (W2.Ctx.restore A Γ0).length r.os = false := by
        unfold W2.Ctx.reachesFrom
        rw [List.any_eq_false]
        intro o ho
        have hq := reach_loc hQ hr o ho
        cases hk : o.lvl with
        | none => simp
        | some m => have := hq.2 m hk; rw [hlen]; simp; omega
      simp [hf]
    · cases h
    · cases h
  | _ => rfl

/-- Along a refinement `A` of `Γ0.hold H`, with the guard's locals given back (`Ctx.restore`):
the first entry named `y` sits where `Γ0`'s does (the same mask bit), and is `Γ0`'s entry `b`
restored over its refinement `a`. -/
theorem restore_find_rel {p : Program} {H : List String} (y : String) :
    ∀ {Γ0 A : W2.Ctx} {mk : List Bool}, KW.Soundness.Ctx.GLe p A (Γ0.hold H) →
      maskOf (W2.Ctx.restore A Γ0) mk y = maskOf Γ0 mk y ∧
      ((W2.Ctx.restore A Γ0).find y = none ∨ ∃ a b, Γ0.find y = some b ∧
        (W2.Ctx.restore A Γ0).find y = some (a.restore b) ∧
        KW.Soundness.Entry.GLe p a (if H.contains y then b.hold else b))
  | [], [], mk, _ => ⟨by cases mk <;> rfl, .inl rfl⟩
  | (z, b) :: Γ0, (x, a) :: A, mk, hg => by
    rw [W2.Ctx.hold_cons] at hg
    obtain ⟨rfl, ha, hg'⟩ := hg
    have ih := restore_find_rel (p := p) (H := H) y (mk := mk.tail) hg'
    show maskOf ((x, a.restore b) :: W2.Ctx.restore A Γ0) mk y = maskOf ((x, b) :: Γ0) mk y ∧
      ((W2.Ctx.find ((x, a.restore b) :: W2.Ctx.restore A Γ0) y = none ∨ ∃ a' b', W2.Ctx.find ((x, b) :: Γ0) y = some b' ∧
        W2.Ctx.find ((x, a.restore b) :: W2.Ctx.restore A Γ0) y = some (a'.restore b') ∧
        KW.Soundness.Entry.GLe p a' (if H.contains y then b'.hold else b')))
    by_cases hxy : (x == y) = true
    · have hx : x = y := by simpa using hxy
      subst hx
      refine ⟨by cases mk <;> simp [maskOf], .inr ⟨a, b, by simp [W2.Ctx.find], by simp [W2.Ctx.find], ha⟩⟩
    · have hxy' : (x == y) = false := by simpa using hxy
      refine ⟨?_, ?_⟩
      · cases mk with
        | nil => rfl
        | cons m mk => simp only [maskOf, hxy', Bool.false_eq_true, ite_false]; exact ih.1
      · simp only [W2.Ctx.find, hxy', Bool.false_eq_true, ite_false]; exact ih.2
  | [], _ :: _, _, hg => by simp [W2.Ctx.hold, KW.Soundness.Ctx.GLe] at hg
  | _ :: _, [], _, hg => by rw [W2.Ctx.hold_cons] at hg; exact absurd hg id

/-- The guard's names, visible where it was installed (`GInst.inst`), are visible on every record
of its guarded code with its locals given back: the same mask bit, and no entry held or a
continuation (a held one is given back owned). -/
theorem vis_restore {p : Program} {H : List String} {g : Expr} {Γ0 A : W2.Ctx} {mk : List Bool}
    (hA : KW.Soundness.Ctx.GLe p A (Γ0.hold H)) (hv : Vis Γ0 mk g) :
    Vis (W2.Ctx.restore A Γ0) mk g := by
  intro y hy
  obtain ⟨hm, hh, hc, hmu⟩ := hv y hy
  obtain ⟨hmk, hf⟩ := restore_find_rel (p := p) (H := H) y (mk := mk) hA
  refine ⟨hmk.trans hm, fun t ht => ?_, fun T kd o ht => ?_, fun hd r ht => ?_⟩
  · rcases hf with hf | ⟨a, b, hb, hf, ha⟩
    · rw [hf] at ht; cases ht
    rw [hf] at ht
    have hb' := hh
    rw [hb] at hb'
    cases a <;> cases b <;> simp only [W2.Entry.restore, Option.some.injEq, reduceCtorEq] at ht <;>
      (try split at ha) <;> simp_all [W2.Entry.hold, KW.Soundness.Entry.GLe]
  · rcases hf with hf | ⟨a, b, hb, hf, ha⟩
    · rw [hf] at ht; cases ht
    rw [hf] at ht
    have hb' := hc
    rw [hb] at hb'
    rcases b with ⟨tb, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> cases a <;>
      simp only [W2.Entry.restore, Option.some.injEq, reduceCtorEq] at ht <;>
      (try split at ha) <;> simp_all [W2.Entry.hold, KW.Soundness.Entry.GLe] <;>
      first | exact hb' _ _ ha.symm | exact hb' _ _ ha.1.symm
  · rcases hf with hf | ⟨a, b, hb, hf, ha⟩
    · rw [hf] at ht; cases ht
    rw [hf] at ht
    have hb' := hmu hd
    rcases b with ⟨tb, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> cases a <;>
      simp only [W2.Entry.restore, Option.some.injEq, reduceCtorEq] at ht <;>
      (try split at ha) <;>
      simp_all [W2.Entry.hold, KW.Soundness.Entry.GLe, KW.Soundness.Entry.RefGLe]

/-- An entry `Γ0` finds is found, restored over its refinement, in `Γ0` with the guard's locals
given back. -/
theorem restore_find_some {p : Program} {H : List String} (y : String) :
    ∀ {Γ0 A : W2.Ctx}, KW.Soundness.Ctx.GLe p A (Γ0.hold H) → ∀ {b : W2.Entry}, Γ0.find y = some b →
      ∃ a, (W2.Ctx.restore A Γ0).find y = some (a.restore b) ∧
        KW.Soundness.Entry.GLe p a (if H.contains y then b.hold else b)
  | [], _, _, _, hb => by simp [W2.Ctx.find] at hb
  | (z, b0) :: Γ0, (x, a) :: A, hg, b, hb => by
    rw [W2.Ctx.hold_cons] at hg
    obtain ⟨rfl, ha, hg'⟩ := hg
    show ∃ a' : W2.Entry, W2.Ctx.find ((x, a.restore b0) :: W2.Ctx.restore A Γ0) y = some (a'.restore b) ∧ _
    by_cases hxy : (x == y) = true
    · have hx : x = y := by simpa using hxy
      subst hx
      simp only [W2.Ctx.find, hxy, ite_true, Option.some.injEq] at hb ⊢
      subst hb; exact ⟨a, rfl, ha⟩
    · have hxy' : (x == y) = false := by simpa using hxy
      simp only [W2.Ctx.find, hxy', Bool.false_eq_true, ite_false] at hb ⊢
      exact restore_find_some y hg' hb
  | _ :: _, [], hg, _, _ => by rw [W2.Ctx.hold_cons] at hg; exact absurd hg id

/-- `self`'s clause target survives the guard's locals given back (a `.other` or `selfS _ none`
entry's refinement is itself). -/
theorem restore_find_selfTgt {p : Program} {H : List String} {Γ0 A : W2.Ctx}
    (hA : KW.Soundness.Ctx.GLe p A (Γ0.hold H)) {y : String} (hs : SelfTgt (Γ0.find y)) :
    SelfTgt ((W2.Ctx.restore A Γ0).find y) := by
  rcases SelfTgt.cases hs with hb | ⟨hn, hb⟩
  · obtain ⟨a, hf, ha⟩ := restore_find_some (p := p) y hA hb
    rw [hf]
    have ha' : KW.Soundness.Entry.GLe p a .other := by split at ha <;> exact ha
    cases a <;> simp_all [KW.Soundness.Entry.GLe, W2.Entry.restore, SelfTgt]
  · obtain ⟨a, hf, ha⟩ := restore_find_some (p := p) y hA hb
    rw [hf]
    have ha' : KW.Soundness.Entry.GLe p a (.selfS hn none) := by split at ha <;> exact ha
    cases a with
    | selfS g o =>
      simp only [KW.Soundness.Entry.GLe, KW.Soundness.Entry.SelfGLe] at ha'
      obtain ⟨rfl, ho, -⟩ := ha'
      cases o with
      | none => trivial
      | some _ => simp at ho
    | _ => exact absurd ha' id

/-- A capability the context with the guard's locals given back finds, `Γ0` finds. -/
theorem restore_find_cap {p : Program} {H : List String} {Γ0 A : W2.Ctx}
    (hA : KW.Soundness.Ctx.GLe p A (Γ0.hold H)) {y : String} {sg : W2.Sig}
    (hf : capSig ((W2.Ctx.restore A Γ0).find y) = some sg) : capSig (Γ0.find y) = some sg := by
  rcases (restore_find_rel (p := p) (H := H) y (mk := []) hA).2 with h | ⟨a, b, hb, h, ha⟩
  · rw [h] at hf; cases hf
  rw [h] at hf; rw [hb]
  rcases b with ⟨tb, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> cases a <;>
    (try split at ha) <;>
    simp_all [W2.Entry.restore, W2.Entry.hold, KW.Soundness.Entry.GLe, capSig]

/-- The simulation invariant where `runGuard` checks guard `g` (no guard outside it in force),
installed at `s1` after its install-time check from `s0` in `Γ0`, at an abort point `s` inside its
guarded expression whose record context `A`, cut to `Γ0`'s length, the abort's flow realizes:
`check₂`'s context for the guard on that record, `(Ctx.restore A Γ0).prune`. -/
theorem cut_inv {p : Program} {C : W2.Cert} {s0 s1 s : St} {g : GuardFrame} {Γ0 A : W2.Ctx}
    {cm0 : Int} {mk0 mkA : List Bool} {H : List String}
    (hi0 : Inv p C s0 Γ0 cm0 mk0) (hc1 : Ctl p s0 s1) (hw1 : WInv p s1) (hg0 : s1.ctx.guards = [])
    (h : GuardAt s1 g s) (hw : WInv p s) (hph : PendHi g s) (hk : s.known = s0.known)
    (hA : Corr p s (guardIn s.ctx g s.flow) (fun _ => False) cm0 (binds s0.ctx) A mkA)
    (hle : KW.Soundness.Ctx.GLe p A (Γ0.hold H)) (hAb : ABnd A)
    (hfl : ∀ cl, s.ctx.clause = some cl → cl.kind ≠ .raise → FrLive s)
    (hsty : ∀ cl, s.ctx.clause = some cl → s.ctx.selfTy = none) :
    Inv p C (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) (W2.Ctx.restore A Γ0).prune cm0 mkA := by
  have hb : binds (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx = binds s0.ctx := by
    rw [h.binds]; unfold KW.Refine.binds; rw [hc1.scopes]
  have hcl : (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx.clause = s0.ctx.clause :=
    h.clause.trans hc1.clause
  have hwi : (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx.withs = s0.ctx.withs :=
    h.withs.trans hc1.withs
  have hlev : (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx.level = s0.ctx.level :=
    h.level.trans hc1.level
  have hpe : (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx.pending = s0.ctx.pending :=
    h.pending.trans hc1.pending
  have hloc0 : LocExt s0 s := LocExt.trans ⟨hc1.locals.1, hc1.locals.2⟩ h.locals
  have hloc : LocExt s0 (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) :=
    ⟨hloc0.size, hloc0.same⟩
  have hlv : ∀ id, id < s0.ctx.locals.size →
      lvlOf (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) id = lvlOf s0 id :=
    fun id hid => LocExt.lvl hloc hid
  have hnl : ∀ c t, NameLv (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) c t → NameLv s0 c t := by
    intro c t; unfold NameLv; rw [hb, hcl]; exact id
  have hel : ∀ c O t fs, EscLv (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) c O t fs →
      EscLv s0 c O t fs := by
    intro c O t fs; unfold EscLv; rw [hb]; exact id
  have hng : ∀ id, ¬ Guarded (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) id :=
    fun id ⟨g', hg', _⟩ => by
      change g' ∈ s1.ctx.guards at hg'; rw [hg0] at hg'; cases hg'
  have hcr := corr_restore_held hA Γ0
  have hpr : (W2.Ctx.restore A Γ0).prune = W2.Ctx.restore A Γ0 := prune_of_bnd hA.locCtx hAb Γ0
  have hk' : (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).known = s0.known := hk
  refine { prog := hw.prog, mute := hw.mute, winv := winv_cutSt hw1 hw h hph, frag := hi0.frag,
           decl := hi0.decl, cont := hi0.cont, cert := by rw [hk']; exact hi0.cert,
           kinds := hi0.kinds, effs := hi0.effs, hnames := hi0.hnames, syn := hi0.syn, ops := hi0.ops,
           corr := ?_, live := guardIn_dead _ _ _, lvl := ?_, noself := ?_, nodup := ?_,
           pendK := ?_, self := ?_, selfF := ?_, known := ?_, guardLv := ?_, capLow := ?_,
           capLv := ?_, escLow := ?_, escLv := ?_, outLow := ?_, answers := ?_, capsU := ?_,
           withLow := hi0.withLow.of_eq hb hwi fun id hid => hlv id (hi0.winv.bindSz id hid),
           noHeld := fun _ => ((hi0.noHeld (hc1.guards.symm.trans hg0)).restore hle).prune,
           frLive := fun cl hcl hk => FrLive.cut hw (hfl cl hcl hk),
           clFr := clFr_mono hi0.clFr hcl (h.frame.trans hc1.frame)
             fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
           selfOut := hi0.selfOut.of_ctx (by show s.ctx.clause = _; rw [h.clause, hc1.clause])
             (by show s.ctx.withs.drop _ = _; rw [h.withs, hc1.withs]) }
  · rw [hb, hpr]
    exact corr_G (fun id hg => hng id hg)
      (Corr.ofCtx (s := s) (s' := cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) rfl rfl rfl hcr
        fun j _ hj hm => hj (by
          have e : binds s.ctx = (s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap
              List.reverse ++ binds (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)).ctx := by
            unfold KW.Refine.binds cutSt; rw [← List.flatMap_append, List.take_append_drop]
          rw [e, locIds_append]; exact List.mem_append_right _ hm))
  · rw [hlev]; exact hi0.lvl
  · rw [hb]; exact hi0.noself
  · rw [hb]; exact hi0.nodup
  · intro id hid; rw [hpe] at hid
    obtain ⟨l, hl, hk'⟩ := hi0.pendK id hid
    exact ⟨l, hloc.same id l hl, hk'⟩
  · intro cl h1 h2; rw [hpr]; rw [hcl] at h1
    exact restore_find_selfTgt hle (hi0.self cl h1 h2)
  · intro cl hcl'
    refine ⟨hsty cl hcl', fun hf => ?_⟩
    obtain ⟨hn, own, he⟩ := (hi0.selfF cl (hcl.symm.trans hcl')).2 hf
    obtain ⟨a, hf', ha⟩ := restore_find_some (p := p) "self" hle he
    have ha' : KW.Soundness.Entry.GLe p a (.selfS hn own) := by split at ha <;> exact ha
    cases a with
    | selfS g' o => obtain ⟨rfl, -, -⟩ := ha'; exact ⟨_, o, by rw [hpr, hf']; rfl⟩
    | _ => exact absurd ha' id
  · show KnownOK p C s.known; rw [hk]; exact hi0.known
  · intro g' hg'; change g' ∈ s1.ctx.guards at hg'; rw [hg0] at hg'; cases hg'
  · intro c t hn ht id hid; rw [hwi] at ht; rw [hb] at hid
    rw [hlv id (hi0.winv.bindSz id hid)]; exact hi0.capLow c t (hnl c t hn) ht id hid
  · intro c t hn ht; rw [hwi] at ht; rw [hlev]; exact hi0.capLv c t (hnl c t hn) ht
  · intro c O t fs hn ht id hid; rw [hwi] at ht; rw [hb] at hid
    rw [hlv id (hi0.winv.bindSz id hid)]; exact hi0.escLow c O t fs (hel c O t fs hn) ht id hid
  · intro c O t fs hn ht; rw [hwi] at ht; rw [hlev]; exact hi0.escLv c O t fs (hel c O t fs hn) ht
  · refine ⟨by rw [hlev]; exact hi0.outLow.1, fun id hid => ?_⟩
    rw [hb] at hid; rw [hlv id (hi0.winv.bindSz id hid)]; exact hi0.outLow.2 id hid
  · show AnswersOK s.known; rw [hk]; exact hi0.answers
  · intro x sg hf; rw [hpr] at hf; exact hi0.capsU x sg (restore_find_cap hle hf)

/-! ## The abort point's record, cut to the guard's install -/

/-- The guarded code's block locals are none of the install's bindings (`nodup`). -/
theorem GuardAt.inner_disj {s1 s : St} {g : GuardFrame} (h : GuardAt s1 g s)
    (hnd : (locIds (KW.Refine.binds s.ctx)).Nodup) {id : Nat} (hi : id ∈ innerIds s.ctx g) :
    id ∉ locIds (KW.Refine.binds s1.ctx) := by
  have hin : id ∈ locIds ((s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap List.reverse) := by
    simp only [innerIds, List.mem_flatMap, List.mem_filterMap] at hi
    obtain ⟨sc, hsc, ⟨x, b⟩, hx, hb⟩ := hi
    cases b with
    | loc j =>
      dsimp only at hb; cases hb
      exact locIds_of_mem (x := x) (List.mem_flatMap.mpr ⟨sc, hsc, List.mem_reverse.mpr hx⟩)
    | cap _ => dsimp only at hb; cases hb
  rw [h.binds_split, seq_locIds_append] at hnd
  exact fun h2 => (List.nodup_append.mp hnd).2.2 id hin id h2 rfl

/-- A relation over the bindings `bs1 ++ bs0` and a context `Γ1 ++ A` whose top `Γ1` pairs with
`bs1` entry by entry (no `self` in it) relates `bs0` to `A`, at a `cm` no higher, at the same
level map. -/
theorem corr_split {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat}
    {bs0 : List (String × Check.Binding)} {A : W2.Ctx} {mkA : List Bool} (bs1 : List (String × Check.Binding)) :
    ∀ {cm : Int} {Γ1 : W2.Ctx} {mk1 : List Bool},
      CorrN p s f G X ν cm (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mkA) → Γ1.length = bs1.length →
      mk1.length = bs1.length → (∀ e ∈ Γ1, e.1 ≠ "self") →
      ∃ cmb, cmb ≤ cm ∧ CorrN p s f G X ν cmb bs0 A mkA := by
  induction bs1 with
  | nil =>
    intro cm Γ1 mk1 h hl hm _
    match Γ1, mk1, hl, hm with
    | [], [], _, _ => exact ⟨cm, Int.le_refl _, h⟩
  | cons b bs1 ih =>
    intro cm Γ1 mk1 h hl hm hns
    cases Γ1 with
    | nil => simp at hl
    | cons e Γ1 =>
    cases mk1 with
    | nil => simp at hm
    | cons m mk1 =>
    have hl' : Γ1.length = bs1.length := by simpa using hl
    have hm' : mk1.length = bs1.length := by simpa using hm
    have hns' : ∀ e ∈ Γ1, e.1 ≠ "self" := fun e he => hns e (List.mem_cons_of_mem _ he)
    simp only [List.cons_append] at h
    cases h with
    | loc _ _ _ _ _ hr => exact ih hr hl' hm' hns'
    | masked _ _ hr => exact ih hr hl' hm' hns'
    | held _ _ _ hr => exact ih hr hl' hm' hns'
    | ref _ _ _ _ hr => exact ih hr hl' hm' hns'
    | cap h1 _ _ hr | inst h1 _ _ _ _ _ hr =>
      obtain ⟨cmb, hle, hc⟩ := ih hr hl' hm' hns'
      exact ⟨cmb, Int.le_trans hle h1, hc⟩
    | self _ _ _ | selfS _ _ _ _ => exact absurd rfl (hns _ List.mem_cons_self)

/-- Obligation (1) of step 8.4's guard runs: the flow an abort from `s` reaches guard `g` with
(`guardIn`) realizes, nothing guarded and at the install's `cm0`, the part `A` of the abort
point's context below the guarded code's own entries `Γ1`, where `A` refines the context `Γx` the
guarded code started in (`Ctx.GLe`, the levels and clause read off as there), `A` bounded (`ABnd`:
its borrows name only its own levels, so the level map below them is all its relation reads). -/
theorem cut_corr {p : Program} {s sx : St} {g : GuardFrame} {Gx G : Nat → Prop} {cm cm0 : Int}
    {bs1 bs0 : List (String × Check.Binding)} {Γ1 A Γx : W2.Ctx} {mk1 mk : List Bool}
    {f0 : Flow} (hx : Corr p sx f0 Gx cm0 bs0 Γx mk)
    (h : Corr p s s.flow G cm (bs1 ++ bs0) (Γ1 ++ A) (mk1 ++ mk))
    (hl : Γ1.length = bs1.length) (hm : mk1.length = bs1.length) (hns : ∀ e ∈ Γ1, e.1 ≠ "self")
    (hg : KW.Soundness.Ctx.GLe p A Γx) (hlv : ∀ id ∈ locIds bs0, lvlOf s id = lvlOf sx id)
    (hcl : s.ctx.clause = sx.ctx.clause) (hAb : ABnd A)
    (hin : ∀ id ∈ innerIds s.ctx g ++ innerPend s.ctx g ++ crossedNodes s.ctx g, id ∉ locIds bs0) :
    Corr p s (guardIn s.ctx g s.flow) (fun _ => False) cm0 bs0 A mk := by
  obtain ⟨_, -, h0⟩ := corr_split bs1 h hl hm hns
  have h1 := corr_flow_other h0 (f' := guardIn s.ctx g s.flow) (fun id hid => by
    rw [guardIn_get]
    split
    · exact absurd hid (hin id ‹_›)
    · rfl) (fun _ j _ ho => by rw [guardIn_orig]; exact ho) (fun _ _ hs => hs.lose fun id hw => by
      rw [guardIn_get] at hw; split at hw
      · cases hw
      · exact hw)
  have h2 := CorrN.X_mono (X' := DeadH p s (guardIn s.ctx g s.flow)) (fun _ hd => hd.keepAll
    (fun k j hj => by rw [guardIn_orig]; exact hj) fun j hj => by
      rw [guardIn_get]; split
      · rfl
      · exact hj) h1
  exact corr_G (fun _ h => h.elim) ((corr_recmN hx h2 hg hlv hcl).narrow
    (fun e he r hr k hk => by
      obtain ⟨y, e'⟩ := e; simp only at hr; subst hr; exact hAb y r he k hk)
    fun n hn => (nuOf_append_low hl hns n hn).symm)

/-- `cut_corr` at a point inside guard `g` installed at `s1`: the bindings split at the frame's
depth, the block locals none of the install's, nor the operands pending there (`pendFresh`). -/
theorem cut_corr_at {p : Program} {s1 s sx : St} {g : GuardFrame} {Gx G : Nat → Prop} {cm cm0 : Int}
    {Γ1 A Γx : W2.Ctx} {mk1 mk : List Bool} (hga : GuardAt s1 g s)
    {f0 : Flow} (hx : Corr p sx f0 Gx cm0 (binds s1.ctx) Γx mk)
    (h : Corr p s s.flow G cm (binds s.ctx) (Γ1 ++ A) (mk1 ++ mk))
    (hl : Γ1.length = ((s.ctx.scopes.take (s.ctx.scopes.length - g.depth)).flatMap List.reverse).length)
    (hm : mk1.length = Γ1.length) (hns : ∀ e ∈ Γ1, e.1 ≠ "self")
    (hnd : (locIds (binds s.ctx)).Nodup) (hpf : ∀ id ∈ s.ctx.pending, id ∉ locIds (binds s.ctx))
    (hg : KW.Soundness.Ctx.GLe p A Γx)
    (hlv : ∀ id ∈ locIds (binds s1.ctx), lvlOf s id = lvlOf sx id)
    (hcl : s.ctx.clause = sx.ctx.clause) (hAb : ABnd A) :
    Corr p s (guardIn s.ctx g s.flow) (fun _ => False) cm0 (binds s1.ctx) A mk := by
  have hin : ∀ id ∈ innerIds s.ctx g ++ innerPend s.ctx g ++ crossedNodes s.ctx g,
      id ∉ locIds (binds s1.ctx) := by
    intro id hid
    rcases List.mem_append.mp hid with hid | hid
    rotate_left
    · intro h2
      refine not_crossed (locIds_scopeIds ?_) hid
      rw [hga.binds_split, seq_locIds_append]; exact List.mem_append_right _ h2
    rcases List.mem_append.mp hid with hid | hid
    · exact hga.inner_disj hnd hid
    · intro h2
      apply hpf id (List.mem_of_mem_take hid)
      rw [hga.binds_split, seq_locIds_append]; exact List.mem_append_right _ h2
  rw [hga.binds_split] at h
  exact cut_corr hx h hl (hm.trans hl) hns hg hlv hcl hAb hin

/-! ## The path recorded after a crossed guard's run -/

/-- Every local at or below `t` keeps its ownership in `unwind`'s last loop (`KillAbove`). -/
theorem corr_kill_low {p : Program} {s : St} {f st : Flow} {X : Nat → Prop} {ν : Nat → Option Nat}
    {cm t : Int} {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f (fun _ => False) X ν cm bs Γ mk) (hk : KillAbove s.ctx.locals t f st)
    (hlow : ∀ id ∈ locIds bs, lvlOf s id ≤ t) :
    CorrN p s st (fun _ => False) X ν cm bs Γ mk :=
  corr_flow_other h (fun id hid => hk.2.1 id fun l hl => by
    have := hlow id hid
    simpa [lvlOf, Array.getD_eq_getD_getElem?, hl] using this) (fun _ j _ ho => by rw [hk.orig]; exact ho)
    fun _ _ hs => hs.lose hk.1

/-- Unwinding to `t` after a crossed guard ran keeps a relation of what the guard left with its
context, where that context owes nothing down to the target `c` (`abortFreeTo`, check₂'s demand
on the guard's output) and every local above `t` is bound below `c` (inside its `with`). -/
theorem corr_kill {p : Program} {s : St} {f st : Flow} {t : Int} {c : String}
    (hk : KillAbove s.ctx.locals t f st) (hcs : c ≠ "self") :
    ∀ {cm : Int} {bs : List (String × Check.Binding)} {Γ : W2.Ctx} {mk : List Bool},
    Corr p s f (fun _ => False) cm bs Γ mk → W2.Ctx.abortFreeTo p Γ c = true → NoHeld Γ →
    (locIds bs).Nodup →
    (∀ id ∈ locIds bs, t < lvlOf s id → id ∈ locIds (bs.takeWhile (·.1 != c))) →
    Corr p s st (fun _ => False) cm bs Γ mk := by
  intro cm bs Γ mk h
  unfold Corr at h ⊢
  generalize nuOf bs Γ = ν at h ⊢
  -- at the target, everything left is at or below `t`
  have atC : ∀ {cm : Int} {y : String} {b : Check.Binding} {bs : List (String × Check.Binding)} {Γ : W2.Ctx}
      {mk : List Bool}, (y == c) = true →
      CorrN p s f (fun _ => False) (DeadH p s f) ν cm ((y, b) :: bs) Γ mk →
      (∀ id ∈ locIds ((y, b) :: bs), t < lvlOf s id →
        id ∈ locIds (((y, b) :: bs).takeWhile (·.1 != c))) →
      CorrN p s st (fun _ => False) (DeadH p s st) ν cm ((y, b) :: bs) Γ mk :=
    fun {_ y _ _ _ _} hy h hpos =>
    CorrN.X_mono (fun _ hd => hd.killAbove hk) <| corr_kill_low h hk fun id hid => Int.not_lt.mp fun hlt => by
      have := hpos id hid hlt
      have hyc : y = c := by simpa using hy
      simp [hyc, locIds] at this
  induction h with
  | nil => intros; exact .nil _
  | @loc cm y id t' o bs' Γ' mk' hl hlv ho hg hcp hr ih =>
    intro haf hnh hnd hpos
    by_cases hy : (y == c) = true
    · exact atC hy (.loc hl hlv ho hg hcp hr) hpos
    have hy' : (y == c) = false := by simpa using hy
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    simp only [locIds, List.nodup_cons] at hnd
    refine .loc hl hlv ⟨fun hw => ho.1 (hk.1 id hw), fun hmd ho' => ?_⟩ (fun h => h) hcp
      (ih haf.2 hnh.tail hnd.2 fun j hj hlt => ?_)
    · subst ho'; simp [W2.Entry.guarded, hmd] at haf
    · have := hpos j (by simp [locIds, hj]) hlt
      have hy2 : (y != c) = true := by simpa using hy
      simp only [List.takeWhile_cons, hy2, ↓reduceIte, locIds, List.mem_cons] at this
      rcases this with rfl | h
      · exact absurd hj hnd.1
      · exact h
  | @masked cm y id t' bs' Γ' mk' hl hlv hr ih =>
    intro haf hnh hnd hpos
    by_cases hy : (y == c) = true
    · exact atC hy (.masked hl hlv hr) hpos
    have hy' : (y == c) = false := by simpa using hy
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    simp only [locIds, List.nodup_cons] at hnd
    refine .masked hl hlv (ih haf.2 hnh.tail hnd.2 fun j hj hlt => ?_)
    have := hpos j (by simp [locIds, hj]) hlt
    have hy2 : (y != c) = true := by simpa using hy
    simp only [List.takeWhile_cons, hy2, ↓reduceIte, locIds, List.mem_cons] at this
    rcases this with rfl | h
    · exact absurd hj hnd.1
    · exact h
  | @ref cm y id r b bs' Γ' mk' hl hlv hrr hφ hr ih =>
    intro haf hnh hnd hpos
    by_cases hy : (y == c) = true
    · exact atC hy (.ref hl hlv hrr hφ hr) hpos
    have hy' : (y == c) = false := by simpa using hy
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    simp only [locIds, List.nodup_cons] at hnd
    have hφ' := hφ.keep hl.lt fun _ j _ ho => by rw [hk.orig]; exact ho
    refine .ref hl hlv hrr ⟨hφ'.1, hφ'.2.1, hφ'.2.2.1, fun hb hs => (hφ'.2.2.2.1 hb hs).killAbove hk, hφ'.2.2.2.2⟩
      (ih haf.2 hnh.tail hnd.2 fun j hj hlt => ?_)
    have := hpos j (by simp [locIds, hj]) hlt
    have hy2 : (y != c) = true := by simpa using hy
    simp only [List.takeWhile_cons, hy2, ↓reduceIte, locIds, List.mem_cons] at this
    rcases this with rfl | h
    · exact absurd hj hnd.1
    · exact h
  | held =>
    intro _ hnh
    exact absurd List.mem_cons_self (hnh _ _)
  | @cap cm cm' y ci sg bs' Γ' mk' h1 h2 h3 hr ih =>
    intro haf hnh hnd hpos
    by_cases hy : (y == c) = true
    · exact atC hy (.cap h1 h2 h3 hr) hpos
    have hy' : (y == c) = false := by simpa using hy
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    have hy2 : (y != c) = true := by simpa using hy
    refine .cap h1 h2 h3 (ih haf.2 hnh.tail (by simpa [locIds] using hnd) fun j hj hlt => ?_)
    have := hpos j (by simpa [locIds] using hj) hlt
    simpa [List.takeWhile_cons, hy2, locIds] using this
  | @inst cm cm' y ci i bs' Γ' mk' h1 h2 h3 h4 h5 h6 hr ih =>
    intro haf hnh hnd hpos
    by_cases hy : (y == c) = true
    · exact atC hy (.inst h1 h2 h3 h4 h5 h6 hr) hpos
    have hy' : (y == c) = false := by simpa using hy
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    have hy2 : (y != c) = true := by simpa using hy
    refine .inst h1 h2 h3 h4 h5 h6 (ih haf.2 hnh.tail (by simpa [locIds] using hnd) fun j hj hlt => ?_)
    have := hpos j (by simpa [locIds] using hj) hlt
    simpa [List.takeWhile_cons, hy2, locIds] using this
  | @self cm cm' bs' Γ' mk' h1 h2 hr ih =>
    intro haf hnh hnd hpos
    have hy' : ("self" == c) = false := by simpa using fun h => hcs h.symm
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    exact .self h1 h2 (ih haf.2 hnh.tail hnd hpos)
  | @selfS cm cm' hn own bs' Γ' mk' h1 h2 h3 hr ih =>
    intro haf hnh hnd hpos
    have hy' : ("self" == c) = false := by simpa using fun h => hcs h.symm
    simp only [W2.Ctx.abortFreeTo, hy', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haf
    exact .selfS h1 h2 (h3.lose hk.1) (ih haf.2 hnh.tail hnd hpos)

/-- `corr_kill`'s position premise from `Inv.withLow`: a local above the level of a `with`'s
capability `c` is bound below `c`. -/
theorem withLow_pos {s : St} (hwl : WithLow s) {c : String} {ci : Check.CapInfo}
    (hf : ((binds s.ctx).find? (·.1 == c)).map (·.2) = some (.cap ci)) (ht : ci.level ∈ s.ctx.withs)
    {id : Nat} (hid : id ∈ locIds (binds s.ctx)) (hlt : ci.level < lvlOf s id) :
    id ∈ locIds ((binds s.ctx).takeWhile (·.1 != c)) := by
  obtain ⟨⟨x, b⟩, hb, hbe⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨hpb, pre, post, heq, hpre⟩ := List.find?_eq_some_iff_append.mp hb
  dsimp only at hbe; subst hbe
  have hx : x = c := by simpa using hpb
  subst hx
  have htw : (binds s.ctx).takeWhile (·.1 != x) = pre := by
    rw [heq, List.takeWhile_append_of_pos fun a ha => by simpa using hpre a ha]
    simp
  rw [htw]
  rw [heq, locIds_append] at hid
  rcases List.mem_append.mp hid with h | h
  · exact h
  · exact absurd (hwl pre x ci post heq ht id (by simpa [locIds] using h)) (Int.not_le.mpr hlt)

/-! ## The guard in force, as the simulation sees it -/


/-- The stack invariant's use at a point inside the guarded code, whose install part `A` is
bounded (`CutOK`): the simulation invariant where `runGuard` checks `g`, at `check₂`'s context
for the guard on the point's context cut to the install (`A`), from the point's own invariant
(`cut_corr_at`, then `cut_inv`). -/
theorem GInst.cutInv {p : Program} {C : W2.Cert} {g : GuardFrame} {s s0 s1 : St} {Γ Γ0 : W2.Ctx}
    {mk mk0 : List Bool} {cm cm0 : Int} {H : List String}
    (hg : GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H) (hi : Inv p C s Γ cm mk)
    (hgs : s.ctx.guards = [g]) {Γ1 A : W2.Ctx} (hL : Γ = Γ1 ++ A) (hlen : A.length = Γ0.length)
    (hAb : ABnd A) :
    KW.Soundness.Ctx.GLe p A (Γ0.hold H) ∧
      Inv p C (cutSt s g s1.ctx.guards (guardIn s.ctx g s.flow)) (W2.Ctx.restore A Γ0).prune cm0 mk0 := by
  obtain ⟨Γ1', A', mk1, hΓ, rfl, hl, hm, hns, hle⟩ := hg.split
  subst hΓ
  have hlA : A'.length = Γ0.length := by
    rw [KW.Soundness.Ctx.GLe.length hle]; simp [W2.Ctx.hold]
  obtain ⟨rfl, rfl⟩ := List.append_inj' hL (hlA.trans hlen.symm)
  obtain ⟨f0, G0, hx⟩ := hg.start
  have hA := cut_corr_at hg.at_ hx hi.corr hl hm hns hi.nodup hi.winv.pendFresh hle
    (fun id hid => LocExt.lvl hg.at_.locals (hg.winv1.bindSz id hid)) hg.at_.clause hAb
  have hb : binds s1.ctx = binds s0.ctx := by unfold KW.Refine.binds; rw [hg.ctl1.scopes]
  rw [hb] at hA
  have hph : PendHi g s := by
    rcases hi.winv.stack with h0 | ⟨g', _, hgs', -, -, -, -, -, hph⟩
    · rw [hgs] at h0; cases h0
    · rw [hgs] at hgs'; cases hgs'; exact hph
  exact ⟨hle,
    cut_inv hg.inv0 hg.ctl1 hg.winv1 hg.guards1 hg.at_ hi.winv hph hg.known hA hle hAb hi.frLive
      fun cl h => (hi.selfF cl h).1⟩

/-- The guard in force's block simulates from the cut state of every state an edge check at an
abort point reaches: the point's `Inv` carried to the check's state, `GInst.cutInv` there, and
`SimB` at the cut state on the record's context with the guard's locals given back, where the
guard's names are visible (`GInst.inst`, `vis_restore`). -/
theorem cutB_of {p : Program} {C : W2.Cert} {n : Nat} (hB : SimB p C n) : CutB p C n := by
  intro s Γ cm mk hi hΓm hΓi hf a hca hwa hfa hfl g hg _ hq g' hg' s0 s1 Γ0 cm0 mk0 H hgi Γ1 A hL hlen hcut
  rw [hg] at hg'
  cases hg'
  have hpk : ∀ id ∈ a.ctx.pending, ∃ l, a.ctx.locals[id]? = some l ∧ l.kind = .pending := by
    intro id hid
    rw [hca.pending] at hid
    obtain ⟨l, hl, hk⟩ := hi.pendK id hid
    exact ⟨l, hca.locals.same id l hl, hk⟩
  have hcorr : Corr p a a.flow (Guarded a) cm (binds s.ctx) Γ mk := by
    rw [hfa]
    exact corr_G (fun id ⟨g', hg', h⟩ => ⟨g', by rw [← hca.guards]; exact hg', h⟩)
      (corr_ext hca.locals hca.clause hca.frame hi.corr
        (fun _ _ h => by unfold KW.Refine.binds at h ⊢; rwa [hca.scopes]) (hh := hca.hdr))
  have hia := call_inv_step hi (call_LR.of_ctl hca) hwa hcorr (by rw [hfa]; exact hi.live)
    (KW.Soundness.Ctx.GLe.refl _) hpk hfl
  obtain ⟨hle, hic⟩ := hgi.cutInv hia hg hL hlen hcut.1
  rw [hgi.guards1] at hic
  have hgm : g ∈ s.ctx.guards := by rw [← hca.guards, hg]; exact List.mem_singleton_self g
  obtain ⟨hcs, hsy, hbf, hvis⟩ := hgi.inst
  have hpr : (W2.Ctx.restore A Γ0).prune = W2.Ctx.restore A Γ0 := by
    have h := hia.corr.locCtx
    rw [hL] at h
    have h' := h.drop Γ1.length
    rw [List.drop_left] at h'
    exact prune_of_bnd h' hcut.1 Γ0
  have hvr : Vis (W2.Ctx.restore A Γ0).prune mk0 g.body := by
    rw [hpr]; exact vis_restore hle hvis
  obtain ⟨Γ1', A', mk1, hΓ', hmk, -, hml, -, hle'⟩ := hgi.split
  have hlA : A'.length = A.length := by
    rw [KW.Soundness.Ctx.GLe.length hle', hlen]; simp [W2.Ctx.hold]
  obtain ⟨rfl, rfl⟩ := List.append_inj' (hL.symm.trans hΓ') hlA.symm
  have hmlen : mk0.length = A.length := by
    have h := hi.corr.len
    rw [hΓ', hmk] at h
    simp only [List.length_append] at h
    omega
  have hmc : MaskCl (Γ1 ++ A) (mk1 ++ mk0) := by rw [← hΓ', ← hmk]; exact hΓm
  have hcl : s0.ctx.clause = a.ctx.clause := by
    rw [hgi.at_.clause, hgi.ctl1.clause]
  have hGI : GImm (cutSt a g [] (guardIn a.ctx g a.flow)) (W2.Ctx.restore A Γ0).prune mk0
      (hasGuard g.body) (bfree g.body) (Check.takesPayload g.body) := by
    refine ⟨MaskCl.prune (MaskCl.restore Γ0 (MaskCl.cut hmc hmlen hcut.1)), fun ⟨_, hc⟩ => ?_,
      fun h => absurd rfl h, fun _ => (hgi.nsf.hold.gle hle').restore.prune⟩
    have hc' : a.ctx.clause ≠ none := hc
    refine ⟨hbf (by rw [hcl]; exact hc'), ?_⟩
    have h := hΓi (by rw [← hca.clause]; exact hc')
    rw [hL] at h
    have h' := h.drop Γ1.length
    rw [List.drop_left] at h'
    rw [hpr]; exact h'.restore Γ0
  obtain ⟨og, hog, hpo, -⟩ := hB g.body (hf g hgm) _ _ cm0 mk0 hcs hsy hgi.args hvr
    (AsgOK.cut hcut.2 Γ0) hGI hic (GH.nil rfl) hq
  exact ⟨hle, og, hog, hpo, hic⟩


end KW.Refine
