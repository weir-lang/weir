/-
`noalias` on the proved fragments (core.md §8.24, model/KW/Semantics.lean `naNote`, `naEnter`,
`naEndCell`): the machine facts `WfState.acts` (`NaOK`) and `WfState.noalias` are kept by.

A marked parameter of `Frag` is an `&T` one (`tyW4` has no `&mut`), so every live activation is
`noalias readonly` and a hit needs a recorded write meeting its referent (`Act.hitWith`). A read
records reads only (`naOK_read`); a write or move of a place meeting no live activation's referent
records nothing (`naOK_write`); an entry adds activations with nothing recorded (`naOK_enter`); a
cell's end drops activations (`naOK_endCell`). The step files supply the one semantic fact,
that a place written meets no live activation's referent.
-/
module

public import KW.Soundness.Wp
public import KW.Soundness.Static

@[expose] public section

namespace KW.Soundness

open KW.W2

/-- A read keeps `NaOK` and notes no hit. -/
theorem naOK_read {s : State} {l : Loc} {via : Nat} (hok : NaOK s) (hn : s.noalias = none) :
    NaOK (naNote s l via false) ∧ (naNote s l via false).noalias = none := by
  unfold naNote
  split
  · exact ⟨hok, hn⟩
  · refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hro, hseen, hroot⟩ := hok b hb
      unfold Act.record
      dsimp only
      split
      · refine ⟨hro, fun e he => ?_, hroot⟩
        rcases List.mem_append.mp he with he | he
        · exact hseen e he
        · rw [List.mem_singleton.mp he]
      · exact ⟨hro, hseen, hroot⟩
    · simp only [hn, Option.map_eq_none_iff, List.find?_eq_none]
      intro a ha
      have hw : a.hitWith l (descends s.parent a.tag via via) false = false := by
        simp only [Act.hitWith, Bool.or_false, List.any_eq_false]
        rintro ⟨y, b, w⟩ he
        have hw : w = false := (hok a ha).2.1 _ he
        simp [hw]
      simp [hw]

/-- A write or move of a place meeting no live activation's referent changes nothing. -/
theorem naOK_write {s : State} {l : Loc} {via : Nat}
    (hm : ∀ a ∈ s.acts, l.meets a.loc = false) : naNote s l via true = s := by
  unfold naNote
  split
  · rfl
  · have hr : s.acts.map (Act.record s.parent l via true) = s.acts :=
      (List.map_congr_left (g := id) fun a ha => by simp [Act.record, hm a ha]).trans (List.map_id _)
    have hf : s.acts.find? (fun a => l.meets a.loc &&
        a.hitWith l (descends s.parent a.tag via via) true) = none :=
      List.find?_eq_none.mpr fun a ha => by simp [hm a ha]
    rw [hr, hf]
    dsimp only
    cases hna : s.noalias <;> (simp only [Option.map_none]; rw [← hna])

/-- Every cell of `cs` that holds a borrow holds one of a `NaRoot` referent: what `naEnter`
watches (`ExtR`: a parameter's referent is a cell or a payload of one). -/
def ParamsRoot (s : State) (cs : List Nat) : Prop :=
  ∀ c ∈ cs, ∀ cell l ep w, s.cells[c]? = some cell → cell.val = some (.ref l ep w) → NaRoot s l

/-- `naEnter`'s steps, from a state differing from `s0` in cells, parent and activations only. -/
private theorem wp_naEnter_ok {who : String} {s0 : State} :
    ∀ {ps : List Param} {cs : List Nat} {s : State}, (∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u) →
      ParamsRoot s cs → NaOK s → s.noalias = none →
      (∃ cells parent acts, s = { s0 with cells, parent, acts }) →
      WP (naEnter who ps cs) s fun _ s' => NaOK s' ∧ s'.noalias = none ∧
        ∃ cells parent acts, s' = { s0 with cells, parent, acts }
  | [], _, _, _, _, hok, hn, hs => by unfold naEnter; exact ⟨hok, hn, hs⟩
  | _ :: _, [], _, _, _, hok, hn, hs => by unfold naEnter; exact ⟨hok, hn, hs⟩
  | q :: ps, c :: cs, s, hps, hl, hok, hn, hs => by
    have ih := @wp_naEnter_ok who s0 ps cs
    have hps' : ∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u := fun q' hq => hps q' (List.mem_cons_of_mem _ hq)
    have hl' : ParamsRoot s cs := fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
    obtain ⟨cl, pa, ac, rfl⟩ := hs
    unfold naEnter
    rw [wp_bind, wp_get]
    dsimp only
    split
    · rename_i ro hro
      have hro' : ro = true := by
        have hq := hps q List.mem_cons_self
        unfold paramAlias at hro
        split at hro
        · split at hro <;> simp_all
        · rename_i u hu; exact absurd hu (hq u)
        · cases hro
      subst hro'
      rw [wp_bind]
      refine wp_cellAt c fun cell hcell => ?_
      split
      · rename_i l a w hv
        have hrl : NaRoot _ l := hl c List.mem_cons_self cell l a w hcell hv
        unfold naFresh
        rw [wp_bind, wp_modifyGet, wp_bind]
        refine wp_modifyCell _ _ ?_
        rw [wp_bind, wp_modify]
        refine ih hps' ?_ ?_ hn ⟨_, _, _, rfl⟩
        · intro c' hc' cell' l' ep' w' hc'' hv'
          change (upd cl c _)[c']? = some cell' at hc''
          rw [getElem?_upd] at hc''
          split at hc''
          · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hc''
            simp only [Option.some.injEq, Value.ref.injEq] at hv'
            rw [← hv'.1]; exact hrl
          · exact hl' c' hc' cell' l' ep' w' hc'' hv'
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hok x hx
          · rw [List.mem_singleton.mp hx]
            exact And.intro rfl (And.intro (fun _ he => nomatch he) hrl)
      · exact ih hps' hl' hok hn ⟨_, _, _, rfl⟩
    · exact ih hps' hl' hok hn ⟨_, _, _, rfl⟩

/-- An activation's entry keeps `NaOK` when every parameter native code may mark is an `&T` one
and every parameter cell holding a borrow holds one of a cell or a payload of one (`ParamsRoot`),
and notes no hit; it changes only the parameters' cells' values (their tags), `parent` and
`acts`. -/
theorem naOK_enter {who : String} {ps : List Param} {cs : List Nat} {s s' : State}
    (hps : ∀ q ∈ ps, ∀ u, q.ty ≠ .refMut u) (hl : ParamsRoot s cs) (hok : NaOK s)
    (hn : s.noalias = none) (he : naEnter who ps cs s = .ok ((), s')) :
    NaOK s' ∧ s'.noalias = none ∧
      s' = { s with cells := s'.cells, parent := s'.parent, acts := s'.acts } := by
  have h := wp_naEnter_ok (who := who) (s0 := s) (cs := cs) hps hl hok hn ⟨_, _, _, rfl⟩
  unfold WP at h
  rw [he] at h
  obtain ⟨h1, h2, _, _, _, rfl⟩ := h
  exact ⟨h1, h2, rfl⟩

/-- A write or move of field `f` of an active instance meets no live activation's referent
(`NaRoot`: a cell, a payload of one, or handler state of an instance no longer active, or a field
no write or move is of), where the field is `mut` or of a non-copy type. -/
theorem naOK_meets_field {s : State} (hok : NaOK s) {i : Nat} {inst : Inst}
    (hi : s.insts[i]? = some inst) (hact : inst.active = true) {f : String}
    (hw : ∀ h caps, inst.kind = .user h caps →
      f ∈ h.mutFields ∨ ∃ q ∈ h.fields, q.name = f ∧ copyTy s.prog q.ty = false) :
    ∀ a ∈ s.acts, (Loc.field i f).meets a.loc = false := by
  intro a ha
  rcases (hok a ha).2.2 with ⟨c, h | ⟨x, j, h⟩⟩ | ⟨i', f', hl, hd⟩
  · rw [h]; simp [Loc.meets, Loc.within, Loc.eqb]
  · rw [h]; simp [Loc.meets, Loc.within, Loc.eqb]
  · have hne : i ≠ i' ∨ f ≠ f' := by
      by_cases hii : i = i'
      · subst hii
        refine .inr fun hff => ?_
        subst hff
        rcases hd with ⟨inst', hi', hdead⟩ | ⟨inst', h, caps, hi', hk, hm, hc⟩
        · rw [hi] at hi'; cases hi'; rw [hact] at hdead; cases hdead
        · rw [hi] at hi'; cases hi'
          rcases hw h caps hk with hw | ⟨q, hq, hqn, hqc⟩
          · exact hm hw
          · rw [hc q hq hqn] at hqc; cases hqc
      · exact .inl hii
    rcases hl with h | ⟨x, j, h⟩ <;> rw [h] <;> rcases hne with hne | hne <;>
      simp [Loc.meets, Loc.within, Loc.eqb, hne, Ne.symm hne]

/-- What `NaRoot` reads of the instances is kept: each instance stays with its kind, an inactive
one stays inactive (only `capArg` activates, an instance it just made), and the program is the
same. -/
def NaKeep (s s' : State) : Prop :=
  s'.prog = s.prog ∧ ∀ (i : Nat) (inst : Inst), s.insts[i]? = some inst →
    ∃ inst', s'.insts[i]? = some inst' ∧ inst'.kind = inst.kind ∧
      (inst.active = false → inst'.active = false)

theorem NaKeep.of_insts {s s' : State} (hi : s'.insts = s.insts) (hp : s'.prog = s.prog) :
    NaKeep s s' := ⟨hp, fun _ inst h => ⟨inst, hi ▸ h, rfl, id⟩⟩

/-- An update of instance `j` keeping its kind, and an inactive instance inactive. -/
theorem NaKeep.upd {s s' : State} {j : Nat} {f : Inst → Inst} (hs : s'.insts = upd s.insts j f)
    (hp : s'.prog = s.prog) (hk : ∀ x : Inst, (f x).kind = x.kind)
    (hf : ∀ x : Inst, x.active = false → (f x).active = false) : NaKeep s s' := by
  refine ⟨hp, fun i inst hi => ?_⟩
  rw [hs, getElem?_upd, hi]
  split
  · exact ⟨f inst, rfl, hk inst, hf inst⟩
  · exact ⟨inst, rfl, rfl, id⟩

/-- Appending instances. -/
theorem NaKeep.append {s s' : State} {l : List Inst} (hs : s'.insts = s.insts ++ l)
    (hp : s'.prog = s.prog) : NaKeep s s' := by
  refine ⟨hp, fun i inst hi => ⟨inst, ?_, rfl, id⟩⟩
  rw [hs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]

theorem NaKeep.trans {s s' s'' : State} (h1 : NaKeep s s') (h2 : NaKeep s' s'') : NaKeep s s'' := by
  refine ⟨h2.1.trans h1.1, fun i inst hi => ?_⟩
  obtain ⟨inst', hi', hk', ha'⟩ := h1.2 i inst hi
  obtain ⟨inst'', hi'', hk'', ha''⟩ := h2.2 i inst' hi'
  exact ⟨inst'', hi'', hk''.trans hk', fun h => ha'' (ha' h)⟩

/-- `NaRoot` reads only what `NaKeep` keeps. -/
theorem NaRoot.mono {s s' : State} {l : Loc} (h : NaRoot s l) (hk : NaKeep s s') : NaRoot s' l := by
  rcases h with h | ⟨i, f, hl, hd⟩
  · exact .inl h
  · refine .inr ⟨i, f, hl, ?_⟩
    rcases hd with ⟨inst, hi, ha⟩ | ⟨inst, h, caps, hi, hkd, hm, hc⟩
    · obtain ⟨inst', hi', -, ha'⟩ := hk.2 i inst hi
      exact .inl ⟨inst', hi', ha' ha⟩
    · obtain ⟨inst', hi', hk', -⟩ := hk.2 i inst hi
      exact .inr ⟨inst', h, caps, hi', hk'.trans hkd, hm, by rw [hk.1]; exact hc⟩

/-- `NaOK` over the same activations, where `NaKeep` keeps what `NaRoot` reads. -/
theorem NaOK.mono {s s' : State} (h : NaOK s) (ha : s'.acts = s.acts) (hk : NaKeep s s') :
    NaOK s' := fun a hm => by
  obtain ⟨h1, h2, h3⟩ := h a (ha ▸ hm)
  exact ⟨h1, h2, h3.mono hk⟩

/-- A cell's end keeps `NaOK`. -/
theorem naOK_endCell {s : State} {c : Nat} (hok : NaOK s) :
    NaOK (if s.acts.any (·.cell == c) then { s with acts := s.acts.filter (·.cell != c) } else s) := by
  split
  · exact fun a ha => hok a (List.mem_filter.mp ha).1
  · exact hok

/-- Dropping activations keeps `NaOK` (`endCells`' `naEndCell`). -/
theorem NaOK.filter {s s' : State} {f : Act → Bool} (h : NaOK s) (hs : s'.acts = s.acts.filter f)
    (hk : NaKeep s s' := by exact NaKeep.of_insts rfl rfl) : NaOK s' :=
  fun a ha => by
    obtain ⟨h1, h2, h3⟩ := h a (List.mem_filter.mp (hs ▸ ha)).1
    exact ⟨h1, h2, h3.mono hk⟩

/-! ### `KTy`'s pins (`PinWalk`) -/

section

variable {p : Program} {C : Cert}

/-- What `KTy` of `f :: k` gives of the stack below `f`: `f`'s own pin, the rest typed at a
watermark not above `w`, or the rest's `PinWalk` at `w`. -/
theorem kty_tail {σ : Store} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
    {w n : Nat} {f : Frame} {k : List Frame} (h : KTy p C σ Γ env T os ab w n (f :: k)) :
    (∃ cs c, f.params? = some cs ∧ cs.head? = some c ∧ c ≤ w) ∨
    (∃ Γ' env' T' os' ab' w' n', w' ≤ w ∧ KTy p C σ Γ' env' T' os' ab' w' n' k) ∨
    PinWalk σ k w := by
  cases f with
  | let_ =>
    simp only [KTy] at h
    obtain ⟨-, _, -, -, _, _, _, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | seq | if_ | match_ =>
    simp only [KTy] at h
    obtain ⟨-, -, _, _, _, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | binR =>
    simp only [KTy] at h
    obtain ⟨-, -, _, _, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | cells =>
    simp only [KTy] at h
    rcases h with ⟨_, _, -, -, hk⟩ | ⟨-, hk⟩ <;>
      exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | binL | event =>
    simp only [KTy] at h
    obtain ⟨_, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | args =>
    simp only [KTy] at h
    obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | destroyList =>
    simp only [KTy] at h
    obtain ⟨-, -, -, -, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | project | glueFields | alloc | allocated | reclaim | release | trapped =>
    simp only [KTy] at h
  | call cs =>
    simp only [KTy] at h
    obtain ⟨-, hpin, -, _, _, _, _, _, _, -, -, -, -, hwc, -, -, -, -, -, hk⟩ := h
    cases hc : cs.head? with
    | some c => exact .inl ⟨cs, c, rfl, hc, hpin c hc⟩
    | none => exact .inr (.inl ⟨_, _, _, _, _, _, _, hwc, hk⟩)
  | guard =>
    simp only [KTy] at h
    obtain ⟨_, _, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | cleanup =>
    simp only [KTy] at h
    exact .inr (.inr h.2.2.2.2)
  | dropBody =>
    simp only [KTy] at h
    obtain ⟨-, -, _, _, _, _, -, -, -, -, hwc, -, -, -, hk⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, hwc, hk⟩)
  | withBody =>
    simp only [KTy] at h
    obtain ⟨-, _, _, _, -, -, -, hk⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | withOuter =>
    simp only [KTy] at h
    obtain ⟨⟨_, _, _, _, -, -, -, -, -, -, -, -, -, _, -, -, _, _, -, hk⟩, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | «finally» =>
    simp only [KTy] at h
    obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, hwc, -, -, -, -, -, hk⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, hwc, hk⟩)
  | clause i op cs ex =>
    simp only [KTy] at h
    rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, hpin, hns, hs⟩
    · exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
    · cases hc : cs.head? with
      | some c => exact .inl ⟨cs, c, rfl, hc, hpin c hc⟩
      | none =>
        have hcs : cs = [] := by cases cs <;> simp_all
        by_cases hsp : SuspAt σ.insts i op
        · obtain ⟨-, b, hb, -⟩ := hs hsp
          rw [hcs] at hb; cases hb
        · obtain ⟨-, _, _, _, _, _, _, -, -, -, -, hwc, -, -, -, -, hk⟩ := hns hsp
          exact .inr (.inl ⟨_, _, _, _, _, _, _, hwc, hk⟩)
  | terminal =>
    simp only [KTy] at h
    exact .inr (.inr h.2.2.2)
  | abort =>
    simp only [KTy] at h
    exact .inr (.inr h.2.2)
  | resume =>
    simp only [KTy] at h
    obtain ⟨-, ⟨_, _, hk⟩, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)
  | resumeRet =>
    simp only [KTy] at h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, h⟩)
  | assign =>
    simp only [KTy] at h
    obtain ⟨-, _, _, hk, -⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩)

/-- A frame `PinQ` holds of, typed at the stack's top, is pinned: its first parameter cell is at
most the watermark (a resumed clause's binder holds no continuation, `InertCells`). -/
theorem kty_pinQ {σ : Store} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
    {w n : Nat} {g : Frame} {k : List Frame} (h : KTy p C σ Γ env T os ab w n (g :: k))
    (hq : PinQ σ g) : ∃ cs c, g.params? = some cs ∧ cs.head? = some c ∧ c ≤ w := by
  cases g with
  | call cs =>
    simp only [KTy] at h
    obtain ⟨-, hpin, -⟩ := h
    simp only [PinQ] at hq
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hq
    exact ⟨_, c, rfl, rfl, hpin c rfl⟩
  | clause i op cs ex =>
    simp only [KTy] at h
    simp only [PinQ] at hq
    obtain ⟨hne, hq⟩ := hq
    rcases h with ⟨hsp, -, hin, -⟩ | ⟨-, -, -, hpin, -⟩
    · exfalso
      rcases hq with hq | ⟨b, c, hb, cell, hcb, hv⟩
      · exact hq hsp
      · obtain ⟨cell', hc', hsafe⟩ := (hin b (List.mem_of_getLast? hb)).1
        rw [hcb] at hc'; cases hc'
        exact (hsafe _ hv).1
    · obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨_, c, rfl, rfl, hpin c rfl⟩
  | _ => simp [PinQ] at hq

/-- A stack `KTy` types at watermark `w` has `PinWalk` at `w`: walking down from its top, each
frame passes on to a stack typed at a watermark not above `w`, until a pinned exit frame, or a frame
carrying `PinWalk` for what is below it. -/
theorem kty_pinWalk_at {σ : Store} : ∀ {pre : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
    {os : List Node} {ab : Bool} {w n : Nat} {g : Frame} {post : List Frame} {r : Nat},
    KTy p C σ Γ env T os ab w n (pre ++ g :: post) → PinQ σ g → CellsAbove r (pre ++ [g]) → r < w
  | [], _, _, _, _, _, _, _, g, post, r, h, hq, hca => by
    obtain ⟨cs, c, hcs, hc, hle⟩ := kty_pinQ h hq
    exact Nat.lt_of_lt_of_le (hca g (by simp) cs hcs c (List.mem_of_head? hc)) hle
  | f :: pre, _, _, _, _, _, _, _, g, post, r, h, hq, hca => by
    rcases kty_tail h with ⟨cs, c, hcs, hc, hle⟩ | ⟨_, _, _, _, _, w', _, hw, hk⟩ | hpw
    · exact Nat.lt_of_lt_of_le (hca f (by simp) cs hcs c (List.mem_of_head? hc)) hle
    · exact Nat.lt_of_lt_of_le
        (kty_pinWalk_at hk hq fun f' hf' => hca f' (List.mem_cons_of_mem _ hf')) hw
    · exact hpw pre g post r rfl hq fun f' hf' => hca f' (List.mem_cons_of_mem _ hf')

/-- `kty_pinWalk_at` as `PinWalk`. -/
theorem kty_pinWalk {σ : Store} {Γ : Ctx} {env : Env} {T : Ty} {os : List Node} {ab : Bool}
    {w n : Nat} {k : List Frame} (h : KTy p C σ Γ env T os ab w n k) : PinWalk σ k w :=
  fun _ _ _ _ hk hq hca => kty_pinWalk_at (hk ▸ h) hq hca

/-- What `UTy` of `f :: k` gives of the stack below `f`, as `kty_tail`. -/
theorem uty_tail {σ : Store} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat} {f : Frame}
    {k : List Frame} (h : UTy p C σ t Γ env w n (f :: k)) :
    (∃ cs c, f.params? = some cs ∧ cs.head? = some c ∧ c ≤ w) ∨
    (∃ t' Γ' env' w' n', w' ≤ w ∧ UTy p C σ t' Γ' env' w' n' k) ∨
    (∃ Γ' env' T' os' ab' w' n', w' ≤ w ∧ KTy p C σ Γ' env' T' os' ab' w' n' k) ∨
    PinWalk σ k w := by
  cases f with
  | let_ | seq | if_ | binR | binL | event | abort | match_ | resume | resumeRet | assign =>
    simp only [UTy] at h
    exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, h⟩)
  | cells =>
    simp only [UTy] at h
    rcases h with ⟨_, _, -, hk⟩ | ⟨-, hk⟩ <;>
      exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, hk⟩)
  | args =>
    simp only [UTy] at h
    exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, h.2⟩)
  | call cs =>
    simp only [UTy] at h
    obtain ⟨-, -, hpin, _, _, _, _, -, -, -, -, hwc, -, -, -, hk⟩ := h
    cases hc : cs.head? with
    | some c => exact .inl ⟨cs, c, rfl, hc, hpin c hc⟩
    | none => exact .inr (.inl ⟨_, _, _, _, _, hwc, hk⟩)
  | clause i op cs ex =>
    simp only [UTy] at h
    rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hpin, _, _, _, _, -, -, -, -, hwc, -, -, -, hk⟩
    · exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, hk⟩)
    · cases hc : cs.head? with
      | some c => exact .inl ⟨cs, c, rfl, hc, hpin c hc⟩
      | none => exact .inr (.inl ⟨_, _, _, _, _, hwc, hk⟩)
  | guard =>
    simp only [UTy] at h
    obtain ⟨-, _, _, _, -, -, -, -, -, -, -, -, hpb⟩ := h
    exact .inr (.inr (.inr hpb.2))
  | withBody i =>
    simp only [UTy] at h
    obtain ⟨-, -, _, _, _, _, -, -, -, -, hpass, hhere⟩ := h
    by_cases hti : t = i
    · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, _, -, hk, -⟩ := hhere hti
      exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, Nat.le_refl _, hk⟩))
    · exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, hpass hti⟩)
  | withOuter =>
    simp only [UTy] at h
    obtain ⟨-, -, -, -, -, -, _, -, -, hk⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, Nat.le_refl _, hk⟩)
  | «finally» =>
    simp only [UTy] at h
    obtain ⟨-, -, -, _, _, _, _, _, -, -, -, -, hwc, -, -, -, -, -, hk⟩ := h
    exact .inr (.inl ⟨_, _, _, _, _, hwc, hk⟩)
  | _ => simp only [UTy] at h

/-- A frame `PinQ` holds of, at the top of an unwind's stack, is pinned. -/
theorem uty_pinQ {σ : Store} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat} {g : Frame}
    {k : List Frame} (h : UTy p C σ t Γ env w n (g :: k)) (hq : PinQ σ g) :
    ∃ cs c, g.params? = some cs ∧ cs.head? = some c ∧ c ≤ w := by
  cases g with
  | call cs =>
    simp only [UTy] at h
    obtain ⟨-, -, hpin, -⟩ := h
    simp only [PinQ] at hq
    obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hq
    exact ⟨_, c, rfl, rfl, hpin c rfl⟩
  | clause i op cs ex =>
    simp only [UTy] at h
    simp only [PinQ] at hq
    obtain ⟨hne, hq⟩ := hq
    rcases h with ⟨hsp, -, hin, -⟩ | ⟨-, -, -, -, -, hpin, -⟩
    · exfalso
      rcases hq with hq | ⟨b, c, hb, cell, hcb, hv⟩
      · exact hq hsp
      · obtain ⟨cell', hc', hsafe⟩ := (hin b (List.mem_of_getLast? hb)).1
        rw [hcb] at hc'; cases hc'
        exact (hsafe _ hv).1
    · obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨_, c, rfl, rfl, hpin c rfl⟩
  | _ => simp [PinQ] at hq

/-- A stack `UTy` types at watermark `w` has `PinWalk` at `w`, as `kty_pinWalk_at`. -/
theorem uty_pinWalk_at {σ : Store} : ∀ {pre : List Frame} {t : Nat} {Γ : Ctx} {env : Env}
    {w n : Nat} {g : Frame} {post : List Frame} {r : Nat},
    UTy p C σ t Γ env w n (pre ++ g :: post) → PinQ σ g → CellsAbove r (pre ++ [g]) → r < w
  | [], _, _, _, _, _, g, post, r, h, hq, hca => by
    obtain ⟨cs, c, hcs, hc, hle⟩ := uty_pinQ h hq
    exact Nat.lt_of_lt_of_le (hca g (by simp) cs hcs c (List.mem_of_head? hc)) hle
  | f :: pre, _, _, _, _, _, g, post, r, h, hq, hca => by
    rcases uty_tail h with ⟨cs, c, hcs, hc, hle⟩ | ⟨_, _, _, w', _, hw, hk⟩ |
        ⟨_, _, _, _, _, w', _, hw, hk⟩ | hpw
    · exact Nat.lt_of_lt_of_le (hca f (by simp) cs hcs c (List.mem_of_head? hc)) hle
    · exact Nat.lt_of_lt_of_le
        (uty_pinWalk_at hk hq fun f' hf' => hca f' (List.mem_cons_of_mem _ hf')) hw
    · exact Nat.lt_of_lt_of_le
        (kty_pinWalk_at hk hq fun f' hf' => hca f' (List.mem_cons_of_mem _ hf')) hw
    · exact hpw pre g post r rfl hq fun f' hf' => hca f' (List.mem_cons_of_mem _ hf')

/-- `uty_pinWalk_at` as `PinWalk`. -/
theorem uty_pinWalk {σ : Store} {t : Nat} {Γ : Ctx} {env : Env} {w n : Nat} {k : List Frame}
    (h : UTy p C σ t Γ env w n k) : PinWalk σ k w :=
  fun _ _ _ _ hk hq hca => uty_pinWalk_at (hk ▸ h) hq hca

/-- Every frame of a stack the scoping expands names only cells that exist (`ClauseAlloc`). -/
theorem Expand.clauseAlloc {s : State} {k L : List Frame} (h : Expand s k L) :
    ∀ f ∈ k, ClauseAlloc s f := by
  induction h with
  | nil => simp
  | plain _ _ ha _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact ih f hf
  | bridge hCP _ ha _ ih =>
    intro f hf
    simp only [List.mem_cons, List.mem_append] at hf
    rcases hf with rfl | hf | rfl | hf
    · intro i op cs ex h; cases h
    · obtain ⟨cs', rfl⟩ := hCP _ hf
      intro i op cs ex h; cases h
    · exact ha
    · exact ih f hf
  | fresh _ ha _ _ _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact ih f hf

/-- The stack's `PinWalk` (`kty_pinWalk`) as the `PinBelow` a frame pushed on it carries
(`.abort`, `.cleanup`, `.terminal`): its clause frames name cells that exist (`ScopeInv`). -/
theorem PinWalk.below {s : State} {σ : Store} {w : Nat} (hs : ScopeInv s)
    (hσc : σ.cells = s.cells) (h : PinWalk σ s.k w) : PinBelow σ s.k w := by
  obtain ⟨L, hE, -⟩ := hs
  refine ⟨fun i op cs ex hm c hc => ?_, h⟩
  rw [hσc]
  exact hE.clauseAlloc _ hm i op cs ex rfl c hc

/-- `PinWalk.below` for frames all of the stack's. -/
theorem PinWalk.below_sub {s : State} {σ : Store} {k : List Frame} {w : Nat} (hs : ScopeInv s)
    (hσc : σ.cells = s.cells) (hk : ∀ f ∈ k, f ∈ s.k) (h : PinWalk σ k w) : PinBelow σ k w := by
  obtain ⟨L, hE, -⟩ := hs
  refine ⟨fun i op cs ex hm c hc => ?_, h⟩
  rw [hσc]
  exact hE.clauseAlloc _ (hk _ hm) i op cs ex rfl c hc

theorem CellsAbove.sub {r : Nat} {fs fs' : List Frame} (h : CellsAbove r fs)
    (hs : ∀ f ∈ fs', f ∈ fs) : CellsAbove r fs' :=
  fun f hf => h f (hs f hf)

/-- Frames `X` that `PinQ` holds of none of, inserted into a stack, keep its `PinWalk`. -/
theorem PinWalk.ins {σ : Store} {P X Q : List Frame} {w : Nat} (hX : ∀ f ∈ X, ¬ PinQ σ f)
    (h : PinWalk σ (P ++ Q) w) : PinWalk σ (P ++ X ++ Q) w := by
  intro pre g post r hk hq hca
  rw [List.append_assoc] at hk
  rcases List.append_eq_append_iff.mp hk with ⟨a', hpre, hgb⟩ | ⟨c', hP, hbd⟩
  · subst hpre
    rcases List.append_eq_append_iff.mp hgb with ⟨a'', ha', hQ⟩ | ⟨c'', hXe, hgp⟩
    · subst ha' hQ
      exact h (P ++ a'') g post r (by simp) hq
        (hca.sub fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · rcases List.mem_append.mp hf with hf | hf
            · exact List.mem_append_left _ (List.mem_append_left _ hf)
            · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hf))
          · exact List.mem_append_right _ hf)
    · cases c'' with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hXe hgp
        subst hXe
        exact h P g post r (by rw [hgp]) hq
          (hca.sub fun f hf => by
            rcases List.mem_append.mp hf with hf | hf
            · exact List.mem_append_left _ (List.mem_append_left _ hf)
            · exact List.mem_append_right _ hf)
      | cons x c''' =>
        simp only [List.cons_append, List.cons.injEq] at hgp
        obtain ⟨rfl, -⟩ := hgp
        exact absurd hq (hX g (by rw [hXe]; simp))
  · subst hP
    cases c' with
    | nil =>
      simp only [List.nil_append] at hbd
      cases X with
      | nil => exact h pre g post r (by simp [hbd]) hq hca
      | cons x X' =>
        simp only [List.cons_append, List.cons.injEq] at hbd
        obtain ⟨rfl, -⟩ := hbd
        exact absurd hq (hX g (by simp))
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hbd
      obtain ⟨rfl, rfl⟩ := hbd
      exact h pre g (c'' ++ Q) r (by simp) hq hca

/-- `PinWalk.ins` for `PinBelow`, the frames inserted naming only cells that exist. -/
theorem PinBelow.ins {σ : Store} {P X Q : List Frame} {w : Nat} (hX : ∀ f ∈ X, ¬ PinQ σ f)
    (hXc : ∀ i op cs ex, Frame.clause i op cs ex ∈ X → ∀ c ∈ cs, c < σ.cells.length)
    (h : PinBelow σ (P ++ Q) w) : PinBelow σ (P ++ X ++ Q) w := by
  refine ⟨fun i op cs ex hm => ?_, h.2.ins hX⟩
  simp only [List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact h.1 i op cs ex (List.mem_append_left _ hm)
  · exact hXc i op cs ex hm
  · exact h.1 i op cs ex (List.mem_append_right _ hm)

end

/-! ### Where activations lie (`NaBnd`) -/

/-- What `NaPos` reads of the state is kept going forward: each instance keeps its kind, each
continuation a cell holds stays held, and each fresh continuation stays as it is; and no clause
frame holds a fresh continuation it did not (`FreshAbove` going forward). -/
def NaFw (s s' : State) : Prop :=
  (∀ (i : Nat) (inst : Inst), s.insts[i]? = some inst →
    ∃ inst', s'.insts[i]? = some inst' ∧ inst'.kind = inst.kind) ∧
    (∀ b c, HoldsCont s.cells b c → HoldsCont s'.cells b c) ∧
    (∀ (c : Nat) (F : List Frame) (j : Nat), s.conts[c]? = some ⟨some F, j, .fresh⟩ →
      s'.conts[c]? = some ⟨some F, j, .fresh⟩) ∧
    ∀ g F, FreshAt s' g F → FreshAt s g F

/-- `FreshAt` back over a store change that adds no instance kind, held continuation or fresh
continuation. -/
theorem FreshAt.back {s s' : State}
    (hi : ∀ (i : Nat) (inst' : Inst), s'.insts[i]? = some inst' →
      ∃ inst, s.insts[i]? = some inst ∧ inst.kind = inst'.kind)
    (hc : ∀ b c, HoldsCont s'.cells b c → HoldsCont s.cells b c)
    (hn : ∀ (c : Nat) (F : List Frame) (j : Nat), s'.conts[c]? = some ⟨some F, j, .fresh⟩ →
      s.conts[c]? = some ⟨some F, j, .fresh⟩) {g : Frame} {F : List Frame}
    (h : FreshAt s' g F) : FreshAt s g F := by
  obtain ⟨i, op, cs, ex, b, c, rfl, ⟨inst', h', caps, cl, hi', hk', hc', hs'⟩, hb, hh, hcn⟩ := h
  obtain ⟨inst, hi0, hk0⟩ := hi i inst' hi'
  exact ⟨i, op, cs, ex, b, c, rfl, ⟨inst, h', caps, cl, hi0, hk0.trans hk', hc', hs'⟩, hb,
    hc b c hh, hn _ _ _ hcn⟩

theorem NaFw.of_eq {s s' : State} (hi : s'.insts = s.insts) (hc : s'.cells = s.cells)
    (hn : s'.conts = s.conts) : NaFw s s' :=
  ⟨fun _ inst h => ⟨inst, hi ▸ h, rfl⟩, fun _ _ h => hc ▸ h, fun _ _ _ h => hn ▸ h,
    fun _ _ => FreshAt.back (fun _ inst h => ⟨inst, hi ▸ h, rfl⟩) (fun _ _ h => hc ▸ h)
      fun _ _ _ h => hn ▸ h⟩

theorem NaFw.trans {s s' s'' : State} (h1 : NaFw s s') (h2 : NaFw s' s'') : NaFw s s'' := by
  refine ⟨fun i inst hi => ?_, fun b c h => h2.2.1 b c (h1.2.1 b c h),
    fun c F j h => h2.2.2.1 c F j (h1.2.2.1 c F j h),
    fun g F h => h1.2.2.2 g F (h2.2.2.2 g F h)⟩
  obtain ⟨inst', hi', hk'⟩ := h1.1 i inst hi
  obtain ⟨inst'', hi'', hk''⟩ := h2.1 i inst' hi'
  exact ⟨inst'', hi'', hk''.trans hk'⟩

/-- An update of instance `j` keeping its kind. -/
theorem NaFw.upd {s s' : State} {j : Nat} {f : Inst → Inst} (hs : s'.insts = upd s.insts j f)
    (hk : ∀ x : Inst, (f x).kind = x.kind) (hc : s'.cells = s.cells) (hn : s'.conts = s.conts) :
    NaFw s s' := by
  refine ⟨fun i inst hi => ?_, fun _ _ h => hc ▸ h, fun _ _ _ h => hn ▸ h,
    fun _ _ => FreshAt.back (fun i inst' hi' => ?_) (fun _ _ h => hc ▸ h) fun _ _ _ h => hn ▸ h⟩
  · rw [hs, getElem?_upd, hi]
    split
    · exact ⟨f inst, rfl, hk inst⟩
    · exact ⟨inst, rfl, rfl⟩
  · rw [hs, getElem?_upd] at hi'
    split at hi'
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi'
      exact ⟨x, hx, (hk x).symm⟩
    · exact ⟨inst', hi', rfl⟩

/-- A store to cell `c`, which held no continuation and holds none. -/
theorem NaFw.cell {s s' : State} {c : Nat} {f : Cell → Cell} (hs : s'.cells = KW.upd s.cells c f)
    (hno : ∀ cell k, s.cells[c]? = some cell → cell.val ≠ some (.cont k))
    (hno' : ∀ cell k, s'.cells[c]? = some cell → cell.val ≠ some (.cont k))
    (hi : s'.insts = s.insts) (hn : s'.conts = s.conts) : NaFw s s' := by
  refine ⟨fun _ inst h => ⟨inst, hi ▸ h, rfl⟩, fun b k ⟨cell, hb, hv⟩ => ?_, fun _ _ _ h => hn ▸ h,
    fun _ _ => FreshAt.back (fun _ inst h => ⟨inst, hi ▸ h, rfl⟩) (fun b k ⟨cell, hb, hv⟩ => ?_)
      fun _ _ _ h => hn ▸ h⟩
  · by_cases hbc : b = c
    · subst hbc; exact absurd hv (hno cell k hb)
    · exact ⟨cell, by rw [hs, getElem?_upd]; simp only [hbc, ↓reduceIte]; exact hb, hv⟩
  · by_cases hbc : b = c
    · subst hbc; exact absurd hv (hno' cell k hb)
    · exact ⟨cell, by rw [hs, getElem?_upd] at hb; simp only [hbc, ↓reduceIte] at hb; exact hb, hv⟩

theorem SuspAt.fw {s s' : State} (hf : NaFw s s') {i : Nat} {op : String}
    (h : SuspAt s.insts i op) : SuspAt s'.insts i op := by
  obtain ⟨inst, h', caps, cl, hi, hk, hc, hs⟩ := h
  obtain ⟨inst', hi', hk'⟩ := hf.1 i inst hi
  exact ⟨inst', h', caps, cl, hi', hk'.trans hk, hc, hs⟩

theorem NoSusp.fw {s s' : State} (hf : NaFw s s') {i : Nat} {op : String}
    (h : NoSusp s.insts i op) : NoSusp s'.insts i op := by
  obtain ⟨inst, h', caps, cl, hi, hk, hc, hs⟩ := h
  obtain ⟨inst', hi', hk'⟩ := hf.1 i inst hi
  exact ⟨inst', h', caps, cl, hi', hk'.trans hk, hc, hs⟩

theorem NoSusp.not {insts : List Inst} {i : Nat} {op : String} (h : NoSusp insts i op) :
    ¬ SuspAt insts i op := by
  rintro ⟨inst, h', caps, cl, hi, hk, hc, hs⟩
  obtain ⟨inst2, h2, caps2, cl2, hi2, hk2, hc2, hs2⟩ := h
  rw [hi] at hi2; cases hi2
  rw [hk] at hk2; cases hk2
  rw [hc] at hc2; cases hc2
  rw [hs] at hs2; cases hs2

theorem Frame.Ends.fw {s s' : State} (hf : NaFw s s') {cs : List Nat} {f : Frame}
    (h : f.Ends s cs) : f.Ends s' cs := by
  cases f <;> simp only [Frame.Ends] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.fw hf⟩

/-- Fresh continuations of no frame. -/
theorem FreshAbove.nil {s : State} {a : Act} : FreshAbove s a [] :=
  .mk (fun _ h => nomatch h) fun _ h => nomatch h

theorem FreshAbove.get {s : State} {a : Act} {fs : List Frame} (h : FreshAbove s a fs) :
    ∀ g ∈ fs, ∀ F, FreshAt s g F → CellsAboveA a F ∧ FreshAbove s a F := by
  cases h with
  | mk h1 h2 => exact fun g hg F hF => ⟨h1 g hg F hF, h2 g hg F hF⟩

theorem FreshAbove.sub {s : State} {a : Act} {fs fs' : List Frame} (h : FreshAbove s a fs)
    (hs : ∀ f ∈ fs', f ∈ fs) : FreshAbove s a fs' :=
  .mk (fun g hg F hF => (h.get g (hs g hg) F hF).1) fun g hg F hF => (h.get g (hs g hg) F hF).2

theorem FreshAbove.append {s : State} {a : Act} {fs fs' : List Frame} (h : FreshAbove s a fs)
    (h' : FreshAbove s a fs') : FreshAbove s a (fs ++ fs') := by
  have key : ∀ g ∈ fs ++ fs', ∀ F, FreshAt s g F → CellsAboveA a F ∧ FreshAbove s a F :=
    fun g hg F hF => (List.mem_append.mp hg).elim (fun hg => h.get g hg F hF)
      fun hg => h'.get g hg F hF
  exact .mk (fun g hg F hF => (key g hg F hF).1) fun g hg F hF => (key g hg F hF).2

/-- Frames holding no fresh continuation. -/
theorem FreshAbove.of_not {s : State} {a : Act} {fs : List Frame}
    (key : ∀ g ∈ fs, ∀ F, ¬ FreshAt s g F) : FreshAbove s a fs :=
  .mk (fun g hg F hF => absurd hF (key g hg F)) fun g hg F hF => absurd hF (key g hg F)

/-- Frames without parameters hold no continuation (`FreshAt` is a clause frame's). -/
theorem FreshAbove.of_none {s : State} {a : Act} {fs : List Frame}
    (h : ∀ f ∈ fs, f.params? = none) : FreshAbove s a fs :=
  .of_not fun g hg F ⟨_, _, _, _, _, _, he, _⟩ => by
    have := h g hg; subst he; simp [Frame.params?] at this

/-- `FreshAbove` going forward, for an activation with the same referent. -/
theorem FreshAbove.fw {s s' : State} {a a' : Act} (hf : NaFw s s') (hl : a'.loc = a.loc) :
    ∀ {fs : List Frame}, FreshAbove s a fs → FreshAbove s' a' fs := by
  intro fs h
  induction h with
  | mk h1 _ ih =>
    exact .mk (fun g hg F hF r hr => h1 g hg F (hf.2.2.2 g F hF) r (hl ▸ hr))
      fun g hg F hF => ih g hg F (hf.2.2.2 g F hF)

/-- `NaPos` going forward, for an activation with the same referent. -/
theorem NaPos.fw {s s' : State} {a a' : Act} {cs : List Nat} (hf : NaFw s s') (hl : a'.loc = a.loc) :
    ∀ {k : List Frame}, NaPos s a cs k → NaPos s' a' cs k := by
  have hfa : ∀ {fs : List Frame}, FreshAbove s a fs → FreshAbove s' a' fs := FreshAbove.fw hf hl
  intro k h
  induction h with
  | here hg hca hfr => exact .here (Frame.Ends.fw hf hg) (fun r hr => hca r (hl ▸ hr)) (hfa hfr)
  | cont hca hfr hsp hb hh hc _ ih =>
    exact .cont (fun r hr => hca r (hl ▸ hr)) (hfa hfr) (hsp.fw hf) hb (hf.2.1 _ _ hh)
      (hf.2.2.1 _ _ _ hc) ih

theorem Frame.Ends.params {s : State} {cs : List Nat} {f : Frame} (h : f.Ends s cs) :
    f.params? ≠ none := by
  cases f <;> simp_all [Frame.Ends, Frame.params?]

/-- Popping frames `pop`, none an activation's exit, and pushing `push`, whose exit frames' cells
are all newer than the activation's referent and whose fresh continuations' too, keeps `NaPos`. -/
theorem NaPos.frames {s : State} {a : Act} {cs : List Nat} {pop push base : List Frame}
    (hpop : ∀ f ∈ pop, f.params? = none) (hpush : CellsAboveA a push)
    (hpushF : FreshAbove s a push)
    (h : NaPos s a cs (pop ++ base)) : NaPos s a cs (push ++ base) := by
  generalize hk : pop ++ base = k at h
  -- the frame `NaPos` names has parameters, so it lies in `base`
  have key : ∀ {pre post : List Frame} {g : Frame}, g.params? ≠ none →
      CellsAboveA a (pre ++ [g]) → FreshAbove s a pre → pre ++ g :: post = pop ++ base →
      ∃ pre', push ++ base = pre' ++ g :: post ∧ CellsAboveA a (pre' ++ [g]) ∧
        FreshAbove s a pre' := by
    intro pre post g hg hca hfr he
    rcases List.append_eq_append_iff.mp he with ⟨a', hpa, hgb⟩ | ⟨c', hpc, hbd⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.append_nil] at hpa hgb
        subst hpa hgb
        refine ⟨push, rfl, fun r hr f hf => ?_, hpushF⟩
        rcases List.mem_append.mp hf with hf | hf
        · exact hpush r hr f hf
        · exact hca r hr f (List.mem_append_right _ hf)
      | cons x a'' =>
        simp only [List.cons_append, List.cons.injEq] at hgb
        obtain ⟨rfl, -⟩ := hgb
        exact absurd (hpop g (by rw [hpa]; simp)) hg
    · subst hpc hbd
      refine ⟨push ++ c', by simp, fun r hr f hf => ?_,
        hpushF.append (hfr.sub fun f hf => List.mem_append_right _ hf)⟩
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact hpush r hr f hf
        · exact hca r hr f (by simp [hf])
      · exact hca r hr f (by simp_all)
  cases h with
  | here hg hca hfr =>
    obtain ⟨pre', he, hca', hfr'⟩ := key (Frame.Ends.params hg) hca hfr hk.symm
    rw [he]; exact .here hg hca' hfr'
  | cont hca hfr hsp hb hh hc hF =>
    obtain ⟨pre', he, hca', hfr'⟩ := key (by simp [Frame.params?]) hca hfr hk.symm
    rw [he]; exact .cont hca' hfr' hsp hb hh hc hF

/-- No exit frame among `fs`: every activation's referent is below all of their cells. -/
theorem CellsAboveA.of_none {a : Act} {fs : List Frame} (h : ∀ f ∈ fs, f.params? = none) :
    CellsAboveA a fs :=
  fun _ _ f hf cs hcs => by rw [h f hf] at hcs; cases hcs

/-- `NaBnd` over a step that pops no activation's exit and keeps what `NaPos` reads: each
activation after it is one before it, with its cell and referent, below whose referent every exit
frame pushed lies (an entry's fresh parameter cells), and every fresh continuation a pushed frame
holds; or lies on the stack anew (`NaPos`; the activation an entry adds, at the frame it pushed). -/
theorem NaBnd.stepA {s s' : State} {pop push base : List Frame} (h : NaBnd s)
    (hk : s.k = pop ++ base) (hk' : s'.k = push ++ base)
    (hpop : ∀ f ∈ pop, f.params? = none) (hf : NaFw s s')
    (ha : ∀ a' ∈ s'.acts, (∃ a ∈ s.acts, a'.cell = a.cell ∧ a'.loc = a.loc ∧ CellsAboveA a push ∧
      FreshAbove s' a push) ∨ ∃ cs, a'.cell ∈ cs ∧ NaPos s' a' cs s'.k) :
    NaBnd s' := by
  intro a' ha'
  rcases ha a' ha' with ⟨a, hm, hc, hl, hpush, hpushF⟩ | hnew
  · obtain ⟨cs, hcs, hp⟩ := h a hm
    refine ⟨cs, hc ▸ hcs, ?_⟩
    rw [hk'] ; rw [hk] at hp
    exact NaPos.frames hpop (fun r hr => hpush r (by rw [← hl]; exact hr))
      (FreshAbove.fw (NaFw.of_eq rfl rfl rfl) hl hpushF) (hp.fw hf hl)
  · exact hnew

/-- `NaBnd` over a step that pops and pushes no activation's exit, keeps what `NaPos` reads, and
keeps every activation with its cell and referent. -/
theorem NaBnd.step {s s' : State} {pop push base : List Frame} (h : NaBnd s)
    (hk : s.k = pop ++ base) (hk' : s'.k = push ++ base)
    (hpop : ∀ f ∈ pop, f.params? = none) (hpush : ∀ f ∈ push, f.params? = none)
    (hf : NaFw s s') (ha : ∀ a' ∈ s'.acts, ∃ a ∈ s.acts, a'.cell = a.cell ∧ a'.loc = a.loc) :
    NaBnd s' :=
  h.stepA hk hk' hpop hf fun a' h' =>
    .inl ((ha a' h').imp fun _ ⟨hm, hc, hl⟩ =>
      ⟨hm, hc, hl, CellsAboveA.of_none hpush, FreshAbove.of_none hpush⟩)

/-- `NaBnd` over a step that keeps the stack. -/
theorem NaBnd.same {s s' : State} (h : NaBnd s) (hk : s'.k = s.k) (hf : NaFw s s')
    (ha : s'.acts = s.acts) : NaBnd s' :=
  h.step (pop := []) (push := []) (base := s.k) rfl (by simp [hk]) (by simp) (by simp) hf
    fun a' h' => ⟨a', ha ▸ h', rfl, rfl⟩

theorem Frame.Ends.params_eq {s : State} {cs : List Nat} {f : Frame} (h : f.Ends s cs) :
    f.params? = some cs := by
  cases f <;> simp_all [Frame.Ends, Frame.params?]

/-- `naEnter`'s steps keep the stack, instances and continuations, every cell's continuation, and
add only activations of cells of `cs0` whose referents' roots are below every cell of `cs0`. -/
private theorem wp_naEnter_bnd {who : String} {s0 : State} {cs0 : List Nat} :
    ∀ {ps : List Param} {cs : List Nat} {s : State}, (∀ c ∈ cs, c ∈ cs0) →
      (∀ c ∈ cs, ∀ cell l ep w, s.cells[c]? = some cell → cell.val = some (.ref l ep w) →
        ∀ r, l.root = .cell r → ∀ c' ∈ cs0, r < c') →
      (∀ a ∈ s.acts, a ∈ s0.acts ∨
        (a.cell ∈ cs0 ∧ ∀ r, a.loc.root = .cell r → ∀ c' ∈ cs0, r < c')) →
      (∀ b k, HoldsCont s0.cells b k → HoldsCont s.cells b k) →
      (∀ b k, HoldsCont s.cells b k → HoldsCont s0.cells b k) →
      s.insts = s0.insts → s.conts = s0.conts → s.k = s0.k →
      WP (naEnter who ps cs) s fun _ s' =>
        (∀ a ∈ s'.acts, a ∈ s0.acts ∨
          (a.cell ∈ cs0 ∧ ∀ r, a.loc.root = .cell r → ∀ c' ∈ cs0, r < c')) ∧
        (∀ b k, HoldsCont s0.cells b k → HoldsCont s'.cells b k) ∧
        (∀ b k, HoldsCont s'.cells b k → HoldsCont s0.cells b k) ∧ s'.insts = s0.insts ∧
        s'.conts = s0.conts ∧ s'.k = s0.k
  | [], _, _, _, _, ha, hh, hh', hi, hn, hk => by unfold naEnter; exact ⟨ha, hh, hh', hi, hn, hk⟩
  | _ :: _, [], _, _, _, ha, hh, hh', hi, hn, hk => by
    unfold naEnter; exact ⟨ha, hh, hh', hi, hn, hk⟩
  | q :: ps, c :: cs, s, hcs, hr, ha, hh, hh', hi, hn, hk => by
    have ih := @wp_naEnter_bnd who s0 cs0 ps cs
    have hcs' : ∀ c ∈ cs, c ∈ cs0 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    have hr' := fun c' (h : c' ∈ cs) => hr c' (List.mem_cons_of_mem _ h)
    unfold naEnter
    rw [wp_bind, wp_get]
    dsimp only
    split
    · rw [wp_bind]
      refine wp_cellAt c fun cell hcell => ?_
      split
      · rename_i l a w hv
        have hrl := hr c List.mem_cons_self cell l a w hcell hv
        unfold naFresh
        rw [wp_bind, wp_modifyGet, wp_bind]
        refine wp_modifyCell _ _ ?_
        rw [wp_bind, wp_modify]
        refine ih hcs' ?_ ?_ ?_ ?_ hi hn hk
        · intro c' hc' cell' l' ep' w' hc'' hv'
          change (upd s.cells c _)[c']? = some cell' at hc''
          rw [getElem?_upd] at hc''
          split at hc''
          · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hc''
            simp only [Option.some.injEq, Value.ref.injEq] at hv'
            rw [← hv'.1]; exact hrl
          · exact hr' c' hc' cell' l' ep' w' hc'' hv'
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ha x hx
          · rw [List.mem_singleton.mp hx]
            exact .inr ⟨hcs c List.mem_cons_self, hrl⟩
        · intro b k h0
          obtain ⟨cb, hb, hcv⟩ := hh b k h0
          refine ⟨_, ?_, hcv⟩
          change (upd s.cells c _)[b]? = some cb
          rw [getElem?_upd]
          split
          · rename_i hbc
            subst hbc
            rw [hcell] at hb; cases hb; rw [hv] at hcv; cases hcv
          · exact hb
        · rintro b k ⟨cb, hb, hcv⟩
          change (upd s.cells c _)[b]? = some cb at hb
          rw [getElem?_upd] at hb
          split at hb
          · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
            simp at hcv
          · exact hh' b k ⟨cb, hb, hcv⟩
      · exact ih hcs' hr' ha hh hh' hi hn hk
    · exact ih hcs' hr' ha hh hh' hi hn hk

/-- An activation's entry, above whose exit frame `f` (for its parameter cells `cs`) every old
activation lies already, keeps `NaBnd`: each activation it adds is of a cell of `cs`, at `f`, its
referent's root below every cell of `cs` (`hr`: the parameters' cells are fresh). -/
theorem naBnd_enter {who : String} {ps : List Param} {cs : List Nat} {s s' : State} {f : Frame}
    (hb : NaBnd { s with k := f :: s.k }) (hf : f.Ends s cs)
    (hr : ∀ c ∈ cs, ∀ cell l ep w, s.cells[c]? = some cell → cell.val = some (.ref l ep w) →
      ∀ r, l.root = .cell r → ∀ c' ∈ cs, r < c')
    (he : naEnter who ps cs s = .ok ((), s')) : NaBnd { s' with k := f :: s'.k } := by
  have h := wp_naEnter_bnd (who := who) (s0 := s) (cs0 := cs) (ps := ps) (cs := cs) (s := s)
    (fun _ h => h) hr (fun a h => .inl h) (fun _ _ h => h) (fun _ _ h => h) rfl rfl rfl
  unfold WP at h
  rw [he] at h
  obtain ⟨ha, hh, hh', hi, hn, hk⟩ := h
  have hfw : NaFw s s' :=
    ⟨fun _ inst h => ⟨inst, hi ▸ h, rfl⟩, hh, fun _ _ _ h => hn ▸ h,
      fun _ _ => FreshAt.back (fun _ inst h => ⟨inst, hi ▸ h, rfl⟩) hh' fun _ _ _ h => hn ▸ h⟩
  refine NaBnd.stepA (pop := []) (push := []) (base := f :: s.k) hb rfl (by simp [hk]) (by simp)
    hfw fun a' h' => ?_
  rcases ha a' h' with h0 | ⟨hc, hroot⟩
  · exact .inl ⟨a', h0, rfl, rfl, CellsAboveA.of_none (by simp), FreshAbove.nil⟩
  · refine .inr ⟨cs, hc, NaPos.here (pre := []) (post := s'.k) (Frame.Ends.fw hfw hf) ?_
      FreshAbove.nil⟩
    intro r hr0 g hg cs' hcs' c hc'
    simp only [List.nil_append, List.mem_singleton] at hg
    subst hg
    rw [Frame.Ends.params_eq hf] at hcs'
    cases hcs'
    exact hroot r hr0 c hc'

/-- An access note keeps every activation's cell and referent. -/
theorem naNote_acts {s : State} {l : Loc} {via : Nat} {w : Bool} :
    ∀ a' ∈ (naNote s l via w).acts, ∃ a ∈ s.acts, a'.cell = a.cell ∧ a'.loc = a.loc := by
  intro a ha
  unfold KW.naNote at ha
  split at ha
  · exact ⟨a, ha, rfl, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    refine ⟨b, hb, ?_⟩
    unfold Act.record
    dsimp only
    split <;> exact ⟨rfl, rfl⟩

/-- An access note keeps `NaBnd`. -/
theorem NaBnd.note {s : State} {l : Loc} {via : Nat} {w : Bool} (h : NaBnd s) :
    NaBnd (naNote s l via w) :=
  h.step (pop := []) (push := []) (base := s.k) rfl (by simp) (by simp) (by simp)
    (NaFw.of_eq (by simp) (by simp) (by simp)) naNote_acts

theorem Loc.root_of_meets {a b : Loc} (h : a.meets b = true) : a.root = b.root := by
  unfold Loc.meets at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Loc.root_of_within h
  · exact (Loc.root_of_within h).symm

/-- The frame ending an activation, with its parameter cell among `cs`, is `PinQ`. -/
theorem Frame.Ends.pinQ {s : State} {σ : Store} {cs : List Nat} {c : Nat} {g : Frame}
    (hσi : σ.insts = s.insts) (hc : c ∈ cs) (hg : g.Ends s cs) : PinQ σ g := by
  cases g with
  | call cs' =>
    simp only [Frame.Ends] at hg
    subst hg; exact List.ne_nil_of_mem hc
  | clause i op cs' ex =>
    simp only [Frame.Ends] at hg
    obtain ⟨rfl, hns⟩ := hg
    exact ⟨List.ne_nil_of_mem hc, .inl (hσi ▸ hns.not)⟩
  | _ => simp [Frame.Ends] at hg

/-- An activation lies where `KTy`'s pins put its referent's root cell below the watermark. -/
theorem NaPos.root_lt {s : State} {σ : Store} {w : Nat} {a : Act} {cs : List Nat}
    (hσi : σ.insts = s.insts) (hσc : σ.cells = s.cells) (hcs : a.cell ∈ cs) :
    ∀ {k : List Frame}, NaPos s a cs k → PinWalk σ k w → ∀ r, a.loc.root = .cell r → r < w := by
  intro k h hpw r hr
  cases h with
  | here hg hca _ => exact hpw _ _ _ r rfl (Frame.Ends.pinQ hσi hcs hg) (hca r hr)
  | cont hca _ _ hb hh _ _ =>
    refine hpw _ _ _ r rfl ?_ (hca r hr)
    refine And.intro ?_ (Or.inr ⟨_, _, hb, hσc ▸ hh⟩)
    rintro rfl
    simp at hb

/-- A write or move of a place rooted at cell `c`, at or above the watermark of the code running
(its own cells, `EnvOK`), meets no live activation's referent: each lies on the stack below
(`NaBnd`, `kty_pinWalk`). -/
theorem naBnd_meets_cell {s : State} {σ : Store} {w : Nat} (hb : NaBnd s) (hσi : σ.insts = s.insts)
    (hσc : σ.cells = s.cells) (hpw : PinWalk σ s.k w) {l : Loc} {c : Nat} (hl : l.root = .cell c)
    (hc : w ≤ c) : ∀ a ∈ s.acts, l.meets a.loc = false := by
  intro a ha
  cases hm : l.meets a.loc
  · rfl
  · obtain ⟨cs, hcs, hp⟩ := hb a ha
    have hr := (Loc.root_of_meets hm).symm.trans hl
    exact absurd hc (Nat.not_le.mpr (hp.root_lt hσi hσc hcs hpw c hr))

/-- `Expand` reads no activation nor noted hit. -/
private theorem expand_acts {s : State} {A : List Act} {N : Option (String × Nat)}
    {k L : List Frame} (h : Expand s k L) : Expand { s with acts := A, noalias := N } k L := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih => exact .plain h1 h2 h3 ih
  | bridge h1 h2 h3 _ ih => exact .bridge h1 h2 h3 ih
  | fresh h1 h2 _ _ ih1 ih2 => exact .fresh h1 h2 ih1 ih2

/-- An access note is a tag-only change (`TagsLe`): it records into `seen` only. -/
theorem tagsLe_naNote {s : State} {l : Loc} {via : Nat} {w : Bool} :
    TagsLe s (naNote s l via w) := by
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · unfold KW.naNote; split <;> exact List.prefix_refl _
  · unfold KW.naNote; split <;> rfl
  · unfold KW.naNote at ha
    split at ha
    · exact ⟨a, ha, rfl, rfl, rfl, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      refine ⟨b, hb, ?_⟩
      unfold Act.record
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Two stores equal but for their tag part (`acts`, `parent`, `writeVia`) agree everywhere. -/
theorem storeAgree_tags {S : Nat → Prop} {σ σ' : Store} (hc : σ'.cells = σ.cells)
    (ho : σ'.objs = σ.objs) (hi : σ'.insts = σ.insts) (hg : σ'.gh = σ.gh)
    (hct : σ'.conts = σ.conts) (hw : σ'.writes = σ.writes) : StoreAgree S σ σ' :=
  ⟨fun _ _ => by rw [hc], ObjsLe.of_objs ho (Nat.le_of_eq (congrArg List.length hc.symm))
      (Nat.le_of_eq (congrArg List.length hi.symm)),
    InstsLe.of_eq hi (by unfold Store.pairs; rw [hg]),
    fun _ cell h => ⟨cell, by rw [hc]; exact h, .inl rfl⟩,
    fun _ ob h => ⟨ob, by rw [ho]; exact h, id, id⟩, hct, fun _ _ _ h _ _ => by rw [hc]; exact h,
    fun _ cell _ h _ => ⟨cell, by rw [← hc]; exact h, rfl⟩,
    fun _ _ => ⟨fun _ _ h => by rw [hg] at h; exact h, fun _ _ _ h => by rw [hg]; exact h⟩,
    ⟨[], by rw [hw]; rfl, fun _ h => nomatch h⟩⟩

/-- The configuration typing reads no tag part of the store (`acts`, `parent`, `writeVia`): no
typing predicate reads it yet (docs/research/store-wiring.md §1.3). `StoreAgreeWE` of the two
stores, then `realW_mono`, `kty_monoW`, `uty_monoW`, `abOKw_mono`, `codeOK_mono`, `susOK_mono`,
`ValW.mono_cells`, `payOK_mono`. -/
theorem config_store {p : Program} {C : W2.Cert} {s s' : State} (h : Config p C s)
    (hm : s'.mode = s.mode) (hk : s'.k = s.k) (hc : s'.cells = s.cells) (ho : s'.objs = s.objs)
    (hi : s'.insts = s.insts) (hct : s'.conts = s.conts) (hw : s'.writes = s.writes) :
    Config p C s' := by
  obtain ⟨g, hcfg⟩ := h
  refine ⟨g, ?_⟩
  have hsa : ∀ S, StoreAgree S (s.store g) (s'.store g) := fun _ =>
    storeAgree_tags hc ho hi rfl hct hw
  have hii : InstsLe (s.store g) (s'.store g) := (hsa fun _ => True).insts
  have hoo : ObjsLe (s.store g) (s'.store g) := (hsa fun _ => True).objs
  have hWE : ∀ w, StoreAgreeWE p (· < w) (fun _ => False) (s.store g) (s'.store g) := fun _ =>
    ⟨(hsa _).toW.widen fun _ _ h => h.elim, InstsAgreeE.of_eq hi⟩
  have hP : PresKeep p (fun _ => False) (s.store g) (s'.store g) := PresKeep.of_insts hi
  have hpend : ∀ k, PendFz (s.store g) (s'.store g) k := fun _ => PendFz.of_same hc hw
  have hfld : ∀ i f, FldSame (s.store g) (s'.store g) i f := fun _ _ inst h =>
    ⟨inst, by show s'.insts[_]? = _; rw [hi]; exact h, rfl, .inl rfl⟩
  have hR : ∀ {Γ env w}, RealW p C (s.store g) Γ env w → RealW p C (s'.store g) Γ env w :=
    fun h => realW_mono (hsa _) (SelfKeep.of_insts hi)
      ⟨fun _ _ _ _ i _ _ _ _ _ _ _ _ _ => (hfld i "").ent, fun _ _ _ _ i f _ _ _ _ _ _ _ _ _ _ =>
        hfld i f⟩ h
  have hU : ∀ {k t Γ env w n}, UTy p C (s.store g) t Γ env w n k →
      UTy p C (s'.store g) t Γ env w n k :=
    fun h => uty_monoW (hWE _) hP (fun _ h => h.elim) (fun _ h => h.elim) (hpend _) h
  rw [hm, hk, hc, hi]
  cases hmd : s.mode with
  | eval e env =>
    rw [hmd] at hcfg
    obtain ⟨Γ, Γk, o, w, n, hr, he, hw', hn, hfb, hchk, hle, hkt, hab, hcode, hsus, hbnd⟩ := hcfg
    exact ⟨Γ, Γk, o, w, n, hR hr, he, hw', hn, hfb, hchk, hle,
      kty_monoW (hWE w) hP (fun _ h => h.elim) (fun _ h => h.elim) (hpend _) hkt,
      abOKw_mono hii (fun _ _ x => hU x) hab, codeOK_mono hii hcode, susOK_mono hii hsus, hbnd⟩
  | ret v =>
    rw [hmd] at hcfg
    obtain ⟨Γ, env, T, os, ab, w, n, hr, he, hw', hn, hfb, hv, hkt⟩ := hcfg
    refine ⟨Γ, env, T, os, ab, w, n, hR hr, he, hw', hn, hfb, ?_,
      kty_monoW (hWE w) hP (fun _ h => h.elim) (fun _ h => h.elim) (hpend _) hkt⟩
    exact ValW.mono_cells (F := fun _ _ => False) hoo hii
      (fun _ _ => (hsa fun _ => True).cells _ trivial)
      (fun _ _ => (hsa fun _ => True).cells _ trivial)
      (fun _ _ h => ⟨by show _ < s'.cells.length; rw [hc]; exact h.1, h.2⟩)
      ⟨[], by show s'.writes = [] ++ s.writes; rw [hw]; rfl, fun _ h => nomatch h⟩
      (SelfKeep.of_insts hi) hr.real
      ⟨fun i _ _ _ _ _ _ => (hfld i "").ent, fun i f _ _ _ _ _ _ _ => hfld i f⟩ hv
  | unwind u =>
    rw [hmd] at hcfg
    obtain ⟨hpay, Γ, env, w, n, hr, he, hw', hn, hfb, hut⟩ := hcfg
    exact ⟨payOK_mono hii hoo hpay, Γ, env, w, n, hR hr, he, hw', hn, hfb, hU hut⟩

/-- H2 frame (docs/research/store-wiring.md §2): the configuration typing reads the store's tag
part (`acts`, `parent`, `writeVia`) only through what a tag-only change keeps (`TagsLe`); today
it reads none of it (`config_store`). -/
theorem config_tags {p : Program} {C : W2.Cert} {s s' : State} (h : Config p C s)
    (hm : s'.mode = s.mode) (hk : s'.k = s.k) (hc : s'.cells = s.cells) (ho : s'.objs = s.objs)
    (hi : s'.insts = s.insts) (hct : s'.conts = s.conts) (hw : s'.writes = s.writes)
    (ht : TagsLe s s') : Config p C s' :=
  ht.elim fun _ _ => config_store h hm hk hc ho hi hct hw

/-- H2 frame: `FieldInv` reads the store only through `VTy` (objects, root lengths). -/
theorem fieldInv_tags {s s' : State} (h : FieldInv s) (hp : s'.prog = s.prog) (hk : s'.k = s.k)
    (hc : s'.cells = s.cells) (ho : s'.objs = s.objs) (hi : s'.insts = s.insts) :
    FieldInv s' := by
  intro x inst hx
  have h1 := h x inst (hi ▸ hx)
  have hσ : ObjsLe (s.store Ghost.none) (s'.store Ghost.none) :=
    ObjsLe.of_objs ho (Nat.le_of_eq (congrArg List.length hc.symm))
      (Nat.le_of_eq (congrArg List.length hi.symm))
  rw [hp, hk]
  cases hkd : inst.kind with
  | root _ => rw [hkd] at h1; exact h1
  | user hd _ =>
    rw [hkd] at h1
    exact ⟨h1.1, h1.2.1, fun q hq v hv => vty_mono hσ (h1.2.2.1 q hq v hv), h1.2.2.2⟩

/-- A read's access note keeps the configuration typing: `naNote` changes only `acts` and
`noalias`, which `WfState` reads in its `noalias`, `acts` and `nabnd` fields, and the typing
through the store's tag part, which a note changes tag-only (`config_tags`). -/
theorem wfState_naNote_read {p : Program} {C : W2.Cert} {s : State} {l : Loc} {via : Nat}
    (h : WfState p C s) : WfState p C (naNote s l via false) := by
  obtain ⟨hok, hn⟩ := naOK_read (l := l) (via := via) h.acts h.noalias
  have hb : NaBnd (naNote s l via false) := h.nabnd.note
  have ht : TagsLe s (naNote s l via false) := tagsLe_naNote
  obtain ⟨hp, hc, hf, hcfg, hobj, ⟨L, hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, hfi⟩, hct, hcl⟩, hfz, -, -,
    -, hpd⟩ := h
  rw [naNote_eq] at hn hok hb ht ⊢
  exact ⟨hp, hc, hf, config_tags hcfg rfl rfl rfl rfl rfl rfl rfl ht, hobj,
    ⟨L, expand_acts hE, ⟨⟨a1, a2, a3, a4⟩, ⟨l1, l2⟩, fieldInv_tags hfi rfl rfl rfl rfl rfl⟩, hct,
      hcl⟩, hfz, hn, hok, hb, hpd⟩

end KW.Soundness
