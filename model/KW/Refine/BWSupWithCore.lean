/-
The core of the `with` case of the expression simulation (`wm_coreT`, `wm_core`): the merge of the
body's exit with the aborts that end at the `with`, the join of their arrival contexts against
weir's merged flow, the `with`'s type, and its abort points (those that pass it, a clause's escapes
through the handler's capabilities whose causes in its handler's facts hold at the signatures
supplied, `finally`'s after a `with` that completes), each recorded by weir's edge checks
(decision 334).
-/
module

public import KW.Refine.SimWithMainW2
public import KW.Refine.GuardRun
public import KW.Refine.FrWith
public import KW.Refine.OuterBnd
public import KW.Refine.SimWithJoin
public import KW.Refine.ReachDirect
public import KW.Refine.ReentryCopy

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- An `ImmNode`, or the variant node of what a borrow parameter borrows (`.variantOut`, a payload
binder's of `match &*o`, S3): the nodes a `with` body's context may hold besides levels. -/
def ImmOutNode (n : W2.Node) : Prop := ImmNode n ∨ n = .variantOut

instance : StaleIn ImmOutNode := ⟨.inl trivial⟩

theorem wm_nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, hnd, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (by rw [he]; exact List.mem_map_of_mem hy') hnd.1
    · exact absurd (by rw [← he]; exact List.mem_map_of_mem hx') hnd.1
    · exact wm_nodup_map_inj hnd.2 hx' hy' he

section
variable {p : Program} {C : W2.Cert} {m l : Nat} {c hn : String} {caps : List String} {body : Expr}
  {s : St} {i : Check.Info} {s' : St}

/-- The flow past the merge: the body's exit, met with the record of the aborts that end at the
`with` if there is a live one (a dead record is no path); the merge holds both sides' origins
(decision 2482). -/
theorem wm_merge (tr : WithTr m l c hn caps body s i s') (hw4 : WInv p tr.s4) :
    ((∀ F, tr.s4.aborted.lookup s.ctx.level = some F → F.dead = true) ∧
      (tr.s4.flow.dead = false → tr.s6.flow = tr.s4.flow)) ∨
    ∃ F, tr.s4.aborted.lookup s.ctx.level = some F ∧ F.dead = false ∧ tr.s6.flow.dead = false ∧
      (∀ id, tr.s6.flow.get id = true → F.get id = true) ∧
      (∀ (id : Nat) (lo : Local), tr.s4.ctx.locals[id]? = some lo → Check.mustDestroy p lo.ty = true →
        tr.s6.flow.get id = F.get id) ∧
      (∀ id x, x ∈ F.orig id → x ∈ tr.s6.flow.orig id) ∧
      (tr.s4.flow.dead = false → (∀ id, tr.s6.flow.get id = true → tr.s4.flow.get id = true) ∧
        (∀ id, tr.s4.flow.get id = true → F.get id = true → tr.s6.flow.get id = true) ∧
        (∀ (id : Nat) (lo : Local), tr.s4.ctx.locals[id]? = some lo → Check.mustDestroy p lo.ty = true →
          tr.s4.flow.get id = F.get id) ∧
        (∀ id x, x ∈ tr.s4.flow.orig id → x ∈ tr.s6.flow.orig id)) := by
  rcases tr.merge with ⟨h1, h2⟩ | ⟨fa, j, h1, h2, h3⟩
  · exact .inl ⟨fun F hF => (by rw [h1] at hF; cases hF), fun _ => by rw [h2]⟩
  · have hj := seq_merge_run h2 hw4.mute
    cases hlive : fa.dead
    · right
      refine ⟨fa, h1, hlive, ?_⟩
      rw [h3]
      dsimp only
      have hp4 := hw4.prog
      have hor := hj.orig_r hlive
      have hol := hj.orig_l
      rcases hj with ⟨ha, rfl⟩ | ⟨ha, hb, -⟩ | ⟨ha, -, hd, hg, hag, -⟩
      · exact ⟨hlive, fun _ h => h, fun _ _ _ _ => rfl, hor, fun h => absurd ha (by rw [h]; decide)⟩
      · rw [hlive] at hb; cases hb
      · refine ⟨hd, fun id h => ?_, fun id lo hl hmd => ?_, hor,
          fun h4 => ⟨fun id h => ?_, fun id h1 h2 => ?_, fun id lo hl hmd => hag id lo hl (by rw [hp4]; exact hmd),
            hol h4⟩⟩
        · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.2
        · rw [hg, hag id lo hl (by rw [hp4]; exact hmd)]; cases fa.get id <;> rfl
        · rw [hg] at h; simp only [Bool.and_eq_true] at h; exact h.1
        · rw [hg, h1, h2]; rfl
    · left
      refine ⟨fun F hF => by rw [h1] at hF; cases hF; exact hlive, fun hd4 => ?_⟩
      rw [h3]
      dsimp only
      rcases hj with ⟨ha, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hb, -⟩
      · exact absurd ha (by rw [hd4]; decide)
      · rfl
      · rw [hlive] at hb; cases hb

theorem wm_immCtx_ref {Q : W2.Node → Prop} {L : W2.Ctx} (h : ImmCtxP Q L) {y : String} {r : W2.RefE}
    (hm : (y, W2.Entry.ref r) ∈ L) : ∀ n ∈ r.os, Q n := by
  rcases h _ hm with h | ⟨r', he, hr⟩ | ⟨i, he⟩ | ⟨_, _, he⟩
  · simp [W2.Entry.old] at h
  · cases he; exact hr
  · cases he
  · cases he

/-- ν of a context whose top binds a capability names only the levels below it. -/
theorem wm_nu_lt {bs : List (String × Binding)} {x y : String} {ci : CapInfo} {e : W2.Entry}
    {L : W2.Ctx} (hy : y ≠ "self") {n j : Nat} (hj : nuOf ((x, .cap ci) :: bs) ((y, e) :: L) n = some j) :
    n < L.length := by
  have := nuOf_lt hj
  simp only [List.length_cons] at this
  rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | rfl
  · exact h'
  · simp [nuOf, hy] at hj

/-- The relation of a context in the shape of the body's start, its head capability peeled off. -/
theorem wm_corr_tail {s0 : St} {f : Flow} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {L : W2.Ctx} {mk : List Bool} {x y : String} {ci : CapInfo} {e : W2.Entry}
    (h : Corr p s0 f G cm ((x, .cap ci) :: bs) ((y, e) :: L) (false :: mk)) (hy : y ≠ "self") :
    ∃ cm0, Corr p s0 f G cm0 bs L mk := by
  cases h with
  | cap _ _ _ hr | inst _ _ _ _ _ _ hr =>
    exact ⟨_, hr.widen (L := L.length) (fun _ _ hj => wm_nu_lt hy hj)
      fun _ hn => (nuOf_cons_lt hy hn).symm⟩
  | self | selfS => exact absurd rfl hy


/-- `wm_corr_tail` at any level map and exemption. -/
theorem wm_corrN_tail {s0 : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {L : W2.Ctx} {mk : List Bool} {x y : String} {ci : CapInfo}
    {e : W2.Entry} (h : CorrN p s0 f G X ν cm ((x, .cap ci) :: bs) ((y, e) :: L) (false :: mk))
    (hy : y ≠ "self") : ∃ cm0, CorrN p s0 f G X ν cm0 bs L mk := by
  cases h with
  | cap _ _ _ hr | inst _ _ _ _ _ _ hr => exact ⟨_, hr⟩
  | self | selfS => exact absurd rfl hy
/-- Each name `capSigs` resolves finds a capability or an instance. -/
theorem wm_capSigs_mem {Γ : W2.Ctx} : ∀ {cs : List String} {sigs : List W2.Sig},
    W2.capSigs Γ cs = some sigs → ∀ c ∈ cs, ∃ sg, capSig (Γ.find c) = some sg
  | [], _, _, _, hc => nomatch hc
  | x :: xs, sigs, h, c, hc => by
    simp only [W2.capSigs] at h
    cases hf : Γ.find x with
    | none => simp [hf] at h
    | some e =>
      cases hxs : W2.capSigs Γ xs with
      | none => cases e <;> simp [hf, hxs] at h
      | some ss =>
        rcases List.mem_cons.mp hc with rfl | hc
        · cases e <;> simp [hf, hxs] at h <;> simp [capSig, hf]
        · exact wm_capSigs_mem hxs c hc

/-- A relation at the body's end, read outside the `with`: the body's context's tail, at the
`with`'s `cm` and the guards outside (any entry `we` for `c`, decision 2483). -/
theorem wm_corr_out {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk)
    (tr : WithTr m l c hn caps body s i s') (hc : c ≠ "self") (h4 : With4 p tr) {f : Flow}
    {G : Nat → Prop} {cm1 : Int} {R : W2.Ctx} {we : W2.Entry}
    (hR : Corr p tr.s4 f G cm1 (binds tr.s3.ctx) R (false :: mk))
    (hg : Soundness.Ctx.GLe p R ((c, we) :: Γ)) :
    Corr p tr.s4 f (Guarded s) cm (binds s.ctx) R.tail mk := by
  rcases R with _ | ⟨⟨y, e⟩, L⟩
  · exact absurd hg id
  obtain ⟨rfl, -, hgL⟩ := hg
  rw [with_binds3 tr] at hR
  obtain ⟨cm0, h0⟩ := wm_corr_tail hR hc
  exact corr_recm hi.corr h0 hgL (fun id hid => h4.lvl id (hi.winv.bindSz id hid)) h4.clause

/-- An abort record of the body, read outside the `with`: the record's context's tail, at the
`with`'s `cm`, keeping the record's level map (the body's levels it popped). -/
theorem wm_recRel_out {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk)
    (tr : WithTr m l c hn caps body s i s') (hc : c ≠ "self") (h4 : With4 p tr) {F : Flow} {t cm1 : Int}
    {R : W2.Ctx} {we : W2.Entry} (h : RecRel p tr.s4 F t cm1 (binds tr.s3.ctx) R (false :: mk))
    (hg : Soundness.Ctx.GLe p R ((c, we) :: Γ)) : RecRel p tr.s4 F t cm (binds s.ctx) R.tail mk := by
  rcases R with _ | ⟨⟨y, e⟩, L⟩
  · exact absurd hg id
  obtain ⟨rfl, -, hgL⟩ := hg
  rw [with_binds3 tr] at h
  obtain ⟨ν, hag, hcN, hR1, hR2⟩ := h
  obtain ⟨cm0, h0⟩ := wm_corrN_tail hcN hc
  show RecRel p tr.s4 F t cm (binds s.ctx) L mk
  refine ⟨ν, fun n hn => ?_, corr_G (fun _ h => h.elim)
    (corr_recmN hi.corr h0 hgL (fun id hid => h4.lvl id (hi.winv.bindSz id hid)) h4.clause),
    fun n j hn hj => ?_, fun m r he id hid hlv n hL j hj hjt => ?_⟩
  · rw [hag n (by simp only [List.length_cons]; omega), nuOf_cons_lt hc hn]
  · rcases Nat.lt_or_ge n (L.length + 1) with hlt | hge
    · obtain rfl : n = L.length := by omega
      rw [hag L.length (by simp)] at hj
      simp [nuOf, hc] at hj
    · exact hR1 n j (by simpa using hge) hj
  · exact hR2 m r (by rw [ent_cons_lt (ent_lt he)]; exact he) id
      (by rw [nuOf_cons_lt hc (ent_lt he)]; exact hid) hlv n hL j hj hjt

/-- `c` names the `with`'s own level in the body. -/
theorem wm_nameLv_c (tr : WithTr m l c hn caps body s i s') : NameLv tr.s3 c s.ctx.level :=
  .inl ⟨tr.info, by rw [wa_find3 tr c]; simp, tr.info_.2.1⟩

/-- A level the alignment maps to a weir local holds a local's entry. -/
theorem corrN_nuOf_locK {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : CorrN p s f G X ν cm bs Γ mk) :
    (∀ b ∈ bs, b.1 ≠ "self") → ∀ m j, nuOf bs Γ m = some j →
      ∃ a, W2.Ctx.ent Γ m = some a ∧ locK a = true := by
  induction h with
  | nil => intro _ m j hj; simp [nuOf] at hj
  | @loc _ y _ _ _ bs' Γ' _ _ _ _ _ _ _ ih | @masked _ y _ _ bs' Γ' _ _ _ _ ih
  | @held _ y _ _ bs' Γ' _ _ _ _ _ ih | @ref _ y _ _ _ bs' Γ' _ _ _ _ _ _ ih =>
    intro hns m j hj
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_cons_lt hy hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      exact ⟨_, ent_cons_top _ _, rfl⟩
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    intro hns m j hj
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_cons_lt hy hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      simp [nuOf, hy] at hj
  | @self _ _ bs' Γ' _ _ _ _ ih | @selfS _ _ _ _ bs' Γ' _ _ _ _ _ ih =>
    intro hns m j hj
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [nuOf_self_lt hlt] at hj
      obtain ⟨a, ha, hl⟩ := ih hns m j hj
      exact ⟨a, by rw [ent_cons_lt hlt]; exact ha, hl⟩
    · have := nuOf_lt hj; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      simp [nuOf] at hj

/-- …and a local's entry is at a level the alignment maps. -/
theorem corrN_locK_nuOf {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : CorrN p s f G X ν cm bs Γ mk) :
    (∀ b ∈ bs, b.1 ≠ "self") → ∀ m a, W2.Ctx.ent Γ m = some a → locK a = true →
      ∃ j, nuOf bs Γ m = some j := by
  induction h with
  | nil => intro _ m a ha; simp [W2.Ctx.ent] at ha
  | @loc _ y _ _ _ bs' Γ' _ _ _ _ _ _ _ ih | @masked _ y _ _ bs' Γ' _ _ _ _ ih
  | @held _ y _ _ bs' Γ' _ _ _ _ _ ih | @ref _ y _ _ _ bs' Γ' _ _ _ _ _ _ ih =>
    intro hns m a ha hl
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at ha
      rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m a ha hl
    · have := ent_lt ha; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      exact ⟨_, nuOf_top hy⟩
  | @cap _ _ y _ _ bs' Γ' _ _ _ _ _ ih | @inst _ _ y _ _ bs' Γ' _ _ _ _ _ _ _ _ ih =>
    intro hns m a ha hl
    have hy := hns _ List.mem_cons_self
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at ha
      rw [nuOf_cons_lt hy hlt]
      exact ih (fun b hb => hns b (List.mem_cons_of_mem _ hb)) m a ha hl
    · have := ent_lt ha; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      rw [ent_cons_top] at ha; cases ha; cases hl
  | @self _ _ bs' Γ' _ _ _ _ ih | @selfS _ _ _ _ bs' Γ' _ _ _ _ _ ih =>
    intro hns m a ha hl
    rcases Nat.lt_or_ge m Γ'.length with hlt | hge
    · rw [ent_cons_lt hlt] at ha
      rw [nuOf_self_lt hlt]
      exact ih hns m a ha hl
    · have := ent_lt ha; simp only [List.length_cons] at this
      obtain rfl : m = Γ'.length := by omega
      rw [ent_cons_top] at ha; cases ha; cases hl

/-- The context `Corr` relates holds `VBC` as the whole outer part of a region. -/
theorem wm_vbc0 {s : St} {f : Flow} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") :
    VBC Γ.length Γ Γ :=
  VBC.of_ent fun n r hn o ho m hm _ => by
    subst hm
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
    obtain ⟨j, hj⟩ := corrN_refLoc h y r hy m (.inr ho)
    exact corrN_nuOf_locK h hns m j hj

/-- The context `Corr` relates holds `OBC` as the whole outer part of a region. -/
theorem wm_obc0 {s : St} {f : Flow} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (h : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self") :
    OBC Γ.length Γ.length Γ Γ := by
  refine OBC.of_ent fun n r hn o ho => ⟨fun k hk => ⟨fun _ => ?_, fun _ => by omega⟩, fun m hm hlt => ?_⟩
  · obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
    obtain ⟨j, hj⟩ := corrN_refLoc h y r hy k
      (hk.elim (fun e => by subst e; exact .inl ho) (fun e => by subst e; exact .inr ho))
    exact nuOf_lt hj
  · subst hm
    obtain ⟨y, hy⟩ := KW.Soundness.Ctx.ent_mem hn
    obtain ⟨j, hj⟩ := corrN_refLoc h y r hy m (.inr ho)
    exact corrN_nuOf_locK h hns m j hj

theorem wm_gle_inst {Γ Γ0 : W2.Ctx} (hgle : KW.Soundness.Ctx.GLe p Γ Γ0) {n : Nat} {i : W2.InstE}
    (he : W2.Ctx.ent Γ n = some (.inst i)) : W2.Ctx.ent Γ0 n = some (.inst i) := by
  obtain ⟨b, hb, hab⟩ := ((KW.Soundness.Ctx.GLe.toPw hgle).ent).1 _ he
  cases b <;> simp only [KW.Soundness.Entry.GLe] at hab
  subst hab; exact hb

/-- A use entering capabilities `caps` may enter only levels the context has. -/
theorem wm_mayEnter_lt {Γ R : W2.Ctx} (hgle : KW.Soundness.Ctx.GLe p R Γ)
    (hb : KW.Soundness.Ctx.InstBnd Γ) (caps : List String) {m : Nat}
    (h : R.mayEnter (R.entered (caps.filterMap R.lvl)) m = true) : m < R.length := by
  unfold W2.Ctx.mayEnter at h
  rcases Bool.or_eq_true _ _ |>.mp h with hc | hp
  · have hm := List.contains_iff_mem.mp hc
    unfold W2.Ctx.entered at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hm; exact lvl_lt hc
    · obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hl
      have hlR := lvl_lt hc
      split at hm
      · rename_i i hi
        have := hb l i (wm_gle_inst hgle hi) m hm
        omega
      · cases hm
  · simp only [Bool.and_eq_true] at hp
    obtain ⟨hp, -⟩ := hp
    unfold W2.Ctx.param at hp
    split at hp
    · rename_i i hi; exact ent_lt hi
    · cases hp

/-- A use entering capabilities `caps` meets no variant of a level it may enter, in a context that
follows `Corr`'s (`GLe`) whose borrows hold variants of outer levels only of locals' (`VBC`), and
`hs` variants only of levels the alignment maps to weir locals. -/
theorem wm_varOutV {s : St} {f : Flow} {G : Nat → Prop} {cm : Int} {bs : List (String × Binding)}
    {Γ R : W2.Ctx} {mk : List Bool} {hs : List W2.Node} (h : Corr p s f G cm bs Γ mk)
    (hns : ∀ b ∈ bs, b.1 ≠ "self") (hgle : KW.Soundness.Ctx.GLe p R Γ) (hv : VBC Γ.length Γ R)
    (hh : ∀ m, W2.Node.variant m none ∈ hs → ∃ j, nuOf bs Γ m = some j) (caps : List String)
    (hcaps : ∀ c ∈ caps, ∃ sg, capSig (Γ.find c) = some sg) :
    VarOut R (R.entered (caps.filterMap R.lvl)) hs := by
  have hE : ∀ m j, nuOf bs Γ m = some j → R.mayEnter (R.entered (caps.filterMap R.lvl)) m = false := by
    intro m j hj
    have hnotC : (R.entered (caps.filterMap R.lvl)).contains m = false := by
      cases hc : (R.entered (caps.filterMap R.lvl)).contains m with
      | false => rfl
      | true =>
        rw [entered_noLoc h hns hgle caps hcaps m (List.contains_iff_mem.mp hc)] at hj; cases hj
    have hnotP : R.param m = false := by
      unfold W2.Ctx.param
      split
      · rename_i i hei
        exact absurd (wm_gle_inst hgle hei) ((CorrN.nuOf_noCap h hns m j hj).2 i)
      · rfl
    simp only [W2.Ctx.mayEnter, hnotC, hnotP, Bool.false_and, Bool.or_false]
  intro m hm
  refine ⟨fun hv' => ?_, fun y r hy hv' => ?_⟩
  · obtain ⟨j, hj⟩ := hh m hv'; rw [hE m j hj] at hm; cases hm
  · have hmL : m < Γ.length := by rw [← hgle.length]; exact wm_mayEnter_lt hgle h.bnd.2 caps hm
    obtain ⟨a, ha, hla⟩ := hv.mem_vl y r hy m hv' hmL
    obtain ⟨j, hj⟩ := corrN_locK_nuOf h hns m a ha hla
    rw [hE m j hj] at hm; cases hm

/-- Contexts entry by entry the same past equally long prefixes. -/
theorem wm_gle_suffix : ∀ {Γ1 Γ1' A A' : W2.Ctx}, KW.Soundness.Ctx.GLe p (Γ1 ++ A) (Γ1' ++ A') →
    A.length = A'.length → KW.Soundness.Ctx.GLe p A A' := by
  intro Γ1 Γ1' A A' h hl
  have hlen := h.length
  simp only [List.length_append] at hlen
  have h' := KW.Soundness.Ctx.GLe.drop_app Γ1' h
  rwa [show Γ1'.length = Γ1.length by omega, List.drop_left] at h'

/-- The guard in force's run on an abort's context owes nothing down to any capability bound before
its install at the level the abort reaches: its run leaves no local it must destroy above that level
(`CrossOk`'s last clause, `corr_gle_abortFreeTo` from the install's `Corr`), whatever the
capability the abort is through (an escape of the `with` through another than its own). -/
theorem wm_crossOk_recap {C : W2.Cert} {s : St} {Γ L : W2.Ctx} {mk : List Bool} {t : Int}
    {c c' : String} (hLg : KW.Soundness.Ctx.GLe p L Γ) (hc' : c' ≠ "self")
    (h : CrossOk p C s Γ mk t c L) : CrossOk p C s Γ mk t c' L := by
  intro g hg hlt s0 s1 Γ0 cm0 mk0 H hgi Γ1 A hL hA hco
  obtain ⟨og, hog, ha, hty, hk⟩ := h g hg hlt s0 s1 Γ0 cm0 mk0 H hgi Γ1 A hL hA hco
  refine ⟨og, hog, ha, hty, fun hn => ⟨fun hnl => ?_, (hk hn).2⟩⟩
  obtain ⟨Γ1', A', mk1, hΓ, -, -, -, -, hA'⟩ := hgi.split
  have hgA : KW.Soundness.Ctx.GLe p A (Γ0.hold H) := by
    rw [hL, hΓ] at hLg
    have hl' : A'.length = Γ0.length := by
      rw [hA'.length]; simp [W2.Ctx.hold]
    exact (wm_gle_suffix hLg (by rw [hA, hl'])).trans hA'
  have hgo : KW.Soundness.Ctx.GLe p og.ctx Γ0 :=
    ((KW.Soundness.chk_gle' g.body hog).1.trans (KW.Soundness.Ctx.GLe.prune _)).trans
      (KW.Soundness.Ctx.GLe.restore H hgA)
  rcases hnl with ⟨ci, hb, ht⟩ | ⟨hs, -⟩
  · exact (corr_gle_abortFreeTo hgi.inv0.corr (.inl ⟨ci, hb, ht⟩) hgi.inv0.decl.fieldsMd hgo (hk hn).2).2
  · exact absurd hs hc'

/-- `WLv` of an abort through another capability than its own (`wm_crossOk_recap`). -/
theorem WLv.recap {C : W2.Cert} {s s' : St} {Γ L : W2.Ctx} {cm t : Int} {mk : List Bool} {ns : Prop}
    {c c' : String} (h : WLv p C s s' Γ cm mk ns c L t) (hLg : KW.Soundness.Ctx.GLe p L Γ)
    (hc' : c' ≠ "self") : WLv p C s s' Γ cm mk ns c' L t :=
  ⟨h.1, h.2.1, wm_crossOk_recap hLg hc' h.2.2.1, h.2.2.2⟩

/-- The context past the `with`: the body's exit joined with the contexts the aborts that end at
it arrive with, pruned, related to the flow past the merge (any entry `we` for `c`, decision
2483). The records keep their level maps (`RecRel`): a borrow the prune kills names a level the body
popped directly (`hU`, `hN`, `hΓ0`: no part names an outer level the body assigns, the others only
shrink), a dead `let` local of the body among its origins (`wj_pruneJoin`). -/
theorem wm_join {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk)
    (tr : WithTr m l c hn caps body s i s') (hc : c ≠ "self") (h4 : With4 p tr) (hw4 : WInv p tr.s4)
    {T : Ty} {e : W2.Entry} {Γb : W2.Ctx} {arr : List W2.Arr} {bos : List W2.Node} {we : W2.Entry}
    (hpb : Post p C tr.s3 ((c, we) :: Γ) s.ctx.level (false :: mk)
      ⟨T, (c, e) :: Γb, arr, bos⟩ tr.bi tr.s4)
    (hgb : Soundness.Ctx.GLe p ((c, e) :: Γb) ((c, we) :: Γ))
    (harr : Soundness.ArrsGLe p arr ((c, we) :: Γ)) (Asg : Nat → Prop)
    (hU : ∀ K ∈ Γb :: wOwn c arr, ∀ k < Γ.length, ¬ Asg k → ∀ r', K.ent k = some (.ref r') →
      ∀ x ∈ r'.os, x = .stale ∨ ∃ r0, Γ.ent k = some (.ref r0) ∧ x ∈ r0.os)
    (hN : ∀ K ∈ Γb :: wOwn c arr, ∀ k, Asg k → ∀ m r, K.ent m = some (.ref r) → ¬ LvIn k r.os)
    (hΓ0 : ∀ k r0, Γ.ent k = some (.ref r0) → ∀ x ∈ r0.os,
      (∀ n, x.lvl = some n → n < Γ.length) ∧ ∀ k', x = .loc k' → ¬ Asg k') :
    ∃ Γj, ((T ≠ .never ∧ W2.joinAll p Γb (wOwn c arr) = some Γj) ∨
      (T = .never ∧ wOwn c arr = [] ∧ Γj = Γb) ∨
      (T = .never ∧ ∃ L Ls, wOwn c arr = L :: Ls ∧ W2.joinAll p L Ls = some Γj)) ∧
    Soundness.Ctx.GLe p Γj Γ ∧
    ((T ≠ .never ∨ wOwn c arr ≠ []) →
      Corr p tr.s4 tr.s6.flow (Guarded s) cm (binds s.ctx) Γj.prune mk ∧ tr.s6.flow.dead = false) ∧
    (∀ L ∈ wOwn c arr, RecRel p tr.s4 tr.s6.flow s.ctx.level cm (binds s.ctx) L mk) := by
  have hgΓb : Soundness.Ctx.GLe p Γb Γ := hgb.2.2
  have hw := hi.winv
  have hns := hi.noself
  have hbind : ∀ j ∈ locIds (binds s.ctx), lvlOf tr.s4 j ≤ s.ctx.level := fun j hj => by
    rw [h4.lvl j (hw.bindSz j hj)]; exact hw.bindLe j hj
  have hb4 : binds tr.s4.ctx = (c, .cap tr.info) :: binds s.ctx := by
    unfold binds; rw [h4.scopes]; simp
  have hbS : ∀ j ∈ locIds (binds tr.s4.ctx), lvlOf tr.s4 j ≤ s.ctx.level := by
    rw [hb4]; intro j hj; exact hbind j (by simpa [locIds] using hj)
  have hb4s : ∀ j ∈ locIds (binds tr.s4.ctx), j ∈ locIds (binds s.ctx) := by
    rw [hb4]; intro j hj; simpa [locIds] using hj
  -- each abort that ends at the `with` arrives with what the record realises, at its level map
  have hrec : ∀ L ∈ wOwn c arr, ∃ F, tr.s4.aborted.lookup s.ctx.level = some F ∧ F.dead = false ∧
      RecRel p tr.s4 F s.ctx.level cm (binds s.ctx) L mk ∧ Soundness.Ctx.GLe p L Γ := by
    intro L hL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    obtain ⟨hr, hrc⟩ := List.mem_filter.mp hr
    have hrc : r.cap = c := by simpa using hrc
    have hwl : s.ctx.level ∈ tr.s3.ctx.withs := by rw [tr.ctx3]; exact List.mem_cons_self
    have hGl : GuardsLe tr.s3 s.ctx.level := fun g hg =>
      hi.winv.guardLe g (by rw [tr.ctx3] at hg; exact hg)
    obtain ⟨F, hF, hd, hcF⟩ :=
      hpb.ab r hr s.ctx.level (ALv.name (hrc ▸ wm_nameLv_c tr)) hwl hGl
    have hgr := harr r hr
    refine ⟨F, hF, hd, wm_recRel_out hi tr hc h4 hcF hgr, ?_⟩
    rcases hR : r.ctx with _ | ⟨⟨y, e'⟩, L'⟩
    · rw [hR] at hgr; exact absurd hgr id
    · rw [hR] at hgr; exact hgr.2.2
  -- the body's exit, when it completes
  have hexit : T ≠ .never → Corr p tr.s4 tr.s4.flow (Guarded s) cm (binds s.ctx) Γb mk ∧
      tr.s4.flow.dead = false := by
    intro hT
    obtain ⟨c1, c2, -, -⟩ := hpb.ok hT
    exact ⟨wm_corr_out hi tr hc h4 (call_corrX_nil c1) hgb, c2⟩
  -- the parts, at their level maps
  have hCrec : ∀ (f : Flow) (L : W2.Ctx), RecRel p tr.s4 f s.ctx.level cm (binds s.ctx) L mk →
      Soundness.Ctx.GLe p L Γ → ∃ ν, (∀ n < L.length, ν n = nuOf (binds s.ctx) L n) ∧
        CorrN p tr.s4 f (Guarded s) (DeadH p tr.s4 f) ν cm (binds s.ctx) L mk ∧
        RecDead p tr.s4 f s.ctx.level (binds s.ctx) L ν := fun f L h hg =>
    let ⟨ν, a, c, d⟩ := h
    ⟨ν, a, corr_recmN hi.corr (c.X_mono fun _ x => x.toH hb4s) hg
      (fun id hid => h4.lvl id (hw.bindSz id hid)) h4.clause, d⟩
  have hCcorr : ∀ (f : Flow) (L : W2.Ctx), Corr p tr.s4 f (Guarded s) cm (binds s.ctx) L mk →
      ∃ ν, (∀ n < L.length, ν n = nuOf (binds s.ctx) L n) ∧
        CorrN p tr.s4 f (Guarded s) (DeadH p tr.s4 f) ν cm (binds s.ctx) L mk ∧
        RecDead p tr.s4 f s.ctx.level (binds s.ctx) L ν := fun _ L h =>
    ⟨nuOf (binds s.ctx) L, fun _ _ => rfl, h, RecDead.of_nuOf hbind⟩
  have hdir : ∀ (A : W2.Ctx) (Ls : List W2.Ctx) (Γj : W2.Ctx), (∀ K ∈ A :: Ls, K ∈ Γb :: wOwn c arr) →
      W2.joinAll p A Ls = some Γj → Soundness.Ctx.GLe p Γj Γ →
      ∀ K ∈ A :: Ls, ∀ m r, K.ent m = some (.ref r) → Γj.reachesFrom Γj.length r.os = true →
        ∃ x ∈ r.os, ∃ n, x.lvl = some n ∧ Γj.length ≤ n := by
    intro A Ls Γj hsub hj hgj
    rw [hgj.length]
    exact wj_hdir (Γ0 := Γ) Asg hj (fun K hK => hU K (hsub K hK)) (fun K hK => hN K (hsub K hK)) hΓ0
  rcases wm_merge (p := p) tr hw4 with ⟨hnone, h6⟩ | ⟨F, hF, -, hd6, hjF, hag, hjo, hlive⟩
  · -- no live record of an abort that ends at the `with`
    have hown : wOwn c arr = [] := by
      cases ho : wOwn c arr with
      | nil => rfl
      | cons L Ls =>
        obtain ⟨F, hF, hd, -⟩ := hrec L (by rw [ho]; exact List.mem_cons_self)
        have := hnone F hF; rw [hd] at this; cases this
    by_cases hT : T = .never
    · rw [hown]
      exact ⟨Γb, .inr (.inl ⟨hT, rfl, rfl⟩), hgΓb, fun h => by simp [hT] at h, fun _ h => nomatch h⟩
    · obtain ⟨c1, c2⟩ := hexit hT
      have hsub : ∀ K ∈ [Γb], K ∈ Γb :: wOwn c arr := fun K hK => by
        simp only [List.mem_singleton] at hK; subst hK; exact List.mem_cons_self
      have hc6 := wj_pruneJoin (A := Γb) (Ls := []) (Γ0 := Γ) hi.decl.fieldsMd hns hbind hbS rfl
        (fun K hK => by simp only [List.mem_singleton] at hK; subst hK; exact hgΓb)
        (fun K hK => by simp only [List.mem_singleton] at hK; subst hK; exact hCcorr _ _ c1)
        (hdir Γb [] Γb hsub rfl hgΓb)
      rw [hown, h6 c2]
      exact ⟨Γb, .inl ⟨hT, rfl⟩, hgΓb, fun _ => ⟨hc6, c2⟩, fun _ h => nomatch h⟩
  · -- the record `F` of the aborts that end there
    have hcF : ∀ L ∈ wOwn c arr, RecRel p tr.s4 F s.ctx.level cm (binds s.ctx) L mk := by
      intro L hL
      obtain ⟨F', hF', -, h1, -⟩ := hrec L hL
      rw [hF] at hF'; cases hF'; exact h1
    have hgL : ∀ L ∈ wOwn c arr, Soundness.Ctx.GLe p L Γ := fun L hL => by
      obtain ⟨_, _, _, _, h⟩ := hrec L hL; exact h
    have hjL : ∀ L ∈ wOwn c arr, RecRel p tr.s4 tr.s6.flow s.ctx.level cm (binds s.ctx) L mk :=
      fun L hL => RecRel.abort_mono hjF ⟨fun id lo hl hmd => hag id lo hl hmd, hjo⟩ (hcF L hL)
    by_cases hT : T = .never
    · cases ho : wOwn c arr with
      | nil =>
        exact ⟨Γb, .inr (.inl ⟨hT, rfl, rfl⟩), hgΓb, fun h => by simp [hT] at h,
          fun L hL => nomatch hL⟩
      | cons L Ls =>
        have hmem : ∀ K ∈ L :: Ls, K ∈ wOwn c arr := fun K hK => by rw [ho]; exact hK
        have hgA : ∀ K ∈ L :: Ls, Soundness.Ctx.GLe p K Γ := fun K hK => hgL K (hmem K hK)
        have hCA : ∀ K ∈ L :: Ls, ∃ ν, (∀ n < K.length, ν n = nuOf (binds s.ctx) K n) ∧
            CorrN p tr.s4 tr.s6.flow (Guarded s) (DeadH p tr.s4 tr.s6.flow) ν cm (binds s.ctx) K mk ∧
            RecDead p tr.s4 tr.s6.flow s.ctx.level (binds s.ctx) K ν := fun K hK =>
          hCrec _ K (hjL K (hmem K hK)) (hgA K hK)
        obtain ⟨Γj, hj⟩ := wj_join_exists hi.decl.fieldsMd hgA fun K hK =>
          let ⟨ν, _, hcK, _⟩ := hCA K hK; ⟨_, ν, hcK⟩
        have hgj := wj_joinAll_gle hj (hgA L List.mem_cons_self)
        exact ⟨Γj, .inr (.inr ⟨hT, L, Ls, rfl, hj⟩), hgj,
          fun _ => ⟨wj_pruneJoin hi.decl.fieldsMd hns hbind hbS hj hgA hCA
            (hdir L Ls Γj (fun K hK => List.mem_cons_of_mem _ (hmem K hK)) hj hgj), hd6⟩,
          fun L' h => hjL L' (hmem L' h)⟩
    · obtain ⟨c1, c2⟩ := hexit hT
      obtain ⟨h1, h2, h3, h4o⟩ := hlive c2
      have hj4 : Corr p tr.s4 tr.s6.flow (Guarded s) cm (binds s.ctx) Γb mk :=
        seq_corr_flow c1 h1 (fun id lo hl hmd h => h2 id h (by rw [← h3 id lo hl hmd]; exact h))
          fun id _ _ ho => h4o id _ ho
      have hgA : ∀ K ∈ Γb :: wOwn c arr, Soundness.Ctx.GLe p K Γ := fun K hK =>
        (List.mem_cons.mp hK).elim (fun e => by subst e; exact hgΓb) (hgL K)
      have hCA : ∀ K ∈ Γb :: wOwn c arr, ∃ ν, (∀ n < K.length, ν n = nuOf (binds s.ctx) K n) ∧
          CorrN p tr.s4 tr.s6.flow (Guarded s) (DeadH p tr.s4 tr.s6.flow) ν cm (binds s.ctx) K mk ∧
          RecDead p tr.s4 tr.s6.flow s.ctx.level (binds s.ctx) K ν := fun K hK =>
        (List.mem_cons.mp hK).elim (fun e => by subst e; exact hCcorr _ _ hj4)
          (fun h => hCrec _ K (hjL K h) (hgL K h))
      obtain ⟨Γj, hj⟩ := wj_join_exists hi.decl.fieldsMd hgA fun K hK =>
        let ⟨ν, _, hcK, _⟩ := hCA K hK; ⟨_, ν, hcK⟩
      have hgj := wj_joinAll_gle hj hgΓb
      exact ⟨Γj, .inl ⟨hT, hj⟩, hgj, fun _ => ⟨wj_pruneJoin hi.decl.fieldsMd hns hbind hbS hj hgA hCA
        (hdir Γb (wOwn c arr) Γj (fun K hK => hK) hj hgj), hd6⟩, hjL⟩

/-- A context an abort that ends at the `with` arrives with refines the `with`'s start (any entry
for `c`, decision 2483). -/
theorem wm_own_gle {Γ : W2.Ctx} {σ : W2.Entry} {arr : List W2.Arr}
    (harr : Soundness.ArrsGLe p arr ((c, σ) :: Γ)) : ∀ L ∈ wOwn c arr, Soundness.Ctx.GLe p L Γ := by
  intro L hL
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
  have hg := harr r (List.mem_filter.mp hr).1
  rcases hR : r.ctx with _ | ⟨⟨y, e'⟩, L'⟩
  · rw [hR] at hg; exact absurd hg id
  · rw [hR] at hg; exact hg.2.2

/-- An abort target the code names is below the current level. -/
theorem wm_nameLv_lt {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) {x : String}
    {t : Int} (h : NameLv s x t) : t < s.ctx.level := by
  by_cases ht : t ∈ s.ctx.withs
  · exact hi.winv.withsLt t ht
  · exact hi.capLv x t h ht

/-- A name other than the `with`'s capability names the same target in the body. -/
theorem wm_nameLv_to3 (tr : WithTr m l c hn caps body s i s') {x : String} {t : Int} (hx : x ≠ c)
    (h : NameLv s x t) : NameLv tr.s3 x t := by
  rcases h with ⟨ci, hb, ht⟩ | ⟨hs, cl, hcl, ht⟩
  · refine .inl ⟨ci, ?_, ht⟩
    rw [wa_find3 tr x, if_neg (Ne.symm hx)]; exact hb
  · exact .inr ⟨hs, cl, by rw [tr.ctx3]; exact hcl, ht⟩

theorem wm_nameLv_of3 (tr : WithTr m l c hn caps body s i s') {x : String} {t : Int} (hx : x ≠ c)
    (h : NameLv tr.s3 x t) : NameLv s x t := by
  rcases wa_nameLv3 tr h with ⟨e, -⟩ | h
  · exact absurd e hx
  · exact h

/-- A recorded path carried along steps that only join records and add locals. -/
theorem wm_carry {a b : St} {t cm : Int} {bs : List (String × Binding)} {L : W2.Ctx} {mk : List Bool}
    (hab : AbExt p a b) (hl : LocExt a b) (hcl : b.ctx.clause = a.ctx.clause)
    (hfr : b.ctx.frame = a.ctx.frame)
    (h : ∃ F, a.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p a F t cm bs L mk)
    (hb : ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) := by
      first | exact fun _ _ h => h | simp_all)
    (hh : HdrEq a.ctx b.ctx := by first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact HdrEq.refl _) :
    ∃ F, b.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p b F t cm bs L mk := by
  obtain ⟨F, hF, hd, hc⟩ := h
  obtain ⟨F', hF', k⟩ := hab t F hF
  obtain ⟨hd', h1, h2⟩ := k hd
  exact ⟨F', hF', hd', (hc.abort_mono h1 h2).ext hl hcl hfr hb hh⟩

theorem wm_md_plain {t : Ty} (ht : W4.tyW4 t = true) (hmd : W2.md p t = true) :
    (CTy.of t).plain = false := by
  cases t <;> simp_all [W4.tyW4, W2.tyW2, W2.md, CTy.of, CTy.plain]

/-- A name other than the `with`'s capability reaches the same levels in the body. -/
theorem wm_aLv_to3 (tr : WithTr m l c hn caps body s i s') {x : String} {O : List String} {t : Int}
    (hx : x ≠ c) (h : ALv s x O t) : ALv tr.s3 x O t := by
  rcases h with h | ⟨fs, ci, hb, rest⟩
  · exact .inl (wm_nameLv_to3 tr hx h)
  · exact .inr ⟨fs, ci, by rw [wa_find3 tr x, if_neg (Ne.symm hx)]; exact hb, rest⟩

theorem wm_escLv_to3 (tr : WithTr m l c hn caps body s i s') {x : String} {O : List String} {t : Int}
    {fs : Check.Fact} (hx : x ≠ c) (h : EscLv s x O t fs) : EscLv tr.s3 x O t fs := by
  obtain ⟨ci, hb, rest⟩ := h
  exact ⟨ci, by rw [wa_find3 tr x, if_neg (Ne.symm hx)]; exact hb, rest⟩

/-- A level an abort point reaches is below the current one. -/
theorem wm_aLv_lt {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) {x : String}
    {O : List String} {t : Int} (h : ALv s x O t) : t < s.ctx.level := by
  by_cases ht : t ∈ s.ctx.withs
  · exact hi.winv.withsLt t ht
  · rcases h with h | ⟨fs, h⟩
    · exact hi.capLv x t h ht
    · exact hi.escLv x O t fs h ht

/-- Outside the unit's `with`s, a level an abort point reaches is below every local bound. -/
theorem wm_aLv_low {Γ : W2.Ctx} {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) {x : String}
    {O : List String} {t : Int} (h : ALv s x O t) (htw : t ∉ s.ctx.withs) :
    ∀ id ∈ locIds (binds s.ctx), t < lvlOf s id := by
  rcases h with h | ⟨fs, h⟩
  · exact hi.capLow x t h htw
  · exact hi.escLow x O t fs h htw

/-- What `Post` asks of one abort point of the `with` (its levels by `WLv`). -/
def WArr (p : Program) (C : W2.Cert) (s s' : St) (Γ : W2.Ctx) (cm : Int) (mk : List Bool) (i : Check.Info)
    (r : W2.Arr) : Prop :=
  (∀ t, ALv s r.cap r.ops t → WLv p C s s' Γ cm mk (r.cap ≠ "self") r.cap r.ctx t) ∧
  (∃ t, NameLv s r.cap t ∧ t ∈ i.eff.aborts.map (·.1)) ∧
  (r.cap = "self" → ∃ cl, s.ctx.clause = some cl ∧ cl.kind = .fallible ∧
    (r.val = .never ∨ cl.withTy.hasErr = true ∨
      (cl.withTy.same (CTy.of r.val) = true ∧ W4.tyW4 r.val = true))) ∧
  (∀ ci, ((binds s.ctx).find? (·.1 == r.cap)).map (·.2) = some (.cap ci) →
    ∀ sg, capSig (W2.Ctx.find Γ r.cap) = some sg → CauseOps i.eff ci sg r.ops) ∧
  (∀ t fs, EscLv s r.cap r.ops t fs →
    t ∈ i.eff.aborts.map (·.1) ∧ ∀ c ∈ fs, c ∈ i.eff.abortsWhy (· == t))

theorem wm_post {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o : W2.Out}
    (hc : Ctl p s s') (hw : WInv p s')
    (hok : o.ty ≠ .never → Corr p s' s'.flow (Guarded s') cm (binds s.ctx) o.ctx mk ∧
      s'.flow.dead = false ∧ i.ty = CTy.of o.ty ∧ (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
      PhiVal s' (nuOf (binds s.ctx) o.ctx) i.origins o.ty o.os)
    (ha : ∀ r ∈ o.arr, WArr p C s s' Γ cm mk i r)
    (hX : ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs →
      CrossAb p C s Γ mk s' t r.cap r.ctx) : Post p C s Γ cm mk o i s' :=
  { ctl := hc, winv := hw,
    ok := fun hn => let h := hok hn; ⟨h.1.X_mono fun _ => Or.inr, h.2⟩
    eff := fun r hr => (ha r hr).2.1
    ab := fun r hr t ht htw hG => ((ha r hr).1 t ht).1 htw hG
    pend := fun r hr t ht => ((ha r hr).1 t ht).2.1
    crossOk := fun r hr t ht => ((ha r hr).1 t ht).2.2.1
    selfOk := fun r hr => (ha r hr).2.2.1
    cause := fun r hr => (ha r hr).2.2.2.1
    escEff := fun r hr => (ha r hr).2.2.2.2
    afT := fun r hr hns t ht => ((ha r hr).1 t ht).2.2.2 hns
    abX := hX }

/-- An entry of a context's tail is the context's at the same level. -/
theorem wm_ent_tail {L : W2.Ctx} {m : Nat} {a : W2.Entry} (h : W2.Ctx.ent L.tail m = some a) :
    W2.Ctx.ent L m = some a := by
  cases L with
  | nil => exact h
  | cons x L =>
    obtain ⟨y, e⟩ := x
    have h' : W2.Ctx.ent L m = some a := h
    rw [ent_cons_lt (ent_lt h')]; exact h'

/-- What origins naming only outer levels no assigned name resolves to reach through the body's
exit stays below the `with` (`hU`: an unassigned outer borrow only shrinks; `hΓ0`: the start's
borrows name such levels only). -/
theorem wm_reach_bnd {Γ Γb : W2.Ctx} (Asg : Nat → Prop)
    (hU : ∀ k < Γ.length, ¬ Asg k → ∀ r', Γb.ent k = some (.ref r') → ∀ x ∈ r'.os,
      x = .stale ∨ ∃ r0, Γ.ent k = some (.ref r0) ∧ x ∈ r0.os)
    (hΓ0 : ∀ k r0, Γ.ent k = some (.ref r0) → ∀ x ∈ r0.os,
      (∀ n, x.lvl = some n → n < Γ.length) ∧ ∀ k', x = .loc k' → ¬ Asg k')
    {N : Nat} (hN : Γ.length ≤ N) {os : List W2.Node}
    (ho : ∀ x ∈ os, (∀ n, x.lvl = some n → n < Γ.length) ∧ ∀ k', x = .loc k' → ¬ Asg k') :
    Γb.reachesFrom N os = false := by
  have hR := KW.Soundness.Ctx.reachF_ind (Γ := Γb)
    (fun x => (∀ n, x.lvl = some n → n < Γ.length) ∧ ∀ k', x = .loc k' → ¬ Asg k')
    (fun m r hm he o ho' => by
      have hml : m < Γ.length := hm.1 m rfl
      rcases hU m hml (hm.2 m rfl) r he o ho' with rfl | ⟨r0, h0, hx0⟩
      · exact ⟨fun n hn => by simp [W2.Node.lvl] at hn, fun k' h => nomatch h⟩
      · exact hΓ0 m r0 h0 o hx0) Γb.length os ho
  unfold W2.Ctx.reachesFrom W2.Ctx.reach
  rw [List.any_eq_false]
  intro x hx
  have := (hR x hx).1
  cases hk : x.lvl with
  | none => simp
  | some k => have := this k hk; simp; omega

/-- `corr_unw` at any level map, no guard in force: the path recorded for an abort to `t` realises
a record's context. -/
theorem wm_corrN_unw {s : St} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx}
    {mk : List Bool} {t : Int} {F : Flow} {ν : Nat → Option Nat}
    (h : CorrN p s s.flow (fun _ => False) (DeadHR p s s.flow bs) ν cm bs Γ mk)
    (hF : UnwFlow p s.ctx s.flow t F)
    (hrep : ∀ id ∈ locIds bs, t < lvlOf s id → s.flow.get id = true →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false)
    (hgd : ∀ id ∈ locIds bs, ¬ Crossed s.ctx t id) :
    CorrN p s F (fun _ => False) (DeadHR p s F bs) ν cm bs Γ mk := by
  have keep : ∀ id t', LocOK s id t' → W2.md p t' = true → s.flow.get id = true →
      lvlOf s id ≤ t → ¬ Crossed s.ctx t id → F.get id = true := by
    intro id t' hl hmd hown hlv hcr
    obtain ⟨l, hl0, _, hlt, ht⟩ := hl
    have hlv' : l.level ≤ t := by
      simpa [lvlOf, Array.getD_eq_getD_getElem?, hl0] using hlv
    exact hF.2.1 id l hl0 (by rw [hlt, ← md_of p t' ht]; exact hmd) hown hlv' hcr
  have unr : ∀ id t', LocOK s id t' → W2.md p t' = true → s.flow.get id = true →
      id ∈ locIds bs → F.get id = true := by
    intro id t' hl hmd hown hid
    refine keep id t' hl hmd hown (Int.not_lt.mp fun hlt => ?_) (hgd id hid)
    have := hrep id hid hlt hown
    obtain ⟨hty, _⟩ := LocOK.getD hl
    rw [hty, ← md_of p t' hl.choose_spec.2.2.2, hmd] at this
    exact Bool.noConfusion this
  have h' := h.X_mono fun _ hd => hd.keep (fun k _ j hj => hF.2.2 k j hj)
    fun j _ hj => Bool.eq_false_iff.mpr fun ht => by rw [hF.1 j ht] at hj; cases hj
  clear h
  generalize DeadHR p s F bs = X at h' ⊢
  induction h' with
  | nil => exact .nil _
  | @loc _ x id t' o bs0 _ _ hl hlv ho hg hcp _ ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs0) := by simp [locIds]
    exact .loc hl hlv ⟨fun hw => ho.1 (hF.1 id hw), fun hmd ho' => unr id t' hl hmd (ho.2 hmd ho') hid⟩
      hg hcp (ih (fun j hj => hrep j (by simp [locIds, hj])) (fun j hj => hgd j (by simp [locIds, hj]))
        fun j t'' a b c e => unr j t'' a b c (by simp [locIds, e]))
  | masked hl hlv _ ih =>
    exact .masked hl hlv (ih (fun j hj => hrep j (by simp [locIds, hj]))
      (fun j hj => hgd j (by simp [locIds, hj])) fun j t'' a b c e => unr j t'' a b c (by simp [locIds, e]))
  | ref hl hlv hr hφ _ ih =>
    exact .ref hl hlv hr (hφ.keep hl.lt fun id j _ h => hF.2.2 id j h)
      (ih (fun j hj => hrep j (by simp [locIds, hj]))
      (fun j hj => hgd j (by simp [locIds, hj])) fun j t'' a b c e => unr j t'' a b c (by simp [locIds, e]))
  | @held _ x id t' bs0 _ _ hl hlv hfo _ ih =>
    have hid : id ∈ locIds ((x, Binding.loc id) :: bs0) := by simp [locIds]
    exact .held hl hlv (fun hmd => unr id t' hl hmd (hfo hmd) hid)
      (ih (fun j hj => hrep j (by simp [locIds, hj])) (fun j hj => hgd j (by simp [locIds, hj]))
        fun j t'' a b c e => unr j t'' a b c (by simp [locIds, e]))
  | cap h1 h2 h3 _ ih =>
    exact .cap h1 h2 h3 (ih (fun j hj => hrep j (by simpa [locIds] using hj))
      (fun j hj => hgd j (by simpa [locIds] using hj)) fun j t'' a b c e => unr j t'' a b c (by simpa [locIds] using e))
  | inst h1 h2 h3 h4 h5 h6 _ ih =>
    exact .inst h1 h2 h3 h4 h5 h6 (ih (fun j hj => hrep j (by simpa [locIds] using hj))
      (fun j hj => hgd j (by simpa [locIds] using hj)) fun j t'' a b c e => unr j t'' a b c (by simpa [locIds] using e))
  | self h1 h2 _ ih => exact .self h1 h2 (ih hrep hgd unr)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 (h3.lose hF.1) (ih hrep hgd unr)

/-- `corr_mdOwn` at any level map. -/
theorem wm_corrN_mdOwn {s : St} {f : Flow} {G X : Nat → Prop} {ν : Nat → Option Nat} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) {id : Nat} (hid : id ∈ mdOwnIds p bs Γ mk) :
    f.get id = true ∧ ∃ T, LocOK s id T ∧ W2.md p T = true := by
  revert hid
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
  | held _ _ _ _ ih | cap _ _ _ _ ih | inst _ _ _ _ _ _ _ ih | ref _ _ _ _ _ ih =>
    intro hid
    rw [mdOwnIds_cons_ne (by simp)] at hid
    simp only [mdHere, List.nil_append] at hid
    exact ih hid
  | self _ _ _ ih => intro hid; rw [mdOwnIds_other] at hid; exact ih hid
  | selfS _ _ _ _ ih => intro hid; rw [mdOwnIds_selfS] at hid; exact ih hid

/-- `FieldsRel.lose` with the flows compared on the state's locals only. -/
theorem wm_fieldsRel_lose {s : St} {F F' : Flow} {hn : String}
    (h1 : ∀ id < s.ctx.locals.size, F'.get id = true → F.get id = true) :
    ∀ {fs : List (String × Bool)} {ws : List (String × Nat)}, FieldsRel p s F hn fs ws →
      FieldsRel p s F' hn fs ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨e, ⟨t, l, ht, hc, hm, hl, hk, hty, ho⟩, hr⟩ =>
    ⟨e, ⟨t, l, ht, hc, hm, hl, hk, hty,
      fun hw => ho.1 (h1 _ (Array.getElem?_eq_some_iff.mp hl).1 hw),
      fun hm' _ => by rw [hm] at hm'; cases hm'⟩, wm_fieldsRel_lose h1 hr⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- `SelfRel.lose` with the flows compared on the state's locals only. -/
theorem wm_selfRel_lose {s : St} {F F' : Flow} {hn : String} {own : Option (List (String × Bool))}
    (h1 : ∀ id < s.ctx.locals.size, F'.get id = true → F.get id = true) (h : SelfRel p s F hn own) :
    SelfRel p s F' hn own := by
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨ha, hb, ?_⟩
  cases own with
  | none => exact hc
  | some fs =>
    obtain ⟨ws, h1', h2', h3'⟩ := hc
    exact ⟨ws, h1', h2', wm_fieldsRel_lose h1 h3'.1, h3'.2⟩

/-- A record's relation on another flow: the bound locals' ownership and every local's origins
kept, an unowned local still unowned. -/
theorem RecRel.flow_other {s : St} {f f' : Flow} {t cm : Int} {bs : List (String × Binding)}
    {L : W2.Ctx} {mk : List Bool} (h : RecRel p s f t cm bs L mk)
    (hf : ∀ id ∈ locIds bs, f'.get id = f.get id) (hk : OKeep s f f')
    (hown : ∀ j < s.ctx.locals.size, f.get j = false → f'.get j = false) :
    RecRel p s f' t cm bs L mk := by
  obtain ⟨ν, hν, hc, hd1, hd2⟩ := h
  have hlose : ∀ j < s.ctx.locals.size, f'.get j = true → f.get j = true := fun j hj h' => by
    cases h0 : f.get j
    · rw [hown j hj h0] at h'; cases h'
    · rfl
  refine ⟨ν, hν, (corr_flow_other hc hf hk (fun _ _ h => wm_selfRel_lose hlose h)).X_mono_lt fun i hi hd =>
    hd.keep (fun k hk' j hj => hk k j (hk'.elim (fun e => e ▸ hi) id) hj) hown, hd1,
    fun m r hm id hid hle n hn j hj hlt => ?_⟩
  obtain ⟨a, d⟩ := hd2 m r hm id hid hle n hn j hj hlt
  refine ⟨a, ?_⟩
  unfold DeadF at d ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at d ⊢
  exact ⟨hown j a d.1, d.2⟩

/-- `WLv` of an abort point whose context a record relates at its own level map (`RecRel` at
`T ≥ t`), no guard in force: the edge check's record realises it (`wm_corrN_unw`, its popped
levels dead on the path, its outer links dead by `UnwDead`), and R-Edge (`EdgeSim.rep`). -/
theorem wm_lv_rec {C : W2.Cert} {s s2 s3 : St} {Γ L : W2.Ctx} {cm T : Int} {mk : List Bool}
    {ns : Prop} {ts : List Int} {t : Int} {P : St → Check.Info → St → Prop} {c : String}
    (hi : Inv p C s Γ cm mk) (hng : s.ctx.guards = [])
    (hb1 : binds s2.ctx = binds s.ctx) (hg2 : s2.ctx.guards = s.ctx.guards)
    (hws : s2.ctx.withs = s.ctx.withs) (hl2 : LocExt s s2)
    (hpend : ∀ id ∈ s.ctx.pending, id ∈ s2.ctx.pending ∧ s2.flow.get id = s.flow.get id)
    (hrec : RecRel p s2 s2.flow T cm (binds s.ctx) L mk) (htT : t ≤ T)
    (hlive : s2.flow.dead = false) (he : EdgeSim p P s2 ts s3) (ht : t ∈ ts) :
    WLv p C s s3 Γ cm mk ns c L t := by
  obtain ⟨ν, hag, hcorr, hrd1, hrd2⟩ := hrec
  have hns := hi.noself
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf s2 id = lvlOf s id := fun id hid =>
    LocExt.lvl hl2 (hi.winv.bindSz id hid)
  have hnc : ∀ id, ¬ Crossed s2.ctx t id := by
    rintro id ⟨g', hg', -⟩; rw [hg2, hng] at hg'; cases hg'
  refine ⟨fun htw _ => ?_, fun id hid hlt ho => ?_, fun g hg => (by rw [hng] at hg; cases hg),
    fun _ id hid => ?_⟩
  · obtain ⟨F, hF, hdF, hU, hUD⟩ := he.rcd hlive t ht (by rw [hws]; exact htw)
      fun g hg => by rw [hg2, hng] at hg; cases hg
    have hcu := wm_corrN_unw hcorr hU
      (fun id hid h1 h2 => he.rep hlive t ht id (.inl (by rw [hb1]; exact hid)) h1 h2
        (.inr (.inl (hnc id))))
      (fun id _ => hnc id)
    have hb3 : binds s3.ctx = binds s2.ctx := by unfold binds; rw [he.ctl.scopes]
    refine ⟨F, hF, hdF, RecRel.ext he.ctl.locals he.ctl.clause he.ctl.frame
      ⟨ν, hag, hcu, fun n j hn hj => ?_, fun m r hm id hid hle n hn j hj hlt => ?_⟩
      (fun j _ h => by rw [hb3]; exact h) he.ctl.hdr⟩
    · obtain ⟨a, b, k⟩ := hrd1 n j hn hj; exact ⟨a, by omega, k⟩
    · rcases Nat.lt_or_ge n L.length with hnl | hnl
      · have hj0 := hj
        rw [hag n hnl] at hj0
        have hjb := rd_nuOf_mem hj0
        obtain ⟨b, hφ⟩ := hcorr.rd_refPhi hns hm hid
        obtain ⟨j', hj', ho⟩ := hφ.2.2.1 n hn
        rw [hj] at hj'; cases hj'
        exact ⟨Nat.lt_of_lt_of_le (hi.winv.bindSz j hjb) hl2.size,
          hUD id (by rw [hb1]; exact rd_nuOf_mem hid) hle j (by rw [hb1]; exact hjb) ho hlt
            (hcorr.rd_kindVar j hjb)⟩
      · obtain ⟨a, b, -⟩ := hrd1 n j hnl hj
        obtain ⟨-, d⟩ := hrd2 m r hm id hid (by omega) n hn j hj b
        exact ⟨a, DeadF.mono d hU.1⟩
  · have hid1 := hi.winv.pendSz id hid
    obtain ⟨hp2, hf2⟩ := hpend id hid
    have := he.rep hlive t ht id (.inr hp2) (by rw [LocExt.lvl hl2 hid1]; exact hlt)
      (by rw [hf2]; exact ho) (.inl hp2)
    rwa [LocExt.getD hl2 hid1] at this
  · have hids := mdOwnIds_locIds hid
    rw [← hlv id hids]
    refine Int.not_lt.mp fun hlt => ?_
    obtain ⟨hown, T', hT, hmd⟩ := wm_corrN_mdOwn hcorr hid
    have h1 := he.rep hlive t ht id (.inl (by rw [hb1]; exact hids)) hlt hown (.inr (.inl (hnc id)))
    have hmdT : Check.mustDestroy p (s2.ctx.locals.getD id default).ty = true := by
      rw [(LocOK.getD hT).1, ← md_of p T' hT.choose_spec.2.2.2]; exact hmd
    rw [hmdT] at h1; cases h1

/-- A capability weir binds is check₂'s capability or an instance whose `self` levels weir's
capability enters (`InstOwn`). -/
theorem wm_find_capInst {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) {x : String} {ci : CapInfo} (hc : x ≠ "self")
    (hb : (bs.find? (·.1 == x)).map (·.2) = some (.cap ci)) :
    (∃ sg, Γ.find x = some (.cap sg)) ∨ ∃ i, Γ.find x = some (.inst i) ∧
      (∀ m ∈ i.reach.getD [], m < Γ.length) ∧ InstOwn s Γ ci i := by
  induction h with
  | nil => simp at hb
  | @loc _ y _ _ _ _ _ _ _ _ _ _ _ _ ih | @masked _ y _ _ _ _ _ _ _ _ ih
  | @held _ y _ _ _ _ _ _ _ _ _ ih | @ref _ y _ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · simp [hy] at hb
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | @cap _ _ y ci' sg _ _ _ _ _ _ _ ih =>
    by_cases hy : (y == x) = true
    · exact .inl ⟨sg, by simp [W2.Ctx.find, hy]⟩
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | @inst _ _ y ci' i' _ _ _ _ _ _ _ hreach hown _ ih =>
    by_cases hy : (y == x) = true
    · simp only [List.find?_cons, hy, Option.map_some, Option.some.injEq, Binding.cap.injEq] at hb
      subst hb
      refine .inr ⟨i', by simp [W2.Ctx.find, hy], fun m hm => by
        have := (hreach m hm).1; simp; omega, fun m hm hs => hown m hm ?_⟩
      rwa [nameAt_cons_lt (hreach m hm).1] at hs
    · simp only [List.find?_cons, Bool.not_eq_true] at hy hb; rw [hy] at hb
      rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
      · exact .inl ⟨sg, by simpa [W2.Ctx.find, hy] using hf⟩
      · refine .inr ⟨i, by simpa [W2.Ctx.find, hy] using hf, fun m hm => by
          have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
        rwa [nameAt_cons_lt (hr m hm)] at hs
  | self _ _ _ ih | selfS _ _ _ _ ih =>
    have hsx : ("self" == x) = false := by simp; exact fun h => hc h.symm
    rcases ih hb with ⟨sg, hf⟩ | ⟨i, hf, hr, ho⟩
    · exact .inl ⟨sg, by simpa [W2.Ctx.find, hsx] using hf⟩
    · refine .inr ⟨i, by simpa [W2.Ctx.find, hsx] using hf, fun m hm => by
        have := hr m hm; simp; omega, fun m hm hs => ho m hm ?_⟩
      rwa [nameAt_cons_lt (hr m hm)] at hs

/-- The instance a `with` binds (reaching what its capability arguments enter) enters weir's own
capability wherever it reaches `self`: weir's instance reaches what it was supplied
(`instReach`), each supplied capability's `InstOwn`. -/
theorem wm_instOwn {s : St} {f : Flow} {G X : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrN p s f G X ν cm bs Γ mk) {cs : List String} {inst : List CapInfo} {info : CapInfo}
    (hbnd : ∀ x ∈ cs, ∃ ci ∈ inst, (bs.find? (·.1 == x)).map (·.2) = some (.cap ci))
    (hself : ∀ x ∈ cs, x ≠ "self") (hreach : info.reach = Check.instReach inst) {i : W2.InstE}
    (hi : ∀ m ∈ i.reach.getD [], m ∈ Γ.entered (cs.filterMap Γ.lvl)) : InstOwn s Γ info i := by
  intro m hm hs
  have hk := hi m hm
  unfold W2.Ctx.entered at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨x, hx, hl⟩ := List.mem_filterMap.mp hk
    rw [nameAt_of_lvl hl] at hs
    exact absurd (Option.some.inj hs) (hself x hx)
  · obtain ⟨lv, hl, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨x, hx, hlx⟩ := List.mem_filterMap.mp hl
    obtain ⟨ci, hci, hb⟩ := hbnd x hx
    rcases wm_find_capInst h (hself x hx) hb with ⟨sg, hf⟩ | ⟨i', hf, -, ho⟩
    · rw [KW.Soundness.Ctx.ent_of_find_lvl hf hlx] at hk; cases hk
    · rw [KW.Soundness.Ctx.ent_of_find_lvl hf hlx] at hk
      obtain ⟨u, hu, hue⟩ := ho m hk hs
      refine ⟨u, hu, List.mem_cons_of_mem _ ?_⟩
      rw [hreach]
      have hpair : ∃ q ∈ ci.lent, q.1 = u := by
        unfold CapInfo.entered at hue
        unfold CapInfo.lent
        rcases List.mem_cons.mp hue with rfl | hue
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hue
          exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hpair
      exact List.mem_map.mpr ⟨q, by
        unfold Check.instReach Check.uniq
        exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨ci, hci, hq⟩), rfl⟩

set_option maxHeartbeats 8000000 in
/-- The simulation of a quiet `with` run past its silent exits, from the state and context its
arguments leave (none for a `with` of no arguments): `check₂`'s tail (`wmTail`) succeeds with an
outcome the run realises. -/
theorem wm_coreT {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (hall : AllLe p C (m + 2)) (_hnf : m + 2 < Check.fuel)
    (hd : 3 * wd (.with_ l c hn caps [] body) < m + 2 + 2)
    (hbody : codeS1 body = true) (hse : synOK (.with_ l c hn caps [] body) = true)
    (hab : W4.argsIn (W4.sigOf p) body = true)
    (hv : Vis Γ mk (.with_ l c hn caps [] body))
    (hgi : GImm s Γ mk (hasGuard (.with_ l c hn caps [] body)) (bfree (.with_ l c hn caps [] body)) (Check.takesPayload (.with_ l c hn caps [] body)))
    (hasg : AsgOK Γ (.with_ l c hn caps [] body)) (hdisj : disj (asgs body) (borrowsOf body) = true)
    (hi : Inv p C s Γ cm mk)
    (tr : WithTr (m + 1) l c hn caps body s i s') {gf : Nat}
    (hgh : GH p C s Γ mk (noGuard (.with_ l c hn caps [] body)) gf) (hgf : gf ≤ m - 3 * wd body) :
    ∃ sigs ce o, findHandler p hn = some tr.h ∧ W2.capSigs Γ caps = some sigs ∧
      W2.findCert C hn sigs = some ce ∧ tr.h.caps.length = caps.length ∧
      wmTail p C tr.h ce caps c body Γ = some o ∧ Post p C s Γ cm mk o i s' ∧
      (noGuard (.with_ l c hn caps [] body) = true →
        ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true) := by
  have hw := hi.winv
  have hp := hw.prog
  -- the syntax
  have hsy := hse
  simp only [synOK, synOKL, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    and_true] at hsy
  obtain ⟨⟨hc, hsynb⟩, -⟩ := hsy
  have hall1 := hall (m + 1) (by omega)
  have hkb : 3 * wd body + 1 < m + 1 := by simp only [wd, wdL] at hd; omega
  -- the site
  have hS := wa_site (hall1.goodB body hkb) hbody hse ⟨hse, hgh.nest⟩ hw hi.glob hi.capScope hi.bindTy tr
  have hfind := hS.find
  -- the signatures W₂ supplies, each narrower than the capability weir binds
  obtain ⟨sigs, hcs, hslen, hsrel⟩ := corr_capSigs hi.corr caps tr.inst hS.len.symm hS.bnd hS.self
  -- the handler's body instance, as known
  obtain ⟨sm, hih, hsm, hhi, hblen, hbf⟩ := hi.cert.known tr.h hS.mem
  have hiface : with_ifaceOf s tr.h = sm := with_ifaceOf_known hsm
  have hhi' : with_hi s tr.h = hih := with_hi_known hsm hhi
  have hU : ∀ sg ∈ sigs, sg ∈ SigU p C := by
    intro sg hsg
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsg
    have hjl : j < tr.inst.length := by rw [← hslen]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨-, x, -, hx⟩ := hsrel j sg tr.inst[j] hj (List.getElem?_eq_getElem hjl)
    exact hi.capsU x sg hx
  have hsle : SigsLe sigs sm.bounds := by
    refine sigsLe_of_supply (caps := tr.h.caps) (inst := tr.inst) hslen hS.hlen hblen ?_ hS.effs hbf
      (by rw [← hiface]; exact hS.viol)
    intro j sg ci hsg hci
    obtain ⟨hr, x, -, hx⟩ := hsrel j sg ci hsg hci
    exact ⟨hr, sigU_ops hi.known (hi.capsU x sg hx)⟩
  -- the certificate's pair: the handler's facts at these signatures
  have hfc : W2.findCert C hn sigs = some (certEntry tr.h sigs hih) := by
    have := hi.cert.find tr.h hS.mem sm hih hsm hhi sigs hU hsle
    rwa [hS.name] at this
  generalize hce : certEntry tr.h sigs hih = ce at hfc
  have hwtyR : W4.retW4 ce.wty = true := by
    rw [← hce]; unfold certEntry; dsimp only; split <;> first | exact retW4_tyOfCTy _ | rfl
  -- the body: `c` bound to what `withEntry` gives under the pair (no loan pairs or modes; an
  -- instance where there is handler state, decision 2483)
  have hwe : W2.withEntry p ce tr.h caps Γ = some (wmE p ce tr.h caps Γ) :=
    withEntry_nil (by rw [← hce]; rfl) (by rw [← hce]; rfl)
  have hbnd : ∀ x ∈ caps, ∃ ci ∈ tr.inst,
      ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.cap ci) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < tr.inst.length := by rw [hS.len]; exact hj
    exact ⟨tr.inst[j], List.getElem_mem hj',
      hS.bnd _ _ (List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_zip]; omega, by simp⟩)⟩
  have hi3 := wa_inv3 tr hi hc hS.sig hS.ok hS.mem
    ((wmE_cases (ce := ce) (cs := caps) hi.corr.instBnd).imp_right
      fun ⟨i, h1, h2, h3, h4⟩ => ⟨i, h1, h2, h3, fun m hm => ⟨(h4 m hm).1,
        entered_noLoc hi.corr hi.noself (KW.Soundness.Ctx.GLe.refl Γ) caps (wm_capSigs_mem hcs) m
          (h4 m hm).2⟩, wm_instOwn hi.corr hbnd hS.self tr.reach_ fun m hm => (h4 m hm).2⟩)
  have hfvb : ∀ y ∈ W2.fv body, y ≠ c → y ∈ W2.fv (.with_ l c hn caps [] body) := fun y hy hyc => by
    simp only [W2.fv, W2.fvs, List.nil_append, List.mem_filter]
    exact ⟨hy, bne_iff_ne.mpr hyc⟩
  have hvb : Vis ((c, wmE p ce tr.h caps Γ) :: Γ) (false :: mk) body := by
    intro y hy
    by_cases hcy : c = y
    · subst hcy
      refine ⟨by simp [maskOf], fun u hu => ?_, fun T kd o hu => ?_, fun _ r hu => ?_⟩ <;>
        simp only [W2.Ctx.find, beq_self_eq_true, if_true, Option.some.injEq] at hu <;>
        (unfold wmE at hu; split at hu <;> cases hu)
    · have hcy' : (c == y) = false := by simpa using hcy
      obtain ⟨h1, h2, h3, h4⟩ := hv y (hfvb y hy (Ne.symm hcy))
      refine ⟨by simpa [maskOf, hcy'] using h1, fun u hu => ?_, fun T kd o hu => ?_,
        fun hd r hu => ?_⟩
      · simp only [W2.Ctx.find, hcy'] at hu
        exact h2 u hu
      · simp only [W2.Ctx.find, hcy'] at hu
        exact h3 T kd o hu
      · simp only [W2.Ctx.find, hcy'] at hu
        exact h4 (by
          simp only [Check.nonDerefNames, Check.nonDerefNamesList, List.nil_append,
            List.mem_append]
          exact .inr hd) r hu
  have hgh3 := wa_gh3 (σ := wmE p ce tr.h caps Γ) tr hw hgh hc (by simpa using hgf)
    (ng' := noGuard body) (fun h => by simp [noGuard, noGuardL] at h; exact h.1)
  have hasgb : AsgOK ((c, wmE p ce tr.h caps Γ) :: Γ) body := fun x hx => by
    have h0 := hasg x (by simpa [asgs, asgsL] using hx)
    exact ⟨NoMv.cons (fun t h => by unfold wmE at h; split at h <;> cases h) h0.1,
      NoBr.cons hi.corr.bnd h0.2 (fun r hr => by unfold wmE at hr; split at hr <;> cases hr)⟩
  have hgi3 : GImm tr.s3 ((c, wmE p ce tr.h caps Γ) :: Γ) (false :: mk) (hasGuard body) (bfree body) (Check.takesPayload body) := by
    refine ⟨hgi.1.push hi.corr.len (fun r hr => by unfold wmE at hr; split at hr <;> cases hr),
      fun ⟨hpre, hc⟩ => ?_, fun h => ?_, fun h => ?_⟩
    · have h0 := hgi.2.1 ⟨by
        rcases hpre with h | h
        · exact .inl (by simp [hasGuard, hasGuardL, h])
        · exact .inr (by rw [tr.ctx3] at h; exact h), by rw [tr.ctx3] at hc; exact hc⟩
      simp only [bfree, bfreeL, Bool.true_and] at h0
      refine ⟨h0.1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · unfold wmE; split
        · exact .inr (.inr (.inl ⟨_, rfl⟩))
        · exact .inl rfl
      · exact h0.2 e he
    · have := hgi.2.2.1 (by rw [tr.ctx3] at h; exact h)
      simpa [Check.takesPayload, Check.takesPayload.go, Check.takesPayload.goList] using this
    · exact NoSelfFin.cons (fun hn fs e => by unfold wmE at e; split at e <;> cases e)
        (hgi.2.2.2 (by
          rcases h with h | h
          · exact .inl (by simp [hasGuard, hasGuardL, h])
          · exact .inr (by rw [tr.ctx3] at h; exact h)))
  have hb := hall1.simB body hkb tr.s3 _ _ _ hbody hsynb hab hvb hasgb hgi3 hi3 hgh3
  unfold QS at hb; rw [tr.body_.1] at hb
  obtain ⟨ob, hob, hpb, habf⟩ := hb tr.body_.2
  have hcb := hall1.ctlB body tr.s3 (w2T hbody) hi3.winv ⟨hsynb, hgh3.nt⟩
  unfold QS at hcb; rw [tr.body_.1] at hcb
  obtain ⟨hc4, hw4, hk4, hst4⟩ := hcb tr.body_.2
  have hfb := hall1.frB body tr.s3 hbody hi3.winv ⟨hsynb, hgh3.nt⟩
  unfold QS at hfb; rw [tr.body_.1] at hfb
  have hfr := with_fr_core tr hw hall1.ctlB hall1.frB hc4 hw4 (hfb tr.body_.2)
  have hR := wm_run tr hw hall1.ctlB hc4 hw4
  have h4 := hR.h4
  obtain ⟨hctl, hw', hk', -⟩ := with_ctl_core tr hw hall1.ctlB ⟨hc4, hw4, hk4, hst4⟩
  -- the body's outcome
  obtain ⟨hgo, harr⟩ := Soundness.chk_gle' (p := p) (C := C) body hob
  obtain ⟨T, e, Γb, arr, bos, rfl⟩ : ∃ T e Γb arr bos, ob = ⟨T, (c, e) :: Γb, arr, bos⟩ := by
    obtain ⟨T, ctx, arr, bos⟩ := ob
    rcases ctx with _ | ⟨⟨y, e⟩, Γb⟩
    · exact absurd hgo id
    · obtain ⟨rfl, -, -⟩ := hgo; exact ⟨T, e, Γb, arr, bos, rfl⟩
  -- the body's outer borrows: variants only of locals' (`chk_varBnd`); an outer level no name the
  -- body assigns resolves to only shrinks, and no borrow names one it assigns (ReachDirect)
  have hns := hi.noself
  obtain ⟨hwr, hwk⟩ := withEntry_kind hwe
  have hbnΔ : KW.Soundness.Ctx.Bnd ((c, wmE p ce tr.h caps Γ) :: Γ) :=
    hi.corr.bnd.pushI (fun r hr => absurd hr (hwr r))
      (KW.Soundness.withEntry_reach_lt hi.corr.bnd.2 hwe)
  have hVB := chk_varBnd (C := C) body (L := Γ.length) (Γ0 := Γ) hbody (by simp)
    (ClsEq.cons (Nat.le_refl _) (fun k hk b hb => ⟨b, hb, rfl⟩))
    ((wm_vbc0 hi.corr hns).cons fun r hr => absurd hr (hwr r)) hob
  have hUs := with_unasgShr (p := p) (C := C) hbody hob
  have hNs := with_asgNoLoc hi.frag.frag hbody hab hdisj hbnΔ (fun y hy => (hasgb y hy).2) hob
  let Asg : Nat → Prop := fun k =>
    ∃ y ∈ asgs body, W2.Ctx.lvl ((c, wmE p ce tr.h caps Γ) :: Γ) y = some k
  have hKsub : ∀ K ∈ Γb :: wOwn c arr, ∃ K' ∈ ((c, e) :: Γb) :: arr.map (·.ctx),
      ∀ m a, W2.Ctx.ent K m = some a → W2.Ctx.ent K' m = some a := by
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨_, List.mem_cons_self, fun m a h => wm_ent_tail (L := (c, e) :: K) h⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hK
      exact ⟨r.ctx, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, (List.mem_filter.mp hr).1, rfl⟩),
        fun m a h => wm_ent_tail h⟩
  have hUw : ∀ K ∈ Γb :: wOwn c arr, ∀ k < Γ.length, ¬ Asg k → ∀ r',
      W2.Ctx.ent K k = some (.ref r') →
      ∀ x ∈ r'.os, x = .stale ∨ ∃ r0, Γ.ent k = some (.ref r0) ∧ x ∈ r0.os := by
    intro K hK k hk hna r' hK' x hx
    obtain ⟨K', hK'm, hsub⟩ := hKsub K hK
    rcases hUs K' hK'm k hk (fun y hy hl => hna ⟨y, hy, hl⟩) r' (hsub k _ hK') x hx with
      h | ⟨r0, h0, hx0⟩
    · exact .inl h
    · exact .inr ⟨r0, by rw [ent_cons_lt hk] at h0; exact h0, hx0⟩
  have hNw : ∀ K ∈ Γb :: wOwn c arr, ∀ k, Asg k → ∀ m r, W2.Ctx.ent K m = some (.ref r) →
      ¬ LvIn k r.os := by
    intro K hK k ⟨y, hy, hl⟩ m r hm
    obtain ⟨K', hK'm, hsub⟩ := hKsub K hK
    exact hNs K' hK'm y hy k hl m r (hsub m _ hm)
  have hΓ0 : ∀ k r0, Γ.ent k = some (.ref r0) → ∀ x ∈ r0.os,
      (∀ n, x.lvl = some n → n < Γ.length) ∧ ∀ k', x = .loc k' → ¬ Asg k' := by
    intro k r0 hk x hx
    refine ⟨fun n hn => hi.corr.bnd.1 k r0 hk x hx n hn, ?_⟩
    rintro k' rfl ⟨y, hy, hl⟩
    obtain ⟨y0, hy0⟩ := KW.Soundness.Ctx.ent_mem hk
    exact (hasgb y hy).2 y0 r0 (List.mem_cons_of_mem _ hy0) k' (.inl hx) (nameAt_of_lvl hl)
  -- the join
  obtain ⟨Γa, hj, hgΓa, hcorrA, hcorrL⟩ := wm_join hi tr hc h4 hw4 hpb hgo harr Asg hUw hNw hΓ0
  -- the states at the two `pointCheck`s and at the end, read back
  have hp4 : tr.s4.prog = p := hw4.prog
  have hl46 : LocExt tr.s4 tr.s6 := ⟨by rw [hR.ctx6]; exact Nat.le_refl _, fun id lo h => by rw [hR.ctx6]; exact h⟩
  have hl48 : LocExt tr.s4 tr.s8 := hl46.trans hR.l68
  have hl911 : LocExt tr.s9 tr.s10 := ⟨by rw [hR.ctx11]; exact Nat.le_refl _, fun id lo h => by rw [hR.ctx11]; exact h⟩
  have hl411 : LocExt tr.s4 tr.s10 := hl48.trans (hR.c89.locals.trans hl911)
  have hl12' : LocExt tr.s12 s' := ⟨by rw [hR.ctx']; exact Nat.le_refl _, fun id lo h => by rw [hR.ctx']; exact h⟩
  have hl4' : LocExt tr.s4 s' := hl411.trans (hR.c1112.locals.trans hl12')
  have hcx11 : tr.s10.ctx.scopes = tr.s8.ctx.scopes ∧ tr.s10.ctx.guards = tr.s8.ctx.guards ∧
      tr.s10.ctx.withs = tr.s8.ctx.withs ∧ tr.s10.ctx.clause = tr.s8.ctx.clause ∧
      tr.s10.ctx.level = tr.s8.ctx.level := by
    rw [hR.ctx11]; exact ⟨hR.c89.scopes, hR.c89.guards, hR.c89.withs, hR.c89.clause, hR.c89.level⟩
  have hb11 : binds tr.s10.ctx = binds s.ctx := by unfold binds; rw [hcx11.1]; exact hR.b8
  have hf11 : ∀ id, id < s.ctx.locals.size → tr.s10.flow.get id = tr.s6.flow.get id := by
    intro id h; rw [hR.f11 id h, hR.f9, hR.f8 id h]
  have hf' : ∀ id, id < s.ctx.locals.size → s'.flow.get id = tr.s6.flow.get id := by
    intro id h; rw [hR.f' id h, hR.f12, hf11 id h]
  have hd11 : tr.s10.flow.dead = tr.s6.flow.dead := by rw [hR.d11, hR.f9, hR.d8]
  have hd' : s'.flow.dead = tr.s6.flow.dead := by rw [hR.d', hR.f12, hd11]
  have hcl' : s'.ctx.clause = s.ctx.clause := hctl.clause
  have hg' : s'.ctx.guards = s.ctx.guards := hctl.guards
  have hcl11 : tr.s10.ctx.clause = s.ctx.clause := hcx11.2.2.2.1.trans hR.cl8
  have hg11 : tr.s10.ctx.guards = s.ctx.guards := hcx11.2.1.trans hR.g8
  have hpf6 := hR.pf6
  -- the body's locals unowned on the merged flow stay unowned at the later states (`WRun.f8'`, …)
  have hu8 : ∀ j < tr.s4.ctx.locals.size, tr.s6.flow.get j = false → tr.s8.flow.get j = false :=
    fun j hj h => by rw [hR.f8' j hj]; exact h
  have hu10 : ∀ j < tr.s4.ctx.locals.size, tr.s6.flow.get j = false → tr.s10.flow.get j = false :=
    fun j hj h => by rw [hR.f11' j hj, hR.f9]; exact hu8 j hj h
  have hu' : ∀ j < tr.s4.ctx.locals.size, tr.s6.flow.get j = false → s'.flow.get j = false :=
    fun j hj h => hR.u' j (by rw [hR.f12]; exact hu10 j hj h)
  have hb4 : locIds (binds tr.s4.ctx) = locIds (binds s.ctx) := by
    have : binds tr.s4.ctx = (c, .cap tr.info) :: binds s.ctx := by
      unfold binds; rw [h4.scopes]; simp
    rw [this]; simp [locIds]
  -- the unit header along the run (`HdrEq`)
  have hH3 : HdrEq s.ctx tr.s3.ctx := by rw [tr.ctx3]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hH46 : HdrEq tr.s4.ctx tr.s6.ctx := by rw [hR.ctx6]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hH910 : HdrEq tr.s9.ctx tr.s10.ctx := by rw [hR.ctx11]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hH12' : HdrEq tr.s12.ctx s'.ctx := by rw [hR.ctx']; exact HdrEq.refl _
  have hH8' : HdrEq tr.s8.ctx s'.ctx := hR.c89.hdr.trans (hH910.trans (hR.c1112.hdr.trans hH12'))
  have hH4' : HdrEq tr.s4.ctx s'.ctx := (hH3.trans hc4.hdr).symm.trans hctl.hdr
  have hH48 : HdrEq tr.s4.ctx tr.s8.ctx := hH4'.trans hH8'.symm
  have hH68 : HdrEq tr.s6.ctx tr.s8.ctx := hH46.symm.trans hH48
  have hH410 : HdrEq tr.s4.ctx tr.s10.ctx := hH48.trans (hR.c89.hdr.trans hH910)
  -- moving a relation of the merged flow to a later state, its frame origins kept (decision 2482)
  have hmove : ∀ {t : St} {L : W2.Ctx}, LocExt tr.s4 t → t.ctx.clause = s.ctx.clause →
      t.ctx.guards = s.ctx.guards → t.ctx.frame = s.ctx.frame → binds t.ctx = binds s.ctx →
      (∀ id, id < s.ctx.locals.size → t.flow.get id = tr.s6.flow.get id) →
      (∀ j < tr.s4.ctx.locals.size, tr.s6.flow.get j = false → t.flow.get j = false) →
      OKeep tr.s4 tr.s6.flow t.flow → HdrEq tr.s4.ctx t.ctx →
      Corr p tr.s4 tr.s6.flow (Guarded s) cm (binds s.ctx) L mk →
      Corr p t t.flow (Guarded t) cm (binds s.ctx) L mk := by
    intro t L hl hcl hg hfr hbt hf hown hk hh h
    have hlose : ∀ j < tr.s4.ctx.locals.size, t.flow.get j = true → tr.s6.flow.get j = true :=
      fun j hj h' => by
        cases h0 : tr.s6.flow.get j
        · rw [hown j hj h0] at h'; cases h'
        · rfl
    refine corr_G (G := Guarded s) (G' := Guarded t)
      (fun id h' => by unfold Guarded at h' ⊢; rw [hg] at h'; exact h') ?_
    exact corr_ext hl (by rw [hcl, h4.clause]) (by rw [hfr, h4.frame])
      ((corr_flow_other h (fun id hid => hf id (hw.bindSz id hid)) hk
        (fun _ _ hs => wm_selfRel_lose hlose hs)).X_mono_lt
        fun i hi hd => hd.okeep hi hk hown)
      (fun j _ hj hj' => hj (by rw [hb4, ← hbt]; exact hj')) hh
  -- a record of the aborts that end at the `with`, moved likewise
  have hmoveR : ∀ {t : St} {L : W2.Ctx} {T' : Int}, LocExt tr.s4 t → t.ctx.clause = s.ctx.clause →
      t.ctx.frame = s.ctx.frame → binds t.ctx = binds s.ctx →
      (∀ id, id < s.ctx.locals.size → t.flow.get id = tr.s6.flow.get id) →
      (∀ j < tr.s4.ctx.locals.size, tr.s6.flow.get j = false → t.flow.get j = false) →
      OKeep tr.s4 tr.s6.flow t.flow → HdrEq tr.s4.ctx t.ctx →
      RecRel p tr.s4 tr.s6.flow T' cm (binds s.ctx) L mk → RecRel p t t.flow T' cm (binds s.ctx) L mk := by
    intro t L T' hl hcl hfr hbt hf hown hk hh h
    exact (h.flow_other (fun id hid => hf id (hw.bindSz id hid)) hk hown).ext hl
      (by rw [hcl, h4.clause]) (by rw [hfr, h4.frame])
      (fun j _ hj hj' => hj (by rw [hb4, ← hbt]; exact hj')) hh
  -- the capabilities the `with` takes are below its level
  have hinst : ∀ (j : Nat) (cn : String) (ci : CapInfo), caps[j]? = some cn → tr.inst[j]? = some ci →
      ((binds s.ctx).find? (·.1 == cn)).map (·.2) = some (.cap ci) ∧ NameLv s cn ci.level ∧
      ci.level < s.ctx.level := by
    intro j cn ci hcn hci
    have hz : (cn, ci) ∈ caps.zip tr.inst :=
      List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hcn, hci⟩⟩
    have hb := hS.bnd cn ci hz
    exact ⟨hb, .inl ⟨ci, hb, rfl⟩, wm_nameLv_lt hi (.inl ⟨ci, hb, rfl⟩)⟩
  -- the `with`'s value
  have hTwT : T ≠ .never → tr.withTy = CTy.of T ∧ W4.tyW4 T = true := by
    intro hT
    obtain ⟨-, -, hty, ⟨htw, -⟩, -⟩ := hpb.ok hT
    obtain ⟨hfr, -⟩ := guard_cty_of_w2 htw
    refine ⟨?_, htw⟩
    rw [hS.wtE (by rw [hty]; exact call_of_ne_never htw) (by rw [hty]; exact hfr), hty]
  have hwtyW : ce.wty ≠ .never → tr.withTy = CTy.of ce.wty ∧
      (tr.bi.ty ≠ .never → tr.bi.ty = CTy.of ce.wty) := by
    intro hn
    cases hans : hih.answer with
    | open_ _ => rw [← hce] at hn; simp [certEntry, hans] at hn
    | fixed u =>
      have hwe : ce.wty = tyOfCTy u := by rw [← hce]; simp [certEntry, hans]
      rw [hwe] at hn ⊢
      obtain ⟨hof, htw⟩ := tyOfCTy_of hn
      exact hS.fixed (tyOfCTy u) (by rw [hhi', hans, hof]) htw
  have h1 : ¬ (T ≠ .never ∧ ce.wty ≠ .never ∧ T ≠ ce.wty) := by
    rintro ⟨hT, hW, hne⟩
    obtain ⟨-, -, hty, ⟨htw, -⟩, -⟩ := hpb.ok hT
    have hbn : tr.bi.ty ≠ .never := by rw [hty]; exact call_of_ne_never htw
    have h2 := (hwtyW hW).2 hbn
    rw [hty] at h2
    exact hne (seq_of_inj h2)
  have hTw : wTw T (wOwn c arr) ce.wty ≠ .never →
      i.ty = CTy.of (wTw T (wOwn c arr) ce.wty) ∧ W4.tyW4 (wTw T (wOwn c arr) ce.wty) = true ∧
      (T ≠ .never ∨ wOwn c arr ≠ []) := by
    intro hn
    rw [tr.value.1]
    unfold wTw at hn ⊢
    by_cases hT : T = .never
    · rw [if_pos hT] at hn ⊢
      by_cases ho : (wOwn c arr).isEmpty = true
      · rw [if_pos ho] at hn; exact absurd rfl hn
      · rw [if_neg ho] at hn ⊢
        exact ⟨(hwtyW hn).1, tyW4_of_retW4 hwtyR hn, .inr (by simpa using ho)⟩
    · rw [if_neg hT] at hn ⊢
      exact ⟨(hTwT hT).1, (hTwT hT).2, .inl hT⟩
  -- clause equalities along the run
  have hcl6 : tr.s6.ctx.clause = s.ctx.clause := by rw [hR.ctx6]; exact h4.clause
  have hcl9 : tr.s9.ctx.clause = s.ctx.clause := hR.c89.clause.trans hR.cl8
  have hcl12 : tr.s12.ctx.clause = s.ctx.clause := hR.c1112.clause.trans hcl11
  have hfr6 : tr.s6.ctx.frame = s.ctx.frame := by rw [hR.ctx6]; exact h4.frame
  have hfr8 : tr.s8.ctx.frame = s.ctx.frame := hR.lr8.frame
  have hfr9 : tr.s9.ctx.frame = s.ctx.frame := hR.c89.frame.trans hfr8
  have hfr11 : tr.s10.ctx.frame = s.ctx.frame := hR.lr10.frame
  have hfr12 : tr.s12.ctx.frame = s.ctx.frame := hR.c1112.frame.trans hfr11
  have hfr' : s'.ctx.frame = s.ctx.frame := hctl.frame
  -- the merged flow's frame origins at the later states (decision 2482)
  have hk8 : OKeep tr.s4 tr.s6.flow tr.s8.flow := fun id j hid h => hR.o8 id hid j h
  have hk10 : OKeep tr.s4 tr.s6.flow tr.s10.flow := fun id j hid h => by
    rw [hR.o11 id hid, hR.f9]; exact hk8 id j hid h
  have hk' : OKeep tr.s4 tr.s6.flow s'.flow := fun id j hid h => by
    rw [hR.o', hR.f12]; exact hk10 id j hid h
  have hl03 : LocExt s tr.s3 := ⟨by rw [with_size3 tr]; omega, with_locals3 tr⟩
  have hl011 : LocExt s tr.s10 := hR.l8.trans (hR.c89.locals.trans hl911)
  have hws11 : tr.s10.ctx.withs = s.ctx.withs := hcx11.2.2.1.trans hR.ws8
  -- the states along the run bind the start's locals (the `with`'s capability aside)
  have hL6 : locIds (binds tr.s6.ctx) = locIds (binds s.ctx) := by
    rw [← hb4]; unfold binds; rw [hR.ctx6]
  have hL8 : locIds (binds tr.s8.ctx) = locIds (binds s.ctx) := by rw [hR.b8]
  have hL9 : locIds (binds tr.s9.ctx) = locIds (binds s.ctx) := by
    rw [← hL8]; unfold binds; rw [hR.c89.scopes]
  have hL10 : locIds (binds tr.s10.ctx) = locIds (binds s.ctx) := by rw [hb11]
  have hL12 : locIds (binds tr.s12.ctx) = locIds (binds s.ctx) := by
    rw [← hL10]; unfold binds; rw [hR.c1112.scopes]
  have hL' : locIds (binds s'.ctx) = locIds (binds s.ctx) := by
    rw [← hL12]; unfold binds; rw [hR.ctx']
  have hbS : ∀ {a b : St}, locIds (binds a.ctx) = locIds (binds s.ctx) →
      locIds (binds b.ctx) = locIds (binds s.ctx) →
      ∀ j < a.ctx.locals.size, j ∉ locIds (binds a.ctx) → j ∉ locIds (binds b.ctx) :=
    fun ha hb j _ h => by rw [hb, ← ha]; exact h
  -- `WLv` carried to the end
  have hext12 : ∀ {L : W2.Ctx} {t : Int} {ns : Prop} {c' : String},
      WLv p C s tr.s12 Γ cm mk ns c' L t → WLv p C s s' Γ cm mk ns c' L t :=
    fun h => WLv.ext (AbExt.of_eq hR.a') hl12' (hcl'.trans hcl12.symm) (hfr'.trans hfr12.symm) h
      (hbS hL12 hL') hH12'
  have hext9 : ∀ {L : W2.Ctx} {t : Int} {ns : Prop} {c' : String},
      WLv p C s tr.s9 Γ cm mk ns c' L t → WLv p C s s' Γ cm mk ns c' L t :=
    fun h => hext12 (WLv.ext hR.c1112.ab hR.c1112.locals (hcl12.trans hcl11.symm) (hfr12.trans hfr11.symm)
      (WLv.ext (AbExt.of_eq hR.a11) hl911 (hcl11.trans hcl9.symm) (hfr11.trans hfr9.symm) h
        (hbS hL9 hL10) hH910) (hbS hL10 hL12) hR.c1112.hdr)
  have hext6 : ∀ {L : W2.Ctx} {t : Int} {ns : Prop} {c' : String},
      WLv p C s tr.s6 Γ cm mk ns c' L t → WLv p C s s' Γ cm mk ns c' L t :=
    fun h => hext9 (WLv.ext hR.c89.ab hR.c89.locals (hcl9.trans hR.cl8.symm) (hfr9.trans hfr8.symm)
      (WLv.ext (AbExt.of_eq hR.a8) hR.l68 (hR.cl8.trans hcl6.symm) (hfr8.trans hfr6.symm) h
        (hbS hL6 hL8) hH68) (hbS hL8 hL9) hR.c89.hdr)
  have hl0' : LocExt s s' := hl011.trans (hR.c1112.locals.trans hl12')
  have hw3 : ∀ t, t ∈ tr.s3.ctx.withs ↔ t = s.ctx.level ∨ t ∈ s.ctx.withs := by
    intro t; rw [tr.ctx3]; exact List.mem_cons
  -- the two `pointCheck`s across the guard in force, its runs simulated (`CutB`, decision 817)
  have hcut : CutB p C (m + 1) := cutB_of hall1.simB
  have hfuelG : ∀ g ∈ s.ctx.guards, 3 * wd g.body + 1 < m + 1 := fun g hg => by
    have := hgh.fuel g hg; omega
  -- where a guard is in force in a clause, the body is guard-world code (`GImm`): its contexts stay
  -- immortal
  have himmA : s.ctx.guards ≠ [] → s.ctx.clause ≠ none → ImmCtx Γa ∧ ∀ L ∈ wOwn c arr, ImmCtx L :=
      fun hg hc => by
    obtain ⟨hbf, himm3⟩ := hgi3.2.1
      ⟨.inr (by rw [tr.ctx3]; exact hg), by rw [tr.ctx3]; exact hc⟩
    obtain ⟨i1, -, i3⟩ := hi3.chkImm (P := ImmNode) hbody hbf himm3 hi3.corr.instIn hob
    have hown : ∀ L ∈ wOwn c arr, ImmCtx L := fun L hL => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
      exact (i3 r (List.mem_filter.mp hr).1).tail
    refine ⟨?_, hown⟩
    rcases hj with ⟨-, hj⟩ | ⟨-, -, rfl⟩ | ⟨-, L, Ls, ho, hj⟩
    · exact i1.tail'.joinAll hown hj
    · exact i1.tail'
    · exact (hown L (by rw [ho]; exact List.mem_cons_self)).joinAll
        (fun L' h' => hown L' (by rw [ho]; exact List.mem_cons_of_mem _ h')) hj
  have hgΓp : Soundness.Ctx.GLe p Γa.prune Γ := (KW.Soundness.Ctx.GLe.prune Γa).trans hgΓa
  have himmP : s.ctx.guards ≠ [] → s.ctx.clause ≠ none → ImmCtx Γa.prune := fun hg hc => by
    rw [prune_imm (himmA hg hc).1]; exact (himmA hg hc).1
  -- the body's abort records below the `with`, its join, closed under the mask (`chk_maskCl`)
  have hmcb := chk_maskCl hi.frag.frag body hbody (by simp [hi.corr.len]) hvb hgi3.1 hob
  have hmcL : ∀ L ∈ wOwn c arr, MaskCl L mk := fun L hL => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    have hg := harr r (List.mem_filter.mp hr).1
    have hm := hmcb.2.2 r (List.mem_filter.mp hr).1
    rcases hRc : r.ctx with _ | ⟨⟨y, e'⟩, L'⟩
    · rw [hRc] at hg; exact absurd hg id
    · rw [hRc] at hg hm
      exact hm.tail (by rw [hg.2.2.length, hi.corr.len])
  have hmcA : MaskCl Γa mk := by
    have hmcΓb : MaskCl Γb mk := hmcb.1.tail (by rw [hgo.2.2.length, hi.corr.len])
    rcases hj with ⟨-, hj⟩ | ⟨-, -, rfl⟩ | ⟨-, L, Ls, ho, hj⟩
    · exact hmcΓb.joinAll hj hmcL
    · exact hmcΓb
    · exact (hmcL L (by rw [ho]; exact List.mem_cons_self)).joinAll hj
        (fun L' h' => hmcL L' (by rw [ho]; exact List.mem_cons_of_mem _ h'))
  -- with a guard in force a record of the aborts that end at the `with` is `Corr`: in a clause it is
  -- immortal, in a function body its borrows name only outer levels (`outerAsg`, `chk_outerBnd`)
  have hownC : s.ctx.guards ≠ [] → ∀ L ∈ wOwn c arr,
      Corr p tr.s4 tr.s6.flow (Guarded s) cm (binds s.ctx) L mk := fun hg L hL => by
    obtain ⟨ν, hag, hcN, -⟩ := hcorrL L hL
    have hc1 := corr_recmN hi.corr (hcN.X_mono fun _ x => x.toH fun j h => by rwa [hb4] at h)
      (wm_own_gle harr L hL) (fun id hid => h4.lvl id (hw.bindSz id hid)) h4.clause
    refine hc1.narrow (ν' := nuOf (binds s.ctx) L) (L := L.length) (fun e he r hr k hk => ?_)
      (fun n hn => (hag n hn).symm)
    obtain ⟨y, e'⟩ := e
    simp only at hr; subst hr
    by_cases hcl0 : s.ctx.clause = none
    · have haw : outerAsg [] body = true := by
        have := hgh.nest.resolve_left hg
        simp only [noGuard, Bool.and_eq_true] at this; exact this.2
      have hOB := chk_outerBnd (C := C) (B := []) (L := Γ.length) (M := Γ.length) (Γ0 := Γ)
        hi.frag.frag body hbody haw
        (.inr ⟨hbnΔ,
          ⟨fun y k hk h1 a ha hl => (by
            have := lvl_lt hk; simp only [List.length_cons] at this
            obtain rfl : k = Γ.length := by omega
            rw [ent_cons_top] at ha; cases ha; rw [hwk] at hl; cases hl),
           fun y hy => nomatch hy⟩, hab⟩)
        (Nat.le_refl _) (by simp) (ClsEq.cons (Nat.le_refl _) (fun k hk b hb => ⟨b, hb, rfl⟩))
        ((wm_obc0 hi.corr hns).cons fun r hr => absurd hr (hwr r))
        (fun _ _ _ _ h1 h2 => absurd h2 (by omega)) hob
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hL
      have hg0 := harr r0 (List.mem_filter.mp hr0).1
      have hob0 := hOB.2.2 r0 (List.mem_filter.mp hr0).1
      rcases hRc : r0.ctx with _ | ⟨⟨z, e0⟩, R'⟩
      · rw [hRc] at hg0; exact absurd hg0 id
      · rw [hRc] at hg0 hob0
        simp only [hRc, List.tail_cons] at he ⊢
        have hl : R'.length = Γ.length := hg0.2.2.length
        have := hob0.tail.mem_lt (by omega) y _ he k hk
        omega
    have himm := (himmA hg hcl0).2 L hL
    have hI := wm_immCtx_ref himm he
    rcases hk with hk | hk <;> exact absurd (hI _ hk) (by simp [ImmNode])
  have he9 : EdgeSim p (fun a gi s2 => (Corr p tr.s8 tr.s8.flow (Guarded tr.s8) cm (binds s.ctx)
      Γa.prune mk ∧ tr.s8.flow.dead = false) → CutP p C Γa.prune mk a gi s2) tr.s8
      (tr.fin.aborts.map (·.1)) tr.s9 :=
    wm_e9 tr hall1.ctlB hall1.frB hR.w8
      (pt_cut_lr hcut hi hR.lr8 hR.pk8 hR.w8 hgΓp hfuelG id (fun h => (hfr h).1)
        hmcA.prune
        himmP)
  have he12 : EdgeSim p (fun a gi s2 => ∀ L ∈ wOwn c arr,
      (Corr p tr.s10 tr.s10.flow (Guarded tr.s10) cm (binds s.ctx) L mk ∧ tr.s10.flow.dead = false) →
        CutP p C L mk a gi s2) tr.s10
      ((tr.esc.aborts.filter (fun (a : Int × Option Nat) => a.1 < s.ctx.level)).map (·.1)) tr.s12 := by
    refine wm_e12 tr hall1.ctlB hall1.frB hR.w11 fun a hca hwa hfa hfl g hg htk => ?_
    unfold QS
    intro hq L hL
    exact pt_cut_lr hcut hi hR.lr10
      (fun id h h0 => absurd (by rw [hR.ctx11] at h; exact h) h0) hR.w11 (wm_own_gle harr L hL) hfuelG
      id (fun h => (hfr h).2.1) (hmcL L hL)
      (fun hg' hc' => (himmA hg' hc').2 L hL) a hca hwa hfa hfl g hg htk hq
  -- crossing records carried to the end
  have hX12 : ∀ {t : Int} {c' : String} {L : W2.Ctx}, CrossAb p C s Γ mk tr.s12 t c' L →
      CrossAb p C s Γ mk s' t c' L :=
    fun h => h.ext (AbExt.of_eq hR.a') hl12' (hcl'.trans hcl12.symm) (hfr'.trans hfr12.symm)
      (hbS hL12 hL') hH12'
  have hX9 : ∀ {t : Int} {c' : String} {L : W2.Ctx}, CrossAb p C s Γ mk tr.s9 t c' L →
      CrossAb p C s Γ mk s' t c' L :=
    fun h => hX12 ((h.ext (AbExt.of_eq hR.a11) hl911 (hcl11.trans hcl9.symm) (hfr11.trans hfr9.symm)
      (hbS hL9 hL10) hH910).ctl hR.c1112)
  -- a body abort point's crossing record at a level below the `with`, through any capability
  -- (`CrossRec` reads none)
  have hXb : ∀ r0 ∈ arr, ∀ t, ALv tr.s3 r0.cap r0.ops t → t ∈ s.ctx.withs → ∀ c' : String,
      CrossAb p C s Γ mk s' t c' r0.ctx.tail := by
    intro r0 hr0 t ht htw c'
    have hne : t ≠ s.ctx.level := by have := hw.withsLt t htw; omega
    have h0 : CrossAb p C tr.s3 ((c, wmE p ce tr.h caps Γ) :: Γ) (false :: mk) tr.s4 t c'
        r0.ctx := hpb.abX r0 hr0 t ht ((hw3 t).2 (.inr htw))
    have h2 : CrossAb p C s Γ mk tr.s4 t c' r0.ctx.tail :=
      (h0.top (L' := r0.ctx.tail) CrossAb.tail).back (s2 := tr.s3) (by rw [tr.ctx3])
        fun g hg _ _ _ _ _ _ hgi => wa_ginst3 tr hw hc hg hgi
    have h6 := CrossAb.ext_eq (a := tr.s4) (b := tr.s6) (hR.ab6 t hne) hl46 (by rw [hR.ctx6])
      (by rw [hR.ctx6]) h2 (hbS hb4 hL6) hH46
    exact hX9 ((CrossAb.ext (AbExt.of_eq hR.a8) hR.l68 (hR.cl8.trans hcl6.symm) (hfr8.trans hfr6.symm)
      h6 (hbS hL6 hL8) hH68).ctl hR.c89)
  -- an abort point of the body, at a level it reaches below the `with`
  have hbodyLv : ∀ r0 ∈ arr, ∀ t, ALv tr.s3 r0.cap r0.ops t → t ≠ s.ctx.level →
      WLv p C s s' Γ cm mk (r0.cap ≠ "self") r0.cap r0.ctx.tail t := by
    intro r0 hr0 t ht hne
    refine hext6 ⟨fun htw hG => ?_, fun id hid hlt ho => ?_, ?_, fun hns id hid => ?_⟩
    · have hG3 : GuardsLe tr.s3 t := fun g hg => hG g (by rw [tr.ctx3] at hg; exact hg)
      obtain ⟨F, hF, hd, hcF⟩ := hpb.ab r0 hr0 t ht ((hw3 t).2 (.inr htw)) hG3
      exact ⟨F, by rw [hR.ab6 t hne]; exact hF, hd,
        (wm_recRel_out hi tr hc h4 hcF (harr r0 hr0)).ext hl46 (by rw [hR.ctx6]) (by rw [hR.ctx6])
          (hbS hb4 hL6) hH46⟩
    · have hsz := hw.pendSz id hid
      have := hpb.pend r0 hr0 t ht id (by rw [tr.ctx3]; exact hid)
        (by rw [with_lvl3 tr hsz]; exact hlt) (by rw [with_flow3 tr hsz]; exact ho)
      rwa [LocExt.getD hl03 hsz] at this
    · exact ((hpb.crossOk r0 hr0 t ht).top (L' := r0.ctx.tail) CrossAb.tail).back (s2 := tr.s3)
        (by rw [tr.ctx3]) fun g hg _ _ _ _ _ _ hgi => wa_ginst3 tr hw hc hg hgi
    · have hsz := hw.bindSz id (mdOwnIds_locIds hid)
      rw [← with_lvl3 tr hsz]
      refine hpb.afT r0 hr0 hns t ht id ?_
      have hg := harr r0 hr0
      rw [with_binds3 tr]
      generalize r0.ctx = R at hg hid ⊢
      rcases R with _ | ⟨⟨y, e⟩, Γr⟩
      · exact absurd hg _root_.id
      · obtain ⟨-, he, -⟩ := hg
        exact mdOwnIds_tail (fun h => by
          subst h; unfold wmE at he; split at he <;> exact absurd he _root_.id) hid
          (fun _ _ h => by subst h; unfold wmE at he; split at he <;> exact absurd he _root_.id)
  -- the effects of the body, the clauses' escapes and `finally` in the `with`'s
  have hBtoI : ∀ {t : Int} {cc : Check.Cause}, cc ∈ tr.bi.eff.abortsWhy (· == t) → t ≠ s.ctx.level →
      cc ∈ i.eff.abortsWhy (· == t) := by
    intro t cc h hne
    refine with_value_mono tr (P := EffLe) EffLe.refl effLe_join_left t cc ?_
    exact effLe_joinHere_left _ _ _ _ (effLe_join_left _ _ _ _ (effLe_joinHere_left _ _ _ _
      (effLe_join_left _ _ _ _ (withoutLevel_why hne h))))
  have hBtoIl : ∀ {t : Int}, t ∈ tr.bi.eff.aborts.map (·.1) → t ≠ s.ctx.level →
      t ∈ i.eff.aborts.map (·.1) := by
    intro t h hne
    obtain ⟨cc, hcc⟩ := abortsWhy_of_level h
    exact level_of_abortsWhy (hBtoI hcc hne)
  have hEtoI : ∀ {t : Int} {cc : Check.Cause}, cc ∈ tr.esc.abortsWhy (· == t) → t < s.ctx.level →
      cc ∈ i.eff.abortsWhy (· == t) := by
    intro t cc h hlt
    refine with_value_mono tr (P := EffLe) EffLe.refl effLe_join_left t cc ?_
    exact effLe_joinHere_right _ _ _ _ (abortsWhy_filter h hlt (tr.esc.susp.filter (·.1 < s.ctx.level)))
  have hEtoIl : ∀ {t : Int}, t ∈ tr.esc.aborts.map (·.1) → t < s.ctx.level →
      t ∈ i.eff.aborts.map (·.1) := by
    intro t h hlt
    obtain ⟨cc, hcc⟩ := abortsWhy_of_level h
    exact level_of_abortsWhy (hEtoI hcc hlt)
  have hFtoI : ∀ {t : Int} {cc : Check.Cause}, cc ∈ tr.fin.abortsWhy (· == t) →
      cc ∈ i.eff.abortsWhy (· == t) := by
    intro t cc h
    refine with_value_mono tr (P := EffLe) EffLe.refl effLe_join_left t cc ?_
    exact effLe_joinHere_left _ _ _ _ (effLe_join_left _ _ _ _ (effLe_joinHere_right _ _ _ _ h))
  have hFtoIl : ∀ {t : Int}, t ∈ tr.fin.aborts.map (·.1) → t ∈ i.eff.aborts.map (·.1) := by
    intro t h
    obtain ⟨cc, hcc⟩ := abortsWhy_of_level h
    exact level_of_abortsWhy (hFtoI hcc)
  have hfilt : ∀ {t : Int}, t ∈ tr.esc.aborts.map (·.1) → t < s.ctx.level →
      t ∈ (tr.esc.aborts.filter (fun (a : Int × Option Nat) => a.1 < s.ctx.level)).map (·.1) := by
    intro t ht hlt
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hlt⟩, rfl⟩
  -- an escape the clause edges' `pointCheck` checked
  have hXE : ∀ L ∈ wOwn c arr, ∀ t, t ∈ tr.esc.aborts.map (·.1) → t < s.ctx.level →
      t ∈ s.ctx.withs → ∀ c' : String, CrossAb p C s Γ mk s' t c' L := by
    intro L hL t ht hlt htw c'
    by_cases hng : s.ctx.guards = []
    · intro g hg; rw [hng] at hg; cases hg
    obtain ⟨-, hd6⟩ := hcorrA (.inr (List.ne_nil_of_mem hL))
    have hQ : Corr p tr.s10 tr.s10.flow (Guarded tr.s10) cm (binds s.ctx) L mk ∧
        tr.s10.flow.dead = false :=
      ⟨hmove hl411 hcl11 hg11 hfr11 hb11 hf11 hu10 hk10 hH410 (hownC hng L hL), by rw [hd11]; exact hd6⟩
    have hx := crossAb_edge (c := c') hR.w11 hQ.2 (he12.mono fun _ _ _ h => h L hL hQ) (hfilt ht hlt)
      (by rw [hws11]; exact htw)
    exact hX12 (hx.back hg11 fun _ hgm _ _ _ _ _ _ hgi => hgi.lr hR.lr10 (wm_own_gle harr L hL))
  -- the abort points that pass the `with`
  have hpassA : ∀ r ∈ wPass c arr, WArr p C s s' Γ cm mk i r ∧
      (∃ t, t ∈ (tr.bi.eff.withoutLevel s.ctx.level).aborts.map (·.1)) ∧
      ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s' t r.cap r.ctx := by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨hr', hrc⟩ := List.mem_filter.mp hr'
    have hrc : r'.cap ≠ c := by simpa using hrc
    obtain ⟨t0, hn0, ht0⟩ := hpb.eff r' hr'
    have hn0' := wm_nameLv_of3 tr hrc hn0
    have hne0 : t0 ≠ s.ctx.level := by have := wm_nameLv_lt hi hn0'; omega
    have hhand : t0 ∈ (tr.bi.eff.withoutLevel s.ctx.level).aborts.map (·.1) := wm_withoutLevel ht0 hne0
    refine ⟨⟨fun t ht => ?_, ⟨t0, hn0', hBtoIl ht0 hne0⟩, fun hs => ?_, fun ci hb sg hf => ?_,
      fun t fs ht => ?_⟩, ⟨t0, hhand⟩, fun t ht htw => hXb r' hr' t (wm_aLv_to3 tr hrc ht) htw _⟩
    · have hne : t ≠ s.ctx.level := by have := wm_aLv_lt hi ht; omega
      exact hbodyLv r' hr' t (wm_aLv_to3 tr hrc ht) hne
    · obtain ⟨cl, hcl, h1, h2⟩ := hpb.selfOk r' hr' hs
      exact ⟨cl, by rw [tr.ctx3] at hcl; exact hcl, h1, h2⟩
    · have hb3 : ((binds tr.s3.ctx).find? (·.1 == r'.cap)).map (·.2) = some (.cap ci) := by
        rw [wa_find3 tr, if_neg (Ne.symm hrc)]; exact hb
      have hf3 : capSig (W2.Ctx.find ((c, wmE p ce tr.h caps Γ) :: Γ) r'.cap) = some sg := by
        have : (c == r'.cap) = false := by simpa using Ne.symm hrc
        simp only [W2.Ctx.find, this]; exact hf
      have hne : ci.level ≠ s.ctx.level := by
        have := wm_nameLv_lt hi (.inl ⟨ci, hb, rfl⟩); omega
      exact (hpb.cause r' hr' ci hb3 sg hf3).mono fun cz hcz => hBtoI hcz hne
    · have hne : t ≠ s.ctx.level := by have := wm_aLv_lt hi (.inr ⟨fs, ht⟩); omega
      obtain ⟨h1, h2⟩ := hpb.escEff r' hr' t fs (wm_escLv_to3 tr hrc ht)
      exact ⟨hBtoIl h1 hne, fun cz hcz => hBtoI (h2 cz hcz) hne⟩
  -- capability `j` of the handler: what weir and W₂ bind it to
  have hcapj : ∀ (j : Nat) (cn : String), caps[j]? = some cn → ∃ ci sg, tr.inst[j]? = some ci ∧
      sigs[j]? = some sg ∧ SigLe sg ci.sig ∧ capSig (W2.Ctx.find Γ cn) = some sg ∧
      ((binds s.ctx).find? (·.1 == cn)).map (·.2) = some (.cap ci) ∧ NameLv s cn ci.level ∧
      ci.level < s.ctx.level := by
    intro j cn hcn
    have hjl : j < tr.inst.length := by rw [hS.len]; exact (List.getElem?_eq_some_iff.mp hcn).1
    obtain ⟨ci, hci⟩ : ∃ ci, tr.inst[j]? = some ci := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨sg, hsg⟩ : ∃ sg, sigs[j]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [hslen]; exact hjl)⟩
    obtain ⟨⟨-, hle⟩, x, hx, hfx⟩ := hsrel j sg ci hsg hci
    rw [hcn] at hx; cases hx
    obtain ⟨hb, hnl, hlt⟩ := hinst j cn ci hcn hci
    exact ⟨ci, sg, hci, hsg, hle, hfx, hb, hnl, hlt⟩
  -- an op a clause's escape is by: the clause, its effect, and a cause through `j` by the op
  have hsrc : ∀ (ops : List String) (j : Nat) (o' : String), o' ∈ W2.escOps ce.escs ops j →
      ∃ (k : Nat) (cl : Clause) (e : Check.Eff) (c0 : Check.Cause) (sg : W2.Sig),
        tr.h.clauses[k]? = some cl ∧ cl.op ∈ ops ∧ hih.facts.clauses[k]? = some (some e) ∧
        c0 ∈ e.abortsWhy (· == (j : Int)) ∧ sigs[j]? = some sg ∧ HoldsOp sg j o' c0 := by
    intro ops j o' ho
    unfold W2.escOps at ho
    obtain ⟨⟨o, j', o2⟩, hm, he⟩ := List.mem_filterMap.mp ho
    dsimp only at he
    split at he
    · rename_i hcj
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcj
      obtain ⟨rfl, hco⟩ := hcj
      cases he
      rw [← hce] at hm
      obtain ⟨k, cl, e, hk, hop, he', -, ho2⟩ := mem_certEscs hm
      obtain ⟨c0, hc0, sg, hsg, hh⟩ := mem_escOpsOf ho2
      exact ⟨k, cl, e, c0, sg, hk, by rw [hop]; exact hco, he', hc0, hsg, hh⟩
    · cases he
  -- a clause that runs on its perform site is no `raise` clause
  have hinlOps : ∀ (k : Nat) (cl : Clause), tr.h.clauses[k]? = some cl →
      Check.isTailLike cl.kind = true → ∀ O, cl.op ∈ O ++ W2.raiseOps tr.h → cl.op ∈ O := by
    intro k cl hk htl O hm
    rcases List.mem_append.mp hm with h | h
    · exact h
    · exfalso
      unfold W2.raiseOps at h
      obtain ⟨cl', hcl', hop'⟩ := List.mem_map.mp h
      obtain ⟨hcl'm, hraise⟩ := List.mem_filter.mp hcl'
      have hnd := (hi.ops tr.h hS.mem).1
      have := wm_nodup_map_inj hnd hcl'm (List.mem_of_getElem? hk) hop'
      subst this
      have hk' : cl'.kind = .raise := by simpa using hraise
      rw [hk'] at htl; simp [Check.isTailLike] at htl
  -- a clause's escapes by where it runs: on its perform site, or at the `with`
  have hkind : ∀ (k : Nat) (cl : Clause) (e : Check.Eff), tr.h.clauses[k]? = some cl →
      hih.facts.clauses[k]? = some (some e) →
      (Check.isTailLike cl.kind = true ∧ Check.writesResume cl.body = false) ∨
      (∀ (t : Int) cc, cc ∈ e.abortsWhy (· == t) → cc ∈ hih.facts.esc.abortsWhy (· == t)) := by
    intro k cl e hk he
    by_cases h : Check.isTailLike cl.kind = true ∧ Check.writesResume cl.body = false
    · exact .inl h
    · refine .inr (hi.cert.atWith tr.h hS.mem sm hih hsm hhi k cl e hk he ?_)
      cases h1 : Check.isTailLike cl.kind <;> cases h2 : Check.writesResume cl.body <;> simp_all
  have hfind3 : ((binds tr.s3.ctx).find? (·.1 == c)).map (·.2) = some (.cap tr.info) := by
    rw [wa_find3 tr c]; simp
  have hinfoE : tr.info.escapes = Check.instEscapes tr.h hih.facts tr.inst s.ctx.level := by
    rw [tr.info_.2.2.2.2, hhi']
  -- an escape of a clause that runs on its perform site: the instance's escapes, in the body
  have hinl : ∀ (k : Nat) (cl : Clause) (e : Check.Eff) (j : Nat) (ci : CapInfo) (sg : W2.Sig)
      (c0 : Check.Cause) (o' : String) (O : List String), tr.h.clauses[k]? = some cl →
      Check.isTailLike cl.kind = true → Check.writesResume cl.body = false → cl.op ∈ O →
      hih.facts.clauses[k]? = some (some e) → tr.inst[j]? = some ci → SigLe sg ci.sig →
      c0 ∈ e.abortsWhy (· == (j : Int)) → HoldsOp sg j o' c0 → ci.level < s.ctx.level →
      (∃ fsx, EscLv tr.s3 c O ci.level fsx ∧ ∃ cz ∈ fsx, HoldsOp sg ci.uid o' cz) ∧
      ∀ ls t fs, (o', ls) ∈ ci.escapes → (t, fs) ∈ ls → t < s.ctx.level →
        ∃ fsx, EscLv tr.s3 c O t fsx ∧ ∀ cc ∈ fs, cc ∈ fsx := by
    intro k cl e j ci sg c0 o' O hk htl hwr hop he hci hle hc0 hh hlt
    refine ⟨?_, fun ls t fs hm ht hlt' => ?_⟩
    · obtain ⟨cz, hcz, hhz⟩ := preSiteEff_holdsOp (level := s.ctx.level) hci hle hc0 hh
      obtain ⟨ls, hm, hls⟩ := mem_instEscapes hk htl hwr he (level_of_abortsWhy hcz) hlt
      exact ⟨_, ⟨tr.info, hfind3, cl.op, hop, ls, by rw [hinfoE]; exact hm, hls⟩, cz, hcz, hhz⟩
    · obtain ⟨hl, hfs⟩ := preSiteEff_chain (level := s.ctx.level) hci hle hc0 hh hm ht
      obtain ⟨ls2, hm2, hls2⟩ := mem_instEscapes hk htl hwr he hl hlt'
      exact ⟨_, ⟨tr.info, hfind3, cl.op, hop, ls2, by rw [hinfoE]; exact hm2, hls2⟩, hfs⟩
  -- an escape of another clause: the site's edges
  have hnin : ∀ (e : Check.Eff) (j : Nat) (ci : CapInfo) (sg : W2.Sig) (c0 : Check.Cause) (o' : String),
      (∀ (t : Int) cc, cc ∈ e.abortsWhy (· == t) → cc ∈ hih.facts.esc.abortsWhy (· == t)) →
      tr.inst[j]? = some ci → SigLe sg ci.sig →
      c0 ∈ e.abortsWhy (· == (j : Int)) → HoldsOp sg j o' c0 →
      (∃ cz ∈ tr.esc.abortsWhy (· == ci.level), HoldsOp sg ci.uid o' cz) ∧
      ∀ ls t fs, (o', ls) ∈ ci.escapes → (t, fs) ∈ ls →
        t ∈ tr.esc.aborts.map (·.1) ∧ ∀ cc ∈ fs, cc ∈ tr.esc.abortsWhy (· == t) := by
    intro e j ci sg c0 o' hat hci hle hc0 hh
    have hc0' := hat _ _ hc0
    refine ⟨?_, fun ls t fs hm ht => ?_⟩
    · obtain ⟨cz, hcz, hhz⟩ := siteEff_holdsOp (w := with_site s tr.inst tr.info tr.bi.eff tr.lacks)
        hci hle hc0' hh
      exact ⟨cz, by rw [tr.escE, hhi']; exact hcz, hhz⟩
    · have := siteEff_chain (w := with_site s tr.inst tr.info tr.bi.eff tr.lacks) hci hle hc0' hh hm ht
      rw [tr.escE, hhi']; exact this
  -- a level an escape of the site reaches, checked by the clause edges' `pointCheck`
  have hchkE : ∀ {ns : Prop} {c' : String}, ∀ L ∈ wOwn c arr, ∀ t, t ∈ tr.esc.aborts.map (·.1) →
      t < s.ctx.level → WLv p C s s' Γ cm mk ns c' L t := by
    intro ns c' L hL t ht hlt
    obtain ⟨-, hd6⟩ := hcorrA (.inr (List.ne_nil_of_mem hL))
    have hpend10 : ∀ id ∈ s.ctx.pending, id ∈ tr.s10.ctx.pending ∧
        tr.s10.flow.get id = s.flow.get id := fun id hid =>
      ⟨by rw [hR.ctx11]; exact hid, by rw [hf11 id (hw.pendSz id hid), hpf6 id hid]⟩
    by_cases hng : s.ctx.guards = []
    · exact hext12 (wm_lv_rec (s2 := tr.s10) (s3 := tr.s12) hi hng hb11 hg11 hws11 hl011 hpend10
        (hmoveR hl411 hcl11 hfr11 hb11 hf11 hu10 hk10 hH410 (hcorrL L hL)) (Int.le_of_lt hlt)
        (by rw [hd11]; exact hd6) he12 (hfilt ht hlt))
    have hQ : Corr p tr.s10 tr.s10.flow (Guarded tr.s10) cm (binds s.ctx) L mk ∧
        tr.s10.flow.dead = false :=
      ⟨hmove hl411 hcl11 hg11 hfr11 hb11 hf11 hu10 hk10 hH410 (hownC hng L hL), by rw [hd11]; exact hd6⟩
    have hT : ∀ g ∈ s.ctx.guards, ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
        GInst p C g tr.s10 L mk s0 s1 Γ0 cm0 mk0 H := fun _ hgm _ _ _ _ _ _ hgi =>
      hgi.lr hR.lr10 (wm_own_gle harr L hL)
    have he12L := he12.mono fun _ _ _ h => h L hL hQ
    have hX := (crossOk_edge (c := c') hR.w11 hQ.2 he12L (hfilt ht hlt)).back hg11 hT
    exact hext12 (wm_lv_check (s2 := tr.s10) (s3 := tr.s12) (Γ' := L) hi hb11 hg11 hws11
      hl011 hpend10
      hR.w11 (fun g hg => by
        rw [hg11] at hg
        obtain ⟨s0, s1, Γ0, cm0, mk0, H, h⟩ := hgh.stack g hg
        exact ⟨s0, s1, Γ0, cm0, mk0, H, hT g hg _ _ _ _ _ _ h⟩)
      hQ.1 hQ.2 he12L (hfilt ht hlt) hX)
  -- the escaping abort points: per op, its clause aborts through the handler's capabilities
  have hescA : ∀ r ∈ W2.withEscs tr.h ce caps c arr, WArr p C s s' Γ cm mk i r ∧
      W2.Ctx.abortFreeTo p r.ctx r.cap = true ∧ r.cap ≠ "self" ∧
      ((tr.bi.eff.withoutLevel s.ctx.level).aborts ≠ [] ∨
        (tr.esc.aborts.filter (fun (a : Int × Option Nat) => a.1 < s.ctx.level)) ≠ []) ∧
      ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s' t r.cap r.ctx := by
    intro r hr
    obtain ⟨r0, hr0, hr0c, hr⟩ := W2.withEscs_mem hr
    obtain ⟨j, cn, hcn, hne, rfl⟩ := W2.escArrs_mem hr
    obtain ⟨ci, sg, hci, hsg, hle, hfx, hb, hnl, hlt⟩ := hcapj j cn hcn
    have hL : r0.ctx.tail ∈ wOwn c arr :=
      List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0, by simp [hr0c]⟩, rfl⟩
    have hr0A : ∀ {t : Int} {fs : Check.Fact}, EscLv tr.s3 c r0.ops t fs → ALv tr.s3 r0.cap r0.ops t :=
      fun h => .inr ⟨_, by rw [hr0c]; exact h⟩
    have hr0E : ∀ {t : Int} {fs : Check.Fact}, EscLv tr.s3 c r0.ops t fs →
        t ∈ tr.bi.eff.aborts.map (·.1) ∧ ∀ cc ∈ fs, cc ∈ tr.bi.eff.abortsWhy (· == t) :=
      fun h => hpb.escEff r0 hr0 _ _ (by rw [hr0c]; exact h)
    have hop : ∀ o' ∈ W2.escOps ce.escs (r0.ops ++ W2.raiseOps tr.h) j,
        ((∃ fsx, EscLv tr.s3 c r0.ops ci.level fsx ∧ ∃ cz ∈ fsx, HoldsOp sg ci.uid o' cz) ∧
          ∀ ls t fs, (o', ls) ∈ ci.escapes → (t, fs) ∈ ls → t < s.ctx.level →
            ∃ fsx, EscLv tr.s3 c r0.ops t fsx ∧ ∀ cc ∈ fs, cc ∈ fsx) ∨
        ((∃ cz ∈ tr.esc.abortsWhy (· == ci.level), HoldsOp sg ci.uid o' cz) ∧
          ∀ ls t fs, (o', ls) ∈ ci.escapes → (t, fs) ∈ ls →
            t ∈ tr.esc.aborts.map (·.1) ∧ ∀ cc ∈ fs, cc ∈ tr.esc.abortsWhy (· == t)) := by
      intro o' ho'
      obtain ⟨k, cl, e, c0, sg', hk, hopm, he, hc0, hsg', hh⟩ := hsrc _ j o' ho'
      rw [hsg] at hsg'; cases hsg'
      rcases hkind k cl e hk he with ⟨htl, hwr⟩ | hat
      · exact .inl (hinl k cl e j ci sg c0 o' r0.ops hk htl hwr (hinlOps k cl hk htl _ hopm) he hci hle
          hc0 hh hlt)
      · exact .inr (hnin e j ci sg c0 o' hat hci hle hc0 hh)
    have hcs : r0.cap ≠ "self" := by rw [hr0c]; exact hc
    have hlv : ∀ t, ALv s cn (W2.escOps ce.escs (r0.ops ++ W2.raiseOps tr.h) j) t →
        WLv p C s s' Γ cm mk (cn ≠ "self") cn r0.ctx.tail t := by
      intro t ht
      have htl : t < s.ctx.level := wm_aLv_lt hi ht
      have hne' : t ≠ s.ctx.level := by omega
      rcases ht with ht | ⟨fs, ci', hb', o2, ho2, ls, hls, hts⟩
      · obtain rfl := call_nameLv_cap hi hb ht
        obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil _ hne
        rcases hop o' ho' with ⟨⟨fsx, hE, -⟩, -⟩ | ⟨⟨cz, hcz, -⟩, -⟩
        · exact ((hbodyLv r0 hr0 _ (hr0A hE) hne').recap (Soundness.Ctx.GLe.tail (harr r0 hr0))
            (hS.self cn (List.mem_of_getElem? hcn))).ns fun _ => hcs
        · exact hchkE _ hL _ (level_of_abortsWhy hcz) htl
      · rw [hb] at hb'; cases hb'
        rcases hop o2 ho2 with ⟨-, hA⟩ | ⟨-, hB⟩
        · obtain ⟨fsx, hE, -⟩ := hA ls t fs hls hts htl
          exact ((hbodyLv r0 hr0 _ (hr0A hE) hne').recap (Soundness.Ctx.GLe.tail (harr r0 hr0))
            (hS.self cn (List.mem_of_getElem? hcn))).ns fun _ => hcs
        · exact hchkE _ hL _ (hB ls t fs hls hts).1 htl
    have hxv : ∀ t, ALv s cn (W2.escOps ce.escs (r0.ops ++ W2.raiseOps tr.h) j) t → t ∈ s.ctx.withs →
        CrossAb p C s Γ mk s' t cn r0.ctx.tail := by
      intro t ht htw
      have htl : t < s.ctx.level := wm_aLv_lt hi ht
      rcases ht with ht | ⟨fs, ci', hb', o2, ho2, ls, hls, hts⟩
      · obtain rfl := call_nameLv_cap hi hb ht
        obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil _ hne
        rcases hop o' ho' with ⟨⟨fsx, hE, -⟩, -⟩ | ⟨⟨cz, hcz, -⟩, -⟩
        · exact hXb r0 hr0 _ (hr0A hE) htw cn
        · exact hXE _ hL _ (level_of_abortsWhy hcz) htl htw cn
      · rw [hb] at hb'; cases hb'
        rcases hop o2 ho2 with ⟨-, hA⟩ | ⟨-, hB⟩
        · obtain ⟨fsx, hE, -⟩ := hA ls t fs hls hts htl
          exact hXb r0 hr0 _ (hr0A hE) htw cn
        · exact hXE _ hL _ (hB ls t fs hls hts).1 htl htw cn
    have hcI : ∀ o' ∈ W2.escOps ce.escs (r0.ops ++ W2.raiseOps tr.h) j,
        ∃ cz ∈ i.eff.abortsWhy (· == ci.level), HoldsOp sg ci.uid o' cz := by
      intro o' ho'
      rcases hop o' ho' with ⟨⟨fsx, hE, cz, hcz, hhz⟩, -⟩ | ⟨⟨cz, hcz, hhz⟩, -⟩
      · exact ⟨cz, hBtoI ((hr0E hE).2 cz hcz) (by omega), hhz⟩
      · exact ⟨cz, hEtoI hcz hlt, hhz⟩
    obtain ⟨o1, ho1⟩ := List.exists_mem_of_ne_nil _ hne
    have hns : cn ≠ "self" := hS.self cn (List.mem_of_getElem? hcn)
    refine ⟨⟨hlv, ⟨ci.level, hnl, ?_⟩, fun hs => absurd hs hns, fun ci'' hb'' sg'' hf'' => ?_,
      fun t fs ht => ?_⟩, (hlv _ (.inl hnl)).abortFreeTo hi (Soundness.Ctx.GLe.tail (harr r0 hr0)) hns hb rfl,
      hns, ?_, hxv⟩
    · obtain ⟨cz, hcz, -⟩ := hcI o1 ho1
      exact level_of_abortsWhy hcz
    · rw [hb] at hb''; cases hb''
      rw [hfx] at hf''; cases hf''
      exact ⟨hne, hcI⟩
    · obtain ⟨ci', hb', o2, ho2, ls, hls, hts⟩ := ht
      rw [hb] at hb'; cases hb'
      have htl : t < s.ctx.level := wm_aLv_lt hi (.inr ⟨fs, ci, hb, o2, ho2, ls, hls, hts⟩)
      rcases hop o2 ho2 with ⟨-, hA⟩ | ⟨-, hB⟩
      · obtain ⟨fsx, hE, hsub⟩ := hA ls t fs hls hts htl
        obtain ⟨h1, h2⟩ := hr0E hE
        exact ⟨hBtoIl h1 (by omega), fun cc hcc => hBtoI (h2 cc (hsub cc hcc)) (by omega)⟩
      · obtain ⟨h1, h2⟩ := hB ls t fs hls hts
        exact ⟨hEtoIl h1 htl, fun cc hcc => hEtoI (h2 cc hcc) htl⟩
    · rcases hop o1 ho1 with ⟨⟨fsx, hE, -⟩, -⟩ | ⟨⟨cz, hcz, -⟩, -⟩
      · left
        intro hnil
        have := wm_withoutLevel (hr0E hE).1 (show ci.level ≠ s.ctx.level by omega)
        rw [hnil] at this; simp at this
      · right
        intro hnil
        have := hfilt (level_of_abortsWhy hcz) hlt
        rw [hnil] at this; simp at this
  -- `finally`'s per-op escapes: its edges through the handler's capabilities, at the site
  have hfinSrc : ∀ (j : Nat) (o : String), o ∈ W2.finOps ce.finEscs j → tr.h.finBody.isSome = true →
      ∃ cn, caps[j]? = some cn ∧ ∀ ci sg, tr.inst[j]? = some ci → sigs[j]? = some sg →
        SigLe sg ci.sig →
        (∃ cz ∈ tr.fin.abortsWhy (· == ci.level), HoldsOp sg ci.uid o cz) ∧
        ∀ ls t fs, (o, ls) ∈ ci.escapes → (t, fs) ∈ ls →
          t ∈ tr.fin.aborts.map (·.1) ∧ ∀ cc ∈ fs, cc ∈ tr.fin.abortsWhy (· == t) := by
    intro j o ho hfbs
    unfold W2.finOps at ho
    obtain ⟨⟨j', o2⟩, hm, he⟩ := List.mem_filterMap.mp ho
    dsimp only at he
    split at he
    · rename_i hjj
      obtain rfl : j' = j := by simpa using hjj
      cases he
      rw [← hce] at hm
      dsimp only [certEntry] at hm
      simp only [escsOf, List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨j2, hj2, o3, ho3, he3⟩ := hm
      simp only [Prod.mk.injEq] at he3
      obtain ⟨rfl, rfl⟩ := he3
      have hjc : j2 < caps.length := by rw [← hS.len, ← hS.hlen]; exact hj2
      refine ⟨caps[j2], List.getElem?_eq_getElem hjc, fun ci sg hci hsg hle => ?_⟩
      obtain ⟨c0, hc0, sg', hsg', hh⟩ := mem_escOpsOf ho3
      rw [hsg] at hsg'; cases hsg'
      cases hfe : hih.facts.fin with
      | none => rw [hfe] at hc0; exact absurd (level_of_abortsWhy hc0) (by simp)
      | some fe =>
        rw [hfe] at hc0
        simp only [Option.getD_some] at hc0
        rcases tr.site_.2 with ⟨-, -, fe', L, hfe', hfin⟩ | ⟨hn, -⟩
        · rw [hhi', hfe] at hfe'; cases hfe'
          obtain ⟨cz, hcz, hhz⟩ := siteEff_holdsOp (w := with_site s tr.inst tr.info tr.bi.eff tr.lacks)
            hci hle hc0 hh
          refine ⟨⟨cz, by rw [hfin]; exact hcz, hhz⟩, fun ls t fs hm ht => ?_⟩
          have := siteEff_chain (w := with_site s tr.inst tr.info tr.bi.eff tr.lacks) hci hle hc0 hh hm ht
          rw [hfin]; exact this
        · exact absurd ⟨by rw [hhi', hfe]; rfl, hfbs⟩ hn
    · cases he
  have hfinAb : ce.finAb = true → ∃ j o, o ∈ W2.finOps ce.finEscs j := by
    intro h
    rw [← hce] at h ⊢
    simp only [certEntry, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨j, o⟩, hm⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨j, o, List.mem_filterMap.mpr ⟨(j, o), hm, by simp⟩⟩
  -- `finally`'s abort points: after a `with` that completes, through the handler's capabilities
  have hfinA : ∀ r ∈ (if (tr.h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true
      then W2.escArrs (W2.finOps ce.finEscs) caps Γa.prune else []),
      WArr p C s s' Γ cm mk i r ∧ W2.Ctx.abortFreeTo p r.ctx r.cap = true ∧ r.cap ≠ "self" ∧
      ∀ t, ALv s r.cap r.ops t → t ∈ s.ctx.withs → CrossAb p C s Γ mk s' t r.cap r.ctx := by
    intro r hr
    split at hr
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hfbs, -⟩, hTn⟩ := hcond
      obtain ⟨j, cn, hcn, hne, rfl⟩ := W2.escArrs_mem hr
      obtain ⟨ci, sg, hci, hsg, hle, hfx, hb, hnl, hlt⟩ := hcapj j cn hcn
      obtain ⟨-, -, hor⟩ := hTw hTn
      obtain ⟨hc6, hd6⟩ := hcorrA hor
      have hQ : Corr p tr.s8 tr.s8.flow (Guarded tr.s8) cm (binds s.ctx) Γa.prune mk ∧
          tr.s8.flow.dead = false :=
        ⟨hmove hl48 hR.cl8 hR.g8 hfr8 hR.b8 hR.f8 hu8 hk8 hH48 hc6, by rw [hR.d8]; exact hd6⟩
      have hTF : ∀ g ∈ s.ctx.guards, ∀ s0 s1 Γ0 cm0 mk0 H, GInst p C g s Γ mk s0 s1 Γ0 cm0 mk0 H →
          GInst p C g tr.s8 Γa.prune mk s0 s1 Γ0 cm0 mk0 H := fun _ hgm _ _ _ _ _ _ hgi =>
        hgi.lr hR.lr8 hgΓp
      have hchk : ∀ t, t ∈ tr.fin.aborts.map (·.1) →
          WLv p C s s' Γ cm mk (cn ≠ "self") cn Γa.prune t :=
        fun t ht => hext9 (wm_lv_check (s2 := tr.s8) (s3 := tr.s9) (Γ' := Γa.prune) hi hR.b8 hR.g8
          hR.ws8 hR.l8 (fun id hid => ⟨hR.p8 id hid, by rw [hR.f8 id (hw.pendSz id hid), hpf6 id hid]⟩)
          hR.w8 (fun g hg => by
            rw [hR.g8] at hg
            obtain ⟨s0, s1, Γ0, cm0, mk0, H, h⟩ := hgh.stack g hg
            exact ⟨s0, s1, Γ0, cm0, mk0, H, hTF g hg _ _ _ _ _ _ h⟩)
          hQ.1 hQ.2 he9 ht ((crossOk_edge (c := cn) hR.w8 hQ.2 (he9.live hQ) ht).back hR.g8 hTF))
      -- `finally`'s crossing records: its `pointCheck` ran the guard in force
      have hXF : ∀ t, t ∈ tr.fin.aborts.map (·.1) → t ∈ s.ctx.withs →
          CrossAb p C s Γ mk s' t cn Γa.prune := fun t ht htw =>
        hX9 ((crossAb_edge (c := cn) hR.w8 hQ.2 (he9.live hQ) ht (by rw [hR.ws8]; exact htw)).back
          hR.g8 fun _ hgm _ _ _ _ _ _ hgi => hgi.lr hR.lr8 hgΓp)
      have hsrcF : ∀ o ∈ W2.finOps ce.finEscs j,
          (∃ cz ∈ tr.fin.abortsWhy (· == ci.level), HoldsOp sg ci.uid o cz) ∧
          ∀ ls t fs, (o, ls) ∈ ci.escapes → (t, fs) ∈ ls →
            t ∈ tr.fin.aborts.map (·.1) ∧ ∀ cc ∈ fs, cc ∈ tr.fin.abortsWhy (· == t) := by
        intro o ho
        obtain ⟨cn', -, hF⟩ := hfinSrc j o ho hfbs
        exact hF ci sg hci hsg hle
      have hfl : ∀ t, ALv s cn (W2.finOps ce.finEscs j) t → t ∈ tr.fin.aborts.map (·.1) := by
        intro t ht
        rcases ht with ht | ⟨fs, ci', hb', o2, ho2, ls, hls, hts⟩
        · obtain rfl := call_nameLv_cap hi hb ht
          obtain ⟨o', ho'⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨⟨cz, hcz, -⟩, -⟩ := hsrcF o' ho'
          exact level_of_abortsWhy hcz
        · rw [hb] at hb'; cases hb'
          exact ((hsrcF o2 ho2).2 ls t fs hls hts).1
      have hlv : ∀ t, ALv s cn (W2.finOps ce.finEscs j) t →
          WLv p C s s' Γ cm mk (cn ≠ "self") cn Γa.prune t :=
        fun t ht => hchk _ (hfl t ht)
      obtain ⟨o1, ho1⟩ := List.exists_mem_of_ne_nil _ hne
      have hns : cn ≠ "self" := hS.self cn (List.mem_of_getElem? hcn)
      refine ⟨⟨hlv, ⟨ci.level, hnl, ?_⟩, fun hs => absurd hs hns, fun ci'' hb'' sg'' hf'' => ?_,
        fun t fs ht => ?_⟩, (hlv _ (.inl hnl)).abortFreeTo hi hgΓp hns hb rfl, hns,
        fun t ht htw => hXF t (hfl t ht) htw⟩
      · obtain ⟨⟨cz, hcz, -⟩, -⟩ := hsrcF o1 ho1
        exact level_of_abortsWhy (hFtoI hcz)
      · rw [hb] at hb''; cases hb''
        rw [hfx] at hf''; cases hf''
        refine ⟨hne, fun o ho => ?_⟩
        obtain ⟨⟨cz, hcz, hhz⟩, -⟩ := hsrcF o ho
        exact ⟨cz, hFtoI hcz, hhz⟩
      · obtain ⟨ci', hb', o2, ho2, ls, hls, hts⟩ := ht
        rw [hb] at hb'; cases hb'
        obtain ⟨h1, h2⟩ := (hsrcF o2 ho2).2 ls t fs hls hts
        exact ⟨hFtoIl h1, fun cc hcc => hFtoI (h2 cc hcc)⟩
    · cases hr
  -- `finally` may abort: nothing passes the `with` and its value needs no destruction
  have h3 : (tr.h.finBody.isSome && ce.finAb &&
      (!(wPass c arr ++ W2.withEscs tr.h ce caps c arr).isEmpty ||
        (decide (wTw T (wOwn c arr) ce.wty ≠ .never) && W2.md p (wTw T (wOwn c arr) ce.wty)))) = false := by
    cases hfa : (tr.h.finBody.isSome && ce.finAb) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hfa
      obtain ⟨hfbs, hfa⟩ := hfa
      obtain ⟨j, o, ho⟩ := hfinAb hfa
      obtain ⟨cn, hcn, hF⟩ := hfinSrc j o ho hfbs
      obtain ⟨ci, sg, hci, hsg, hle, -, -, -, hlt⟩ := hcapj j cn hcn
      obtain ⟨⟨cz, hcz, -⟩, -⟩ := hF ci sg hci hsg hle
      have hlev : ci.level ∈ tr.fin.aborts.map (·.1) := level_of_abortsWhy hcz
      have hfnil : tr.fin.aborts ≠ [] := by intro h; rw [h] at hlev; simp at hlev
      have hob := tr.onAbort
      have hpe : wPass c arr = [] := by
        cases hpa : wPass c arr with
        | nil => rfl
        | cons r rs =>
          obtain ⟨t, ht⟩ := (hpassA r (by rw [hpa]; exact List.mem_cons_self)).2.1
          exact absurd ⟨hfbs, hfnil, .inl fun h => by rw [h] at ht; simp at ht⟩ hob
      have hee : W2.withEscs tr.h ce caps c arr = [] := by
        cases hpa : W2.withEscs tr.h ce caps c arr with
        | nil => rfl
        | cons r rs =>
          have := (hescA r (by rw [hpa]; exact List.mem_cons_self)).2.2.2.1
          exact absurd ⟨hfbs, hfnil, this⟩ hob
      rw [hpe, hee]
      simp only [List.append_nil, List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.true_and]
      cases hT : decide (wTw T (wOwn c arr) ce.wty ≠ .never) with
      | false => rfl
      | true =>
        simp only [decide_eq_true_eq] at hT
        obtain ⟨hity, htw, hor⟩ := hTw hT
        cases hmd : W2.md p (wTw T (wOwn c arr) ce.wty) with
        | false => rfl
        | true =>
          exfalso
          have hpl : tr.withTy.plain = false := by
            rw [← tr.value.1, hity]; exact wm_md_plain htw hmd
          obtain ⟨N, hN, hNo, hNt, hNl⟩ := hR.held8 hpl
          obtain ⟨-, hd6⟩ := hcorrA hor
          have := he9.rep (by rw [hR.d8]; exact hd6) ci.level hlev N (.inr hN) (by rw [hNl]; exact hlt)
            hNo (.inl hN)
          rw [hNt, ← tr.value.1, hity, ← md_of4 p htw, hmd] at this
          cases this
  have h2 : (W2.withEscs tr.h ce caps c arr ++
      (if (tr.h.finBody.isSome && ce.finAb && decide (wTw T (wOwn c arr) ce.wty ≠ .never)) = true then
        W2.escArrs (W2.finOps ce.finEscs) caps Γa.prune else [])).all
          (fun r => r.ctx.abortFreeTo p r.cap) = true := by
    refine List.all_eq_true.mpr fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact (hescA r hr).2.1
    · exact (hfinA r hr).2.1
  -- a borrow value keeps its origins: what outlives the unit, or an outer local (S1b)
  have hbl : ∀ n ∈ W2.tyOs T bos, ValNode n := fun n hn => by
    by_cases hnT : T = .never
    · rw [hnT] at hn; simp [W2.tyOs, W2.isRefTy] at hn
    · exact (hpb.ok hnT).2.2.2.1.2 n (by unfold W2.tyOs at hn; split at hn <;> simp_all)
  have hblL : ∀ n ∈ W2.tyOs T bos, LocNode n := fun n hn => by
    have := hbl n hn
    cases n with
    | variant _ v => cases v <;> simp_all [ValNode, LocNode]
    | _ => simp_all [ValNode, LocNode]
  -- the body's contexts hold only W₂ entries, instances and borrows of `LocNode`s (`chk_loc`)
  have hLP : ∀ n, LocP ImmOutNode n → LocNode n := fun n h => by
    rcases h with (h | rfl) | ⟨k, rfl | rfl⟩
    · exact h.locNode
    all_goals trivial
  have hPL : ∀ n, LocNode n → LocP ImmOutNode n := fun n h => by
    cases n with
    | variant k v =>
      cases v with
      | none => exact .inr ⟨k, .inr rfl⟩
      | some _ => exact absurd h id
    | variantOut => exact .inl (.inr rfl)
    | _ => first | exact .inr ⟨_, .inl rfl⟩ | exact .inl (.inl trivial) | exact absurd h id
  obtain ⟨hbI1, -, hbI3⟩ := chk_loc (P := ImmOutNode) hi3.decl.inert hi3.cert.borrows body hbody
    (hi3.corr.locCtx.mono hPL) hi3.corr.instIn hob
  have hownI : ∀ L ∈ wOwn c arr, ImmCtxP LocNode L := fun L hL => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    exact ((hbI3 r (List.mem_filter.mp hr).1).tail).mono hLP
  have hoa : ImmCtxP LocNode Γa.prune := by
    have hb1 := (hbI1.tail').mono hLP
    refine ImmCtxP.prune ?_
    rcases hj with ⟨-, hj⟩ | ⟨-, -, rfl⟩ | ⟨-, L, Ls, ho, hj⟩
    · exact hb1.joinAll hownI hj
    · exact hb1
    · exact (hownI L (by rw [ho]; exact List.mem_cons_self)).joinAll
        (fun L' h' => hownI L' (by rw [ho]; exact List.mem_cons_of_mem _ h')) hj
  have hor : ∀ r ∈ wPass c arr ++ W2.withEscs tr.h ce caps c arr, ImmCtxP LocNode r.ctx := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact ((hbI3 r' (List.mem_filter.mp hr').1).tail).mono hLP
    · obtain ⟨r0, hr0, -, hr⟩ := W2.withEscs_mem hr
      rw [W2.escArrs_ctx hr]
      exact ((hbI3 r0 hr0).tail).mono hLP
  -- a `.loc` (or variant) origin of the value is an outer local's: ν of the body's end has none at `c`
  have hlocb : ∀ k, LvIn k (W2.tyOs T bos) → T ≠ .never → k < Γb.length := by
    intro k hk hnT
    obtain ⟨j, hj, -⟩ := (hpb.ok hnT).2.2.2.2.2.2.1 k hk
    rw [with_binds3 tr] at hj
    exact wm_nu_lt hc hj
  -- the value reaches no level the body popped: its outer borrows only shrink, or are not named
  -- (ReachDirect; `NoBrO`: the value names no level the body assigns)
  have hlb : Γb.length = Γ.length := hgo.2.2.length
  have hnbo : ∀ y ∈ asgs body, NoBrO ⟨T, (c, e) :: Γb, arr, bos⟩ y := fun y hy =>
    chk_noBrO hi.frag.frag body hbody hab
      (by have := List.all_eq_true.mp hdisj y hy; simpa using this) hbnΔ (hasgb y hy).2 hob
  have hrf : W2.Ctx.reachesFrom Γb Γb.length (W2.tyOs T bos) = false := by
    by_cases hnT : T = .never
    · rw [hnT]; simp [W2.tyOs, W2.isRefTy, W2.Ctx.reachesFrom_nil]
    · refine wm_reach_bnd Asg (fun k hk hna r' he' => hUw Γb List.mem_cons_self k hk hna r' he')
        hΓ0 (Nat.le_of_eq hlb.symm) fun x hx => ⟨fun n hn => ?_, ?_⟩
      · have hl := hblL x hx
        rw [← hlb]
        cases x with
        | loc k' =>
          simp only [W2.Node.lvl, Option.some.injEq] at hn; subst hn
          exact hlocb _ (.inl hx) hnT
        | variant k' v =>
          cases v with
          | none =>
            simp only [W2.Node.lvl, Option.some.injEq] at hn; subst hn
            exact hlocb _ (.inr hx) hnT
          | some _ => simp_all [LocNode]
        | _ => simp_all [LocNode, W2.Node.lvl]
      · rintro k' rfl ⟨y, hy, hl⟩
        exact (hnbo y hy).2.1 k' (.inl (tyOs_sub hx))
          (by rw [nameAt_of_names (Soundness.Ctx.GLe.names hgo) k']; exact nameAt_of_lvl hl)
  have hnames : Γa.prune.map Prod.fst = Γb.map Prod.fst :=
    (Soundness.Ctx.GLe.names hgΓp).trans (Soundness.Ctx.GLe.names hgo.2.2).symm
  -- the uses `with` makes meet no variant of a level they may enter (`varOut_of_corr`, S2)
  have hνΓ : ∀ k, LvIn k (W2.tyOs T bos) → ∃ j, nuOf (binds s.ctx) Γ k = some j := by
    intro k hk
    by_cases hnT : T = .never
    · rw [hnT] at hk; simp [LvIn, W2.tyOs, W2.isRefTy] at hk
    obtain ⟨j, hj, -⟩ := (hpb.ok hnT).2.2.2.2.2.2.1 k hk
    rw [with_binds3 tr] at hj
    rw [nuOf_cons_lt hc (wm_nu_lt hc hj), nuOf_names _ (Soundness.Ctx.GLe.names hgo.2.2)] at hj
    exact ⟨j, hj⟩
  have hcapsW := wm_capSigs_mem hcs
  have hvbA : VBC Γ.length Γ Γa := by
    have hbt : VBC Γ.length Γ Γb := hVB.1.tail'
    have hown : ∀ L ∈ wOwn c arr, VBC Γ.length Γ L := fun L hL => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
      exact (hVB.2.2 r (List.mem_filter.mp hr).1).tail'
    rcases hj with ⟨-, hj⟩ | ⟨-, -, rfl⟩ | ⟨-, L, Ls, ho, hj⟩
    · exact VBC.joinAll hj hbt hown
    · exact hbt
    · exact VBC.joinAll hj (hown L (by rw [ho]; exact List.mem_cons_self))
        (fun L' h' => hown L' (by rw [ho]; exact List.mem_cons_of_mem _ h'))
  have hvo := wm_varOutV hi.corr hns hgΓp (hs := W2.tyOs T bos) (VBC.shr (CtxShr.prune Γa) hvbA)
    (fun m hm => hνΓ m (.inr hm)) caps hcapsW
  have hgleT : ∀ {L : W2.Ctx} {x : String × W2.Entry}, KW.Soundness.Ctx.GLe p L (x :: Γ) →
      KW.Soundness.Ctx.GLe p L.tail Γ := fun {L x} h => by
    obtain ⟨a, b⟩ := x
    cases L with
    | nil => exact absurd h id
    | cons y L => exact h.2.2
  have hsh : ∀ r ∈ wPass c arr ++ W2.withEscs tr.h ce caps c arr,
      VBC Γ.length Γ r.ctx ∧ KW.Soundness.Ctx.GLe p r.ctx Γ := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      have hm := (List.mem_filter.mp hr').1
      exact ⟨(hVB.2.2 r' hm).tail', hgleT (harr r' hm)⟩
    · obtain ⟨r0, hr0, -, hr⟩ := W2.withEscs_mem hr
      rw [W2.escArrs_ctx hr]
      exact ⟨(hVB.2.2 r0 hr0).tail', hgleT (harr r0 hr0)⟩
  have hvr : ∀ r ∈ wPass c arr ++ W2.withEscs tr.h ce caps c arr,
      VarOut r.ctx (r.ctx.entered (caps.filterMap r.ctx.lvl)) [] := fun r hr =>
    wm_varOutV hi.corr hns (hsh r hr).2 (hsh r hr).1 (fun m hm => by simp at hm) caps hcapsW
  -- `finally`'s entries pass check₂'s re-entry test: a clause names only copy fields, `finally`'s
  -- `self` owns only non-copy ones (`reentryOk_copy`)
  have hreG : ∀ (Γ' : W2.Ctx) (E : List Nat), KW.Soundness.Ctx.GLe p Γ' Γ → Γ'.reentryOk p E = true :=
    fun Γ' E hg => reentryOk_copy hi.decl hi.corr hg E
  refine ⟨sigs, ce, _, hfind, hcs, hfc, hS.hlen.trans hS.len, wm_tail_eq hwe hblL hrf
    hoa hor hvo (hreG _ _ hgΓp) hvr (fun r hr => hreG _ _ (hsh r hr).2) hob hj h1 h2 h3,
    ?_, ?_⟩
  · refine wm_post hctl hw' (fun hn => ?_) (fun r hr => ?_)
      fun r hr t ht htw => by
        simp only [List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · exact (hpassA r hr).2.2 t ht htw
        · exact (hescA r hr).2.2.2.2 t ht htw
        · exact (hfinA r hr).2.2.2 t ht htw
    · obtain ⟨hity, htw, hor⟩ := hTw hn
      obtain ⟨hc6, hd6⟩ := hcorrA hor
      have hb' : binds s'.ctx = binds s.ctx := by unfold binds; rw [hctl.scopes]
      refine ⟨hmove hl4' hcl' hg' hfr' hb' hf' hu' hk' hH4' hc6, by rw [hd']; exact hd6, hity, ⟨htw, hbl⟩, ?_⟩
      -- the value's φ: the body's, its origins among the `with`'s (decision 2482)
      by_cases hnT : T = .never
      · exact PhiVal.of_sub PhiVal.nil fun n hn => by rw [hnT] at hn; simp [W2.tyOs, W2.isRefTy] at hn
      · have hwT : wTw T (wOwn c arr) ce.wty = T := by unfold wTw; rw [if_neg hnT]
        rw [hwT]
        refine PhiVal.nu (ν := nuOf (binds tr.s3.ctx) ((c, e) :: Γb)) ?_ fun n hn => ?_
        · exact (((hpb.ok hnT).2.2.2.2.of_sub fun _ h => tyOs_sub h).mono tr.origins).of_ctx
            (hcl'.trans h4.clause.symm) (hfr'.trans h4.frame.symm)
        · have hk := hlocb n (hn.sub fun _ h => tyOs_sub h) hnT
          rw [with_binds3 tr, nuOf_cons_lt hc hk, nuOf_names _ hnames]
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact (hpassA r hr).1
      · exact (hescA r hr).1
      · exact (hfinA r hr).1
  · intro hng r hr t ht htw
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨hr'm, hrc⟩ := List.mem_filter.mp hr'
      have hrc : r'.cap ≠ c := by simpa using hrc
      have htl : t < s.ctx.level := wm_aLv_lt hi ht
      exact seq_abortFree_tail (habf (by simp [noGuard, noGuardL] at hng; exact hng.1) r' hr'm t
        (wm_aLv_to3 tr hrc ht) (fun h => ((hw3 t).1 h).elim (fun h' => by omega) htw))
    · obtain ⟨r0, hr0, -, hr1⟩ := W2.withEscs_mem hr
      have hL : Soundness.Ctx.GLe p r.ctx Γ := by
        rw [W2.escArrs_ctx hr1]; exact Soundness.Ctx.GLe.tail (harr r0 hr0)
      exact ((hescA r hr).1.1 t ht).abortFree hi hL (hescA r hr).2.2.1 (wm_aLv_low hi ht htw)
    · have hL : Soundness.Ctx.GLe p r.ctx Γ := by
        have hr' := hr
        split at hr'
        · rw [W2.escArrs_ctx hr']; exact hgΓp
        · cases hr'
      exact ((hfinA r hr).1.1 t ht).abortFree hi hL (hfinA r hr).2.2.1 (wm_aLv_low hi ht htw)

/-- The simulation of a quiet `with` of no arguments past its silent exits (its handler has no
fields): `wm_coreT`, with `chk`'s empty `chkArgs`. -/
theorem wm_core {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    (hall : AllLe p C (m + 2)) (hnf : m + 2 < Check.fuel)
    (hd : 3 * wd (.with_ l c hn caps [] body) < m + 2 + 2)
    (hbody : codeS1 body = true) (hse : synOK (.with_ l c hn caps [] body) = true)
    (hab : W4.argsIn (W4.sigOf p) body = true)
    (hv : Vis Γ mk (.with_ l c hn caps [] body))
    (hgi : GImm s Γ mk (hasGuard (.with_ l c hn caps [] body)) (bfree (.with_ l c hn caps [] body)) (Check.takesPayload (.with_ l c hn caps [] body)))
    (hasg : AsgOK Γ (.with_ l c hn caps [] body)) (hdisj : disj (asgs body) (borrowsOf body) = true)
    (hi : Inv p C s Γ cm mk)
    (tr : WithTr (m + 1) l c hn caps body s i s') (hfl : tr.h.fields = []) {gf : Nat}
    (hgh : GH p C s Γ mk (noGuard (.with_ l c hn caps [] body)) gf) (hgf : gf ≤ m - 3 * wd body) :
    ∃ o, W2.chk p C Γ (.with_ l c hn caps [] body) = some o ∧ Post p C s Γ cm mk o i s' ∧
      (noGuard (.with_ l c hn caps [] body) = true →
        ∀ r ∈ o.arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true) := by
  obtain ⟨sigs, ce, o, hf, hcs, hfc, hlen, ht, hp, ha⟩ :=
    wm_coreT hall hnf hd hbody hse hab hv hgi hasg hdisj hi tr hgh hgf
  refine ⟨o, ?_, hp, ha⟩
  rw [wm_chk_args (Γ0 := Γ) (aarr := []) hf hcs hfc hlen (aos := []) (by simp [hfl, W2.chkArgs]), ht]
  simp

end

end KW.Refine
