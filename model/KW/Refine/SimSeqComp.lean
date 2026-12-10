/-
Composing the outcomes of subterm checks for `;`, `bin`, `event`, `let` and `if`: quiet specs of
`withLater`, `expectTy` and `droppedValue`, the invariant after a subterm that completes, and the
`Post` of two subterms checked in sequence (`PostE.cat`) or of a subterm `chk` types `!` followed
by a frame-only run of the rest (`PostE.first`).
-/
module

public import KW.Refine.SimSeqBase
public import KW.Soundness.Static

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-! ## The S1b premises of a subterm -/

theorem GImm.sub {s : St} {Γ : W2.Ctx} {mk : List Bool} {hg bf tp hg' bf' tp' : Bool}
    (h : GImm s Γ mk hg bf tp) (hh : hg' = true → hg = true)
    (hb : bf = true → bf' = true) (htp : tp = false → tp' = false) : GImm s Γ mk hg' bf' tp' :=
  ⟨h.1, fun t =>
    let ⟨h1, h2⟩ := h.2.1 (t.imp_left (Or.imp hh id))
    ⟨hb h1, h2⟩,
   fun g => htp (h.2.2.1 g), fun t => h.2.2.2 (t.imp_left hh)⟩

theorem GImm.st {s s' : St} {Γ : W2.Ctx} {mk : List Bool} {hg bf tp : Bool}
    (h : GImm s Γ mk hg bf tp) (hgs : s'.ctx.guards = s.ctx.guards)
    (hcl : s'.ctx.clause = s.ctx.clause) : GImm s' Γ mk hg bf tp := by
  unfold GImm; rw [hgs, hcl]; exact h

/-- A later subterm's `GImm`: `chk` keeps the mask closure over code whose names are unmasked
(`chk_maskCl`), and over `bfree` code from an `ImmCtx` context, `ImmCtx`. -/
theorem GImm.next {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {hg bf tp hg' bf' tp' : Bool} {a : Expr} {o : W2.Out}
    (hi : Inv p C s Γ cm mk) (h : GImm s Γ mk hg bf tp) (hgs : s'.ctx.guards = s.ctx.guards)
    (hcl : s'.ctx.clause = s.ctx.clause) (hw : codeS1 a = true) (hv : Vis Γ mk a)
    (hc : W2.chk p C Γ a = some o)
    (hh : hg' = true → hg = true)
    (hb : bf = true → bfree a = true ∧ bf' = true) (htp : tp = false → tp' = false) :
    GImm s' o.ctx mk hg' bf' tp' := by
  refine ⟨(chk_maskCl hi.frag.frag a hw (CorrN.len hi.corr) hv h.1 hc).1, fun t => ?_, fun g => ?_,
    fun t => ?_⟩
  · rw [hgs, hcl] at t
    obtain ⟨h1, h2⟩ := h.2.1 (t.imp_left (Or.imp hh id))
    obtain ⟨ha, hb'⟩ := hb h1
    exact ⟨hb', (chk_imm hi.decl.inert hi.cert.borrows a hw ha h2 hi.corr.instIn hc).1⟩
  · rw [hgs] at g; exact htp (h.2.2.1 g)
  · rw [hgs] at t; exact (h.2.2.2 (t.imp_left hh)).gle (KW.Soundness.chk_gle a hc)

/-- A tail's context is a clause's (`SideNode .frame`): over `bfree` code it gives `GImm`. -/
theorem tail_gimm {s : St} {Γ : W2.Ctx} {mk : List Bool} {hg bf tp : Bool} (hbf : bf = true)
    (htp : bf = true → tp = false)
    (hm : ImmCtxP (SideNode .frame) Γ) (hns : NoSelfFin Γ) : GImm s Γ mk hg bf tp :=
  ⟨MaskCl.of_locFree fun y r hy m hm' => (by
      rcases hm _ hy with he | ⟨r', he, hr'⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
      · simp [W2.Entry.old] at he
      · cases he; rcases hr' _ hm' with h | h <;> cases h
      · cases he
      · cases he),
    fun _ => ⟨hbf, hm.mono fun n h => by rcases h with rfl | rfl <;> trivial⟩,
    fun _ => htp hbf, fun _ => hns⟩

/-- A wider block: more exempt. -/
theorem Ex.mono {E E' : List Nat} (h : ∀ g ∈ E, g ∈ E') {s : St} {f : Flow} {x : Nat}
    (hx : Ex E s f x) : Ex E' s f x := by
  match E, E', hx with
  | _ :: _, [], ⟨g, hg, _⟩ => exact absurd (h g hg) (List.not_mem_nil)
  | _ :: _, _ :: _, ⟨g, hg, hp⟩ => exact ⟨g, h g hg, hp⟩

theorem PostE.mono {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {E E' : List Nat} {o : W2.Out} {i : Check.Info} (h : ∀ g ∈ E, g ∈ E')
    (hp : PostE p C s Γ cm mk E o i s') : PostE p C s Γ cm mk E' o i s' :=
  { hp with ok := fun hn => let ⟨c, r⟩ := hp.ok hn
                            ⟨CorrN.X_mono (fun _ => Or.imp_left (Ex.mono h)) c, r⟩ }

/-- A strict `Post` is one for any block. -/
theorem PostE.toE {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {E : List Nat} {o : W2.Out} {i : Check.Info}
    (hp : Post p C s Γ cm mk o i s') : PostE p C s Γ cm mk E o i s' :=
  hp.mono fun _ h => absurd h List.not_mem_nil

/-! ## Helper specs -/

theorem seq_qs_withLater {α} {names : List String} {m : Check.M α} {s : St} {P : α → St → Prop}
    (hm : Fr m) (h : ∀ s1, SeqEq s s1 → QS m s1 fun a s2 => ∀ s3, SeqEq s2 s3 → P a s3) :
    QS (Check.withLater names m) s P := by
  unfold Check.withLater
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  refine qs_bind' hm (fun _ => by fr_tac)
    (qs_mono (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl)) fun a s1 hp _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact qs_pure (hp _ (seq_eq_ctx s1 _ rfl rfl rfl rfl rfl rfl rfl))

/-- `seq_qs_withLater`, also tracking weir's `block` (which `withLater` leaves alone). -/
theorem seq_qs_withLaterB {α} {names : List String} {m : Check.M α} {s : St} {P : α → St → Prop}
    (hm : Fr m) (h : ∀ s1, SeqEq s s1 → s1.ctx.block = s.ctx.block → QS m s1 fun a s2 =>
      ∀ s3, SeqEq s2 s3 → s3.ctx.block = s2.ctx.block → P a s3) :
    QS (Check.withLater names m) s P := by
  unfold Check.withLater
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  refine qs_bind' hm (fun _ => by fr_tac)
    (qs_mono (h _ (seq_eq_ctx s _ rfl rfl rfl rfl rfl rfl rfl) rfl) fun a s1 hp _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  exact qs_pure (hp _ (seq_eq_ctx s1 _ rfl rfl rfl rfl rfl rfl rfl) rfl)

/-- `chkExpr` restores weir's `block` (it starts one of its own, then restores the enclosing one). -/
theorem qs_chkExpr_block {n : Nat} {e : Expr} {s : St} (hn : 0 < n) :
    QS (Check.chkExpr n e) s fun _ s' => s'.ctx.block = s.ctx.block := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Check.chkExpr]
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  refine qs_bind' (fr_chkKind' _ _) (fun _ => by fr_tac)
    (qs_mono (qs_of (P := fun _ _ => True) trivial) fun i s2 _ _ _ => ?_)
  qs_bindc; apply qs_modifyCtx; intro _ _
  qs_bindc; apply qs_prog; intro _ _
  split
  · refine qs_bind' (by fr_tac) (fun _ => by fr_tac) (qs_noop (noop_pathDiesOwed _ _) fun _ _ => ?_)
    refine qs_bind' (fr_modifyFlow _) (fun _ => by fr_tac) (qs_modifyFlow fun _ _ => ?_)
    exact qs_pure rfl
  · exact qs_pure rfl

theorem seq_qs_droppedValue {t : CTy} {l : Nat} {s : St} (hm : s.mute = 0) :
    QS (Check.droppedValue t l) s fun _ s' => s' = s ∧ Check.mustDestroy s.prog t = false := by
  unfold Check.droppedValue
  qs_bindc; apply qs_prog; intro _ _
  dsimp only
  split
  · exact qs_errBlamed hm
  · split
    · exact qs_errBlamed hm
    · rename_i h
      exact qs_pure ⟨rfl, by simpa using h⟩

/-! ## W₂ types as weir sees them -/

theorem seq_same_of {t u : Ty} (ht : W2.tyW2 t = true) (hu : W2.tyW2 u = true)
    (h : (CTy.of u).same (CTy.of t) = true) : u = t := by
  cases t <;> cases u <;> simp_all [W2.tyW2, CTy.of, CTy.same]

/-- A quiet `expectTy (CTy.of u) (CTy.of t)` of W₂ types, `t` not `!`: they agree. -/
theorem seq_expect_of {t u : Ty} (ht : W4.tyW4 t = true) (hu : W2.tyW2 u = true)
    (h : CTy.of t = .never ∨ CTy.of t = .fresh ∨ (CTy.of u).hasErr = true ∨
      (CTy.of t).hasErr = true ∨ (CTy.of u).same (CTy.of t) = true) : u = t := by
  rcases h with h | h | h | h | h
  · cases t <;> simp [W4.tyW4, W2.tyW2, CTy.of] at ht h
  · cases t <;> simp [CTy.of] at h
  · rw [CTy.of_hasErr] at h; cases h
  · rw [CTy.of_hasErr] at h; cases h
  · exact unit_same4 ht (W4.tyW4_of_tyW2 hu) h

/-! ## Contexts `chk` passes through keep the shape -/

theorem seq_held_gle : ∀ {Γ Δ : W2.Ctx} (bs : List (String × Binding)) (mk : List Bool),
    Soundness.Ctx.GLe p Δ Γ → heldIds bs Δ mk = heldIds bs Γ mk := by
  intro Γ
  induction Γ with
  | nil =>
    intro Δ bs mk h
    cases Δ with
    | nil => rfl
    | cons _ _ => exact absurd h id
  | cons e Γ ih =>
    intro Δ bs mk h
    cases Δ with
    | nil => exact absurd h id
    | cons d Δ =>
      obtain ⟨y, b⟩ := e
      obtain ⟨z, a⟩ := d
      obtain ⟨_, hab, hr⟩ := h
      cases mk with
      | nil => cases bs <;> cases a <;> cases b <;> simp [heldIds]
      | cons m mk =>
        cases a <;> cases b <;> simp only [Soundness.Entry.GLe] at hab <;>
          first
          | (simp only [heldIds]; exact ih bs mk hr)
          | (cases bs with
            | nil => simp [heldIds]
            | cons hd bs =>
              obtain ⟨u, (id | ci)⟩ := hd <;> simp only [heldIds, ih bs mk hr])

/-! ## Facts that move along a run restoring the context shape -/

section
variable {p : Program} {C : W2.Cert}

theorem seq_nameLv_ctl {s s' : St} (hc : Ctl p s s') {n : String} {t : Int} :
    NameLv s' n t ↔ NameLv s n t := by
  unfold NameLv; rw [seq_ctl_binds hc, hc.clause]

theorem seq_escLv_ctl {s s' : St} (hc : Ctl p s s') {n : String} {O : List String} {t : Int}
    {fs : Check.Fact} : EscLv s' n O t fs ↔ EscLv s n O t fs := by
  unfold EscLv; rw [seq_ctl_binds hc]

theorem seq_aLv_ctl {s s' : St} (hc : Ctl p s s') {n : String} {O : List String} {t : Int} :
    ALv s' n O t ↔ ALv s n O t :=
  ALv.of_eq (seq_ctl_binds hc) hc.clause

theorem seq_ab_carry_of {s1 s2 : St} {t : Int} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (hab : AbExt p s1 s2) (hl : LocExt s1 s2)
    (hcl : s2.ctx.clause = s1.ctx.clause) (hfr : s2.ctx.frame = s1.ctx.frame)
    (hh : HdrEq s1.ctx s2.ctx)
    (h : ∃ F, s1.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s1 F t cm bs Γ mk)
    (hb : ∀ j < s1.ctx.locals.size, j ∉ locIds (binds s1.ctx) → j ∉ locIds (binds s2.ctx) := by
      first | exact fun _ _ h => h | simp_all) :
    ∃ F, s2.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s2 F t cm bs Γ mk := by
  obtain ⟨F, hF, hd, hcr⟩ := h
  obtain ⟨F', hF', k⟩ := hab t F hF
  obtain ⟨hd', h1, h2⟩ := k hd
  exact ⟨F', hF', hd', (hcr.abort_mono h1 h2).ext hl hcl hfr hb hh⟩

theorem seq_ab_carry {s1 s2 : St} {t : Int} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (hc : Ctl p s1 s2)
    (h : ∃ F, s1.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s1 F t cm bs Γ mk) :
    ∃ F, s2.aborted.lookup t = some F ∧ F.dead = false ∧ RecRel p s2 F t cm bs Γ mk :=
  seq_ab_carry_of hc.ab hc.locals hc.clause hc.frame hc.hdr h fun _ _ hj => by
    rw [seq_ctl_binds hc]; exact hj

/-- `Post.pend` of a later subterm, read back at the start of the whole check. -/
theorem seq_pend_back {s s' : St} {t : Int} (hw : WInv p s) (hc : Ctl p s s')
    (h : ∀ id ∈ s'.ctx.pending, t < lvlOf s' id → s'.flow.get id = true →
      Check.mustDestroy p (s'.ctx.locals.getD id default).ty = false) :
    ∀ id ∈ s.ctx.pending, t < lvlOf s id → s.flow.get id = true →
      Check.mustDestroy p (s.ctx.locals.getD id default).ty = false := by
  intro id hid hl ho
  have hsz := hw.pendSz id hid
  have := h id (by rw [hc.pending]; exact hid) (by rw [LocExt.lvl hc.locals hsz]; exact hl)
    (by rw [hc.pend id hid]; exact ho)
  rwa [LocExt.getD hc.locals hsz] at this

/-- `Post.afT` of a later subterm, read back at the start of the whole check. -/
theorem seq_af_back {s s' : St} {L : W2.Ctx} {mk : List Bool} {t : Int} (hw : WInv p s)
    (hc : Ctl p s s') (h : ∀ id ∈ mdOwnIds p (binds s'.ctx) L mk, lvlOf s' id ≤ t) :
    ∀ id ∈ mdOwnIds p (binds s.ctx) L mk, lvlOf s id ≤ t := by
  intro id hid
  have hsz := hw.bindSz id (mdOwnIds_locIds hid)
  have := h id (by rw [seq_ctl_binds hc]; exact hid)
  rwa [LocExt.lvl hc.locals hsz] at this

/-- A refinement of a context keeps a `.selfS` entry a `.selfS` of the same handler (`SelfGLe`). -/
theorem seq_selfS_find_gle {p : Program} : ∀ {Δ Γ : W2.Ctx} {x hn : String} {own : Option (List (String × Bool))},
    Soundness.Ctx.GLe p Δ Γ → W2.Ctx.find Γ x = some (.selfS hn own) →
    ∃ own', W2.Ctx.find Δ x = some (.selfS hn own')
  | [], [], _, _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, hn, own, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    by_cases hyx : (y == x) = true
    · simp only [W2.Ctx.find, hyx, ite_true, Option.some.injEq] at h ⊢
      subst h
      cases a with
      | selfS g oa => obtain ⟨rfl, -, -⟩ := hab; exact ⟨oa, rfl⟩
      | _ => exact absurd hab id
    · simp only [W2.Ctx.find, hyx, Bool.false_eq_true, ite_false] at h ⊢
      exact seq_selfS_find_gle hr h
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => absurd h id

/-- The invariant after a subterm that completes, in the context `chk` leaves. -/
theorem seq_inv_post {s s1 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o : W2.Out}
    {i : Check.Info} (hi : Inv p C s Γ cm mk) (hp : Post p C s Γ cm mk o i s1) (hn : o.ty ≠ .never)
    (hg : Soundness.Ctx.GLe p o.ctx Γ) (hf : FrLive s → FrLive s1) : Inv p C s1 o.ctx cm mk := by
  have hc := hp.ctl
  have hb := seq_ctl_binds hc
  obtain ⟨hcorr, hlive, -, -⟩ := hp.ok hn
  refine { prog := hp.winv.prog, mute := hp.winv.mute, winv := hp.winv, frag := hi.frag, decl := hi.decl,
           cont := hi.cont,
           kinds := hi.kinds, effs := hi.effs, corr := by rw [hb]; exact hcorr.seqNil,
           live := hlive, lvl := by rw [hc.level]; exact hi.lvl, noself := by rw [hb]; exact hi.noself,
           nodup := by rw [hb]; exact hi.nodup, pendK := ?_, self := ?_,
           selfF := fun cl hcl => by
             rw [hc.clause] at hcl
             obtain ⟨h1, h2⟩ := hi.selfF cl hcl
             refine ⟨hc.hdr.1.trans h1, fun hf => ?_⟩
             obtain ⟨hn, own, he⟩ := h2 hf
             obtain ⟨own', he'⟩ := seq_selfS_find_gle hg he
             exact ⟨hn, own', he'⟩,
           clFr := clFr_mono hi.clFr hc.clause hc.frame fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
           known := by rw [hc.keeps.known]; exact hi.known,
           selfOut := hi.selfOut.of_ctx hc.clause hc.withs, guardLv := ?_, capLow := ?_,
           capLv := ?_, escLow := ?_, escLv := ?_, outLow := ?_, hnames := hi.hnames,
           answers := by rw [hc.keeps.known]; exact hi.answers, cert := by rw [hc.keeps.known]; exact hi.cert, syn := hi.syn, ops := hi.ops,
           capsU := fun x sg hf => hi.capsU x sg (capSig_gle hg hf),
           withLow := hi.withLow.of_eq hb hc.withs fun id hid =>
             LocExt.lvl hc.locals (hi.winv.bindSz id hid),
           noHeld := fun h0 => (hi.noHeld (by rw [← hc.guards]; exact h0)).gle hg,
           frLive := FrLive.clause hc.clause hf hi.frLive }
  · intro id hid
    rw [hc.pending] at hid
    obtain ⟨l, hl, hk⟩ := hi.pendK id hid
    exact ⟨l, hc.locals.same id l hl, hk⟩
  · intro cl hcl hk
    rw [hc.clause] at hcl
    exact selfTgt_gle hg (hi.self cl hcl hk)
  · intro g hgd id hid hbd
    rw [hc.guards] at hgd; rw [hb] at hbd
    rw [LocExt.lvl hc.locals (hi.winv.bindSz id hbd)]
    exact hi.guardLv g hgd id hid hbd
  · intro c t hnl hw id hid
    rw [hb] at hid; rw [hc.withs] at hw
    rw [LocExt.lvl hc.locals (hi.winv.bindSz id hid)]
    exact hi.capLow c t ((seq_nameLv_ctl hc).1 hnl) hw id hid
  · intro c t hnl hw
    rw [hc.level]; rw [hc.withs] at hw
    exact hi.capLv c t ((seq_nameLv_ctl hc).1 hnl) hw
  · intro c O t fs hnl hw id hid
    rw [hb] at hid; rw [hc.withs] at hw
    rw [LocExt.lvl hc.locals (hi.winv.bindSz id hid)]
    exact hi.escLow c O t fs ((seq_escLv_ctl hc).1 hnl) hw id hid
  · intro c O t fs hnl hw
    rw [hc.level]; rw [hc.withs] at hw
    exact hi.escLv c O t fs ((seq_escLv_ctl hc).1 hnl) hw
  · refine ⟨by rw [hc.level]; exact hi.outLow.1, fun id hid => ?_⟩
    rw [hb] at hid
    rw [LocExt.lvl hc.locals (hi.winv.bindSz id hid)]
    exact hi.outLow.2 id hid

/-! ## Two subterms in sequence -/

/-- Both subterms simulated: the second from where the first left (`Inv` there). -/
theorem PostE.cat {s s1 s2 s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {oa ob o : W2.Out} {ia ib i : Check.Info} (hi : Inv p C s Γ cm mk)
    (h1 : Post p C s Γ cm mk oa ia s1) (he : SeqEq s1 s2) (h2 : PostE p C s2 oa.ctx cm mk E ob ib s3)
    (hg : Soundness.Ctx.GLe p oa.ctx Γ)
    (hctx : o.ctx = ob.ctx) (harr : o.arr = oa.arr ++ ob.arr)
    (hty : o.ty ≠ .never → ob.ty ≠ .never ∧ i.ty = CTy.of o.ty ∧
      (W4.tyW4 o.ty = true ∧ ∀ n ∈ o.os, ValNode n) ∧
      PhiVal s3 (nuOf (binds s.ctx) o.ctx) i.origins o.ty o.os)
    (hea : EffLe ia.eff i.eff) (heb : EffLe ib.eff i.eff) :
    PostE p C s Γ cm mk E o i s3 := by
  have hc1 : Ctl p s s2 := h1.ctl.trans he.ctl
  have hb := seq_ctl_binds hc1
  have hnl := fun {n : String} {t : Int} => seq_nameLv_ctl (n := n) (t := t) hc1
  have hal := fun {n : String} {O : List String} {t : Int} => seq_aLv_ctl (n := n) (O := O) (t := t) hc1
  refine { ctl := hc1.trans h2.ctl, winv := h2.winv, ok := fun hn => ?_, eff := fun r hr => ?_,
           ab := fun r hr t ht hw hgl => ?_, pend := fun r hr t ht => ?_,
           crossOk := fun r hr t ht => ?_, selfOk := fun r hr hs => ?_,
           cause := fun r hr ci hci sg hsg => ?_, escEff := fun r hr t fs ht => ?_,
           afT := fun r hr hns t ht => ?_, abX := fun r hr t ht hw => ?_ }
  · obtain ⟨hbn, hi1, hi2, hi3⟩ := hty hn
    obtain ⟨c1, c2, -, -⟩ := h2.ok hbn
    rw [hctx, ← hb] at hi3 ⊢; exact ⟨c1, c2, hi1, hi2, hi3⟩
  all_goals try (rw [harr] at hr; rcases List.mem_append.mp hr with hr | hr)
  · obtain ⟨t, h3, h4⟩ := h1.eff r hr; exact ⟨t, h3, hea.level h4⟩
  · obtain ⟨t, h3, h4⟩ := h2.eff r hr; exact ⟨t, hnl.1 h3, heb.level h4⟩
  · exact seq_ab_carry (he.ctl.trans h2.ctl) (h1.ab r hr t ht hw hgl)
  · rw [← hb]; exact h2.ab r hr t (hal.2 ht) (by rw [hc1.withs]; exact hw) (hgl.of hc1.guards)
  · exact h1.pend r hr t ht
  · exact seq_pend_back hi.winv hc1 (h2.pend r hr t (hal.2 ht))
  · exact h1.crossOk r hr t ht
  · exact (h2.crossOk r hr t (hal.2 ht)).back_ctl hc1 hg
  · exact h1.selfOk r hr hs
  · rw [← hc1.clause]; exact h2.selfOk r hr hs
  · exact (h1.cause r hr ci hci sg hsg).mono (hea _)
  · exact (h2.cause r hr ci (by rw [hb]; exact hci) sg
      (capSig_gle_rev hg hsg)).mono (heb _)
  · obtain ⟨h3, h4⟩ := h1.escEff r hr t fs ht
    exact ⟨hea.level h3, fun c hc => hea t c (h4 c hc)⟩
  · obtain ⟨h3, h4⟩ := h2.escEff r hr t fs ((seq_escLv_ctl hc1).2 ht)
    exact ⟨heb.level h3, fun c hc => heb t c (h4 c hc)⟩
  · exact h1.afT r hr hns t ht
  · exact seq_af_back hi.winv hc1 (h2.afT r hr hns t (hal.2 ht))
  · exact (h1.abX r hr t ht hw).ctl (he.ctl.trans h2.ctl)
  · exact (h2.abX r hr t (hal.2 ht) (by rw [hc1.withs]; exact hw)).back_ctl hc1 hg

/-- The first subterm typed `!`; the rest checked by a frame-only run. -/
theorem PostE.first {s s1 s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool}
    {oa o : W2.Out} {ia i : Check.Info}
    (h1 : Post p C s Γ cm mk oa ia s1) (hc : Ctl p s1 s3) (hw : WInv p s3)
    (hon : o.ty = .never) (harr : o.arr = oa.arr)
    (hea : EffLe ia.eff i.eff) :
    Post p C s Γ cm mk o i s3 := by
  refine { ctl := h1.ctl.trans hc, winv := hw, ok := fun hn => absurd hon hn,
           eff := fun r hr => ?_, ab := fun r hr t ht hw hgl => ?_, pend := fun r hr => ?_,
           crossOk := fun r hr => ?_, selfOk := fun r hr => ?_, cause := fun r hr => ?_,
           escEff := fun r hr => ?_, afT := fun r hr => ?_,
           abX := fun r hr t ht hw => ?_ }
  all_goals try rw [harr] at hr
  · obtain ⟨t, h3, h4⟩ := h1.eff r hr; exact ⟨t, h3, hea.level h4⟩
  · exact seq_ab_carry hc (h1.ab r hr t ht hw hgl)
  · exact h1.pend r hr
  · exact h1.crossOk r hr
  · exact h1.selfOk r hr
  · intro ci hci sg hsg
    exact (h1.cause r hr ci hci sg hsg).mono (hea _)
  · intro t fs ht
    obtain ⟨h3, h4⟩ := h1.escEff r hr t fs ht
    exact ⟨hea.level h3, fun c hc => hea t c (h4 c hc)⟩
  · exact h1.afT r hr
  · exact (h1.abX r hr t ht hw).ctl hc

/-- A `Post` for an outcome with the same context and abort points and a value read off it. -/
theorem PostE.retype {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {o o' : W2.Out}
    {i i' : Check.Info} (hp : Post p C s Γ cm mk o i s') (hctx : o'.ctx = o.ctx) (harr : o'.arr = o.arr)
    (hty : o'.ty ≠ .never → o.ty ≠ .never ∧ i'.ty = CTy.of o'.ty ∧
      (W4.tyW4 o'.ty = true ∧ ∀ n ∈ o'.os, ValNode n) ∧
      PhiVal s' (nuOf (binds s.ctx) o'.ctx) i'.origins o'.ty o'.os)
    (he : EffLe i.eff i'.eff) :
    Post p C s Γ cm mk o' i' s' := by
  refine { ctl := hp.ctl, winv := hp.winv, ok := fun hn => ?_, eff := fun r hr => ?_,
           ab := fun r hr => ?_, pend := fun r hr => ?_, crossOk := fun r hr => ?_,
           selfOk := fun r hr => ?_, cause := fun r hr => ?_, escEff := fun r hr => ?_,
           afT := fun r hr => ?_, abX := fun r hr => ?_ }
  all_goals try rw [harr] at hr
  · obtain ⟨h1, h2, h3, h4⟩ := hty hn
    obtain ⟨c1, c2, -, -⟩ := hp.ok h1
    rw [hctx] at h4 ⊢; exact ⟨c1, c2, h2, h3, h4⟩
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr; exact ⟨t, h1, he.level h2⟩
  · exact hp.ab r hr
  · exact hp.pend r hr
  · exact hp.crossOk r hr
  · exact hp.selfOk r hr
  · intro ci hci sg hsg
    exact (hp.cause r hr ci hci sg hsg).mono (he _)
  · intro t fs ht
    obtain ⟨h3, h4⟩ := hp.escEff r hr t fs ht
    exact ⟨he.level h3, fun c hc => he t c (h4 c hc)⟩
  · exact hp.afT r hr
  · exact hp.abX r hr

/-- SimAt's last conjunct: abort points to targets outside this unit's `with`s owe nothing. -/
def SeqArrOk (p : Program) (s : St) (arr : List W2.Arr) : Prop :=
  ∀ r ∈ arr, ∀ t, ALv s r.cap r.ops t → t ∉ s.ctx.withs → r.ctx.abortFree p = true

theorem seq_arrOk_cat {s s2 : St} {a b : List W2.Arr} (ha : SeqArrOk p s a) (hc : Ctl p s s2)
    (hb : SeqArrOk p s2 b) : SeqArrOk p s (a ++ b) := by
  intro r hr t ht hw
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r hr t ht hw
  · exact hb r hr t ((seq_aLv_ctl hc).2 ht) (by rw [hc.withs]; exact hw)

theorem seq_arrOk_pre {s s1 : St} {a : List W2.Arr} (hc : Ctl p s s1) (h : SeqArrOk p s1 a) :
    SeqArrOk p s a := fun r hr t ht hw =>
  h r hr t ((seq_aLv_ctl hc).2 ht) (by rw [hc.withs]; exact hw)

/-! ## The side conditions in the context a subterm leaves -/

theorem seq_scope_gle : ∀ {Δ Γ : W2.Ctx}, Soundness.Ctx.GLe p Δ Γ → W2.ctxScope Δ = W2.ctxScope Γ
  | [], [], _ => rfl
  | (y, a) :: Δ, (z, b) :: Γ, ⟨hyz, hab, hr⟩ => by
    subst hyz
    have ih := seq_scope_gle hr
    simp only [W2.ctxScope, List.map_cons] at ih ⊢
    rw [ih]
    cases a <;> cases b <;> simp only [Soundness.Entry.GLe] at hab <;> simp_all
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem seq_maskOf_gle : ∀ {Δ Γ : W2.Ctx} (mk : List Bool) (x : String), Soundness.Ctx.GLe p Δ Γ →
    maskOf Δ mk x = maskOf Γ mk x
  | [], [], _, _, _ => rfl
  | (y, a) :: Δ, (z, b) :: Γ, mk, x, ⟨hyz, _, hr⟩ => by
    subst hyz
    cases mk with
    | nil => rfl
    | cons m mk => simp only [maskOf]; rw [seq_maskOf_gle mk x hr]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => absurd h id

theorem seq_held_find_gle : ∀ {Δ Γ : W2.Ctx} {x : String} {t : Ty}, Soundness.Ctx.GLe p Δ Γ →
    W2.Ctx.find Δ x = some (.held t) → W2.Ctx.find Γ x = some (.held t)
  | [], [], _, _, _, h => h
  | (y, a) :: Δ, (z, b) :: Γ, x, t, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h
      cases b <;> simp only [Soundness.Entry.GLe] at hab
      simp_all
    · simp_all [seq_held_find_gle hr h]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem seq_vis_gle {Δ Γ : W2.Ctx} {mk : List Bool} {e e' : Expr} (hg : Soundness.Ctx.GLe p Δ Γ)
    (hv : Vis Γ mk e) (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e)
    (hn : ∀ x ∈ Check.nonDerefNames e', x ∈ Check.nonDerefNames e := by nd_sub) : Vis Δ mk e' :=
  vis_gle hg (fun x => seq_maskOf_gle mk x hg) (fun _ _ h => seq_held_find_gle hg h) hv hs hn

end

end KW.Refine
