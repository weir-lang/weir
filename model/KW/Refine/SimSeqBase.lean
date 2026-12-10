/-
Shared steps of the `seq` slice (literals, `structLit`, `let`, `;`, `if`, `bin`, `event`, and the
`chkExpr`/`chkBlock`/`chkChain` wrappers): states that differ only by bookkeeping no relation
reads (`SeqEq`), and quiet specs of the helpers these cases call.
-/
module

public import KW.Refine.SimSeqLv

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `s'` differs from `s` only by context fields no relation reads (`later`, `block`, …). -/
structure SeqEq (s s' : St) : Prop where
  keeps : Keeps s s'
  locals : s'.ctx.locals = s.ctx.locals
  scopes : s'.ctx.scopes = s.ctx.scopes
  level : s'.ctx.level = s.ctx.level
  withs : s'.ctx.withs = s.ctx.withs
  guards : s'.ctx.guards = s.ctx.guards
  pending : s'.ctx.pending = s.ctx.pending
  clause : s'.ctx.clause = s.ctx.clause
  flow : s'.flow = s.flow
  aborted : s'.aborted = s.aborted
  frame : s'.ctx.frame = s.ctx.frame
  resumeTy : s'.ctx.resumeTy = s.ctx.resumeTy
  ownWrites : s'.ctx.ownWrites = s.ctx.ownWrites
  mutFree : ∀ p, MutFree p s.ctx → MutFree p s'.ctx
  /-- The unit's `self`, Δ_inst and loan-generation nodes (`FrameNode`, decision 2482). -/
  selfDeps : s'.ctx.selfDeps = s.ctx.selfDeps
  instStates : s'.ctx.instStates = s.ctx.instStates
  loanGens : s'.ctx.loanGens = s.ctx.loanGens
  keepBlock : s'.ctx.keepBlock = s.ctx.keepBlock
  loans : s'.ctx.loans = s.ctx.loans
  variants : s'.ctx.variants = s.ctx.variants
  selfState : s'.ctx.selfState = s.ctx.selfState
  /-- The unit's answer node (`FrameNode`, decision 3662). -/
  answer : s'.ctx.answer = s.ctx.answer
  /-- The unit header (slice B: `HdrEq`). -/
  hdr : HdrEq s.ctx s'.ctx

theorem SeqEq.refl (s : St) : SeqEq s s :=
  ⟨Keeps.refl s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => id, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, HdrEq.refl _⟩

/-- A step that only rewrites context fields no relation reads. -/
theorem seq_eq_ctx (s : St) (c : Check.Ctx) (h1 : c.locals = s.ctx.locals)
    (h2 : c.scopes = s.ctx.scopes) (h3 : c.level = s.ctx.level) (h4 : c.withs = s.ctx.withs)
    (h5 : c.guards = s.ctx.guards) (h6 : c.pending = s.ctx.pending) (h7 : c.clause = s.ctx.clause)
    (h8 : c.frame = s.ctx.frame := by rfl) (h9 : c.resumeTy = s.ctx.resumeTy := by rfl)
    (h10 : c.ownWrites = s.ctx.ownWrites := by rfl)
    (h11 : ∀ p, MutFree p s.ctx → MutFree p c := by exact fun _ h => MutFree.of_ctx h)
    (h12 : c.selfDeps = s.ctx.selfDeps := by rfl) (h13 : c.instStates = s.ctx.instStates := by rfl)
    (h14 : c.loanGens = s.ctx.loanGens := by rfl) (h15 : c.keepBlock = s.ctx.keepBlock := by rfl)
    (h16 : c.loans = s.ctx.loans := by rfl) (h17 : c.variants = s.ctx.variants := by rfl)
    (h18 : c.selfState = s.ctx.selfState := by rfl) (h19 : c.answer = s.ctx.answer := by rfl)
    (h20 : HdrEq s.ctx c := by exact ⟨rfl, rfl, rfl, rfl⟩) :
    SeqEq s { s with ctx := c } :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, h8, h9, h10, h11,
   h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem SeqEq.binds {s s' : St} (h : SeqEq s s') : KW.Refine.binds s'.ctx = KW.Refine.binds s.ctx := by
  unfold KW.Refine.binds; rw [h.scopes]

theorem SeqEq.lvlOf {s s' : St} (h : SeqEq s s') (id : Nat) : lvlOf s' id = lvlOf s id := by
  unfold KW.Refine.lvlOf; rw [h.locals]

theorem SeqEq.guarded {s s' : St} (h : SeqEq s s') (id : Nat) : Guarded s' id ↔ Guarded s id := by
  unfold Guarded; rw [h.guards]

theorem SeqEq.ctl {p : Program} {s s' : St} (h : SeqEq s s') : Ctl p s s' :=
  ⟨h.keeps, h.scopes, h.level, h.withs, h.guards, h.pending, h.clause,
   ⟨by rw [h.locals]; exact Nat.le_refl _, fun _ _ hl => by rw [h.locals]; exact hl⟩,
   fun _ _ => by rw [h.flow], AbExt.of_eq h.aborted, h.frame, h.resumeTy,
   fun _ _ _ _ _ ho => OrigOn.of_eq (by rw [h.flow]; exact ho) h.aborted, h.hdr⟩

theorem SeqEq.stk {s s' : St} (h : SeqEq s s') : StaleK s s' :=
  fun _ _ _ _ hs => StaleAll.of_eq h.flow h.aborted hs

theorem SeqEq.winv {p : Program} {s s' : St} (hw : WInv p s) (h : SeqEq s s') : WInv p s' := by
  have hb := h.binds
  refine { prog := by rw [h.keeps.prog]; exact hw.prog, mute := by rw [h.keeps.mute]; exact hw.mute,
           abKeys := ?_, withsLt := ?_, pendLe := ?_, pendSz := ?_, pendFresh := ?_,
           pendNG := ?_, abPend := ?_, guardIds := ?_, flowSz := ?_, bindSz := ?_, bindLe := ?_,
           guardLe := ?_, abSz := ?_, outer := ?_, capsLe := ?_, frame := ?_,
           selfIds := by rw [h.hdr.2.1, h.locals, hb, h.pending, h.frame]; exact hw.selfIds, ownW := ?_,
           mutFree := h.mutFree p hw.mutFree, kb := by rw [h.keepBlock]; exact hw.kb,
           loanK := by rw [h.loans, h.locals]; exact hw.loanK,
           varK := by rw [h.variants, h.locals]; exact hw.varK,
           genU := by rw [hb, h.locals, h.flow, h.aborted]; exact hw.genU,
           stack := hw.stack.lex h.guards h.scopes h.withs h.pending (by rw [h.level]; exact Int.le_refl _)
             ⟨by rw [h.locals]; exact Nat.le_refl _, fun _ _ hl => by rw [h.locals]; exact hl⟩ h.frame
             h.clause }
  · rw [h.aborted, h.withs]; exact hw.abKeys
  · rw [h.withs, h.level]; exact hw.withsLt
  · intro id hid; rw [h.lvlOf, h.level]; rw [h.pending] at hid; exact hw.pendLe id hid
  · rw [h.pending, h.locals]; exact hw.pendSz
  · rw [h.pending, hb]; exact hw.pendFresh
  · intro id hid; rw [h.guarded]; rw [h.pending] at hid; exact hw.pendNG id hid
  · intro u F hF id hid hl; rw [h.aborted] at hF; rw [h.pending] at hid; rw [h.lvlOf] at hl
    rw [h.flow]; exact hw.abPend u F hF id hid hl
  · rw [h.guards, h.locals]; exact hw.guardIds
  · rw [h.flow, h.locals]; exact hw.flowSz
  · rw [hb, h.locals]; exact hw.bindSz
  · intro id hid; rw [h.lvlOf, h.level]; rw [hb] at hid; exact hw.bindLe id hid
  · rw [h.guards, h.level]; exact hw.guardLe
  · rw [h.aborted, h.locals]; exact hw.abSz
  · rw [h.level]; exact hw.outer
  · unfold CapsLe; rw [hb, h.level]; exact hw.capsLe
  · intro f hf
    rw [h.frame] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by rw [h.locals]; exact h1, by rw [hb]; exact h2, by rw [h.pending]; exact h3,
      h4.of_ctx (by rw [h.locals]; exact Nat.le_refl _) (fun _ _ => by rw [h.locals]) h.selfDeps h.instStates
        h.loanGens (fun t ht => .inl ?_) h.selfState h.answer⟩
    rw [h.withs] at ht; exact ht
  · rw [h.ownWrites]; exact hw.ownW

/-- A wider exemption on the bound locals (the only ones the relation's borrow entries read). -/
theorem CorrN.X_mono_on {p : Program} {s : St} {f : Flow} {G X X' : Nat → Prop}
    {ν : Nat → Option Nat} {cm : Int} {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (hx : ∀ i ∈ locIds bs, X i → X' i) (h : CorrN p s f G X ν cm bs Γ mk) :
    CorrN p s f G X' ν cm bs Γ mk := by
  induction h with
  | nil => exact .nil _
  | loc h1 h2 h3 h4 h5 _ ih =>
    exact .loc h1 h2 h3 h4 h5 (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))
  | masked h1 h2 _ ih => exact .masked h1 h2 (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))
  | held h1 h2 h3 _ ih => exact .held h1 h2 h3 (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))
  | cap h1 h2 h3 _ ih => exact .cap h1 h2 h3 (ih hx)
  | inst h1 h2 h3 h4 h5 h6 _ ih => exact .inst h1 h2 h3 h4 h5 h6 (ih hx)
  | self h1 h2 _ ih => exact .self h1 h2 (ih hx)
  | selfS h1 h2 h3 _ ih => exact .selfS h1 h2 h3 (ih hx)
  | @ref _ x id r b bs' Γ' mk' h1 h2 h3 h4 _ ih =>
    exact .ref h1 h2 h3 ⟨h4.1, h4.2.1, h4.2.2.1, fun hb hs => hx id List.mem_cons_self (h4.2.2.2.1 hb hs), h4.2.2.2.2⟩
      (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))

/-- A dead holder depends on the state only through its locals and which of them are unbound. -/
theorem DeadH.seqLocals {p : Program} {s s' : St} {f : Flow} {id : Nat}
    (hl : s'.ctx.locals = s.ctx.locals) (h : DeadH p s f id)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadH p s' f id :=
  h.of_locals (fun _ hj => by rw [hl]; exact ⟨hj, rfl⟩) hb

/-- A dead holder stays dead as locals get added. -/
theorem DeadH.locExt {p : Program} {s s' : St} {f : Flow} {id : Nat} (he : LocExt s s')
    (h : DeadH p s f id)
    (hb : ∀ j < s.ctx.locals.size, j ∉ locIds (binds s.ctx) → j ∉ locIds (binds s'.ctx) := by
      first | exact fun _ _ h => h | simp_all) : DeadH p s' f id :=
  h.of_locals (fun _ hj => ⟨Nat.lt_of_lt_of_le hj he.size, he.getD hj⟩) hb

/-- `Corr` is `CorrX` with any block exemption. -/
theorem Corr.seqX {p : Program} {s : St} {f : Flow} {G X : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : Corr p s f G cm bs Γ mk) : CorrX p s f G X cm bs Γ mk :=
  CorrN.X_mono (fun _ hd => Or.inr hd) h

/-- `CorrX` with no block exemption is `Corr`. -/
theorem CorrX.seqNil {p : Program} {s s' : St} {f f' : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool}
    (h : CorrX p s f G (Ex [] s' f') cm bs Γ mk) : Corr p s f G cm bs Γ mk :=
  CorrN.X_mono (fun _ hx => hx.resolve_left fun h => h.elim) h

theorem SeqEq.corr {p : Program} {s s' : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} (h : SeqEq s s')
    (hc : Corr p s f G cm bs Γ mk) : Corr p s' f G cm bs Γ mk :=
  CorrN.X_mono (fun _ hd => DeadH.seqLocals h.locals hd fun _ _ hj => by rw [h.binds]; exact hj)
    (corr_ctx h.locals h.clause h.frame hc h.hdr)

/-- `Corr` of the current flow and guards moves along a `SeqEq` step. -/
theorem SeqEq.corrS {p : Program} {s s' : St} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} (h : SeqEq s s')
    (hc : Corr p s s.flow (Guarded s) cm bs Γ mk) : Corr p s' s'.flow (Guarded s') cm bs Γ mk := by
  rw [h.flow]; exact corr_G (fun id hg => (h.guarded id).1 hg) (h.corr hc)

/-- A weir origin path through bound locals depends on the state only through its bindings. -/
theorem BPath.of_binds {s s' : St} {f : Flow} {a b : Nat} (hb : binds s'.ctx = binds s.ctx)
    (h : BPath s f a b) : BPath s' f a b := by
  induction h with
  | refl g => exact .refl g
  | step h1 h2 _ ih => exact .step h1 (by rw [hb]; exact h2) ih

/-- The block exemption moves along a `SeqEq` step. -/
theorem SeqEq.ex {s s' : St} (h : SeqEq s s') {E : List Nat} {f : Flow} {x : Nat}
    (hx : Ex E s f x) : Ex E s' f x := by
  match E, hx with
  | _ :: _, ⟨g, hg, hp⟩ => exact ⟨g, hg, hp.of_binds h.binds⟩

/-- `CorrX` of the current flow, guards and block exemption moves along a `SeqEq` step. -/
theorem SeqEq.corrX {p : Program} {s s' : St} {cm : Int} {bs : List (String × Binding)}
    {Γ : W2.Ctx} {mk : List Bool} {E : List Nat} (h : SeqEq s s')
    (hc : CorrX p s s.flow (Guarded s) (Ex E s s.flow) cm bs Γ mk) :
    CorrX p s' s'.flow (Guarded s') (Ex E s' s'.flow) cm bs Γ mk := by
  rw [h.flow]
  exact CorrN.X_mono (fun _ hx => hx.imp h.ex fun hd =>
      DeadH.seqLocals h.locals hd fun _ _ hj => by rw [h.binds]; exact hj)
    (corr_G (fun id hg => (h.guarded id).1 hg) (corr_ctx h.locals h.clause h.frame hc h.hdr))

theorem SeqEq.nameLv {s s' : St} (h : SeqEq s s') {n : String} {t : Int} :
    NameLv s' n t ↔ NameLv s n t := by
  unfold NameLv; rw [h.binds, h.clause]

theorem SeqEq.escLv {s s' : St} (h : SeqEq s s') {n : String} {O : List String} {t : Int}
    {fs : Check.Fact} : EscLv s' n O t fs ↔ EscLv s n O t fs := by
  unfold EscLv; rw [h.binds]

theorem SeqEq.aLv {s s' : St} (h : SeqEq s s') {n : String} {O : List String} {t : Int} :
    ALv s' n O t ↔ ALv s n O t :=
  ALv.of_eq h.binds h.clause

theorem SeqEq.inv {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} (hi : Inv p C s Γ cm mk) (h : SeqEq s s') : Inv p C s' Γ cm mk := by
  have hb := h.binds
  refine { prog := by rw [h.keeps.prog]; exact hi.prog, mute := by rw [h.keeps.mute]; exact hi.mute,
           winv := h.winv hi.winv, frag := hi.frag, decl := hi.decl, cont := hi.cont,
           cert := by rw [h.keeps.known]; exact hi.cert,
           kinds := hi.kinds, capsU := hi.capsU,
           effs := hi.effs, hnames := hi.hnames, corr := ?_, live := ?_,
           lvl := ?_, noself := ?_, nodup := ?_,
           pendK := ?_, self := ?_, selfF := by rw [h.clause, h.hdr.1]; exact hi.selfF, known := ?_, selfOut := ?_, guardLv := ?_, capLow := ?_,
           capLv := ?_, escLow := ?_, escLv := ?_, outLow := ?_, answers := ?_, syn := hi.syn, ops := hi.ops,
           clFr := clFr_mono hi.clFr h.clause h.frame fun _ _ id hid => .inl (by rw [hb] at hid; exact hid),
           withLow := hi.withLow.of_eq hb h.withs fun id _ => h.lvlOf id,
           noHeld := fun h0 => hi.noHeld (by rw [← h.guards]; exact h0),
           frLive := FrLive.clause h.clause (FrLive.of_eq h.frame (fun _ _ => by rw [h.flow]) h.aborted)
             hi.frLive }
  · rw [hb]; exact h.corrS hi.corr
  · rw [h.flow]; exact hi.live
  · rw [h.level]; exact hi.lvl
  · rw [hb]; exact hi.noself
  · rw [hb]; exact hi.nodup
  · rw [h.pending, h.locals]; exact hi.pendK
  · rw [h.clause]; exact hi.self
  · rw [h.keeps.known]; exact hi.known
  · exact hi.selfOut.of_ctx h.clause h.withs
  · intro g hg id hid hb'; rw [h.lvlOf]; rw [h.guards] at hg; rw [hb] at hb'
    exact hi.guardLv g hg id hid hb'
  · intro c t hn hw id hid; rw [h.lvlOf]; rw [hb] at hid; rw [h.withs] at hw
    exact hi.capLow c t (h.nameLv.1 hn) hw id hid
  · intro c t hn hw; rw [h.level]; rw [h.withs] at hw; exact hi.capLv c t (h.nameLv.1 hn) hw
  · intro c O t fs hn hw id hid; rw [h.lvlOf]; rw [hb] at hid; rw [h.withs] at hw
    exact hi.escLow c O t fs (h.escLv.1 hn) hw id hid
  · intro c O t fs hn hw; rw [h.level]; rw [h.withs] at hw; exact hi.escLv c O t fs (h.escLv.1 hn) hw
  · refine ⟨by rw [h.level]; exact hi.outLow.1, fun id hid => ?_⟩
    rw [h.lvlOf]; rw [hb] at hid; exact hi.outLow.2 id hid
  · rw [h.keeps.known]; exact hi.answers

theorem SeqEq.glob {p : Program} {C : W2.Cert} {s s' : St} (hg : Glob p C s) (h : SeqEq s s') :
    Glob p C s' :=
  { hg with known := by rw [h.keeps.known]; exact hg.known
            answers := by rw [h.keeps.known]; exact hg.answers
            cert := by rw [h.keeps.known]; exact hg.cert }

theorem SeqEq.capScope {p : Program} {s s' : St} {sc : W2.Scope} (hc : CapScope p s sc)
    (h : SeqEq s s') : CapScope p s' sc := by
  unfold CapScope; rw [h.binds]; exact hc

/-- A `Post` from a state reached by a `SeqEq` step holds from the state before it. -/
theorem PostE.pre {p : Program} {s s1 s2 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {o : W2.Out} {i : Check.Info} (h : SeqEq s s1) (hp : PostE p C s1 Γ cm mk E o i s2) :
    PostE p C s Γ cm mk E o i s2 := by
  have hb := h.binds
  refine { ctl := h.ctl.trans hp.ctl, winv := hp.winv, ok := fun hn => ?_, eff := fun r hr => ?_,
           ab := fun r hr t ht hw hgl => ?_, pend := fun r hr t ht id hid hl ho => ?_,
           crossOk := fun r hr t ht => (hp.crossOk r hr t (h.aLv.2 ht)).back_ctl
             h.ctl (KW.Soundness.Ctx.GLe.refl _),
           selfOk := fun r hr hs => ?_,
           cause := fun r hr ci hci sg hsg => by rw [← hb] at hci; exact hp.cause r hr ci hci sg hsg,
           escEff := fun r hr t fs ht => hp.escEff r hr t fs (h.escLv.2 ht),
           afT := fun r hr hns t ht id hid => ?_,
           abX := fun r hr t ht hw => (hp.abX r hr t (h.aLv.2 ht) (by rw [h.withs]; exact hw)).back_ctl
             h.ctl (KW.Soundness.Ctx.GLe.refl _) }
  · rw [← hb]; exact hp.ok hn
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr; exact ⟨t, h.nameLv.1 h1, h2⟩
  · rw [← hb]; exact hp.ab r hr t (h.aLv.2 ht) (by rw [h.withs]; exact hw) (hgl.of (h.ctl (p := p)).guards)
  · have := hp.pend r hr t (h.aLv.2 ht) id (by rw [h.pending]; exact hid) (by rw [h.lvlOf]; exact hl)
      (by rw [h.flow]; exact ho)
    rw [h.locals] at this; exact this
  · rw [← h.clause]; exact hp.selfOk r hr hs
  · rw [← h.lvlOf]; exact hp.afT r hr hns t (h.aLv.2 ht) id (by rw [hb]; exact hid)

/-- A `Post` followed by a `SeqEq` step. -/
theorem PostE.post {p : Program} {s s2 s3 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {o : W2.Out} {i : Check.Info} (hp : PostE p C s Γ cm mk E o i s2) (h : SeqEq s2 s3) :
    PostE p C s Γ cm mk E o i s3 := by
  refine { hp with
    ctl := hp.ctl.trans h.ctl
    winv := h.winv hp.winv
    ok := fun hn => ?_
    ab := fun r hr t ht hw hgl => ?_
    abX := fun r hr t ht hw => (hp.abX r hr t ht hw).ctl h.ctl }
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hp.ok hn
    exact ⟨h.corrX h1, by rw [h.flow]; exact h2, h3, h4, h5.of_ctx h.clause h.frame⟩
  · obtain ⟨F, h1, hd, h2⟩ := hp.ab r hr t ht hw hgl
    exact ⟨F, by rw [h.aborted]; exact h1, hd,
      RecRel.of_ctx h.locals h.clause h.frame h2 (fun _ _ hj => by rw [h.binds]; exact hj) h.hdr⟩

/-- A `Post` survives a value of the same type with at least the same abort levels, and the same
origins unless it is no borrow (decision 2482). -/
theorem PostE.info {p : Program} {s s' : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {o : W2.Out} {i i' : Check.Info} (hp : PostE p C s Γ cm mk E o i s') (hty : i'.ty = i.ty)
    (hos : i'.origins = i.origins ∨ ∀ u, i.ty ≠ .ref u) (he : EffLe i.eff i'.eff) :
    PostE p C s Γ cm mk E o i' s' := by
  refine { hp with
    ok := fun hn => ?_
    eff := fun r hr => ?_
    cause := fun r hr ci hci sg hsg => (hp.cause r hr ci hci sg hsg).mono (he _)
    escEff := fun r hr t fs ht => ?_ }
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hp.ok hn
    refine ⟨h1, h2, hty.trans h3, h4, ?_⟩
    rcases hos with hos | hos
    · rw [hos]; exact h5
    · refine PhiVal.of_notRef ?_
      cases e : o.ty <;> try rfl
      all_goals first
        | (rw [e] at h3; exact absurd h3 (hos _))
        | (rw [e] at h4; simp [W4.tyW4, W2.tyW2] at h4)
  · obtain ⟨t, h1, h2⟩ := hp.eff r hr; exact ⟨t, h1, he.level h2⟩
  · obtain ⟨h1, h2⟩ := hp.escEff r hr t fs ht; exact ⟨he.level h1, fun c hc => he t c (h2 c hc)⟩

theorem SeqEq.bindTy {s s' : St} (hb : BindTy s) (h : SeqEq s s') : BindTy s' := by
  unfold BindTy; rw [h.binds, h.locals]; exact hb

theorem seq_of_never : ∀ {t : Ty}, CTy.of t = .never → t = .never
  | .never, _ => rfl
  | .unit, h | .int, h | .bool, h | .str, h | .struct _, h | .ref _, h | .cont .., h
  | .queue .., h | .enum _, h | .owner _, h | .rref .., h | .rbox .., h => by simp [CTy.of] at h

/-! ## `chkBlock`'s dead flow after a value of type `!` -/

/-- The state with its flow marked dead. -/
abbrev seqDead (s : St) : St := { s with flow := { s.flow with dead := true } }

theorem seq_ctl_dead (p : Program) (s : St) : Ctl p s (seqDead s) :=
  ⟨keeps_triv rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨Nat.le_refl _, fun _ _ h => h⟩,
   fun _ _ => rfl, AbExt.of_eq rfl, rfl, rfl, fun _ _ _ _ _ h => OrigOn.of_eq h rfl, HdrEq.refl _⟩

theorem seq_stk_dead (s : St) : StaleK s (seqDead s) :=
  fun _ _ _ _ hs => ⟨⟨hs.1.1, hs.1.2⟩, hs.2⟩

theorem seq_winv_dead {p : Program} {s : St} (h : WInv p s) : WInv p (seqDead s) :=
  ⟨{ h.toWInv0 with }, h.stack.of_ctx rfl⟩

/-- `chkBlock` marks the flow dead after a value of type `!`, where `Post.ok` says nothing. -/
theorem PostE.dead {p : Program} {s s2 : St} {Γ : W2.Ctx} {cm : Int} {mk : List Bool} {E : List Nat}
    {o : W2.Out} {i : Check.Info} (hp : PostE p C s Γ cm mk E o i s2) (hn : i.ty = .never) :
    PostE p C s Γ cm mk E o i (seqDead s2) := by
  refine { hp with
    ctl := hp.ctl.trans (seq_ctl_dead p s2)
    winv := seq_winv_dead hp.winv
    ok := fun ho => ?_
    ab := fun r hr t ht hw hgl => ?_
    abX := fun r hr t ht hw => (hp.abX r hr t ht hw).ctl (seq_ctl_dead p s2) }
  · exact absurd (seq_of_never ((hp.ok ho).2.2.1.symm.trans hn)) ho
  · obtain ⟨F, h1, hd, h2⟩ := hp.ab r hr t ht hw hgl
    exact ⟨F, h1, hd, RecRel.of_ctx (s := s2) rfl rfl rfl h2⟩

/-! ## Ownership of locals no name of the expression denotes -/

theorem seq_ctl_binds {p : Program} {a b : St} (hc : Ctl p a b) : binds b.ctx = binds a.ctx := by
  unfold binds; rw [hc.scopes]

/-- A step that leaves the flow's ownership and the abort records as they were. -/
theorem seq_keep_same {N : List String} {a b : St} (hf : ∀ id, b.flow.get id = a.flow.get id)
    (ha : b.aborted = a.aborted) : Keep N a b where
  flow := fun id _ _ ho => by rw [hf]; exact ho
  paths := fun u F hF hn => by rw [ha, hn] at hF; cases hF
  old := fun u F F' hF hF' _ _ _ _ _ _ h => by rw [ha, hF] at hF'; cases hF'; exact h

theorem SeqEq.keep {N : List String} {a b : St} (h : SeqEq a b) : Keep N a b :=
  seq_keep_same (fun _ => by rw [h.flow]) h.aborted

theorem seq_keep_dead (N : List String) (s : St) : Keep N s (seqDead s) :=
  seq_keep_same (fun _ => rfl) rfl

/-! ## The value of a check that changes nothing -/

/-- The outcome of a literal of W₂ type `t`, from an `Inv` state left as it was. -/
theorem seq_post_lit {p : Program} {C : W2.Cert} {s : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} (hi : Inv p C s Γ cm mk) (t : Ty) (i : Check.Info) (hty : i.ty = CTy.of t)
    (hw : W2.tyW2 t = true) : Post p C s Γ cm mk ⟨t, Γ, [], []⟩ i s :=
  { ctl := Ctl.refl p s, winv := hi.winv,
    ok := fun _ => ⟨hi.corr.seqX, hi.live, hty, ⟨W4.tyW4_of_tyW2 hw, by simp⟩, PhiVal.nil⟩,
    eff := fun _ hr => (nomatch hr), ab := fun _ hr => (nomatch hr), pend := fun _ hr => (nomatch hr),
    crossOk := fun _ hr => (nomatch hr), selfOk := fun _ hr => (nomatch hr),
    cause := fun _ hr => (nomatch hr), escEff := fun _ hr => (nomatch hr),
    afT := fun _ hr => (nomatch hr), abX := fun _ hr => (nomatch hr) }

end KW.Refine
