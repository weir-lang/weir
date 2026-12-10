/-
Suspension (W₃): `resume`/`cancel` steps. `resume k(v)` evaluates `v` above a `resume` frame; the
value reaching that frame, or a `cancel`, puts the continuation's frames back above a `resumeRet`
bridge over the clause's inert scope ends.
-/
module

public import KW.Soundness.Resume
public import KW.Soundness.ContScope

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

/-! ## Machine -/

/-- A resumed or cancelled continuation's frames leave `contsObjs`. -/
theorem count_contsObjs_upd (x : Nat) :
    ∀ (l : List Cont) (c : Nat) (f : Cont → Cont) (ct : Cont) (F : List Frame), l[c]? = some ct →
      ct.frames = some F → (f ct).frames = none →
      (contsObjs (upd l c f)).count x + (F.flatMap frameObjs).count x = (contsObjs l).count x
  | [], _, _, _, _, h, _, _ => by simp at h
  | a :: l, 0, f, ct, F, h, hF, hf => by
    simp at h; subst h
    simp only [upd, contsObjs, List.flatMap_cons, hF, hf, List.count_append, List.nil_append]
    omega
  | a :: l, c + 1, f, ct, F, h, hF, hf => by
    simp at h
    have := count_contsObjs_upd x l c f ct F h hF hf
    simp only [contsObjs] at this
    simp only [upd, contsObjs, List.flatMap_cons, List.count_append]
    omega

theorem take_prefix_upd {α : Type} (f : α → α) : ∀ (l : List α) (c : Nat), l.take c <+: upd l c f
  | [], _ => by simp [upd]
  | _ :: _, 0 => by simp
  | a :: l, c + 1 => by
    simp only [List.take_succ_cons, upd]
    exact (List.prefix_cons_inj a).mpr (take_prefix_upd f l c)

/-- Resuming (`some v`) or cancelling (`none`) a fresh continuation. -/
theorem wp_resumeCont {s : State} {Q : Mode → State → Prop} {c i : Nat} {F : List Frame}
    {inst : Inst} {v : Option Value}
    (hc : s.conts[c]? = some ⟨some F, i, .fresh⟩) (hi : s.insts[i]? = some inst)
    (h : Q (match v with | some v => .ret v | none => .unwind ⟨i, .cancel⟩)
      { s with
        conts := upd s.conts c (fun x => { x with
          state := (if v.isSome then .resumed else .cancelled), frames := none }),
        insts := upd s.insts i (fun x => { x with loan := false }),
        k := F ++ .resumeRet i inst.loan v.isNone :: s.k }) :
    WP (resumeCont c v) s Q := by
  unfold resumeCont contAt
  rw [wp_bind, wp_bind, wp_get]
  simp only [hc]
  rw [wp_pure, wp_bind]
  unfold modifyCont
  rw [wp_modify, wp_bind]
  refine wp_instAt i fun inst' hi' => ?_
  rw [hi] at hi'; cases hi'
  rw [wp_bind]; refine wp_modifyInst _ _ ?_
  rw [wp_bind, wp_modify]
  cases v <;> exact h

/-! ## Typing -/

/-- Below its scope ends, a suspending clause whose binder holds continuation `c` types it. -/
theorem kty_cp_clause {σ : Store} {i : Nat} {op : String} {cs : List Nat} {ex : Bool}
    {rest : List Frame} {b c w n : Nat} (hs : SuspAt σ.insts i op) (hb : cs.getLast? = some b)
    (hbc : HoldsCont σ.cells b c) :
    ∀ {CP : List Frame} {Γ : Ctx} {env : Env} {os : List Node} {ab : Bool},
      (∀ f ∈ CP, ∃ cs', f = .cells cs') →
      KTy p C σ Γ env .never os ab w n (CP ++ .clause i op cs ex :: rest) →
      w ≤ b ∧ ∃ (_ : c < σ.conts.length) (F : List Frame),
        σ.conts[c]? = some ⟨some F, i, .fresh⟩ ∧
        (∃ F0, F = F0 ++ [.withBody i] ∧ ∀ f ∈ F0, f ≠ .withBody i) ∧
        ∃ Tc osc Γt envt abt wt nl, ResTy p σ.insts i op Tc ∧ RealW p C σ Γt envt wt ∧
          EnvOK wt envt ∧ (∀ x ∈ cellsOf envt, x < w) ∧ wt ≤ w ∧ nl ≤ n ∧
          FinOK Γt envt nl (F ++ rest) ∧
          KTy p C (σ.trunc c) Γt envt Tc osc abt wt nl (F ++ rest) ∧
          (isRefTy Tc = true → CallHops p σ w Γt envt wt osc ∧
            ResRoot p σ i (fun _ => True) Γt envt osc) ∧
          (OnceAt σ.insts i op → ∃ Γu, RealW p C σ Γu envt wt ∧ FinOK Γu envt nl (F ++ rest) ∧
            UTy p C (σ.trunc c) i Γu envt wt nl (F ++ rest))
  | [], Γ, env, os, ab, _, h => by
    rw [List.nil_append, KTy] at h
    rcases h with ⟨-, -, hi, -⟩ | ⟨-, -, -, -, -, hsp⟩
    · obtain ⟨cell, hc, hv⟩ := hbc
      exact absurd hv (cellSafe_noCont (hi b (List.mem_of_getLast? hb)).1 cell c hc)
    · obtain ⟨-, b', hb', hwb, -, hc⟩ := hsp hs
      rw [hb] at hb'; cases hb'
      obtain ⟨hcl, F, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, -, he, hlt, hwt, -, hnl,
        hfb, hk, hch, ho⟩ := hc c hbc
      exact ⟨hwb, hcl, F, hF, hF0, Tc, osc, Γt, envt, abt, wt, nl, hres, hr, he, hlt, hwt, hnl, hfb,
        hk, hch, fun hon => (ho hon).imp fun _ ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  | f :: CP, Γ, env, os, ab, hCP, h => by
    obtain ⟨cs', rfl⟩ := hCP f List.mem_cons_self
    rw [List.cons_append, KTy] at h
    have hCP' : ∀ f ∈ CP, ∃ cs', f = .cells cs' := fun f hf => hCP f (List.mem_cons_of_mem _ hf)
    rcases h with ⟨env0, Γ0, -, -, hk⟩ | ⟨-, hk⟩
    · exact kty_cp_clause hs hb hbc hCP' hk
    · exact kty_cp_clause hs hb hbc hCP' hk

/-- A `resume` operand's borrow (`HandOs`) names handler state of instances the clause's
environment enters (`EnvIn`): rooted where the continuation performed (`CallHops`, `ResRoot`
for any instance the clause enters; 5c-op-c). -/
theorem valExt_of_resume {σ : Store} {Γ Γc : Ctx} {env envc : Env} {w wc i : Nat} {v : Value}
    {T : Ty} {os osc : List Node} (hreal : Real p C σ Γ env)
    (hvt : VTy p σ v T) (hxe : ValExt p σ w Γ env v T os) (hho : HandOs Γ.length os)
    (hin : EnvIn σ i env) (hr : isRefTy T = true) (hch : CallHops p σ w Γc envc wc osc)
    (hrr : ResRoot p σ i (fun _ => True) Γc envc osc) :
    ValExt p σ wc Γc envc v T osc := by
  obtain ⟨hlive, hnl0, hvo, hnv⟩ := hho
  -- at `&mut u` `ValExt` asks nothing
  by_cases hmu : ∃ u, T = .refMut u
  · obtain ⟨u, rfl⟩ := hmu; intro _ _ _ _ _ ht _; cases ht
  obtain ⟨u, rfl⟩ : ∃ u, T = .ref u := by cases T <;> simp [isRefTy] at hr hmu ⊢
  obtain ⟨l, ep, wr, rfl⟩ : ∃ l ep wr, v = .ref l ep wr := by cases v <;> simp [VTy] at hvt ⊢
  have key : ∀ j f, Enters σ i j → FieldOf p σ j f u → W4.fieldB p f = true →
      ValExt p σ wc Γc envc (.ref (.field j f) ep wr) (.ref u) osc := fun j f hj hf hfb => by
    obtain ⟨hsh, m', hm', hst⟩ := hrr j f u hj trivial hf
    exact fun l' ep' u' _ hv ht _ => by
      simp only [Value.ref.injEq, Ty.ref.injEq] at hv ht
      obtain ⟨rfl, rfl, rfl⟩ := hv; subst ht
      exact .inl (.inr (.inr (.inl ⟨m', j, f, hm', hst, rfl, hf, hsh, hfb⟩)))
  have hent : ∀ m c, envInst env m = some c → Enters σ i c := fun m c hc => by
    rcases envInst_bind hc with h | h
    · obtain ⟨y, hy⟩ := envAt_mem h; exact hin y c (.inl hy)
    · obtain ⟨y, hy⟩ := envAt_mem h; exact hin y c (.inr hy)
  rcases hxe l ep u rfl rfl hlive with
    (⟨m, c, hm, -⟩ | ⟨m, i', hn', own, f, ⟨hfm, hsm⟩, h1, rfl, h3, -, hfty, hfb⟩ |
      ⟨m, j, f, hsm, ⟨c, hc, hjc⟩, rfl, hfo, -, hfb⟩ | ⟨m, c, -, -, -, ⟨hm, -⟩, -⟩ |
      ⟨m, _, _, _, f, _, _, _, ⟨-, -, hvm⟩, -⟩) | ⟨-, hx⟩ | ⟨⟨-, hvo', -⟩, -⟩
  · exact absurd hm (hnl0 m)
  · obtain ⟨inst, hd, caps, hi1, hi2, -, hfh⟩ := real_self hreal h3 h1
    obtain ⟨hd', q, hfh', hq, hqn, hqt⟩ := fieldTy_spec hfty
    rw [hfh] at hfh'; cases hfh'
    have hfo : FieldOf p σ i' f u :=
      ⟨inst, hd, caps, q, hi1, hi2, by rw [findHandler_name hfh]; exact hfh, hq, hqn, hqt⟩
    exact key i' f (hent m i' (by unfold envInst; rw [h1])) hfo hfb
  · have hji : Enters σ i j := by
      rcases hjc with rfl | ⟨-, hj⟩
      · exact hent m _ hc
      · exact (hent m c hc).trans hj
    exact key j f hji hfo hfb
  · exact absurd hm (hnl0 m)
  · exact absurd hvm (hnv m _)
  · obtain ⟨c, -, -, hR, -⟩ := extR_loc hx
    exact hch _ u ep hR.2 (frozenOK_of_extR hx) (extR_inst hx)
  · exact absurd hvo' hvo

/-- Emptying the binder's cell and updating instances' flags (fields and activity kept) adds
nothing a location holds. -/
theorem resume_locHolds_back {σ σ' : Store} {b : Nat} {cell : Cell}
    (hcb' : σ'.cells[b]? = some { cell with val := none })
    (hoth : ∀ x, x ≠ b → σ'.cells[x]? = σ.cells[x]?)
    (hfi : ∀ (i : Nat) (inst' : Inst), σ'.insts[i]? = some inst' → ∃ inst : Inst,
      σ.insts[i]? = some inst ∧
      inst'.active = inst.active ∧ inst'.fields = inst.fields) :
    ∀ {l : Loc} {v : Value}, LocHolds σ' l v → LocHolds σ l v
  | .cell c, _, ⟨cl', h1, h2, h3⟩ => by
    by_cases hc : c = b
    · subst hc; rw [hcb'] at h1; cases h1; simp at h3
    · exact ⟨cl', (hoth c hc).symm.trans h1, h2, h3⟩
  | .field i f, _, ⟨inst', h1, h2, h3⟩ => by
    obtain ⟨inst, e1, e2, e3⟩ := hfi i inst' h1
    exact ⟨inst, e1, by rw [← e2]; exact h2, by rw [← e3]; exact h3⟩
  | .obj _, _, h => h
  | .payload _ _ _, _, ⟨ty, ps, h1, h2⟩ => ⟨ty, ps, resume_locHolds_back hcb' hoth hfi h1, h2⟩
  | .member _ _, _, ⟨o, fs, j, h1, h2⟩ => ⟨o, fs, j, resume_locHolds_back hcb' hoth hfi h1, h2⟩
  | .box _, _, h => h

/-- `FrozenOK` survives emptying the binder's cell and updating instances' flags, where the
instances whose state it borrows keep their kinds and clause-entry counts (`FzKeep`). -/
theorem resume_frozenOK {σ σ' : Store} {b : Nat} {cell : Cell}
    (hcb' : σ'.cells[b]? = some { cell with val := none })
    (hoth : ∀ x, x ≠ b → σ'.cells[x]? = σ.cells[x]?)
    (hfi : ∀ (i : Nat) (inst' : Inst), σ'.insts[i]? = some inst' → ∃ inst : Inst,
      σ.insts[i]? = some inst ∧
      inst'.active = inst.active ∧ inst'.fields = inst.fields)
    (hwr : σ'.writes = σ.writes) {v : Value} (hz : FzKeep σ σ' v) (h : FrozenOK σ v) :
    FrozenOK σ' v :=
  ⟨h.1, fun l ep hv he hr => ⟨by rw [hwr]; exact (h.2.1 l ep hv he hr).1,
    fun v' hv' => (h.2.1 l ep hv he hr).2 v' (resume_locHolds_back hcb' hoth hfi hv')⟩,
  fun l ep i f hv hr hp hx he => by
    obtain ⟨hx', he'⟩ := hz.field hv hr hx he
    rw [hwr]; exact h.2.2 l ep i f hv hr hp hx' he'⟩

/-- A store change that maps one instance by `f`, keeping its kind (resume's loan reset), and logs
no write keeps `ShCalm`. -/
theorem ShKeep.of_upd {σ σ' : Store} {v : Value} {i : Nat} {f : Inst → Inst}
    (h : σ'.insts = upd σ.insts i f) (hk : ∀ x, (f x).kind = x.kind)
    (hw : σ'.writes = σ.writes) : ShKeep σ σ' v :=
  .of_calm (fun j inst h1 => by
      rw [h, getElem?_upd, h1]
      split
      · exact ⟨f inst, rfl, hk inst⟩
      · exact ⟨inst, rfl, rfl⟩)
    fun _ _ _ _ _ _ hc => by rw [hw]; exact hc

/-- No op returns `&mut _` in the fragment (`retW4`, decision 8120). -/
theorem findOp_notMut (hf : Frag p) {eff op : String} {od : OpDecl}
    (h : findOp p eff op = some od) : isMutRef od.ret = false := by
  simp only [findOp, findEffect, Option.bind_eq_some_iff] at h
  obtain ⟨ed, h1, h2⟩ := h
  have hed := List.mem_of_find?_eq_some h1
  have hod := List.mem_of_find?_eq_some h2
  have hr : W4.retW4 od.ret = true := by
    rcases hf with hw | hw
    · simp only [inW2, Bool.and_eq_true, List.all_eq_true] at hw
      exact W4.retW4_of_retW2 (hw.1.2 ed hed od hod).2
    · simp only [W4.inW4, Bool.and_eq_true, List.all_eq_true] at hw
      exact (hw.1.1.1.2 ed hed od hod).2
  cases hm : isMutRef od.ret
  · rfl
  · obtain ⟨u, hu⟩ : ∃ u, od.ret = .refMut u := by
      revert hm; cases od.ret <;> simp [isMutRef]
    rw [hu] at hr
    simp only [W4.retW4, W4.tyW4, tyW2, Bool.or_false] at hr
    cases hr

/-! ## `noalias`: activations across `resume`/`cancel` -/

/-- A frame of a stack holding a fresh continuation stays in the stack's expansion, and so do the
frames the continuation expands to. -/
theorem Expand.fresh_in {s : State} {k L : List Frame} (h : Expand s k L) :
    ∀ g ∈ k, ∀ F, FreshAt s g F → g ∈ L ∧ ∃ LF, Expand s F LF ∧ ∀ x ∈ LF, x ∈ L := by
  induction h with
  | nil => intro g hg; cases hg
  | plain _ hnf _ _ ih =>
    intro g hg F hF
    rcases List.mem_cons.mp hg with rfl | hg
    · exact absurd hF (hnf F)
    · obtain ⟨h1, LF, h2, h3⟩ := ih g hg F hF
      exact ⟨List.mem_cons_of_mem _ h1, LF, h2, fun x hx => List.mem_cons_of_mem _ (h3 x hx)⟩
  | @bridge i l cn CP op cs ex k' L' hCP hnf _ _ ih =>
    intro g hg F hF
    simp only [List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg | rfl | hg
    · obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; cases he
    · obtain ⟨_, rfl⟩ := hCP g hg
      obtain ⟨_, _, _, _, _, _, he, _⟩ := hF; cases he
    · exact absurd hF (hnf F)
    · obtain ⟨h1, LF, h2, h3⟩ := ih g hg F hF
      exact ⟨by simp [h1], LF, h2, fun x hx => by simp [h3 x hx]⟩
  | @fresh f F0 k' LF L' hF0 _ hEF _ _ ih =>
    intro g hg F hF
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨List.mem_cons_self, LF, (FreshAt.uniq hF0 hF) ▸ hEF, fun x hx => by simp [hx]⟩
    · obtain ⟨h1, LF', h2, h3⟩ := ih g hg F hF
      exact ⟨by simp [h1], LF', h2, fun x hx => by simp [h3 x hx]⟩

/-- `FreshAbove` over a change that makes no continuation fresh at a frame. -/
theorem FreshAbove.of_back {s s' : State} {a : Act}
    (hb : ∀ g F, FreshAt s' g F → FreshAt s g F) :
    ∀ {fs : List Frame}, FreshAbove s a fs → FreshAbove s' a fs := by
  intro fs h
  induction h with
  | mk h1 _ ih =>
    exact .mk (fun g hg F hF => h1 g hg F (hb g F hF)) fun g hg F hF => ih g hg F (hb g F hF)

/-- `NaPos` over a change that keeps every instance's kind, makes no continuation fresh at a frame,
and keeps fresh each one a frame of the expansion `L` holds: in frames whose expansion lies in `L`. -/
theorem NaPos.moveIn {s s' : State} {a : Act} {cs : List Nat} {L : List Frame}
    (hi : ∀ (j : Nat) (inst : Inst), s.insts[j]? = some inst →
      ∃ inst', s'.insts[j]? = some inst' ∧ inst'.kind = inst.kind)
    (hb : ∀ g F, FreshAt s' g F → FreshAt s g F)
    (hf : ∀ g F, g ∈ L → FreshAt s g F → FreshAt s' g F) :
    ∀ {k : List Frame}, NaPos s a cs k → ∀ {Lk : List Frame}, Expand s k Lk →
      (∀ x ∈ Lk, x ∈ L) → NaPos s' a cs k := by
  intro k h
  induction h with
  | @here pre post g hg hca hfr =>
    intro _ _ _
    have hg' : g.Ends s' cs := by
      cases g <;> simp only [Frame.Ends] at hg ⊢
      · exact hg
      · obtain ⟨h1, inst, h', caps, cl, hi0, hk0, hc0, hs0⟩ := hg
        obtain ⟨inst', hi', hk'⟩ := hi _ inst hi0
        exact ⟨h1, inst', h', caps, cl, hi', hk'.trans hk0, hc0, hs0⟩
    exact .here hg' hca (hfr.of_back hb)
  | @cont pre post F i c b0 op cs' ex hca hfr hsp hb0 hh hcn _ ih =>
    intro Lk hE hL
    have hfr0 : FreshAt s (.clause i op cs' ex) F := ⟨i, op, cs', ex, b0, c, rfl, hsp, hb0, hh, hcn⟩
    obtain ⟨hm, LF, hEF, hLF⟩ := hE.fresh_in _ (by simp) F hfr0
    obtain ⟨i', op', cs'', ex', b', c', he, hsp', hb', hh', hcn'⟩ := hf _ F (hL _ hm) hfr0
    simp only [Frame.clause.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact .cont hca (hfr.of_back hb) hsp' hb' hh' hcn' (ih hEF fun x hx => hL x (hLF x hx))

/-- `NaPos` over more frames below. -/
theorem NaPos.append_right {s : State} {a : Act} {cs : List Nat} {k : List Frame}
    (h : NaPos s a cs k) (X : List Frame) : NaPos s a cs (k ++ X) := by
  cases h with
  | here hg hca hfr => rw [List.append_assoc, List.cons_append]; exact .here hg hca hfr
  | cont hca hfr hsp hb hh hcn hF =>
    rw [List.append_assoc, List.cons_append]; exact .cont hca hfr hsp hb hh hcn hF

/-- An activation lies at a frame with parameters. -/
theorem NaPos.params {s : State} {a : Act} {cs : List Nat} {k : List Frame} (h : NaPos s a cs k) :
    ∃ f ∈ k, f.params? ≠ none := by
  cases h with
  | @here pre post g hg => exact ⟨g, by simp, Frame.Ends.params hg⟩
  | @cont pre post F i c b op cs' ex => exact ⟨.clause i op cs' ex, by simp, by simp [Frame.params?]⟩

/-- `resume`/`cancel` of the suspending clause below its scope ends `CP` (`pre0` popped): its
continuation's frames `F` go back on top above a `resumeRet` bridge; its binder `b` no longer holds
`c`, which is no longer fresh. An activation lying through the clause lies in `F`; one below it
stays, `F` newer than its referent (`FreshAbove` at the clause). Every other clause frame of the
expanded stack keeps its fresh continuation: none holds `c`, since receiver-loan keeps every clause
of `c`'s instance off the expanded stack below its clause. -/
theorem NaBnd.resume {s s' : State} {i : Nat} {op : String} {cs : List Nat}
    {pre0 CP rest F : List Frame} {b c : Nat} {ex l cn : Bool}
    (h : NaBnd s) (hsc : ScopeInv s) (hk : s.k = pre0 ++ CP ++ .clause i op cs ex :: rest)
    (hpre0 : ∀ f ∈ pre0, f.params? = none ∧ ∀ j l cn, f ≠ .resumeRet j l cn)
    (hCP : ∀ f ∈ CP, ∃ cs', f = .cells cs')
    (hb : cs.getLast? = some b) (hbc : HoldsCont s.cells b c)
    (hcF : s.conts[c]? = some ⟨some F, i, .fresh⟩) (hsusp : SuspAt s.insts i op)
    (hi : s'.insts = upd s.insts i fun x => { x with loan := false })
    (hk' : s'.k = F ++ .resumeRet i l cn :: CP ++ .clause i op cs ex :: rest)
    (hcells : ∀ b', b' ≠ b → s'.cells[b']? = s.cells[b']?)
    (hcb : ∃ cell, s'.cells[b]? = some cell ∧ cell.val = none)
    (hnc : ∀ c', c' ≠ c → s'.conts[c']? = s.conts[c']?)
    (hnf : ∀ F' i', s'.conts[c]? ≠ some ⟨some F', i', .fresh⟩) (hacts : s'.acts = s.acts) :
    NaBnd s' := by
  obtain ⟨L, hE, hV, -, -⟩ := hsc
  rw [hk] at hE
  have hnoF : ∀ f : Frame, f.params? = none → ∀ F', ¬ FreshAt s f F' :=
    fun f hf F' ⟨_, _, _, _, _, _, he, _⟩ => by subst he; simp [Frame.params?] at hf
  have hCPn : ∀ f ∈ CP, f.params? = none := fun f hf => by
    obtain ⟨cs', rfl⟩ := hCP f hf; rfl
  obtain ⟨L2, rfl, hE2⟩ := expand_append_plain (pop := pre0 ++ CP) hE fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact ⟨(hpre0 f hf).2, hnoF f (hpre0 f hf).1⟩
    · obtain ⟨cs', rfl⟩ := hCP f hf
      exact ⟨fun _ _ _ he => (nomatch he), hnoF _ rfl⟩
  have hfr : FreshAt s (.clause i op cs ex) F := ⟨i, op, cs, ex, b, c, rfl, hsusp, hb, hbc, hcF⟩
  obtain ⟨LF, Lrest, rfl, hEF, hEr, -⟩ := expand_cons_fresh hE2 hfr
  have hsusp' : ∀ j op', SuspAt s'.insts j op' ↔ SuspAt s.insts j op' := fun j op' => by
    rw [hi]; exact suspAt_upd fun _ => rfl
  obtain ⟨cellb, hcb1, hcb2⟩ := hcb
  have hback : ∀ g F', FreshAt s' g F' → FreshAt s g F' := by
    rintro g F' ⟨j, op', cs', ex', b', c', rfl, hs, hb', ⟨cell, hc, hv⟩, hF'⟩
    by_cases hbb : b' = b
    · subst hbb; rw [hcb1] at hc; cases hc; rw [hcb2] at hv; cases hv
    rw [hcells b' hbb] at hc
    by_cases hcc : c' = c
    · subst hcc; exact absurd hF' (hnf F' j)
    rw [hnc c' hcc] at hF'
    exact ⟨j, op', cs', ex', b', c', rfl, (hsusp' j op').mp hs, hb', ⟨cell, hc, hv⟩, hF'⟩
  -- a clause of the continuation's instance below the resumed clause would break receiver-loan
  have hfwd : ∀ g F', g ∈ LF ++ Lrest → FreshAt s g F' → FreshAt s' g F' := by
    rintro g F' hm ⟨j, op', cs', ex', b', c', rfl, hs, hb', ⟨cell, hc, hv⟩, hF'⟩
    by_cases hcc : c' = c
    · subst hcc
      rw [hcF] at hF'
      simp only [Option.some.injEq, Cont.mk.injEq] at hF'
      obtain ⟨-, rfl, -⟩ := hF'
      obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hm
      obtain ⟨N, h1, -, h3, -⟩ := hV.loans.above (pre0 ++ CP ++ .clause i op cs ex :: P) i op'
        cs' ex' Q (by
          simp only [List.append_assoc, List.cons_append] at hPQ ⊢
          rw [hPQ])
      have := h3 (.clause i op cs ex) (by simp) i (by simp [frameInst])
      omega
    have hbb : b' ≠ b := by
      rintro rfl
      obtain ⟨cell0, hc0, hv0⟩ := hbc
      rw [hc0] at hc; cases hc; rw [hv0] at hv; cases hv; exact hcc rfl
    rw [← hcells b' hbb] at hc
    rw [← hnc c' hcc] at hF'
    exact ⟨j, op', cs', ex', b', c', rfl, (hsusp' j op').mpr hs, hb', ⟨cell, hc, hv⟩, hF'⟩
  have hkind : ∀ (j : Nat) (inst : Inst), s.insts[j]? = some inst →
      ∃ inst', s'.insts[j]? = some inst' ∧ inst'.kind = inst.kind := by
    rw [hi]; exact upd_kind_fw fun _ => rfl
  intro a ha
  rw [hacts] at ha
  obtain ⟨cs0, hcs0, hp⟩ := h a ha
  refine ⟨cs0, hcs0, ?_⟩
  rw [hk, show pre0 ++ CP ++ Frame.clause i op cs ex :: rest =
    (pre0 ++ CP ++ [.clause i op cs ex]) ++ rest by simp] at hp
  rcases hp.split with hin | ⟨hca, hfa, hrest⟩
  · -- through the clause: at its binder, which holds `c`, so in the continuation's frames
    rcases hin.split with hin0 | ⟨-, -, hcl⟩
    · obtain ⟨f, hf, hfp⟩ := hin0.params
      rcases List.mem_append.mp hf with hf | hf
      · exact absurd (hpre0 f hf).1 hfp
      · exact absurd (hCPn f hf) hfp
    have hF : NaPos s a cs0 F := by
      generalize hx : [Frame.clause i op cs ex] = x at hcl
      cases hcl with
      | @here pre post g hg _ _ =>
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hx
          obtain ⟨rfl, -⟩ := hx
          simp only [Frame.Ends] at hg
          exact absurd hsusp hg.2.not
        | cons _ _ => simp at hx
      | @cont pre post F' i' c' b' op' cs' ex' _ _ _ hb' hh' hcn' hF' =>
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, Frame.clause.injEq] at hx
          obtain ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩ := hx
          rw [hb] at hb'; cases hb'
          obtain ⟨cell0, hc0, hv0⟩ := hbc
          obtain ⟨cell1, hc1, hv1⟩ := hh'
          rw [hc0] at hc1; cases hc1; rw [hv0] at hv1; cases hv1
          rw [Option.some.inj (Cont.mk.inj (Option.some.inj (hcF.symm.trans hcn'))).1]
          exact hF'
        | cons _ _ => simp at hx
    have hF' := NaPos.moveIn hkind hback hfwd hF hEF fun x hx => List.mem_append_left _ hx
    rw [hk', show F ++ Frame.resumeRet i l cn :: CP ++ Frame.clause i op cs ex :: rest =
      F ++ (Frame.resumeRet i l cn :: CP ++ Frame.clause i op cs ex :: rest) by simp]
    exact hF'.append_right _
  · -- below the clause: the continuation's frames are newer than the referent
    obtain ⟨hcaF, hfaF⟩ := hfa.get _ (by simp) F hfr
    have hrest' := NaPos.moveIn hkind hback hfwd hrest hEr fun x hx => List.mem_append_right _ hx
    have hX : CellsAboveA a (F ++ .resumeRet i l cn :: CP ++ [.clause i op cs ex]) := by
      intro r hr f hf
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (hf | rfl | hf) | rfl
      · exact hcaF r hr f hf
      · intro cs1 hcs1; simp [Frame.params?] at hcs1
      · exact hca r hr f (by simp [hf])
      · exact hca r hr _ (by simp)
    have hXF : FreshAbove s a (F ++ .resumeRet i l cn :: CP ++ [.clause i op cs ex]) :=
      (hfaF.append (FreshAbove.of_none fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf
        · rfl
        · exact hCPn f hf)).append (hfa.sub fun f hf => by rw [List.mem_singleton.mp hf]; simp)
    rw [hk', show F ++ Frame.resumeRet i l cn :: CP ++ Frame.clause i op cs ex :: rest =
      (F ++ Frame.resumeRet i l cn :: CP ++ [.clause i op cs ex]) ++ rest by simp]
    exact NaPos.prepend hrest' hX (hXF.of_back hback)

/-! ## The step -/

/-- `resume`/`cancel` of the binder `kn` of the suspending clause below the scope ends of `k1`
(`pre0` the frames popped on the way: the `resume` frame, or none): the binder's continuation
goes back on top, above a `resumeRet` bridge over the clause's inert scope ends, and the value
returns into it, or the cancel unwinds it to its `with`. -/
theorem wp_resume_core {s : State} {k1 pre0 : List Frame} {l1 : Nat} {v : Option Value}
    {Γ Γk : Ctx} {env : Env} {os : List Node} {ab : Bool} {w n : Nat} {kn : String} {T : Ty}
    {kk : Kind}
    {canc : Bool} (hwf : WfState p C s) (hk : s.k = pre0 ++ k1)
    (hpre0 : ∀ f ∈ pre0, frameInst f = [] ∧ (∀ j l cn, f ≠ .resumeRet j l cn) ∧
      ∀ j op cs ex, f ≠ .clause j op cs ex) (hpre0p : ∀ f ∈ pre0, f.params? = none)
    (hmo : ∀ o, (match v with | some x => valObjs x | none => []).count o ≤
      (modeObjs s.mode).count o)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env) (hw : w ≤ s.cells.length)
    (hnI : n ≤ s.insts.length)
    (hfind : Γ.find kn = some (.loc (.cont T kk) true)) (hmd : (Γ.disown kn).mdFree p = true)
    (htail : TailK p C (s.store g) Γ env kn canc k1)
    (hkty : KTy p C (s.store g) Γk env .never os ab w n k1)
    {osv : List Node}
    (hv : ∀ x, v = some x → VTy p (s.store g) x T ∧
      (isRefTy T = true → ValExt p (s.store g) w Γ env x T osv ∧ HandOs Γ.length osv ∧
        EpochOK (s.store g) x))
    (hcn : v = none → canc = true ∧ kk = .once) :
    WP (takeCont env kn >>= fun c => resumeCont c v) { s with k := k1, line := l1 } (Post p C) := by
  obtain ⟨CP, i, op, cs, rest, b, inst, h, caps, cl, od, rfl, hCP, hi1, hkind, hcl, -, hks,
    hod, ⟨o', hfind'⟩, hlook, hlast, hcells, hcanc, hin⟩ := htail
  rw [hfind] at hfind'
  simp only [Option.some.injEq, Entry.loc.injEq, Ty.cont.injEq] at hfind'
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hfind'
  obtain ⟨b', cell, c, hl, hcb, hlive, hval⟩ := real_cont hreal.real hfind
  rw [hlook] at hl; cases hl
  replace hi1 : s.insts[i]? = some inst := hi1
  have hsusp : SuspAt s.insts i op := ⟨inst, h, caps, cl, hi1, hkind, hcl, hks⟩
  obtain ⟨hwb, -, F, hcF, ⟨F0, rfl, hF0⟩, Tc, osc, Γt, envt, abt, wt, nl, hres, hrt, henvt, hlt, hwt,
    hnl, hfbt, hkt, hch, hon⟩ := kty_cp_clause (σ := s.store g) hsusp hlast ⟨cell, hcb, hval⟩ hCP hkty
  have hTc : Tc = od.ret := by
    obtain ⟨inst', h', caps', od', e1, e2, e3, e4⟩ := hres
    have e1' : s.insts[i]? = some inst' := e1
    rw [hi1] at e1'; cases e1'; rw [hkind] at e2; cases e2; rw [hod] at e3; cases e3
    exact e4.symm
  subst hTc
  replace hcb : s.cells[b]? = some cell := hcb
  replace hcF : s.conts[c]? = some ⟨some (F0 ++ [.withBody i]), i, .fresh⟩ := hcF
  rw [wp_bind]
  refine wp_takeCont hlook hcb hlive hval ?_
  refine wp_resumeCont (inst := inst) hcF hi1 ?_
  dsimp only
  generalize hcN : upd s.cells b (fun y => { y with val := none }) = cellsN
  generalize hiN : upd s.insts i (fun x => { x with loan := false }) = instsN
  -- the store after the step, but for its continuations
  have hcb' : cellsN[b]? = some { cell with val := none } := by
    rw [← hcN, getElem?_upd]; simp [hcb]
  have hoth : ∀ x, x ≠ b → cellsN[x]? = s.cells[x]? := fun x hx => by
    rw [← hcN, getElem?_upd]; simp [hx]
  have hlenN : cellsN.length = s.cells.length := by rw [← hcN, length_upd]
  have hIL : ∀ ns, InstsLe (s.store g) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ := fun _ =>
    instsLe_upd (f := fun x => { x with loan := false }) (fun _ => rfl) hiN.symm rfl
  have hOL : ∀ ns, ObjsLe (s.store g) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ := fun ns =>
    ObjsLe.of_objs rfl (by show s.cells.length ≤ cellsN.length; omega) (hIL ns).length
  have hkeepN : ∀ ns j, InstKeep p (s.store g) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ j :=
    fun _ => InstKeep.of_upd (f := fun x => { x with loan := false }) hiN.symm
      (fun _ => ⟨rfl, rfl⟩)
  -- the step writes nothing, and changes no instance's fields
  have hwrN : ∀ S ns, WritesOff S (s.store g) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ :=
    fun _ _ => ⟨[], rfl, fun _ h => nomatch h⟩
  have hfiN : ∀ (j : Nat) (inst' : Inst), instsN[j]? = some inst' → ∃ inst0 : Inst,
      s.insts[j]? = some inst0 ∧
      inst'.active = inst0.active ∧ inst'.fields = inst0.fields := fun j inst' hj => by
    rw [← hiN, getElem?_upd] at hj
    split at hj
    · obtain ⟨inst0, h0, rfl⟩ := Option.map_eq_some_iff.mp hj
      exact ⟨inst0, h0, rfl, rfl⟩
    · exact ⟨inst', hj, rfl, rfl⟩
  have hreal' : Real p C ⟨cellsN, s.objs, instsN, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ (Γ.disown kn) env :=
    real_disown (σ := s.store g) (σ' := ⟨cellsN, s.objs, instsN, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) hcb hcb'
      hoth
      (hOL _) (hIL _) (hkeepN _) henv.1 hlook (by rw [hfind]; simp) (fun _ => by rw [hfind]; simp)
      hreal.real
  -- the clause's scope ends hold nothing to destroy
  have hsafe : ∀ σ'' : Store, (σ''.cells = cellsN ∧ σ''.objs = s.objs ∧ σ''.insts = instsN) →
      ∀ x ∈ framesCells CP ++ cs, CellSafe p σ'' x ∧ w ≤ x := by
    rintro σ'' ⟨e1, e2, -⟩ x hx
    obtain ⟨cl0, h1, h2⟩ := cellSafe_of_real hreal' hmd x (hcells x hx)
    exact ⟨⟨cl0, by rw [e1]; exact h1, fun v hv =>
      dropOK_objs (σ := ⟨cellsN, s.objs, instsN, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩) e2 (h2 v hv)⟩,
      henv.2 x (hcells x hx)⟩
  have hup : ∀ ns, s.conts.take c <+: ns →
      StoreUp (· < wt) ((s.store g).trunc c) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ :=
    fun ns hns =>
    ⟨fun x hx => hoth x (by have hx' : x < wt := hx; omega),
      ObjsLe.of_objs rfl (by show s.cells.length ≤ cellsN.length; omega)
        (by show s.insts.length ≤ instsN.length; rw [← hiN, length_upd]; exact Nat.le_refl _),
      instsLe_upd (f := fun x => { x with loan := false }) (fun _ => rfl) hiN.symm rfl,
      fun x cl0 h => by
        by_cases hx : x = b
        · subst hx
          have h' : s.cells[x]? = some cl0 := h
          rw [hcb] at h'; cases h'
          exact ⟨_, hcb', .inr rfl⟩
        · exact ⟨cl0, by rw [hoth x hx]; exact h, .inl rfl⟩,
      fun o ob h => ⟨ob, h, id, id⟩, hns, fun _ _ => ⟨fun _ _ h => h, fun _ _ _ h => h⟩,
      ⟨[], rfl, fun _ h => nomatch h⟩⟩
  have hupE : ∀ ns, s.conts.take c <+: ns → StoreUpE p (· < wt) (fun _ => False)
      ((s.store g).trunc c) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ := fun ns hns =>
    ⟨hup ns hns, .upd_state (i := i) (f := fun x => { x with loan := false })
      (fun _ => ⟨rfl, rfl, rfl⟩) hiN.symm⟩
  have hrt' : ∀ ns Γ', RealW p C (s.store g) Γ' envt wt →
      RealW p C ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ Γ' envt wt :=
    fun ns _ h => RealW.mk' (real_mono' (hOL ns) (hIL ns)
      (fun x hx => hoth x (by have := hlt x hx; omega)) (SelfKeep.of_keep (hkeepN ns)) h.real)
      (cellRooted_mono_cells (fun x hx => hoth x (by have := hlt x hx; omega))
        (fun x hx => hoth x (by omega)) (hwrN _ _) (hIL ns) h.real h.ext
        (FldAll.of_upd (σ := s.store g) (f := fun x => { x with loan := false }) hiN.symm
          (fun _ => ⟨rfl, fun _ => .inl rfl⟩)).ref (SelfKeep.of_keep (hkeepN ns)) h.rooted)
      (h.ext.mono (hOL ns) (hIL ns) (fun x hx => hoth x (by have := hlt x hx; omega))
        (fun x hx => hoth x (by omega)) (hops_grow_of (hOL ns)) (hwrN _ _))
  have hPK : ∀ ns, PresKeep p (fun _ => False) ((s.store g).trunc c)
      ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ := fun ns => PresKeep.of_keep (hkeepN ns)
  -- emptying the binder's cell adds nothing a cell holds, and nothing is written
  have hpendN : ∀ ns {k : List Frame}, PendFz ((s.store g).trunc c)
      ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ k := fun _ {_} =>
    PendFz.of_cells rfl fun x _ _ ⟨cl, h1, h2, h3⟩ => by
      by_cases hx : x = b
      · rw [hx, hcb'] at h1; cases h1; simp at h3
      · exact ⟨cl, (hoth x hx).symm.trans h1, h2, h3⟩
  have hnlN : nl ≤ instsN.length := by rw [← hiN, length_upd]; omega
  have hexS : ∀ σ'' : Store, σ''.insts = instsN → ExOK σ'' i (!h.shared) := fun σ'' hS =>
    ⟨{ inst with loan := false }, h, caps, by rw [hS, ← hiN, getElem?_upd]; simp [hi1], hkind,
      rfl⟩
  have hX : ∀ cn, ∀ f ∈ (Frame.resumeRet i inst.loan cn :: CP ++ [.clause i op cs (!h.shared)]),
      ∀ j, f ≠ .withBody j := by
    intro cn f hf j he
    subst he
    simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or, or_false,
      List.not_mem_nil] at hf
    obtain ⟨_, h⟩ := hCP _ hf; cases h
  have hsuspN : SuspAt instsN i op :=
    ⟨{ inst with loan := false }, h, caps, cl, by rw [← hiN, getElem?_upd]; simp [hi1], hkind, hcl,
      hks⟩
  have hXP : ∀ cn, ∀ f ∈ (Frame.resumeRet i inst.loan cn :: CP ++ [.clause i op cs (!h.shared)]),
      (∀ j, f ≠ .withBody j) ∧ ∀ σ : Store,
        (σ.cells = cellsN ∧ σ.objs = s.objs ∧ σ.insts = instsN) →
        ¬ PinQ σ f ∧ ∀ i op cs ex, f = .clause i op cs ex → ∀ c ∈ cs, c < σ.cells.length := by
    intro cn f hf
    refine ⟨hX cn f hf, fun σ he => ?_⟩
    obtain ⟨e1, -, e3⟩ := he
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | hf | rfl
    · exact ⟨by simp [PinQ], fun _ _ _ _ h => nomatch h⟩
    · obtain ⟨cs', rfl⟩ := hCP _ hf; exact ⟨by simp [PinQ], fun _ _ _ _ h => nomatch h⟩
    · refine ⟨fun ⟨_, hq⟩ => ?_, fun i' op' cs' ex' he c' hc' => ?_⟩
      · rcases hq with hq | ⟨b', c', hb', hh⟩
        · exact hq (by rw [e3]; exact hsuspN)
        · rw [hlast] at hb'; cases hb'
          obtain ⟨cl', h1, h2⟩ := hh
          rw [e1, hcb'] at h1; cases h1; simp at h2
      · cases he
        rw [e1, hlenN]
        exact real_cells_lt hreal.real c' (hcells c' (List.mem_append_right _ hc'))
  have hhd : ∀ f, ([Frame.withBody i] ++ rest).head? = some f →
      (∀ cs, f ≠ .cells cs) ∧ ∀ i op cs ex, f ≠ .clause i op cs ex := by
    intro f hf
    simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hf
    subst hf
    exact ⟨fun _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
  have hB : Below w envt wt := ⟨hlt, hwt⟩
  have hk' : s.k = pre0 ++ CP ++ .clause i op cs (!h.shared) :: rest := by
    rw [hk, List.append_assoc]
  have hcv : cellValObjs cell = [] := by simp [cellValObjs, hval, valObjs]
  have hnc : ∀ (f : Cont → Cont) c', c' ≠ c → (upd s.conts c f)[c']? = s.conts[c']? :=
    fun f c' hc' => by rw [getElem?_upd]; simp [hc']
  have hcntL : ∀ (cn : Bool) (st : ContState) o,
      (cellObjs cellsN ++ (F0 ++ [Frame.withBody i] ++
        Frame.resumeRet i inst.loan cn ::
          (CP ++ .clause i op cs (!h.shared) :: rest)).flatMap frameObjs ++
        contsObjs (upd s.conts c fun x => { x with state := st, frames := none }) ++
        instObjs instsN).count o ≤
      (cellObjs s.cells ++ s.k.flatMap frameObjs ++ contsObjs s.conts ++ instObjs s.insts).count o := by
    intro cn st o
    have h1 := count_cellObjs_upd o s.cells b (fun y => { y with val := none }) cell hcb
    rw [hcN, hcv] at h1
    have h2 := count_contsObjs_upd o s.conts c
      (fun x => { x with state := st, frames := none }) _ _ hcF rfl rfl
    have hkF : (F0 ++ [Frame.withBody i] ++ Frame.resumeRet i inst.loan cn ::
        (CP ++ .clause i op cs (!h.shared) :: rest)).flatMap frameObjs =
        (F0 ++ [Frame.withBody i]).flatMap frameObjs ++
          (CP ++ .clause i op cs (!h.shared) :: rest).flatMap frameObjs := by simp [frameObjs]
    rw [hk, hkF, ← hiN, instObjs_upd_same (f := fun x => { x with loan := false }) (fun _ => rfl)]
    simp only [cellValObjs, List.count_nil, List.flatMap_append, List.count_append] at h1 h2 ⊢
    omega
  -- the continuation's frames held no pending borrow, nor do the scope ends, the clause and what
  -- lies below it (`TailK`: no operands' frame among them)
  have hpdN : ∀ (cn : Bool) (st : ContState) (s' : State),
      s'.k = F0 ++ [Frame.withBody i] ++ Frame.resumeRet i inst.loan cn ::
        (CP ++ .clause i op cs (!h.shared) :: rest) →
      s'.conts = upd s.conts c (fun x => { x with state := st, frames := none }) →
      (∀ e env, s'.mode ≠ .eval e env) → PendShape s' := by
    intro cn st s' hk1 hc1 hm1
    have hrest : ∀ (A : List Frame) x f, f ∈ rest → f ∈ (A ++ x :: rest).tail := by
      intro A x f hf
      cases A <;> simp [hf]
    have hall : ∀ f ∈ s'.k, ¬ PendRef f := by
      rw [hk1]
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hwf.pend.2.1 c _ _ _ hcF f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [PendRef]
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨cs', rfl⟩ := hCP f hf
        simp [PendRef]
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [PendRef]
      · apply hwf.pend.1 f
        rw [hk']
        exact hrest _ _ f hf
    refine ⟨fun f hf => hall f (List.mem_of_mem_tail hf), fun c' F' i' st' hc' f hf => ?_,
      fun e env _ he => absurd he (hm1 e env)⟩
    rw [hc1] at hc'
    by_cases hceq : c' = c
    · subst hceq
      rw [getElem?_upd] at hc'
      simp [hcF] at hc'
    · rw [hnc _ c' hceq] at hc'
      exact hwf.pend.2.1 c' F' i' st' hc' f hf
  cases v with
  | some x =>
    simp only [Option.isSome_some, Option.isNone_some, ↓reduceIte]
    have hK := kty_subst (N := w)
      (S := fun σ'' => σ''.cells = cellsN ∧ σ''.objs = s.objs ∧ σ''.insts = instsN)
      (A := [.withBody i])
      (X := .resumeRet i inst.loan false :: CP ++ [.clause i op cs (!h.shared)])
      (B := rest) (fun _ _ h => h) (hXP false) hhd
      (fun σ'' _ _ _ _ _ _ _ hS hb h => bridge_kty hCP (hsafe σ'' hS) (hexS σ'' hS.2.2)
        (by rw [hS.2.2]; exact hsuspN) hb h)
      (fun σ'' _ _ _ _ _ hS hb h => bridge_uty hCP (hsafe σ'' hS) (hexS σ'' hS.2.2)
        (by rw [hS.2.2]; exact hsuspN) hb h)
      (F := F0) ⟨rfl, rfl, rfl⟩ hB (kty_lift (hupE _ (take_prefix_upd
        (fun (x : Cont) => { x with state := .resumed, frames := none }) _ _)) (hPK _)
        (fun _ h => h.elim) (hpendN _) hkt)
    have he : F0 ++ [Frame.withBody i] ++ (.resumeRet i inst.loan false :: CP ++
        [.clause i op cs (!h.shared)]) ++ rest = F0 ++ [Frame.withBody i] ++
        Frame.resumeRet i inst.loan false :: (CP ++ .clause i op cs (!h.shared) :: rest) := by simp
    rw [he] at hK
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γt, envt, od.ret, osc, abt, wt, nl, hrt' _ _ hrt,
      henvt, (by show wt ≤ cellsN.length; omega), hnlN,
      hfbt.sub (fun _ _ hv => by
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hv
        rcases hv with h | h <;> simp [h]),
      ?_, hK⟩, ?_, ?_, hwf.frozen, hwf.noalias,
      hwf.acts.mono rfl (NaKeep.upd hiN.symm rfl (fun _ => rfl) fun _ hx => hx),
      NaBnd.resume (l := inst.loan) (cn := false) hwf.nabnd hwf.scope hk'
        (fun f hf => ⟨hpre0p f hf, (hpre0 f hf).2.1⟩) hCP hlast
        ⟨cell, hcb, hval⟩ hcF hsusp hiN.symm (by simp) hoth ⟨_, hcb', rfl⟩ (hnc _)
        (fun F' i' h => by rw [getElem?_upd] at h; simp [hcF] at h) rfl,
      hpdN false .resumed _ rfl rfl fun _ _ h => nomatch h⟩
    · -- the value: not a borrow, or one of the hops the clause reached through its parameters,
      -- which are rooted where the continuation performed (5c-op-b), or a field of handler state
      -- the clause's environment enters, rooted there too (5c-op-c)
      obtain ⟨hvt, hvr⟩ := hv x rfl
      cases hr : isRefTy od.ret
      · exact ValW.of_vty (vty_mono (hOL _) hvt) hr
      have hmuR : isMutRef od.ret = false := findOp_notMut hwf.frag hod
      obtain ⟨hxe, hho, hep⟩ := hvr hr
      obtain ⟨hcH, hrr⟩ := hch hr
      have hx := valExt_of_resume hreal.real hvt hxe hho hin hr hcH hrr
      have hepN : ∀ ns, EpochOK ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ x := fun ns => by
        have hkeep : ∀ j, Excl ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ j →
            Excl (s.store g) j ∧ EntSame (s.store g) ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩ j :=
          fun j hx' => by
            have hj : ∃ inst, s.insts[j]? = some inst := by
              obtain ⟨inst', -, -, h1, -⟩ := hx'
              have hlt : j < instsN.length := (List.getElem?_eq_some_iff.mp h1).1
              rw [← hiN, length_upd] at hlt
              exact ⟨_, List.getElem?_eq_getElem hlt⟩
            exact ⟨excl_back (hIL ns) hj hx', EntAll.of_upd (σ := s.store g)
              (σ' := ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩)
              (f := fun x => { x with loan := false }) hiN.symm (fun _ => rfl) j⟩
        exact epochOK_mono (fun j _ _ _ _ hx' => hkeep j hx')
          (VarOK.of_noLoc hxe hvt hmuR hho.1 hho.2.1 hho.2.2.1 fun y hy => hoth y (by omega))
          (fun _ => FVarOK.of_noVar hxe hvt hmuR hho.1 fun m f => hho.2.2.2 m (some f))
          (fun _ h => excl_mono (hIL ns) h)
          (resume_frozenOK (σ := s.store g) (σ' := ⟨cellsN, s.objs, instsN, g, ns, s.writes, s.acts, s.parent, s.writeVia⟩)
            hcb' hoth hfiN rfl (fun _ _ j _ _ _ hx' => hkeep j hx'))
          (ShKeep.of_upd (f := fun x => { x with loan := false }) hiN.symm (fun _ => rfl) rfl) hep
      exact ValW.mk' (vty_mono (hOL _) hvt)
        (hx.mono (hOL _) (hIL _) (fun y hy => hoth y (by omega)) (hops_grow_of (hOL _))
          (hwrN _ _))
        (fun _ => hepN _)
        (hrt' _ _ hrt) hmuR
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have h3 := hmo o
      have hc := hcntL false .resumed o
      have hm' : modeObjs (Mode.ret x) = valObjs x := rfl
      simp only [heldObjs, hm', List.count_append] at h3 hc ⊢
      omega
    · exact inv_resume (s := s) (F := F0 ++ [.withBody i]) (b := b) (c := c) (l := inst.loan)
        (cn := false) hwf.scope hk' hpre0
        hCP hlast ⟨cell, hcb, hval⟩ hcF ⟨F0, rfl⟩ hsusp hiN.symm (by simp) hoth ⟨_, hcb', rfl⟩
        hlenN (length_upd _ _ _) (hnc _) (fun F' i' h => by
          rw [getElem?_upd] at h; simp [hcF] at h) rfl
        ⟨rfl, fun _ ob h => ⟨ob, h, rfl⟩, by show s.cells.length ≤ cellsN.length; omega⟩
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hcn1, hkk⟩ := hcn rfl
    obtain ⟨Γu, hru, hfbu, hu⟩ := hon ⟨inst, h, caps, cl, hi1, hkind, hcl, hkk⟩
    have hwty : WithInst p C ⟨cellsN, s.objs, instsN, g,
        upd s.conts c (fun x => { x with state := .cancelled, frames := none }), s.writes, s.acts, s.parent, s.writeVia⟩ i
        (fun _ ce => ce.wty = .unit) :=
      withInst_mono (hIL _) (fun _ _ x => x) (hcanc hcn1)
    have hU := uty_subst_t (N := w) (t := i)
      (A := [.withBody i]) (X := .resumeRet i inst.loan true :: CP ++ [.clause i op cs (!h.shared)])
      (B := rest) (fun f hf => ⟨hX true f hf, (hXP true f hf).2 _ ⟨rfl, rfl, rfl⟩⟩)
      (fun _ _ _ _ hb h => bridge_cancel hCP (hsafe _ ⟨rfl, rfl, rfl⟩) (hexS _ rfl) hsuspN hb hwty h)
      (F := F0) hF0 hB (uty_lift (hupE _ (take_prefix_upd
        (fun (x : Cont) => { x with state := .cancelled, frames := none }) _ _)) (hPK _)
        (fun _ h => h.elim) (hpendN _) hu)
    have he : F0 ++ [Frame.withBody i] ++ (.resumeRet i inst.loan true :: CP ++
        [.clause i op cs (!h.shared)]) ++ rest = F0 ++ [Frame.withBody i] ++
        Frame.resumeRet i inst.loan true :: (CP ++ .clause i op cs (!h.shared) :: rest) := by simp
    rw [he] at hU
    refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, hwty, Γu, envt, wt, nl, hrt' _ _ hru, henvt,
      (by show wt ≤ cellsN.length; omega), hnlN,
      hfbu.sub (fun _ _ hv => by
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hv
        rcases hv with h | h <;> simp [h]),
      hU⟩, ?_, ?_, hwf.frozen, hwf.noalias,
      hwf.acts.mono rfl (NaKeep.upd hiN.symm rfl (fun _ => rfl) fun _ hx => hx),
      NaBnd.resume (l := inst.loan) (cn := true) hwf.nabnd hwf.scope hk'
        (fun f hf => ⟨hpre0p f hf, (hpre0 f hf).2.1⟩) hCP hlast
        ⟨cell, hcb, hval⟩ hcF hsusp hiN.symm (by simp) hoth ⟨_, hcb', rfl⟩ (hnc _)
        (fun F' i' h => by rw [getElem?_upd] at h; simp [hcF] at h) rfl,
      hpdN true .cancelled _ rfl rfl fun _ _ h => nomatch h⟩
    · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
      have hc := hcntL true .cancelled o
      have hm' : modeObjs (Mode.unwind ⟨i, .cancel⟩) = [] := rfl
      simp only [heldObjs, hm', List.count_append, List.count_nil] at hc ⊢
      omega
    · exact inv_resume (s := s) (F := F0 ++ [.withBody i]) (b := b) (c := c) (l := inst.loan)
        (cn := true) hwf.scope hk' hpre0
        hCP hlast ⟨cell, hcb, hval⟩ hcF ⟨F0, rfl⟩ hsusp hiN.symm (by simp) hoth ⟨_, hcb', rfl⟩
        hlenN (length_upd _ _ _) (hnc _) (fun F' i' h => by
          rw [getElem?_upd] at h; simp [hcF] at h) rfl
        ⟨rfl, fun _ ob h => ⟨ob, h, rfl⟩, by show s.cells.length ≤ cellsN.length; omega⟩

/-! ## `resume` and `cancel` -/

/-- A `resume` operand `handedOk` passes has live origins that are no local's and no outer variant
(5c-op-b, 6c). -/
theorem handedOk_handOs {Γ : Ctx} {T : Ty} {os : List Node}
    (hc : (Γ.reach (tyOs T os)).all Γ.handedOk = true) (ht : isRefTy T = true)
    (hb : OsBnd Γ.length os) : HandOs Γ.length os := by
  rw [List.all_eq_true] at hc
  have key : ∀ n ∈ os, (∃ m, n = .state m) ∨ (∃ m f, n = .field m f) ∨ n = .frame :=
    fun n hn => by
      have := hc n (subset_reachF _ _ _ (by simpa [tyOs, ht] using hn))
      cases n <;> simp [Ctx.handedOk] at this ⊢
  refine ⟨⟨fun hn => ?_, hb⟩, fun m hm => ?_, fun hm => ?_, fun m g hm => ?_⟩
  · rcases key _ hn with ⟨m, h⟩ | ⟨m, f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h
  · rcases key _ hm with ⟨m', h⟩ | ⟨m', f, h⟩ | h <;> cases h

section
variable {s : State} {env : Env} {Γ Γk : Ctx} {o : Out} {w n : Nat} {l : Nat}
  (hwf : WfState p C s) (hmo : modeObjs s.mode = []) (hreal : RealW p C (s.store g) Γ env w)
  (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
  (hfb : FinOK Γ env n s.k)
  (hle : o.ty ≠ .never → Ctx.Le p o.ctx Γk)
  (hkty : KTy p C (s.store g) Γk env o.ty o.os o.ab w n s.k)
  (habok : AbOK p C (s.store g) o.arr Γ env w n s.k)
  (hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode) (hsus : SusOK (s.store g) Γ env s.k)
include hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus

/-- `resume k(v)` evaluates `v` above a `resume` frame, which finds the clause below its scope
ends. -/
theorem eval_resume {ln : Nat} {kn : String} {x : Expr}
    (hchk : chk p C Γ (.resume ln kn x) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.resume ln kn x))
    (hcc : Ctx.Bnd Γ) (hph : ∀ f, s.k.head? = some f → ¬ PendRef f) :
    WP (eval (.resume ln kn x) env) { s with line := l } (Post p C) := by
  obtain ⟨kn', ht, hself, hA, htail⟩ : ∃ kn', W4.tailInW4m (matchOk p) kn' (.resume ln kn x) = true ∧
      SelfOK p Γ (W4.finTailM (matchOk p) · kn' (.resume ln kn x)) ∧
      W4.argsIn (W4.sigOf p) (.resume ln kn x) = true ∧
      TailK p C (s.store g) Γ env kn' (cancels (.resume ln kn x)) s.k :=
    hcode.resolve_left (by simp [W4.exprInW4m])
  simp only [W4.tailInW4m, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨rfl, hw2⟩ := ht
  simp only [cancels] at htail
  simp only [eval]
  rw [wp_bind]; refine wp_push _ ?_
  rw [wp_pure]
  refine post_eval (g := g) hwf hmo rfl rfl rfl rfl rfl rfl rfl (by simp [frameInst])
    (fun _ _ _ h => nomatch h) (by simp [frameCaps]) hcap ?_ hph
  simp only [chk] at hchk
  split at hchk
  · rename_i T kk hfind
    split at hchk
    · cases hchk
    rename_i ov hov
    have hkeep := find_keep_cont (p := p) (C := C) rfl hw2 hov hfind
    have hg := chk_gle x hov
    have hab : o.arr = ov.arr ∧ o.ty = .never ∧
        (ov.ty ≠ .never → ov.ty = T ∧ (ov.ctx.disown kn).mdFree p = true ∧
          (ov.ctx.reach (tyOs ov.ty ov.os)).all ov.ctx.handedOk = true) := by
      split at hchk
      · cases hchk; exact ⟨rfl, rfl, fun h => absurd ‹_› h⟩
      split at hchk
      · cases hchk
      split at hchk
      · cases hchk
      rename_i hho
      split at hchk
      · cases hchk
        exact ⟨rfl, rfl, fun _ => ⟨by simpa using ‹¬ov.ty ≠ T›, ‹_›, by simpa using hho⟩⟩
      · cases hchk
    obtain ⟨harr, hty, hres⟩ := hab
    rw [hty] at hkty
    rw [harr] at habok
    refine ⟨Γ, ov.ctx, ov, w, n, hreal, henv, hw, hnI, hfb.cons _, hov, fun _ => Ctx.Le.refl _, ?_,
      abOK_push (fun _ _ h => by rw [UTy]; exact h) habok,
      .inl ⟨hw2, hself.mono fun _ h => by simp only [W4.finTailM, Bool.and_eq_true] at h; exact h.2,
        by simpa [W4.argsIn] using hA⟩,
      susOK_push (X := [.resume kn env]) (freshWB_of (by simp)) hsus,
      hcc⟩
    rw [KTy]
    refine ⟨rfl, ⟨Γk, o.ab, kty_never hkty⟩, fun hT => ?_⟩
    obtain ⟨rfl, hmd, hho⟩ := hres hT
    refine ⟨⟨kk, hkeep⟩, hmd, tailK_gle hg htail, fun hr => handedOk_handOs hho hr ?_⟩
    have hb := (chk_bnd hwf.frag x hov (by simpa [W4.argsIn] using hA) hcc).2
    rw [(chk_gle x hov).length]; exact hb
  · cases hchk

omit hfb hcap hsus in
/-- `cancel k` puts the continuation's frames back above a `resumeRet` bridge and unwinds them to
their `with`. -/
theorem eval_cancel {ln : Nat} {kn : String}
    (hchk : chk p C Γ (.cancel ln kn) = some o)
    (hcode : CodeOK p C (s.store g) Γ env s.k (.cancel ln kn)) :
    WP (eval (.cancel ln kn) env) { s with line := l } (Post p C) := by
  obtain ⟨kn', ht, -, -, htail⟩ : ∃ kn', W4.tailInW4m (matchOk p) kn' (.cancel ln kn) = true ∧
      SelfOK p Γ (W4.finTailM (matchOk p) · kn' (.cancel ln kn)) ∧
      W4.argsIn (W4.sigOf p) (.cancel ln kn) = true ∧
      TailK p C (s.store g) Γ env kn' (cancels (.cancel ln kn)) s.k :=
    hcode.resolve_left (by simp [W4.exprInW4m])
  simp only [W4.tailInW4m, beq_iff_eq] at ht
  subst ht
  simp only [chk] at hchk
  split at hchk
  · rename_i T hfind
    split at hchk
    · rename_i hmd
      cases hchk
      simp only [eval]
      exact wp_resume_core (pre0 := []) (v := none) (osv := []) hwf rfl (by simp) (by simp)
        (by simp [hmo])
        hreal henv hw hnI hfind hmd htail hkty (fun _ h => nomatch h) (fun _ => ⟨rfl, rfl⟩)
    · cases hchk
  · cases hchk

end

/-- A value reaches a `resume` frame: the continuation's frames go back above a `resumeRet`
bridge over the clause's inert scope ends, and the value returns into them. -/
theorem ret_resume {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
    {os : List Node} {ab : Bool} {w n : Nat} {kn : String} {env' : Env} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = .resume kn env' :: k) (hreal : RealW p C (s.store g) Γ env w)
    (henv : EnvOK w env) (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.resume kn env' :: k)) :
    WP (retFrame (.resume kn env') v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  obtain ⟨rfl, ⟨Γk, ab2, hk2⟩, hr⟩ := hkty
  obtain ⟨⟨kk, hfind⟩, hmd, htail, hho⟩ := hr (vty_ne_never hv.vty)
  simp only [retFrame]
  exact wp_resume_core (pre0 := [.resume kn env']) (l1 := s.line) (v := some v) hwf
    (by rw [hk]; rfl) (by simp [frameInst]) (by simp [Frame.params?]) (by simp [hm, modeObjs])
    hreal henv hw hnI hfind hmd
    htail hk2 (fun _ h => by
      cases h
      have hmuT : isMutRef T = false := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, od, -, -, -, -, -, -, -, hod, ⟨o', hfind'⟩, -⟩ := htail
        rw [hfind] at hfind'
        simp only [Option.some.injEq, Entry.loc.injEq, Ty.cont.injEq] at hfind'
        rw [hfind'.1.1]; exact findOp_notMut hwf.frag hod
      exact ⟨hv.vty, fun hr => ⟨hv.ext, hho hr, hv.epoch (hho hr).1 hmuT⟩⟩)
    (fun h => nomatch h)

/-- A value reaches a `resumeRet` bridge: the resuming clause gets its loan back, and the value (or
after a cancel `()`) goes on through the clause's inert scope ends. -/
theorem ret_resumeRet {s : State} {v : Value} {k : List Frame} {Γ : Ctx} {env : Env} {T : Ty}
    {os : List Node} {ab : Bool} {w n i : Nat} {l cn : Bool} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = .resumeRet i l cn :: k)
    (hreal : RealW p C (s.store g) Γ env w) (henv : EnvOK w env)
    (hw : w ≤ s.cells.length) (hnI : n ≤ s.insts.length) (hfb : FinOK Γ env n k)
    (hv : ValW p (s.store g) Γ env w v T os)
    (hkty : KTy p C (s.store g) Γ env T os ab w n (.resumeRet i l cn :: k)) :
    WP (retFrame (.resumeRet i l cn) v) { s with k := k } (Post p C) := by
  rw [KTy] at hkty
  have hT : T ≠ .never := vty_ne_never hv.vty
  simp only [hT, ite_false] at hkty
  simp only [retFrame]
  rw [wp_bind]
  refine wp_modifyInst _ _ ?_
  rw [wp_pure]
  have hle : InstsLe (s.store g) ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g,
      s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ := instsLe_upd (f := fun x => { x with loan := l }) (fun _ => rfl) rfl rfl
  have hag : ∀ S, StoreAgree S (s.store g)
      ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
    fun S => storeAgree_insts rfl rfl hle rfl
  have hkeep : ∀ j, InstKeep p (s.store g)
      ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ j :=
    InstKeep.of_upd rfl (fun _ => ⟨rfl, rfl⟩)
  have hent : FldAll (s.store g)
      ⟨s.cells, s.objs, upd s.insts i fun x => { x with loan := l }, g, s.conts, s.writes, s.acts, s.parent, s.writeVia⟩ :=
    FldAll.of_upd (σ := s.store g) (f := fun x => { x with loan := l }) rfl
      fun _ => ⟨rfl, fun _ => .inl rfl⟩
  refine ⟨hwf.prog, hwf.checked, hwf.frag, ⟨g, Γ, env, if cn then .unit else T,
    if cn then [] else os, ab, w, n,
    realW_mono (hag _) (SelfKeep.of_keep hkeep) hent.ref hreal, henv, hw,
    (by show n ≤ (upd s.insts i _).length; rw [length_upd]; exact hnI), hfb,
    ?_, kty_mono_keep ⟨hag _, .upd_state (i := i)
      (f := fun x => { x with loan := l }) (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩ hkeep
      (PendFz.of_same rfl rfl) hkty⟩, ?_, ?_,
    hwf.frozen, hwf.noalias, hwf.acts.mono rfl (NaKeep.upd rfl rfl (fun _ => rfl) fun _ hx => hx),
    hwf.nabnd.pop0 hk rfl (NaFw.upd rfl (fun _ => rfl) rfl rfl) rfl (fun a h => h),
    hwf.pend.pop1 hk []⟩
  · cases cn
    · exact hv.mono_cells (hag fun _ => True).objs (hag fun _ => True).insts
        (fun c _ => (hag fun _ => True).cells c trivial) (fun c _ => (hag fun _ => True).cells c trivial)
        ((hag fun _ => True).hops_grow fun _ _ => trivial) (hag _).writes (SelfKeep.of_keep hkeep)
        hreal.real hent.val
    · exact ValW.of_vty trivial rfl
  · refine objInv_le hwf.objects (fun o => ?_) fun o _ ob h1 h2 => ⟨ob, h1, h2⟩
    cases cn <;> simp [heldObjs, hk, frameObjs, hm, modeObjs, valObjs,
      instObjs_upd_same (f := fun x => { x with loan := l }) (fun _ => rfl)]
  · exact inv_bridge hwf.scope hk rfl rfl (by simp [modeCaps]) (Kept.of_agree (g := g) (hag fun _ => False))

end KW.Soundness
