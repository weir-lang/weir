/-
The soundness theorem for the fragment `Frag` (Kernel W₂, or Kernel W₄ with borrows of locals, of
handler state in clause bodies, of `shared` handler state in `finally`, of exclusive handler
state in a `finally` that installs no `with`, borrow parameters of functions, ops and clauses
anywhere, with a call's or perform's operands after its first borrow operand atomic, and borrow
results of functions without capabilities, `W4.inW4oa`, which contains `W4.inW4a`, `W4.inW4r`,
`W4.inW4p`, `W4.inW4f`, `W4.inW4e`, `W4.inW4b`, `W4.inW4l`, W₃ and borrow-free W₄): progress and
preservation of `WfState` for one `step` (`wf_step_abort`), the initial state, and `frag_sound`
over every reachable state and every `runPath` run, specialised to W₂ (`w2_sound`, `w2_runPath`),
W₃ (`w3_sound`, `w3_runPath`), borrow-free W₄ (`w4s_sound`, `w4s_runPath`), W₄ with borrows of
locals (`w4l_sound`, `w4l_runPath`), W₄ with borrows of `shared` handler state (`w4b_sound`,
`w4b_runPath`), W₄ with borrows of exclusive handler state in clauses (`w4e_sound`, `w4e_runPath`)
and in `finally` too (`w4f_sound`, `w4f_runPath`), with a last borrow parameter of functions
(`w4p_sound`, `w4p_runPath`), with borrow results of functions (`w4r_sound`, `w4r_runPath`), with
borrow parameters anywhere (`w4a_sound`, `w4a_runPath`), with borrow parameters of ops and
clauses (`w4oa_sound`, `w4oa_runPath`), and on to `W4.inW4n`, `W4.inW4m` (`w4m_sound`,
`w4m_runPath`: `match &x {…}` of a local, step 6a), `W4.inW4mb` (`w4mb_sound`, `w4mb_runPath`:
`match &mut x {…}` and `*b = e` too, step 6b) and on to Kernel W₄ as proved, `W4.inW4` (step 7,
decision 798): `wf_step_loan`, `w4_sound`, `w4_runPath`.
-/
module

public import KW.Soundness.StepRet
public import KW.Soundness.StepEval
public import KW.Soundness.StepEvalLoc
public import KW.Soundness.StepEvalCall
public import KW.Soundness.StepBorrow
public import KW.Soundness.StepWith
public import KW.Soundness.ResumeSteps
public import KW.Soundness.StepAssign
public import KW.Soundness.StepMatch
public import KW.Soundness.StepFields

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program} {C : Cert} {g : Ghost}

theorem eval_step {s : State} {e : Expr} {env : Env} (hwf : WfState p C s)
    (hm : s.mode = .eval e env) : WP (eval e env) { s with line := e.line } (Post p C) := by
  have hc := hwf.config
  simp only [Config, hm] at hc
  obtain ⟨g, Γ, Γk, o, w, n, hreal, henv, hw, hnI, hfb, hchk, hle, hkty, habok, hcode, hsus, hcc⟩ :=
    hc
  have hmo : modeObjs s.mode = [] := by simp [hm, modeObjs]
  have hcap : ∀ x ∈ envCaps env, x ∈ modeCaps s.mode := by rw [hm]; exact fun _ h => h
  cases e with
  | unit ln =>
    simp only [chk, Option.some.injEq] at hchk; subst hchk
    exact eval_lit hwf hmo hreal henv hw hnI hfb hle hkty (v := .unit) rfl rfl (by simp [chk]) rfl trivial rfl
  | int ln n =>
    simp only [chk, Option.some.injEq] at hchk; subst hchk
    exact eval_lit hwf hmo hreal henv hw hnI hfb hle hkty (v := (.int n)) rfl rfl (by simp [chk]) rfl trivial rfl
  | bool ln b =>
    simp only [chk, Option.some.injEq] at hchk; subst hchk
    exact eval_lit hwf hmo hreal henv hw hnI hfb hle hkty (v := (.bool b)) rfl rfl (by simp [chk]) rfl trivial rfl
  | str ln x =>
    simp only [chk, Option.some.injEq] at hchk; subst hchk
    exact eval_lit hwf hmo hreal henv hw hnI hfb hle hkty (v := (.str x)) rfl rfl (by simp [chk]) rfl trivial rfl
  | coin ln => exact eval_coin hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
  | read ln q =>
    cases q with
    | var x =>
      by_cases hr : ∃ r, Γ.find x = some (.ref r)
      · obtain ⟨r, hf⟩ := hr
        exact eval_readRef hwf hmo hreal henv hw hnI hfb hle hkty hf hchk
      · exact eval_read hwf hmo hreal henv hw hnI hfb hle hkty habok (fun r h => hr ⟨r, h⟩) hchk
    | selfField f => exact eval_readSelf hwf hmo hreal henv hw hnI hfb hle hkty hchk
    | deref q' => exact eval_readDeref hwf hmo hreal henv hw hnI hfb hle hkty hcap hchk
    | field q f =>
      exact eval_readField hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
    | gen _ _ => simp [chk] at hchk
  | borrow ln q =>
    cases q with
    | var x => exact eval_borrow hwf hmo hreal henv hw hnI hfb hle hkty hchk
    | selfField f =>
      have hcin := codeOK_w4 hcode (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)
      exact eval_borrowSelf hwf hmo hreal henv hw hnI hfb hle hkty hcin.2.1 hcin.2.2 hchk
    | deref q' => simp [chk, borrowPlace] at hchk
    | field _ _ => simp [chk, borrowPlace] at hchk
    | gen _ _ => simp [chk, borrowPlace] at hchk
  | let_ =>
    exact eval_let hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | seq =>
    exact eval_seq hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | if_ =>
    exact eval_if hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | bin =>
    exact eval_bin hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | structLit => exact eval_structLit hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
  | destroy =>
    exact eval_destroy hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
      (hwf.pend.head_of_eval hm rfl)
  | discard => exact eval_discard hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
  | forget => exact eval_forget hwf hmo hreal henv hw hnI hfb hle hkty habok hchk
  | event =>
    exact eval_event hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | call =>
    exact eval_call hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | variant =>
    exact eval_variant hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | perform =>
    exact eval_perform hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | onAbort =>
    exact eval_onAbort hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | with_ =>
    exact eval_with hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | assign =>
    exact eval_assign hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | abort =>
    exact eval_abort hwf hmo hreal henv hw hnI hfb hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | match_ ln b x pats bodies =>
    cases b with
    | none =>
      exact eval_match hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
        (hwf.pend.head_of_eval hm rfl)
    | some _ =>
      exact eval_matchRef hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
        (hwf.pend.head_of_eval hm rfl)
  | resume =>
    exact eval_resume hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | cancel => exact eval_cancel hwf hmo hreal henv hw hnI hle hkty habok hchk hcode
  | borrowMut ln q =>
    cases q with
    | var x => exact eval_borrowMut hwf hmo hreal henv hw hnI hfb hle hkty hchk
    | _ => simp [chk] at hchk
  | fieldLit =>
    exact eval_fieldLit hwf hmo hreal henv hw hnI hfb hle hkty habok hcap hsus hchk hcode hcc
      (hwf.pend.head_of_eval hm rfl)
  | _ =>
    first
    | (simp [chk] at hchk; done)
    | (have := (codeOK_w4 hcode
          (fun _ => ⟨by simp [W4.tailInW4m], fun _ => by simp [W4.finTailM]⟩)).1
       simp [W4.exprInW4m] at this)

theorem ret_step {s : State} {v : Value} {f : Frame} {k : List Frame} (hwf : WfState p C s)
    (hm : s.mode = .ret v) (hk : s.k = f :: k) :
    WP (retFrame f v) { s with k := k } (Post p C) := by
  have hc := hwf.config
  simp only [Config, hm] at hc
  obtain ⟨g, Γ, env, T, os, ab, w, n, hreal, henv, hw, hnI, hfb, hv, hkty⟩ := hc
  rw [hk] at hkty
  have hfbk : FinOK Γ env n (f :: k) := hk ▸ hfb
  cases f with
  | project | glueFields | alloc | allocated | reclaim | release | trapped =>
    simp only [KTy] at hkty
  | destroyList =>
    exact ret_destroyList hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | let_ => exact ret_let hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | cells => exact ret_cells hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | seq => exact ret_seq hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | if_ => exact ret_if hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | binR => exact ret_binR hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | binL => exact ret_binL hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | event => exact ret_event hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | assign => exact ret_assign hwf hwf.pend hm hk hreal henv hw hnI
                (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | args => exact ret_args hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | call => exact ret_call hwf hm hk hreal henv hw hnI hv hkty
  | dropBody => exact ret_dropBody hwf hm hk hw hnI hv hkty
  | guard => exact ret_guard hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | cleanup => exact ret_cleanup hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | withBody => exact ret_withBody hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | withOuter =>
    exact ret_withOuter hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | «finally» => exact ret_finally hwf hm hk hreal hv hkty hw hnI
  | clause => exact ret_clause hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | terminal => exact ret_terminal hv hkty
  | abort => exact ret_abort hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | match_ => exact ret_match hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty
  | resume => exact ret_resume hwf hm hk hreal henv hw hnI hv hkty
  | resumeRet =>
    exact ret_resumeRet hwf hm hk hreal henv hw hnI (hfbk.pop fun _ _ h => nomatch h) hv hkty

/-- Progress and preservation for the fragment: a well-typed state is not stuck, and its successor is
well typed. An unwind crosses every `guard` frame (W-GuardMoved, R-OnAbort) and every `with` it does
not target (its `finally` runs as cleanup and cannot abort), ends at its target's `with` (an
`abort(v)` value of the `with`'s type, or a `raise` clause run there) or at the root (ambient),
and reaches no `cleanup`, `dropBody` or `terminal` frame (cleanup-escape, terminal-return); a
perform finds its instance active (ambient) and, for an exclusive handler, its loan free
(receiver-loan). -/
theorem wf_step_abort {s : State} (hwf : WfState p C s) :
    (∀ m d l, step s ≠ .stuck m d l) ∧ (∀ s', step s = .next s' → WfState p C s') := by
  cases hm : s.mode with
  | eval e env =>
    refine step_of_wp (fun v h => by simp [hm] at h) (fun u h => by simp [hm] at h) ?_
    exact wp_stepM_eval hm (eval_step hwf hm)
  | ret v =>
    cases hk : s.k with
    | nil =>
      have : step s = .final (.value (showValue s v)) s.trace := by
        unfold step; rw [hm, hk]
      rw [this]; exact ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons f k =>
      refine step_of_wp (fun _ _ => by simp [hk]) (fun u h => by simp [hm] at h) ?_
      exact wp_stepM_ret hm hk (ret_step hwf hm hk)
  | unwind u =>
    cases hk : s.k with
    | nil =>
      have hc := hwf.config
      simp only [Config, hm] at hc
      rw [hk] at hc
      obtain ⟨g, -, Γ, env, w, n, -, -, -, -, -, hu⟩ := hc
      rw [UTy] at hu
      obtain ⟨inst, e, hinst, hkind⟩ := hu
      change s.insts[u.target]? = some inst at hinst
      obtain ⟨kind, effect, active, fields, loan, entries⟩ := inst
      simp only at hkind; subst hkind
      have : step s = .final (.unwind (unwindReason u)) s.trace := by
        unfold step; rw [hm, hk]; simp only [hinst]
      rw [this]; exact ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons f k =>
      refine step_of_wp (fun v h => by simp [hm] at h) (fun _ _ => by simp [hk]) ?_
      exact wp_stepM_unwind hm hk (wp_unwind hwf hm hk)

/-! ## The initial state -/

theorem real_insts_append {cells : List Cell} {objs : List Obj} {insts : List Inst}
    {pairs : Ghost} {conts : List Cont} {writes : List Loc} (more : List Inst) {Γ : Ctx} {env : Env}
    {acts : List Act} {par wv : List Nat}
    (h : Real p C ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩ Γ env) :
    Real p C ⟨cells, objs, insts ++ more, pairs, conts, writes, acts, par, wv⟩ Γ env :=
  real_mono (σ := ⟨cells, objs, insts, pairs, conts, writes, acts, par, wv⟩) (storeAgree_insts rfl rfl
    (fun i inst hi => by
      change insts[i]? = some inst at hi
      exact ⟨inst, by
        show (insts ++ more)[i]? = some inst
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, rfl, rfl⟩)
    rfl) (SelfKeep.of_keep (InstKeep.of_append rfl)) h

/-- Capabilities that are root instances need no delimiter: a root runs no clause, so none of
its ops suspends. -/
theorem susOK_roots {σ : Store} {Γ : Ctx} {env : Env} {k : List Frame}
    (h : ∀ x i, lookup env x = some (.cap i) →
      ∃ inst e, σ.insts[i]? = some inst ∧ inst.kind = .root e) : SusOK σ Γ env k := by
  intro x i s hl _
  obtain ⟨inst, e, hi, hk⟩ := h x i hl
  have hnot : ∀ inst' hd caps, σ.insts[i]? = some inst' → inst'.kind ≠ .user hd caps :=
    fun inst' hd caps h1 h2 => by rw [hi] at h1; cases h1; rw [hk] at h2; cases h2
  exact ⟨.mk ⟨inst, hi⟩ fun _ _ _ ⟨_, _, _, _, h1, h2, _⟩ => absurd h2 (hnot _ _ _ h1),
    .mk ⟨inst, hi⟩ (fun _ _ _ _ _ _ _ h1 h2 _ _ _ => absurd h2 (hnot _ _ _ h1))
      (fun _ _ _ _ h1 h2 _ => absurd h2 (hnot _ _ _ h1))⟩

/-- A root instance serves a signature of its effect whose ops are all at the root's kind, as
`mainOk` checked it. -/
theorem serves_root {σ : Store} {i : Nat} {inst : Inst} {eff : String} {k0 : Kind} {sg : Sig}
    (hi : σ.insts[i]? = some inst) (hk : inst.kind = .root eff) (hr : rootKind eff = some k0)
    (hret : k0 = .tail → ∀ od ∈ effOps p eff, od.ret = .unit) (he : sg.effect = eff)
    (hks : ∀ x ∈ sg.kinds, kindLe x.2 k0 = true) : Serves p C σ sg i := by
  refine .root hi hk he hr (fun op k hl => hks (op, k) (lookup_mem hl)) fun ho od hod => hret ?_ od hod
  simp only [rootKind, ho, Option.some.injEq] at hr; exact hr.symm

/-- The loop of `initial` binds each capability of `main` to a fresh root instance, which serves
its signature. -/
theorem initial_loop {f : CapParam → (List Inst × Env) → Except String
    (ForInStep ((List Inst × Env)))}
    (hf : ∀ cp r, f cp r = if !rootEffects.contains cp.effect then
      throw s!"the root supplies no `{cp.effect}` for `main`'s `{cp.name}`"
      else pure (.yield ⟨r.1 ++ [⟨.root cp.effect, cp.effect, true, [], false, 0⟩],
        (cp.name, .cap r.1.length) :: r.2⟩)) :
    ∀ (l : List CapParam) (sgs : List Sig) (insts : List Inst) (env : Env) (Γ : Ctx) r,
      l.length = sgs.length →
      (∀ cp sg, (cp, sg) ∈ l.zip sgs → ∃ k0, rootKind cp.effect = some k0 ∧
        (k0 = .tail → ∀ od ∈ effOps p cp.effect, od.ret = .unit) ∧ sg.effect = cp.effect ∧
        ∀ x ∈ sg.kinds, kindLe x.2 k0 = true) →
      Real p C ⟨[], [], insts, Ghost.none, [], [], [], [], []⟩ Γ env → cellsOf env = [] →
        (∀ x ∈ envCaps env, x < insts.length) →
      (∀ (i : Nat) inst, insts[i]? = some inst →
        (∃ e, inst.kind = .root e) ∧ inst.active = true ∧ inst.loan = false ∧ inst.fields = []) →
      forIn l ((insts, env) : (List Inst × Env)) f = .ok r →
      Real p C ⟨[], [], r.1, Ghost.none, [], [], [], [], []⟩
          ((l.zip sgs).reverse.map (fun x => (x.1.name, Entry.cap x.2)) ++ Γ) r.2 ∧
        cellsOf r.2 = [] ∧ (∀ x ∈ envCaps r.2, x < r.1.length) ∧
        ∀ (i : Nat) inst, r.1[i]? = some inst →
          (∃ e, inst.kind = .root e) ∧ inst.active = true ∧ inst.loan = false ∧
          inst.fields = []
  | [], sgs, insts, env, Γ, r, _, _, hr, hc, he, hi, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simpa using hr, hc, he, hi⟩
  | _ :: _, [], _, _, _, _, hl, _, _, _, _, _, _ => by simp at hl
  | cp :: l, sg :: sgs, insts, env, Γ, r, hlen, hl, hr, hc, he, hi, h => by
    rw [List.forIn_cons, hf] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [pure, Except.pure, bind, Except.bind] at h
      obtain ⟨k0, hk0, hret, hse, hks⟩ := hl cp sg (by simp)
      have hnew : (insts ++ [⟨.root cp.effect, cp.effect, true, [], false, 0⟩])[insts.length]? =
          some ⟨.root cp.effect, cp.effect, true, [], false, 0⟩ := by simp
      have := initial_loop hf l sgs (insts ++ [⟨.root cp.effect, cp.effect, true, [], false, 0⟩])
        ((cp.name, .cap insts.length) :: env) ((cp.name, .cap sg) :: Γ) r (by simpa using hlen)
        (fun cp' sg' h' => hl cp' sg' (by simp [h']))
        ⟨rfl, serves_root hnew rfl hk0 hret hse hks, real_insts_append _ hr⟩
        (by simp [cellsOf, hc])
        (fun x hx => by
          simp only [envCaps, List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · have := he x hx; simp; omega)
        (fun i inst h => by
          by_cases hlt : i < insts.length
          · rw [List.getElem?_append_left hlt] at h; exact hi i inst h
          · rw [List.getElem?_append_right (by omega)] at h
            have : i - insts.length = 0 := by
              cases hh : i - insts.length with
              | zero => rfl
              | succ m => rw [hh] at h; simp at h
            rw [this] at h; simp at h; subst h; exact ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩) h
      simpa [List.zip_cons_cons, List.reverse_cons, List.map_append, List.append_assoc] using this

/-- An environment realizing a context of capabilities binds only capabilities. -/
theorem lookup_real_caps {σ : Store} : ∀ {Γ : Ctx} {env : Env} {n : String} {b : Bind},
    Real p C σ Γ env → (∀ x ∈ Γ, ∃ s, x.2 = .cap s) → lookup env n = some b → ∃ i, b = .cap i
  | [], [], _, _, _, _, h => by simp [lookup] at h
  | (x, e) :: Γ, (y, b0) :: env, n, b, ⟨_, he, hr⟩, hc, h => by
    by_cases hy : y = n
    · subst hy
      simp only [lookup, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at h
      subst h
      obtain ⟨s, hs⟩ := hc (x, e) (List.mem_cons_self ..)
      simp only at hs; subst hs
      cases b0 <;> simp only [EntryReal] at he
      exact ⟨_, rfl⟩
    · exact lookup_real_caps hr (fun x hx => hc x (List.mem_cons_of_mem _ hx))
        (by simpa [lookup, List.find?_cons, hy] using h)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => absurd h id

/-- The initial state is well typed: `main`'s body (W₂ code) runs above a `call` frame, with
every capability of `main` a fresh root instance. -/
theorem initial_wf {forced : List Bool} {s : State} (hck : check₂ p C = true)
    (hf : Frag p) (h : initial p forced = .ok s) : WfState p C s := by
  have hspec := check₂_spec hck
  unfold initial at h
  split at h
  · contradiction
  unfold initialMain at h
  have hmain := hspec.2.2.1
  unfold mainOk at hmain
  split at hmain
  · rename_i main hfind
    simp only [hfind] at h
    simp only [bind, Except.bind] at h
    split at h
    · contradiction
    rename_i r hloop
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem : main ∈ p.fns := by unfold findFn at hfind; exact List.mem_of_find?_eq_some hfind
    have hname : main.name = "main" := by
      unfold findFn at hfind; simpa using List.find?_some hfind
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hmain
    obtain ⟨⟨hparams, hlen⟩, hcaps⟩ := hmain
    obtain ⟨-, -, o, ho, hoty, hofree, harr, hfos⟩ := fnOk_spec (hspec.1 main hmem)
    have hcw : Ctx.asCap (fnCtxW p C main) = fnCtx p C main :=
      fnCtxW_asCap (by simp [hparams])
    obtain ⟨hreal, hcells, henvc, hinsts⟩ := initial_loop (fun _ _ => rfl) main.caps
      (fnSigs p C main) [] [] [] r hlen.symm
      (fun cp sg hcs => by
        have := hcaps (cp, sg) hcs
        simp only at this
        split at this
        · rename_i k0 hk0
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
          obtain ⟨⟨hret, hse⟩, hks⟩ := this
          refine ⟨k0, hk0, fun ht od hod => ?_, hse, hks⟩
          subst ht
          have h1 : (Kind.tail != Kind.tail) = false := by decide
          simp only [h1, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at hret
          exact hret od hod
        · contradiction)
      trivial rfl (by simp [envCaps]) (by simp) hloop
    have hctx : fnCtx p C main =
        (main.caps.zip (fnSigs p C main)).reverse.map (fun x => (x.1.name, Entry.cap x.2)) := by
      simp [fnCtx, capsCtx, hparams]
    have hlive : ∀ x, Live r.1 [.call []] x ↔ ∃ inst, r.1[x]? = some inst := fun x => by
      constructor
      · rintro (⟨inst, -, h1, -⟩ | h | ⟨v, h⟩)
        · exact ⟨inst, h1⟩
        · simp at h
        · simp at h
      · rintro ⟨inst, h1⟩
        exact .inl ⟨inst, (hinsts x inst h1).1.choose, h1, (hinsts x inst h1).1.choose_spec⟩
    have hrealm : Real p C ⟨[], [], r.1, Ghost.none, [], [], [], [], []⟩
        ((main.caps.zip (fnSigs p C main)).reverse.map fun x => (x.1.name, Entry.cap x.2)) r.2 := by
      simpa using hreal
    have hcapRoot : ∀ x i, lookup r.2 x = some (.cap i) →
        ∃ inst e, r.1[i]? = some inst ∧ inst.kind = .root e := fun x i hl => by
      have h1 := List.getElem?_eq_getElem (henvc i (lookup_cap_mem hl))
      exact ⟨_, _, h1, (hinsts _ _ h1).1.choose_spec⟩
    -- `main`'s instances are roots: no field of handler state exists yet (5c-op-c-excl)
    have hcovm : ∀ (Γ : Ctx) (env : Env), Ctx.InstBnd Γ →
        Cover p ⟨[], [], r.1, Ghost.none, [], [], [], [], []⟩ Γ env := fun Γ env hb =>
      ⟨hb, fun _ _ j _ _ _ _ _ hfo _ _ _ => by
        obtain ⟨inst, hd, caps, q, h1, h2, -⟩ := hfo
        obtain ⟨⟨e, he⟩, -⟩ := hinsts j inst h1
        rw [he] at h2; cases h2⟩
    -- what `main`'s environment enters needs no boundary below it: there is none
    have hunder0 : ∀ σ0 : Store, σ0.insts = r.1 → Under σ0 [] [] 0 r.2 := fun σ0 hσ =>
      ⟨fun _ _ => .inr ⟨Nat.zero_le _, fun _ _ h => by simp [envInst, envAt] at h⟩, fun m i hm => by
        rw [hσ]
        rcases envInst_mem hm with h | h
        · exact henvc i h
        · exact (real_selfs_lt hrealm).self h,
       fun _ _ _ _ _ _ _ _ hn => by simp [Ctx.ent] at hn⟩
    refine ⟨rfl, hck, hf, ?_, ?_, ⟨[.call []],
      .plain (fun _ _ _ h => nomatch h) (fun _ ⟨_, _, _, _, _, _, he, _⟩ => nomatch he)
        (clauseAlloc_of (.inl rfl)) .nil,
      ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun x inst h1 => by
        obtain ⟨⟨e, he⟩, -, -, hfl⟩ := hinsts x inst h1
        rw [he]; exact hfl⟩,
      fun c F i h => by simp at h, fun b cell c h => by simp at h⟩, rfl, rfl,
      fun _ ha => by simp at ha, fun _ ha => by simp at ha,
      ⟨fun _ hf => by simp at hf, fun _ _ _ _ h => by simp at h,
        fun _ _ _ _ hf hp => by simp at hf; subst hf; simp [PendRef] at hp⟩⟩
    · have hpm : Ctx.NoRef (fnCtx p C main) ∧ Ctx.Old (fnCtx p C main) := by
        rw [hctx]
        exact ⟨fun e he => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp he; rfl,
          fun e he => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp he; rfl⟩
      refine ⟨Ghost.none, fnCtxW p C main, o.ctx, o, 0, 0,
        RealW.of_noRefAsCap (by rw [hcw, hctx]; simpa [State.store] using hreal)
          (by rw [hcw]; exact hpm.1)
          (by
            rw [hcw]
            exact copyOwned_of fun x hx t he => by
              rw [hctx] at hx; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; cases he)
          (by
            rw [hcw]
            exact SelfFree.of_noClause fun x hx hn he => by
              rw [hctx] at hx; obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; cases he)
          (finReach_of_noOwn (by
            rw [hcw, hctx]
            intro x hx hn fs he
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; cases he))
          ((UnitCaps.fnW main).facts (real_asCap.mp (by rw [hcw, hctx]; simpa [State.store] using hreal))).1
          ((UnitCaps.fnW main).facts (real_asCap.mp (by rw [hcw, hctx]; simpa [State.store] using hreal))).2.1
          ((UnitCaps.fnW main).facts (real_asCap.mp (by rw [hcw, hctx]; simpa [State.store] using hreal))).2.2
          (hcovm _ _ (fnCtxW_instBnd main)) (selfU_fnCtxW C main)
          (fun _ x _ _ _ _ _ inst hd caps h1 h2 => by
            -- `main`'s instances are roots, with no clause (step 6d)
            obtain ⟨⟨e, he⟩, -⟩ := hinsts x inst h1
            rw [he] at h2; cases h2),
        ⟨by simp [hcells], by simp [hcells]⟩, Nat.zero_le _, Nat.zero_le _,
        FinOK.asCap_iff.mp (by rw [hcw]; exact FinOK.of_old hpm.2),
        ho, fun _ => Ctx.Le.refl _, ?_,
        ⟨fun x hx => ⟨_, List.getElem?_eq_getElem (henvc x hx)⟩,
        fun ra hra => ⟨fun hv => absurd (fnArrOk_spec (harr ra hra)).1 hv,
          fun Γa hg _ _ t ht => ?_⟩⟩,
        .inl ⟨W4.exprInW4m_of_finInM _ (frag_fn hf hmem).1, selfOK_asCap (by
          rw [hcw, hctx]
          exact selfOK_noFin fun x hx hn fs he => by
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; cases he), frag_fn_argsIn hf hmem⟩,
        susOK_roots hcapRoot,
        Ctx.NoRef.bnd (Ctx.NoRef.asCap_iff.mp (by rw [hcw]; exact hpm.1)) (fnCtxW_instBnd main)⟩
      · rw [KTy]
        refine ⟨by simp, by simp, fun hn => ⟨hofree hn, fun hr => ?_⟩, [], [], 0, 0, false, [],
          RealW.of_noRef trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h)
            (SelfFree.of_noClause fun _ h => nomatch h)
            (FinReach.of_noFin fun _ _ _ h => by simp [Ctx.ent] at h)
            (fun _ _ _ _ h => by simp [Ctx.ent] at h) (fun _ _ _ h => by simp [Ctx.ent] at h)
            (fun _ _ _ h => by simp [envAt] at h)
            (Cover.of_noCap (fun _ _ h => by simp [Ctx.ent] at h) fun _ _ h => by simp [envAt] at h)
            (Ctx.SelfU.of_noSelf (by simp)) (fun _ _ _ _ h => by simp [envInst, envAt] at h),
          hunder0 _ rfl, ⟨by simp [cellsOf], by simp [cellsOf]⟩,
          by simp [cellsOf], Nat.le_refl _, fun _ _ h => by simp [envInst, envAt] at h, Nat.le_refl _,
          ⟨FinAll.nil_left, FinAll.nil_left⟩, fun _ _ _ _ _ h => False.elim h,
          (fun _ _ _ _ _ j _ _ _ _ hfo => by
            -- `main`'s instances are roots: no field of handler state exists yet (5c-res-c)
            obtain ⟨inst, hd, caps, q, h1, h2, -⟩ := hfo
            obtain ⟨⟨e, he⟩, -⟩ := hinsts j inst h1
            rw [he] at h2; cases h2),
          by simp [KTy]⟩
        -- a borrow result's origins are `main`'s parameters' referents (it has none) or
        -- capability states, at levels its context has (5c-res, 5c-res-c)
        have hos : ∀ x ∈ o.os, x = .ext ∨ ∃ m, x = .state m :=
          fun x hx => by
            have := hfos x (by unfold tyOs; rw [ite_eq_left hr]; exact Ctx.reachF_self _ _ _ hx)
            cases x <;> simp_all [fnOsOk]
        refine ⟨⟨fun hs => ?_, ?_⟩, hos⟩
        · rcases hos _ hs with h | ⟨_, h⟩ <;> cases h
        · have := (chk_bnd hf main.body ho (frag_fn_argsIn hf hmem)
            ((Ctx.NoRef.asCap_iff.mp (by rw [hcw]; exact hpm.1)).bnd (fnCtxW_instBnd main))).2
          rw [(chk_gle main.body ho).length]; exact this
      · -- every capability of `main` is a root instance, so its aborts end at the root
        have hroot : ∃ inst e, r.1[t]? = some inst ∧ inst.kind = .root e := by
          rcases ht with ⟨i, -, hli, -, -, hti⟩ | ⟨i, hli, -⟩
          · rcases tgt_cases hti with rfl | ⟨-, -, -, inst, h, ids, ce, j, c, s, O', h1, h2, -⟩
            · exact hcapRoot _ _ hli
            · obtain ⟨⟨e, he⟩, -⟩ := hinsts _ _ h1
              rw [he] at h2; cases h2
          · obtain ⟨_, h⟩ := lookup_real_caps hrealm (fun x hx => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact ⟨_, rfl⟩) hli
            cases h
        have hg' : Ctx.GLe p (Ctx.asCap Γa) (fnCtx p C main) := hcw ▸ hg.asCap
        rw [hctx] at hg'
        dsimp only
        rw [UTy]
        exact ⟨by
            rw [← Ctx.mdFree_asCap]
            exact mdFree_of_caps (fun x hx => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; exact .inr (.inl ⟨_, rfl⟩)) hg',
          by simp, by simp, [], [], 0, 0,
          RealW.of_noRef trivial (fun _ h => nomatch h) (fun _ _ h => nomatch h)
            (SelfFree.of_noClause fun _ h => nomatch h)
            (FinReach.of_noFin fun _ _ _ h => by simp [Ctx.ent] at h)
            (fun _ _ _ _ h => by simp [Ctx.ent] at h) (fun _ _ _ h => by simp [Ctx.ent] at h)
            (fun _ _ _ h => by simp [envAt] at h)
            (Cover.of_noCap (fun _ _ h => by simp [Ctx.ent] at h) fun _ _ h => by simp [envAt] at h)
            (Ctx.SelfU.of_noSelf (by simp)) (fun _ _ _ _ h => by simp [envInst, envAt] at h),
          hunder0 _ rfl,
          ⟨by simp [cellsOf], by simp [cellsOf]⟩,
          by simp [cellsOf], Nat.le_refl _, fun _ _ h => by simp [envInst, envAt] at h, Nat.le_refl _,
          ⟨FinAll.nil_left, FinAll.nil_left⟩, by rw [UTy]; exact hroot⟩
    · have hio : instObjs r.1 = [] := by
        rw [instObjs_eq, List.flatMap_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
        exact fieldObjs_none x (by rw [(hinsts j x hj).2.2.2]; simp)
      exact ⟨by simp [heldObjs, modeObjs, cellObjs, frameObjs, contsObjs, hio],
        by simp [heldObjs, modeObjs, cellObjs, frameObjs, contsObjs, hio]⟩
    · exact ⟨by simp [frameCaps], trivial, trivial⟩
    · intro x hx
      have := henvc x hx
      exact (hlive x).mpr ⟨_, List.getElem?_eq_getElem this⟩
    · intro x hx
      obtain ⟨inst, h1⟩ := (hlive x).mp hx
      exact ⟨inst, h1, (hinsts x inst h1).2.1⟩
    · intro x inst h caps h1 h2
      obtain ⟨⟨e, he⟩, -⟩ := hinsts x inst h1
      rw [he] at h2; cases h2
    · intro i inst h' caps' h1 hk1 hsh h2
      rw [(hinsts i inst h1).2.2.1] at h2; cases h2
    · intro pre i op cs ex post h
      match pre, h with
      | [], h => simp at h
      | [_], h => simp at h
      | _ :: _ :: _, h => simp at h
  · contradiction

/-! ## The theorem -/

theorem reach_wf {s : State} (hck : check₂ p C = true) (hf : Frag p) (h : Reach p s) :
    WfState p C s := by
  induction h with
  | init forced s hi => exact initial_wf hck hf hi
  | next s s' _ hs ih => exact (wf_step_abort ih).2 s' hs

/-- **Soundness for the fragment.** A program in `Frag` that the checker accepts under
any certificate reaches no stuck state, on any choice path, for any fuel: no monitor of core.md §4
fires. -/
theorem frag_sound (hck : check₂ p C = true) (hf : Frag p) : NeverStuck p := by
  intro s hs
  refine ⟨fun hstuck => ?_, (reach_wf hck hf hs).frozen, (reach_wf hck hf hs).noalias⟩
  have := (wf_step_abort (reach_wf hck hf hs)).1
  unfold IsStuck at hstuck
  split at hstuck
  · rename_i m d l heq; exact this m d l heq
  · exact hstuck

theorem drive_ok {s : State} (hck : check₂ p C = true) (hf : Frag p) (hs : Reach p s) :
    ∀ n m d l, frozenReport (driveS n s).1 (driveS n s).2 ≠ .violation m d l
  | 0, m, d, l, h => by
    have hz := (reach_wf hck hf hs).frozen
    have hna := (reach_wf hck hf hs).noalias
    simp [driveS, frozenReport, hz, hna] at h
  | n + 1, m, d, l, h => by
    have hwf := wf_step_abort (reach_wf hck hf hs)
    have hz := (reach_wf hck hf hs).frozen
    have hna := (reach_wf hck hf hs).noalias
    unfold driveS at h
    split at h
    · rename_i s' hn; exact drive_ok hck hf (.next s s' hs hn) n m d l h
    · simp [frozenReport, hz, hna] at h
    · rename_i m' d' l' hn; exact hwf.1 m' d' l' hn
    · simp [frozenReport, hz, hna] at h
    · simp [frozenReport, hz, hna] at h

/-- What `kw` and `weir run` observe: no run of an accepted program in the fragment ends in a
violation. -/
theorem frag_runPath (hck : check₂ p C = true) (hf : Frag p) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l := by
  intro m d l h
  unfold runPath at h
  split at h
  · simp at h
  · rename_i s hi; exact drive_ok hck hf (.init forced s hi) fuel m d l h

/-- **W₂ soundness.** A program the W₂ checker accepts under any certificate reaches no stuck
state, on any choice path, for any fuel: no monitor of core.md §4 fires. -/
theorem w2_sound (hck : check₂ p C = true) (hw : W2.inW2 p = true) : NeverStuck p :=
  frag_sound hck (.inl hw)

/-- What `kw` and `weir run` observe of a W₂ program: no run of an accepted one ends in a
violation. -/
theorem w2_runPath (hck : check₂ p C = true) (hw : W2.inW2 p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (.inl hw) fuel forced

/-- **W₃ soundness.** A Kernel W₃ program (`linear`/`once` clauses that suspend and `resume` or
`cancel` their continuation) the checker accepts under any certificate reaches no stuck state.
It rests on the W₃ step lemmas `wp_suspend` (`SuspendStep.lean`) and `eval_resume`,
`eval_cancel`, `ret_resume`, `ret_resumeRet` (`ResumeSteps.lean`). -/
theorem w3_sound (hck : check₂ p C = true) (hw : W3.inW3 p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW3 hw)

/-- No run of an accepted Kernel W₃ program ends in a violation; it rests on the same W₃ step
lemmas. -/
theorem w3_runPath (hck : check₂ p C = true) (hw : W3.inW3 p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW3 hw) fuel forced

/-- **Borrow-free W₄ soundness.** A Kernel W₄ program without borrows (`W4.inW4s`: handler
fields read, assigned and moved out through `self.f`, `with` operands, `finally`, on top of W₃) the
checker accepts under any certificate reaches no stuck state. -/
theorem w4s_sound (hck : check₂ p C = true) (hw : W4.inW4s p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4s hw)

/-- No run of an accepted borrow-free Kernel W₄ program ends in a violation. -/
theorem w4s_runPath (hck : check₂ p C = true) (hw : W4.inW4s p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4s hw) fuel forced

/-- **W₄ soundness with borrows of locals (step 5a).** A Kernel W₄ program in `W4.inW4l` (borrows
`&x` of locals and of borrow locals, reads through them `*r`, borrow locals assigned, bound by
`let` and live across calls, performs and `with`; a unit that holds a guard takes no borrow) the
checker accepts under any certificate reaches no stuck state. -/
theorem w4l_sound (hck : check₂ p C = true) (hw : W4.inW4l p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4l hw)

/-- No run of an accepted Kernel W₄ program with borrows of locals ends in a violation. -/
theorem w4l_runPath (hck : check₂ p C = true) (hw : W4.inW4l p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4l hw) fuel forced

/-- **W₄ soundness with borrows of `shared` handler state (step 5b-shared).** A Kernel W₄
program in `W4.inW4b` (`W4.inW4l`, and `&self.f` in the clause and `finally` bodies of `shared`
handlers, read through `*r`; `checkAccess` never fires on `shared` state) the checker accepts
under any certificate reaches no stuck state. -/
theorem w4b_sound (hck : check₂ p C = true) (hw : W4.inW4b p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4b hw)

/-- No run of an accepted Kernel W₄ program with borrows of `shared` handler state ends in a
violation. -/
theorem w4b_runPath (hck : check₂ p C = true) (hw : W4.inW4b p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4b hw) fuel forced

/-- **W₄ soundness with borrows of exclusive handler state in clauses (step 5b-excl).** A Kernel W₄
program in `W4.inW4e` (`W4.inW4b`, and `&self.f` in the clause bodies of exclusive handlers too:
no capability of a clause's context enters its own instance, so the borrow's epoch stays its
instance's entry count, decision W4k-1) the checker accepts under any certificate reaches no stuck
state. -/
theorem w4e_sound (hck : check₂ p C = true) (hw : W4.inW4e p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4e hw)

/-- No run of an accepted Kernel W₄ program with borrows of exclusive handler state in clauses
ends in a violation. -/
theorem w4e_runPath (hck : check₂ p C = true) (hw : W4.inW4e p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4e hw) fuel forced

/-- **W₄ soundness with borrows of exclusive handler state in `finally` (step 5b-fin).** A Kernel
W₄ program in `W4.inW4f` (`W4.inW4e`, and `&self.f` in the `finally` of an exclusive handler that
installs no `with`, `W4.finInM false true`: a perform or call entering the `finally`'s own instance kills
the borrow at the use, `Ctx.use`, decision W4m-1) the checker accepts under any certificate
reaches no stuck state. -/
theorem w4f_sound (hck : check₂ p C = true) (hw : W4.inW4f p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4f hw)

/-- No run of an accepted Kernel W₄ program with borrows of exclusive handler state in `finally`
ends in a violation. -/
theorem w4f_runPath (hck : check₂ p C = true) (hw : W4.inW4f p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4f hw) fuel forced

/-- **W₄ soundness with borrow parameters of functions (step 5c-param).** A Kernel W₄ program in
`W4.inW4p` (`W4.inW4f`, and a function's last parameter may be a borrow, whose referent lies below
the callee's cells; such a function holds no guard, and then no handler has fields) the checker
accepts under any certificate reaches no stuck state. -/
theorem w4p_sound (hck : check₂ p C = true) (hw : W4.inW4p p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4p hw)

/-- No run of an accepted Kernel W₄ program with borrow parameters of functions ends in a
violation. -/
theorem w4p_runPath (hck : check₂ p C = true) (hw : W4.inW4p p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4p hw) fuel forced

/-- **W₄ soundness with borrow results of functions (step 5c-res-a).** A Kernel W₄ program in
`W4.inW4r` (`W4.inW4p`, and a function's result may be a borrow, if the function takes no
capability; then no handler has fields) the checker accepts under any certificate reaches no stuck
state: a result is rooted in the caller through the hops its callee reached below its cells. -/
theorem w4r_sound (hck : check₂ p C = true) (hw : W4.inW4r p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4r hw)

/-- No run of an accepted Kernel W₄ program with borrow results of functions ends in a
violation. -/
theorem w4r_runPath (hck : check₂ p C = true) (hw : W4.inW4r p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4r hw) fuel forced

/-- **W₄ soundness with borrow operands that are not last (step 5c-res-b).** A Kernel W₄ program
in `W4.inW4a` (`W4.inW4r`, but a function's parameters may be borrows anywhere, and every call's
operands after its first borrow operand are atomic: a literal, `coin()`, `Name {}`, or a read or
`&` of a named local) the checker accepts under any certificate reaches no stuck state: an
evaluated borrow operand is pending while the atomic operands after it run, which leave it as it
was. -/
theorem w4a_sound (hck : check₂ p C = true) (hw : W4.inW4a p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4a hw)

/-- No run of an accepted Kernel W₄ program with borrow operands that are not last ends in a
violation. -/
theorem w4a_runPath (hck : check₂ p C = true) (hw : W4.inW4a p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4a hw) fuel forced

/-- **W₄ soundness with borrow parameters of ops and clauses (step 5c-op-a).** A Kernel W₄
program in `W4.inW4oa` (`W4.inW4a`, and op and clause parameters may be borrows, a perform's
operands after its first borrow operand atomic, a clause that takes a borrow holds no guard, and
no handler has fields once some signature has a borrow) the checker accepts under any certificate
reaches no stuck state: a clause's borrow parameter, of origin `frame`, is rooted below the
clause's watermark as a function's is below its callee's. -/
theorem w4oa_sound (hck : check₂ p C = true) (hw : W4.inW4oa p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4oa hw)

/-- No run of an accepted Kernel W₄ program with borrow parameters of ops and clauses ends in a
violation. -/
theorem w4oa_runPath (hck : check₂ p C = true) (hw : W4.inW4oa p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4oa hw) fuel forced

/-- **W₄ soundness with op results that borrow the frame (step 5c-op-b).** A Kernel W₄ program in
`W4.inW4ob` (`W4.inW4oa`, and an op's result may be a borrow, in a program then without handler
state or guards) the checker accepts under any certificate reaches no stuck state: a clause's
borrow value (`clauseOsOk`, `handedOk`: of origin `frame`) is one of the hops it reached through
its parameters, which are rooted at the perform site under the origins the result goes on with. -/
theorem w4ob_sound (hck : check₂ p C = true) (hw : W4.inW4ob p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4ob hw)

/-- No run of an accepted Kernel W₄ program with op results that borrow the frame ends in a
violation. -/
theorem w4ob_runPath (hck : check₂ p C = true) (hw : W4.inW4ob p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4ob hw) fuel forced

/-- **W₄ soundness with op results that borrow `shared` handler state (step 5c-op-c-shared).** A
Kernel W₄ program in `W4.inW4ocs` (`W4.inW4ob`, and an op's result may borrow handler state where
every handler with fields is `shared`, in a program without guards) the checker accepts under any
certificate reaches no stuck state: a field an op result borrows is rooted at the perform site by a
level whose state `opOrigins` names (`StRoot`, through `InstReach`/`InstRes`), and stays valid
while that level's capability does (`checkAccess` skips `shared` state). -/
theorem w4ocs_sound (hck : check₂ p C = true) (hw : W4.inW4ocs p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4ocs hw)

/-- No run of an accepted Kernel W₄ program with op results that borrow `shared` handler state
ends in a violation. -/
theorem w4ocs_runPath (hck : check₂ p C = true) (hw : W4.inW4ocs p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4ocs hw) fuel forced

/-- **W₄ soundness with op results that borrow exclusive handler state (step 5c-op-c-excl).** A
Kernel W₄ program in `W4.inW4oc` (`W4.inW4ocs`, or an op's result may borrow exclusive handler
state where no function takes a capability in an `exclOK` program: no handler has a `raise` clause
or a `finally`) the checker accepts under any certificate reaches no stuck state: a level whose state
stands for an exclusive instance with fields is one every use that may enter that instance kills
(`Cover`: the `with`'s `modesOk` and `loanBad`, carried as `InstModes`/`InstLoans`). -/
theorem w4oc_sound (hck : check₂ p C = true) (hw : W4.inW4oc p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4oc hw)

/-- No run of an accepted Kernel W₄ program with op results that borrow exclusive handler state
ends in a violation. -/
theorem w4oc_runPath (hck : check₂ p C = true) (hw : W4.inW4oc p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4oc hw) fuel forced

/-- **W₄ soundness with functions that take capabilities beside op results that borrow exclusive
handler state (step 5c-op-d).** A Kernel W₄ program in `W4.inW4o` (`W4.inW4oc` without its
condition on functions' capabilities) the checker accepts under any certificate reaches no stuck
state: a function's entry is covered by its call site, whose `callUse` checked the callee's modes
and loan pairs over its capability arguments (`ThenKill`, `modesOK_of_site`, `loansOK_of_site`). -/
theorem w4o_sound (hck : check₂ p C = true) (hw : W4.inW4o p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4o hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4o` ends in a violation. -/
theorem w4o_runPath (hck : check₂ p C = true) (hw : W4.inW4o p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4o hw) fuel forced

/-- **W₄ soundness with guards over borrows (step 5a′).** A Kernel W₄ program in `W4.inW4g`
(`W4.inW4o` where a guard may sit over code that borrows, in a unit that takes a borrow or beside op
results that borrow) the checker accepts under any certificate reaches no stuck state: a crossed
guard runs on the abort's own context with its locals given back, which `Ctx.Le`, `Ctx.restore`
and `Ctx.prune` keep realized (decision 799), and is bounded since `chk` keeps every held borrow
local held with origins only fewer (`chk_held`). -/
theorem w4g_sound (hck : check₂ p C = true) (hw : W4.inW4g p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4g hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4g` ends in a violation. -/
theorem w4g_runPath (hck : check₂ p C = true) (hw : W4.inW4g p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4g hw) fuel forced

/-- **W₄ soundness with `finally` beside op results that borrow exclusive handler state (decision
614's item).** A Kernel W₄ program in `W4.inW4n` (`W4.inW4g`, where an op result may borrow
exclusive handler state in a program whose handlers have a `finally`; only a `raise` clause still
keeps them apart) the checker accepts under any certificate reaches no stuck state: `finally` runs,
on the way out and as cleanup, above what `check₂` left after its use (`finUse`, `finArrs`), which
kills every borrow of exclusive state its capabilities may enter and was handed none (`FinCover`,
`avoid_of_fin`); its own entry is covered by its instance's modes and loans (`cover_finEnv`). -/
theorem w4n_sound (hck : check₂ p C = true) (hw : W4.inW4n p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4n hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4n` ends in a violation. -/
theorem w4n_runPath (hck : check₂ p C = true) (hw : W4.inW4n p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4n hw) fuel forced

/-- **W₄ soundness with `match &x {…}` of a local (step 6a, decision 686).** A Kernel W₄
program in `W4.inW4m` (`W4.inW4n` whose code may match a local by borrow where no function, op or
clause signature has a borrow) the checker accepts under any certificate reaches no stuck state:
the arm's binders are borrows of the payloads of the variant the local's cell holds, rooted at the
local's level and variant node (`PayRoot`), and a write that could change the variant kills them
first (`VarOK`, `Ctx.retire`). -/
theorem w4m_sound (hck : check₂ p C = true) (hw : W4.inW4m p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4m hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4m` ends in a violation. -/
theorem w4m_runPath (hck : check₂ p C = true) (hw : W4.inW4m p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4m hw) fuel forced

/-- **W₄ soundness with `match &mut x {…}` and `*b = e` (step 6b).** A Kernel W₄ program in
`W4.inW4mb` (`W4.inW4m` whose code may also match a local by `&mut` where no signature has a
borrow) the checker accepts under any certificate reaches no stuck state: a `&mut` binder holds a
borrow into a payload of the local's enum (`CellRooted.mu`, `PayRoot`), and `*b = e` writes that
payload, keeping the enum's variant and type, so every borrow into it stays valid (`VarOK`). -/
theorem w4mb_sound (hck : check₂ p C = true) (hw : W4.inW4mb p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mb hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mb` ends in a violation. -/
theorem w4mb_runPath (hck : check₂ p C = true) (hw : W4.inW4mb p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mb hw) fuel forced

/-- **W₄ soundness with `match &*o {…}` through a borrow local (step 6c).** A Kernel W₄ program in
`W4.inW4mc` (`W4.inW4mb` whose code may also match by `&` through a borrow local where no handler
has fields, and no parameter may hold a payload borrow) the checker accepts under any certificate
reaches no stuck state: a binder borrows a payload of the enum in the cell the borrow local
reaches, a local's (`PayRoot`) or one below the watermark (`OutPay`: origins `ext`/`frame` and
`variantOut`; the cell's variant is unchanged while the activation runs, `StoreAgree (· < w)`), and
no such borrow leaves the activation (no exit admits `variantOut`, no operand may hold one). -/
theorem w4mc_sound (hck : check₂ p C = true) (hw : W4.inW4mc p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mc hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mc` ends in a violation. -/
theorem w4mc_runPath (hck : check₂ p C = true) (hw : W4.inW4mc p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mc hw) fuel forced

/-- **W₄ soundness with `match &self.f {…}` (step 6d).** A Kernel W₄ program in `W4.inW4md`
(`W4.inW4mc` whose code may also match a field of `self` by borrow, in a program whose handlers
with fields are `shared` and have no `finally`) the checker accepts under any certificate reaches
no stuck state: such a `self` is a clause's (`SelfReal`: a `finally`'s `self` belongs to a handler
with one), whose non-unique path `check₂` lets bind no payload (`nu`), and the field is present
(`FieldInv`: only `finally` moves one out). -/
theorem w4md_sound (hck : check₂ p C = true) (hw : W4.inW4md p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4md hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4md` ends in a violation. -/
theorem w4md_runPath (hck : check₂ p C = true) (hw : W4.inW4md p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4md hw) fuel forced

/-- **W₄ soundness with borrow results of functions beside capabilities (step 5c-res-c).** A
Kernel W₄ program in `W4.inW4me` (`W4.inW4md` whose functions may return a borrow whatever
capabilities they take, with handler fields beside such results) the checker accepts under any
certificate reaches no stuck state: a function's borrow result of a capability's state is a field
of an instance that capability's instance enters, rooted at the call site by a level whose state
`callBorrows` names (`CallRes`, the analogue of an op result's `ResRoot`). -/
theorem w4me_sound (hck : check₂ p C = true) (hw : W4.inW4me p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4me hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4me` ends in a violation. -/
theorem w4me_runPath (hck : check₂ p C = true) (hw : W4.inW4me p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4me hw) fuel forced

/-- **W₄ soundness with `match &self.f {…}` of an exclusive handler without `finally` (step 6d).** A
Kernel W₄ program in `W4.inW4mf` (`W4.inW4me` whose code may also match a field of an exclusive
handler's `self` by borrow, where no handler with fields has a `finally` and no parameter may hold a
payload borrow) the checker accepts under any certificate reaches no stuck state: a binder borrows
the field's payload (`FPayRoot`) at the instance's clause-entry count, which no later clause entry
keeps (`Ctx.hit`), and a write of the field retires it (`Ctx.retire`); the field stays present
(`FieldInv`) and in the variant (`FVarOK`). -/
theorem w4mf_sound (hck : check₂ p C = true) (hw : W4.inW4mf p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mf hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mf` ends in a violation. -/
theorem w4mf_runPath (hck : check₂ p C = true) (hw : W4.inW4mf p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mf hw) fuel forced

/-- **W₄ soundness with `match &self.f {…}` of an exclusive handler with `finally` (step 6d).** A
Kernel W₄ program in `W4.inW4mg` (`W4.inW4mf` whose code may also match a field of `self` by borrow
where every handler with fields and a `finally` is exclusive, its `finally` may borrow `self`
(`W4.finBm`) and one of its clauses names the field, `W4.finG`) the checker accepts under any
certificate reaches no stuck state: every instance an activation may enter has the fields its
clauses name (`PresEnv`, a field of `CellRooted`) unless the context binds that instance's
`finally` `self`, whose uses entering it passed `Ctx.reentryOk` (`ThenKill`'s `FinOwned`). -/
theorem w4mg_sound (hck : check₂ p C = true) (hw : W4.inW4mg p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mg hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mg` ends in a violation. -/
theorem w4mg_runPath (hck : check₂ p C = true) (hw : W4.inW4mg p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mg hw) fuel forced

/-- **W₄ soundness with handler fields beside borrow parameters, apart by type (decision 794).** A
Kernel W₄ program in `W4.inW4mh` (`W4.inW4mg` whose handlers may have fields beside a borrow
parameter where no function or op parameter may hold a borrow of a field's type, `W4.fieldsApart`)
the checker accepts under any certificate reaches no stuck state: it is in `W4.inW4mi`, whose code
then takes `&self.f` of any field (`W4.fieldB`). -/
theorem w4mh_sound (hck : check₂ p C = true) (hw : W4.inW4mh p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mh hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mh` ends in a violation. -/
theorem w4mh_runPath (hck : check₂ p C = true) (hw : W4.inW4mh p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mh hw) fuel forced

/-- **W₄ soundness with handler fields beside borrow parameters, apart by code (decision 795).** A
Kernel W₄ program in `W4.inW4mi` (`W4.inW4mh` without `W4.fieldsApart`: its code takes `&self.f`
only of fields of no type a function or op parameter may hold a borrow of, `W4.argsIn` at
`W4.fieldB`) the checker accepts under any certificate reaches no stuck state: a borrow of a field
records that its field is one (`LocRooted`'s field cases), so a borrow operand, of a type its
parameter's, is never rooted at a field, at any depth, and is a chain of cells below the callee
(`extS_of_valW`, `DoneW.of_valW`). -/
theorem w4mi_sound (hck : check₂ p C = true) (hw : W4.inW4mi p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mi hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mi` ends in a violation. -/
theorem w4mi_runPath (hck : check₂ p C = true) (hw : W4.inW4mi p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mi hw) fuel forced

/-- **W₄ soundness with `match &*o {…}` beside handler fields no code borrows (decision 796).** A
Kernel W₄ program in `W4.inW4mj` (`W4.inW4mi` whose code may also match through a borrow local
beside fields of which code takes no `&self.f`, `W4.mtJ`) the checker accepts under any certificate
reaches no stuck state: a borrow of a field records a field `W4.fieldB` admits (`LocRooted`'s field
cases), so the scrutinee's referent is a cell, as where no handler has fields (`eval_matchRef`). -/
theorem w4mj_sound (hck : check₂ p C = true) (hw : W4.inW4mj p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mj hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mj` ends in a violation. -/
theorem w4mj_runPath (hck : check₂ p C = true) (hw : W4.inW4mj p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mj hw) fuel forced

/-- **W₄ soundness with payload borrows as operands (decision 797).** A Kernel W₄ program in
`W4.inW4mk` (`W4.inW4mj` whose by-borrow `match`es of a local or through a borrow local need not
that no parameter may hold a payload borrow, only that such a parameter is a function's or op's last,
`W4.mtL`, `W4.payLast`) the checker accepts under any certificate reaches no stuck state: a borrow
operand into a payload is a chain's last hop, a payload of a cell below the callee holding the
borrowed variant (`ExtR`'s payload case), recorded among the callee's hops (`Hop.pay`, keyed by
location) and rooted in the caller under the result's origins (`CallHops`, `hop_rooted`), and is
never pending: it is the last operand (`ret_args`, `thenTy_payLast`). -/
theorem w4mk_sound (hck : check₂ p C = true) (hw : W4.inW4mk p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4mk hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4mk` ends in a violation. -/
theorem w4mk_runPath (hck : check₂ p C = true) (hw : W4.inW4mk p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4mk hw) fuel forced

/-- **Progress and preservation on Kernel W₄ (`wf_step_loan`, step 7).** For a program in
`W4.inW4` (Kernel W₄ as proved, decision 798) a well-typed state is not stuck and its successor is
well typed: `wf_step_abort`, whose `WfState` carries `Frag p` (`frag_of_inW4`). -/
theorem wf_step_loan {s : State} (_hw : W4.inW4 p = true) (hwf : WfState p C s) :
    (∀ m d l, step s ≠ .stuck m d l) ∧ (∀ s', step s = .next s' → WfState p C s') :=
  wf_step_abort hwf

/-- **Kernel W₄ soundness (step 7, decision 798).** A Kernel W₄ program in `W4.inW4` (the
fragment the steps above reach, inside the syntax `W4.inW4k` by `W4.inW4k_of_inW4`) the checker
accepts under any certificate reaches no stuck state. -/
theorem w4_sound (hck : check₂ p C = true) (hw : W4.inW4 p = true) : NeverStuck p :=
  frag_sound hck (frag_of_inW4 hw)

/-- No run of an accepted Kernel W₄ program in `W4.inW4` ends in a violation. -/
theorem w4_runPath (hck : check₂ p C = true) (hw : W4.inW4 p = true) (fuel : Nat)
    (forced : List Bool) : ∀ m d l, (runPath p fuel forced).1 ≠ .violation m d l :=
  frag_runPath hck (frag_of_inW4 hw) fuel forced

end KW.Soundness
