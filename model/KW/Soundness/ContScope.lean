/-
The scope steps of suspension (W₃): `suspend` moves the frames down to the first `withBody i` into
a continuation and pushes the clause, whose logical stack inlines the continuation's frames below
it (a W₂ clause entry above the perform site); `resume`/`cancel` puts the frames back above a
`resumeRet` bridge, whose logical stack has the ghost `withBody i` in place of the clause.
-/
module

public import KW.Soundness.Code

@[expose] public section

namespace KW.Soundness

open KW.W2

/-! ## The logical stack across a change of the continuations -/

/-- The same logical stack in another store, whose clauses' binders hold the continuations they
held where the stack expands them (`hfwd`) and no new fresh one (`hback`). -/
theorem expand_transfer {s s' : State} {k L : List Frame}
    (hlen : s.cells.length ≤ s'.cells.length)
    (hback : ∀ f F, ClauseAlloc s f → FreshAt s' f F → FreshAt s f F)
    (hfwd : ∀ f F, f ∈ L → FreshAt s f F → FreshAt s' f F) (h : Expand s k L) :
    Expand s' k L := by
  induction h with
  | nil => exact .nil
  | plain h1 h2 h3 _ ih =>
    exact .plain h1 (fun F hF => h2 F (hback _ F h3 hF)) (h3.mono hlen)
      (ih fun f F hf => hfwd f F (List.mem_cons_of_mem _ hf))
  | bridge h1 h2 h3 _ ih =>
    exact .bridge h1 (fun F hF => h2 F (hback _ F h3 hF)) (h3.mono hlen)
      (ih fun f F hf => hfwd f F (by simp [hf]))
  | fresh h1 h2 _ _ ih1 ih2 =>
    exact .fresh (hfwd _ _ List.mem_cons_self h1) (h2.mono hlen)
      (ih1 fun f F hf => hfwd f F (by simp [hf])) (ih2 fun f F hf => hfwd f F (by simp [hf]))

theorem getLast?_cons_of {f g : Frame} {F : List Frame} (h : F.getLast? = some f) :
    (g :: F).getLast? = some f := by
  cases F with
  | nil => simp at h
  | cons a F => rw [List.getLast?_cons_cons]; exact h

theorem expand_split_aux {s : State} {k m L : List Frame} (h : Expand s m L) :
    ∀ F, m = F ++ k → (∀ f, F.getLast? = some f → (∀ cs, f ≠ .cells cs) ∧
      (∀ i op cs ex, f ≠ .clause i op cs ex) ∧ (∀ i l cn, f ≠ .resumeRet i l cn)) →
      ∃ LF Lk, L = LF ++ Lk ∧ Expand s F LF ∧ Expand s k Lk := by
  induction h with
  | nil =>
    intro F hm _
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hm.symm
    exact ⟨[], [], rfl, .nil, .nil⟩
  | @plain f k' L' h1 h2 h3 hk ih =>
    intro F hm hl
    cases F with
    | nil => subst hm; exact ⟨[], _, rfl, .nil, .plain h1 h2 h3 hk⟩
    | cons g F' =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨LF, Lk, rfl, hF, hK⟩ := ih F' rfl fun f hf => hl f (getLast?_cons_of hf)
      exact ⟨f :: LF, Lk, rfl, .plain h1 h2 h3 hF, hK⟩
  | @bridge i l cn CP op cs ex k0 L0 hCP h2 h3 hk ih =>
    intro F hm hl
    cases F with
    | nil => subst hm; exact ⟨[], _, rfl, .nil, .bridge hCP h2 h3 hk⟩
    | cons g F' =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      -- the bridge does not end inside `F`: its last frame is no scope end and no clause
      have hlast : ∀ f ∈ CP, F' ≠ [] → (∃ A, CP = F' ++ A) ∨ F' = CP → False := by
        intro _ _ hne hpre
        obtain ⟨x, hx⟩ : ∃ x, F'.getLast? = some x := by
          cases hF : F'.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hF) hne
          | some x => exact ⟨x, rfl⟩
        have hxF : x ∈ F' := List.mem_of_getLast? hx
        have hxC : x ∈ CP := by
          rcases hpre with ⟨A, rfl⟩ | rfl
          · exact List.mem_append_left _ hxF
          · exact hxF
        obtain ⟨cs', rfl⟩ := hCP x hxC
        exact (hl _ (getLast?_cons_of hx)).1 cs' rfl
      have hne : F' ≠ [] := by
        rintro rfl
        exact (hl _ rfl).2.2 i l cn rfl
      rcases List.append_eq_append_iff.mp hm with ⟨a', hF', ha'⟩ | ⟨c', hCP', -⟩
      · cases a' with
        | nil =>
          simp only [List.append_nil] at hF'
          subst hF'
          obtain ⟨x, hx⟩ : ∃ x, F'.getLast? = some x := by
            cases hF : F'.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.mp hF) hne
            | some x => exact ⟨x, rfl⟩
          exact hlast x (List.mem_of_getLast? hx) hne (.inr rfl) |>.elim
        | cons y a'' =>
          simp only [List.cons_append, List.cons.injEq] at ha'
          obtain ⟨rfl, rfl⟩ := ha'
          subst hF'
          obtain ⟨LF, Lk, rfl, hF, hK⟩ := ih a'' rfl fun f hf => by
            refine hl f (getLast?_cons_of ?_)
            rw [List.getLast?_append, List.getLast?_cons, hf]; rfl
          exact ⟨.resumeRet i l cn :: .withBody i :: LF, Lk, rfl, .bridge hCP h2 h3 hF, hK⟩
      · obtain ⟨x, hx⟩ : ∃ x, F'.getLast? = some x := by
          cases hF : F'.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hF) hne
          | some x => exact ⟨x, rfl⟩
        exact (hlast x (by rw [hCP']; exact List.mem_append_left _ (List.mem_of_getLast? hx)) hne
          (.inl ⟨c', hCP'⟩)).elim
  | @fresh f F0 k' LF0 L0 h1 h2 hF0 hk _ ih2 =>
    intro F hm hl
    cases F with
    | nil => subst hm; exact ⟨[], _, rfl, .nil, .fresh h1 h2 hF0 hk⟩
    | cons g F' =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨LF, Lk, rfl, hF, hK⟩ := ih2 F' rfl fun f hf => hl f (getLast?_cons_of hf)
      exact ⟨f :: LF0 ++ LF, Lk, by simp, .fresh h1 h2 hF0 hF, hK⟩

/-- A logical stack splits where a frame that starts or ends no bridge does. -/
theorem expand_split {s : State} : ∀ {F k L : List Frame}, Expand s (F ++ k) L →
    (∀ f, F.getLast? = some f → (∀ cs, f ≠ .cells cs) ∧ (∀ i op cs ex, f ≠ .clause i op cs ex) ∧
      (∀ i l cn, f ≠ .resumeRet i l cn)) →
    ∃ LF Lk, L = LF ++ Lk ∧ Expand s F LF ∧ Expand s k Lk :=
  fun h hl => expand_split_aux h _ rfl hl

/-- Frames on top of both logical stacks. -/
theorem expand_append {s : State} {k Lk : List Frame} (hk : Expand s k Lk) {m L : List Frame}
    (h : Expand s m L) : Expand s (m ++ k) (L ++ Lk) := by
  induction h with
  | nil => exact hk
  | plain h1 h2 h3 _ ih => exact .plain h1 h2 h3 ih
  | bridge h1 h2 h3 _ ih =>
    simpa using (Expand.bridge h1 h2 h3 ih : Expand s _ _)
  | fresh h1 h2 hF _ _ ih2 => simpa using (Expand.fresh h1 h2 hF ih2 : Expand s _ _)

/-- A clause binder holds one continuation. -/
theorem freshAt_det {s : State} {f : Frame} {F F' : List Frame} (h : FreshAt s f F)
    (h' : FreshAt s f F') : F = F' := by
  obtain ⟨i, op, cs, ex, b, c, rfl, -, hb, ⟨cell, hc, hv⟩, hF⟩ := h
  obtain ⟨i', op', cs', ex', b', c', he, -, hb', ⟨cell', hc', hv'⟩, hF'⟩ := h'
  simp only [Frame.clause.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hb] at hb'; cases hb'
  rw [hc] at hc'; cases hc'
  rw [hv] at hv'; cases hv'
  rw [hF] at hF'
  simp only [Option.some.injEq, Cont.mk.injEq] at hF'
  exact hF'.1

/-- A fresh clause expands to itself above its continuation's frames. -/
theorem expand_cons_fresh {s : State} {f : Frame} {F k L : List Frame} (h : Expand s (f :: k) L)
    (hf : FreshAt s f F) :
    ∃ LF Lk, L = f :: LF ++ Lk ∧ Expand s F LF ∧ Expand s k Lk ∧ ClauseAlloc s f := by
  generalize hx : f :: k = x at h
  cases h with
  | nil => cases hx
  | plain _ h2 _ _ => injection hx with h1 _; subst h1; exact absurd hf (h2 F)
  | bridge =>
    injection hx with h1 _; subst h1
    obtain ⟨_, _, _, _, _, _, he, _⟩ := hf; cases he
  | fresh h1 h2 hF hk =>
    injection hx with e1 e2; subst e1 e2
    obtain rfl := freshAt_det hf h1
    exact ⟨_, _, rfl, hF, hk, h2⟩

/-- A logical stack ends with the frame its stack ends with, if that is no clause. -/
theorem expand_concat {s : State} {f : Frame} (hf : ∀ i op cs ex, f ≠ .clause i op cs ex)
    {m L : List Frame} (h : Expand s m L) : ∀ m0, m = m0 ++ [f] → ∃ L0, L = L0 ++ [f] := by
  induction h with
  | nil => intro m0 hm; simp at hm
  | @plain g k L' _ _ _ hk ih =>
    intro m0 hm
    cases m0 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases hk
      exact ⟨[], rfl⟩
    | cons g' m1 =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨L0, rfl⟩ := ih m1 hm.2
      exact ⟨g :: L0, rfl⟩
  | @bridge i l cn CP op cs ex k0 L0 _ _ _ _ ih =>
    intro m0 hm
    cases m0 with
    | nil => simp at hm
    | cons g' m1 =>
      simp only [List.cons_append, List.cons.injEq] at hm
      rcases List.eq_nil_or_concat k0 with rfl | ⟨m2, x, rfl⟩
      · have := congrArg List.getLast? hm.2
        simp at this
        exact absurd this.symm (hf i op cs ex)
      · simp only [List.concat_eq_append] at hm ih
        have := congrArg List.getLast? hm.2
        rw [show CP ++ Frame.clause i op cs ex :: (m2 ++ [x]) =
          (CP ++ Frame.clause i op cs ex :: m2) ++ [x] by simp] at this
        simp only [List.getLast?_concat, Option.some.injEq] at this
        subst this
        obtain ⟨L1, rfl⟩ := ih m2 rfl
        exact ⟨.resumeRet i l cn :: .withBody i :: L1, rfl⟩
  | @fresh g F0 k LF0 L' h1 _ _ _ _ ih2 =>
    intro m0 hm
    cases m0 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      obtain ⟨i, op, cs, ex, _, _, he, _⟩ := h1
      exact absurd he (hf i op cs ex)
    | cons g' m1 =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨L0, rfl⟩ := ih2 m1 hm.2
      exact ⟨g :: LF0 ++ L0, by simp⟩

/-- An instance runs `op` by a suspending clause however its loan and entries change. -/
theorem suspAt_upd {insts : List Inst} {i j : Nat} {op : String} {f : Inst → Inst}
    (hf : ∀ x, (f x).kind = x.kind) : SuspAt (upd insts i f) j op ↔ SuspAt insts j op := by
  constructor
  · rintro ⟨inst, h, caps, cl, h1, h2, h3, h4⟩
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some h1
    have : inst.kind = b.kind := by
      by_cases hj : j = i
      · rw [hb1 hj, hf]
      · rw [hb2 hj]
    exact ⟨b, h, caps, cl, hb, this ▸ h2, h3, h4⟩
  · rintro ⟨inst, h, caps, cl, h1, h2, h3, h4⟩
    refine ⟨if j = i then f inst else inst, h, caps, cl, ?_, ?_, h3, h4⟩
    · rw [getElem?_upd, h1]; split <;> rfl
    · split
      · rw [hf]; exact h2
      · exact h2

/-! ## Scope across frames that keep nothing in scope -/

theorem live_insert {insts : List Inst} {x : Nat} {A X B : List Frame}
    (hX : ∀ f ∈ X, liveFree f = true) : Live insts (A ++ X ++ B) x ↔ Live insts (A ++ B) x := by
  have hw : ∀ j, Frame.withOuter j ∉ X := fun j h => by simpa [liveFree] using hX _ h
  have hf : ∀ j v, Frame.finally j v ∉ X := fun j v h => by simpa [liveFree] using hX _ h
  unfold Live
  simp only [List.mem_append]
  simp [hw, hf]
theorem scoped_insert {insts : List Inst} {X B : List Frame} (hX : ∀ f ∈ X, liveFree f = true)
    (hXB : Scoped insts (X ++ B)) : ∀ {A : List Frame}, Scoped insts (A ++ B) →
      Scoped insts (A ++ X ++ B)
  | [], _ => by simpa using hXB
  | f :: A, ⟨h1, h2, h3⟩ => by
    have hl : ∀ x, Live insts (A ++ X ++ B) x ↔ Live insts (A ++ B) x := fun _ => live_insert hX
    refine ⟨fun x hx => (hl x).mpr (h1 x hx), ?_, scoped_insert hX hXB h3⟩
    cases f <;> simp only [FrameScoped] at h2 ⊢
    case withBody j =>
      exact List.mem_append.mpr ((List.mem_append.mp h2).imp
        (fun h => List.mem_append.mpr (.inl h)) id)
    all_goals
      obtain ⟨hn, inst, hd, caps, hi, hkd, hc⟩ := h2
      exact ⟨fun h => hn ((hl _).mp h), inst, hd, caps, hi, hkd, fun x hx => (hl x).mpr (hc x hx)⟩

/-! ## Suspending -/

/-- `suspend` moves the frames down to `i`'s `with` body into a continuation and enters the
clause, which holds it: the logical stack is a W₂ clause entry above the perform site. -/
theorem inv_suspend {s s' : State} {i : Nat} {inst : Inst} {h : HandlerDecl} {caps : List Nat}
    {op : String} {cs : List Nat} {ex : Bool} {vs : List Value} {env : Env} {pre post : List Frame}
    (hsc : ScopeInv { s with k := .args [] vs env (.perform i op) :: s.k, mode := .ret .unit })
    (hk : s.k = pre ++ .withBody i :: post) (_hpre : ∀ f ∈ pre, f ≠ .withBody i)
    (hii : s.insts[i]? = some inst) (hkind : inst.kind = .user h caps)
    (hi : s'.insts = upd s.insts i (enterInst ex))
    (hk' : s'.k = .clause i op cs ex :: post)
    (hcells : ∀ b < s.cells.length, s'.cells[b]? = s.cells[b]?)
    (hlen : s.cells.length ≤ s'.cells.length)
    (hnew : ∀ b cell c, s.cells.length ≤ b → s'.cells[b]? = some cell → cell.val = some (.cont c) →
      c = s.conts.length)
    (hn : s'.conts = s.conts ++ [⟨some (pre ++ [.withBody i]), i, .fresh⟩])
    (hfresh : FreshAt s' (.clause i op cs ex) (pre ++ [.withBody i]))
    (halloc : ∀ c ∈ cs, c < s'.cells.length)
    (hmode : ∀ x ∈ modeCaps s'.mode, x ∈ caps) (hp : s'.prog = s.prog)
    (hobj : ∀ (o : Nat) (ob : Obj), s.objs[o]? = some ob → ∃ ob' : Obj, s'.objs[o]? = some ob' ∧
      ob'.ty = ob.ty) : ScopeInv s' := by
  obtain ⟨L, hE, hV, hci, hG⟩ := hsc
  simp only at hE hci hG
  rw [hk] at hE
  obtain ⟨L1, rfl, hE1⟩ := expand_cons_plain hE (plainF_of (.inl rfl) fun _ _ _ h => nomatch h)
  obtain ⟨LF, Lpost, rfl, hEF, hEp⟩ := expand_split (F := pre ++ [.withBody i]) (k := post)
    (by simpa using hE1) fun f hf => by
      simp only [List.getLast?_concat, Option.some.injEq] at hf
      subst hf
      exact ⟨(fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  have hcl : ∀ c x, s.conts[c]? = some x → s'.conts[c]? = some x := fun c x h => by
    rw [hn, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have hsusp : ∀ j op', SuspAt s'.insts j op' ↔ SuspAt s.insts j op' := fun j op' => by
    rw [hi]; exact suspAt_upd fun _ => rfl
  -- an old clause's binder is an old cell, holding an old continuation
  have hback : ∀ f F, ClauseAlloc s f → FreshAt s' f F → FreshAt s f F := by
    rintro f F hA ⟨j, op', cs', ex', b, c, rfl, hs, hb, ⟨cell, hc, hv⟩, hF⟩
    have hbl : b < s.cells.length := hA j op' cs' ex' rfl b (List.mem_of_getLast? hb)
    rw [hcells b hbl] at hc
    have hcl' := hG b cell c hc hv
    rw [hn, List.getElem?_append_left hcl'] at hF
    exact ⟨j, op', cs', ex', b, c, rfl, (hsusp j op').mp hs, hb, ⟨cell, hc, hv⟩, hF⟩
  have hfwd : ∀ f F, FreshAt s f F → FreshAt s' f F := by
    rintro f F ⟨j, op', cs', ex', b, c, rfl, hs, hb, ⟨cell, hc, hv⟩, hF⟩
    rw [← hcells b (List.getElem?_eq_some_iff.mp hc).1] at hc
    exact ⟨j, op', cs', ex', b, c, rfl, (hsusp j op').mpr hs, hb, ⟨cell, hc, hv⟩, hcl c _ hF⟩
  refine ⟨.clause i op cs ex :: LF ++ Lpost, ?_, ?_, fun c F j hc => ?_, fun b cell c hc hv => ?_⟩
  · rw [hk']
    exact .fresh hfresh (fun _ _ _ _ he => by cases he; exact halloc)
      (expand_transfer (s := { s with k := _, mode := .ret .unit }) hlen
        (fun f F hA hF => hback f F hA hF) (fun f F _ hF => hfwd f F hF) hEF)
      (expand_transfer (s := { s with k := _, mode := .ret .unit }) hlen
        (fun f F hA hF => hback f F hA hF) (fun f F _ hF => hfwd f F hF) hEp)
  · exact invV_enter (s := { s with k := _, mode := .ret .unit }) (s' := { s' with k := _ })
      (push := []) hV rfl rfl (by simp [frameCaps, thenCaps])
      (hV.ambient.stack.1 i (by simp [frameCaps, thenCaps])) hii hkind hi rfl (by simp) hmode
      ⟨hp, hobj, hlen⟩
  · rw [hi, length_upd]
    by_cases hlt : c < s.conts.length
    · exact hci c F j (by rw [hn, List.getElem?_append_left hlt] at hc; exact hc)
    · rw [hn, List.getElem?_append_right (by omega)] at hc
      cases hcc : c - s.conts.length with
      | zero =>
        rw [hcc] at hc
        simp only [List.getElem?_cons_zero, Option.some.injEq, Cont.mk.injEq] at hc
        rw [← hc.2.1]; exact (List.getElem?_eq_some_iff.mp hii).1
      | succ m => rw [hcc] at hc; simp at hc
  · rw [hn, List.length_append]
    by_cases hb : b < s.cells.length
    · rw [hcells b hb] at hc
      have := hG b cell c hc hv; simp; omega
    · have := hnew b cell c (by omega) hc hv; simp; omega

/-! ## Resuming -/

/-- `resume`/`cancel` (W₃): the continuation's frames `LF0 ++ [withBody i]`, which the logical
stack had below the clause, go back on top above the bridge, whose ghost `withBody i` stands for
the clause; the clause gives its loan back. -/
theorem invV_resume {s s' : State} {i : Nat} {op : String} {cs : List Nat} {ex l cn : Bool}
    {pre CP LF0 Lrest : List Frame} (hsc : ScopeV s)
    (hk : s.k = pre ++ CP ++ .clause i op cs ex :: LF0 ++ .withBody i :: Lrest)
    (hpre : ∀ f ∈ pre, ∀ j op cs ex, f ≠ .clause j op cs ex)
    (hCP : ∀ f ∈ CP, ∃ cs', f = .cells cs')
    (hi : s'.insts = upd s.insts i fun x => { x with loan := false })
    (hk' : s'.k = LF0 ++ .withBody i :: .resumeRet i l cn :: .withBody i :: Lrest)
    (hmode : modeCaps s'.mode = []) (hkept : StoreKept s s') : ScopeV s' := by
  obtain ⟨⟨hst, hmo, hac, hbe⟩, ⟨hlo, hab⟩, hfl⟩ := hsc
  have hsame : InstsSame s.insts s'.insts := hi ▸ instsSame_upd _ _ (fun _ => rfl)
  have hX : ∀ f ∈ [Frame.resumeRet i l cn, .withBody i], liveFree f = true := by
    simp [liveFree]
  have ek : s.k = (pre ++ CP ++ [.clause i op cs ex]) ++ ((LF0 ++ [.withBody i]) ++ Lrest) := by
    rw [hk]; simp
  have ek' : s'.k = (LF0 ++ [.withBody i]) ++ [.resumeRet i l cn, .withBody i] ++ Lrest := by
    rw [hk']; simp
  rw [ek] at hst
  have hAB := scoped_append hst
  have hwb : Scoped s.insts (Frame.withBody i :: Lrest) := by
    have := scoped_append (pre := LF0) (k := Frame.withBody i :: Lrest) (by simpa using hAB)
    exact this
  have hXB : Scoped s.insts ([Frame.resumeRet i l cn, .withBody i] ++ Lrest) :=
    ⟨by simp [frameCaps], trivial, hwb⟩
  have hlive : ∀ x, Live s'.insts s'.k x ↔ Live s.insts ((LF0 ++ [.withBody i]) ++ Lrest) x :=
    fun x => by rw [ek', live_insert hX, live_same hsame]
  have hlive0 : ∀ x, Live s.insts ((LF0 ++ [.withBody i]) ++ Lrest) x → Live s.insts s.k x :=
    fun x h => by rw [ek]; exact live_append h
  have hii : ∃ a, s.insts[i]? = some a := by
    obtain ⟨a, h1, -⟩ := hac i (hlive0 i (live_append (pre := LF0 ++ [.withBody i])
      (.inr (.inl hwb.2.1))))
    exact ⟨a, h1⟩
  -- frames below the old clause: `CP`, then the logical stack's own frames
  have hold : ∀ f ∈ pre ++ CP, ∀ j op cs ex, f ≠ .clause j op cs ex := by
    intro f hf j op' cs' ex' he
    rcases List.mem_append.mp hf with hf | hf
    · exact hpre f hf j op' cs' ex' he
    · obtain ⟨cs'', rfl⟩ := hCP f hf; cases he
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [ek']
    exact scoped_same hsame (scoped_insert hX hXB hAB)
  · intro x hx; rw [hmode] at hx; cases hx
  · intro x hx
    obtain ⟨a, h1, h2⟩ := hac x (hlive0 x ((hlive x).mp hx))
    refine ⟨if x = i then { a with loan := false } else a, ?_, ?_⟩
    · rw [hi, getElem?_upd, h1]; split <;> rfl
    · split <;> exact h2
  · intro x a h' cs' h1 h2 y hy
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
    exact hbe x b h' cs' hb (this.trans h2) y hy
  · intro x a h' caps' h1 hk1 hsh h2
    obtain ⟨b, hb, hb1, hb2⟩ := getElem?_upd_some (hi ▸ h1)
    by_cases hx : x = i
    · rw [hb1 hx] at h2; cases h2
    · rw [hb2 hx] at h2 hk1
      obtain ⟨op', cs', ex', hm⟩ := hlo x b h' caps' hb hk1 hsh h2
      rw [ek] at hm
      refine ⟨op', cs', ex', ?_⟩
      rw [ek']
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with ((hm | hm) | hm) | (hm | hm) | hm
      · exact (hpre _ hm x op' cs' ex' rfl).elim
      · obtain ⟨cs'', h⟩ := hCP _ hm; cases h
      · simp only [Frame.clause.injEq] at hm; exact absurd hm.1 hx
      · exact .inl (.inl (.inl hm))
      · cases hm
      · exact .inr hm
  · intro pre' j op' cs' ex' post' hs
    rw [hk'] at hs
    have hs' : (LF0 ++ [.withBody i]) ++ Frame.resumeRet i l cn :: .withBody i :: Lrest =
        pre' ++ Frame.clause j op' cs' ex' :: post' := by
      rw [List.append_assoc, List.singleton_append]; exact hs
    -- the old stack's facts, for a clause of `Lrest` or of the continuation's frames
    have hrest : ∀ (P Q : List Frame), (∀ f ∈ pre', f ∈ P ∨ f = .resumeRet i l cn ∨
          f = .withBody i) →
        s.k = P ++ Frame.clause j op' cs' ex' :: Q → .clause i op cs ex ∈ P →
        ∃ N, j < N ∧ N ≤ s'.insts.length ∧
          (∀ f ∈ pre', ∀ x ∈ frameCaps f ++ frameInst f, x < j ∨ N ≤ x) ∧
          (∀ x ∈ modeCaps s'.mode, x < j ∨ N ≤ x) ∧
          (∀ (x : Nat) inst h caps, N ≤ x → s'.insts[x]? = some inst →
            inst.kind = .user h caps → ∀ y ∈ caps, y < j ∨ N ≤ y) := by
      intro P Q hP hsk hcl
      obtain ⟨N, h1, h2, h3, -, h5⟩ := hab P j op' cs' ex' Q hsk
      have hiN := h3 _ hcl i (by simp [frameInst])
      refine ⟨N, h1, by rw [hi, length_upd]; exact h2, fun f hf x hx => ?_,
        fun x hx => by simp [hmode] at hx, fun x a h' cs'' hx h6 h7 y hy => ?_⟩
      · rcases hP f hf with hf | rfl | rfl
        · exact h3 f hf x hx
        · simp [frameCaps, frameInst] at hx
        · simp [frameCaps, frameInst] at hx; subst hx; exact hiN
      · obtain ⟨b, hb', hb1, hb2⟩ := getElem?_upd_some (hi ▸ h6)
        have : b.kind = a.kind := by by_cases hx : x = i <;> simp_all
        exact h5 x b h' cs'' hx hb' (this.trans h7) y hy
    rcases List.append_eq_append_iff.mp hs' with ⟨a', hpre', ha'⟩ | ⟨c', hA, hc'⟩
    · -- in `Lrest`
      match a', ha' with
      | [], ha' => simp at ha'
      | [_], ha' => simp at ha'
      | _ :: _ :: a2, ha' =>
        simp only [List.cons_append, List.cons.injEq] at ha'
        obtain ⟨rfl, rfl, rfl⟩ := ha'
        subst hpre'
        refine hrest (pre ++ CP ++ Frame.clause i op cs ex :: (LF0 ++ [.withBody i]) ++ a2)
          post' (fun f hf => ?_) (by rw [hk]; simp) (by simp)
        rcases List.mem_append.mp hf with hf | hf
        · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))
        · rcases List.mem_cons.mp hf with rfl | hf
          · exact .inr (.inl rfl)
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact .inr (.inr rfl)
            · exact .inl (List.mem_append_right _ hf)
    · -- in the continuation's frames
      match c', hc' with
      | [], hc' => simp at hc'
      | _ :: c1, hc' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        refine hrest (pre ++ CP ++ Frame.clause i op cs ex :: pre') (c1 ++ Lrest)
          (fun f hf => .inl (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))
          (by rw [ek, hA]; simp) (by simp)
  · refine fieldInv_of hkept (by rw [hi, length_upd]; exact Nat.le_refl _)
      (insts_upd_same hi fun _ => ⟨rfl, rfl, rfl⟩) (fun x hw => ?_) hfl
    rw [ek'] at hw; rw [ek]
    refine List.mem_append_right _ ?_
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact List.mem_append_left _ hw
      · simp at hw
    · exact List.mem_append_right _ hw

/-- `resume` (`pre0` the `resume` frame) or `cancel` (`pre0 = []`) of the suspending clause below
its scope ends `CP`: the continuation's frames `F` go back on top, above a `resumeRet` bridge; the
clause's binder no longer holds its continuation, and it gives its loan back. -/
theorem inv_resume {s s' : State} {i : Nat} {op : String} {cs : List Nat}
    {pre0 CP rest F : List Frame} {b c : Nat} {ex l cn : Bool}
    (hsc : ScopeInv s) (hk : s.k = pre0 ++ CP ++ .clause i op cs ex :: rest)
    (hpre0 : ∀ f ∈ pre0, frameInst f = [] ∧ (∀ j l cn, f ≠ .resumeRet j l cn) ∧
      ∀ j op cs ex, f ≠ .clause j op cs ex)
    (hCP : ∀ f ∈ CP, ∃ cs', f = .cells cs')
    (hb : cs.getLast? = some b) (hbc : HoldsCont s.cells b c)
    (hcF : s.conts[c]? = some ⟨some F, i, .fresh⟩) (hF : ∃ F0, F = F0 ++ [.withBody i])
    (hsusp : SuspAt s.insts i op)
    (hi : s'.insts = upd s.insts i fun x => { x with loan := false })
    (hk' : s'.k = F ++ .resumeRet i l cn :: CP ++ .clause i op cs ex :: rest)
    (hcells : ∀ b', b' ≠ b → s'.cells[b']? = s.cells[b']?)
    (hcb : ∃ cell, s'.cells[b]? = some cell ∧ cell.val = none)
    (hlen : s'.cells.length = s.cells.length)
    (hnlen : s'.conts.length = s.conts.length) (hnc : ∀ c', c' ≠ c → s'.conts[c']? = s.conts[c']?)
    (hnf : ∀ F' i', s'.conts[c]? ≠ some ⟨some F', i', .fresh⟩)
    (hmode : modeCaps s'.mode = []) (hkept : StoreKept s s') : ScopeInv s' := by
  obtain ⟨L, hE, hV, hci, hG⟩ := hsc
  obtain ⟨F0, rfl⟩ := hF
  rw [hk] at hE
  obtain ⟨L2, rfl, hE2⟩ := expand_append_plain (pop := pre0 ++ CP) hE fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact plainF_of (.inl (hpre0 f hf).1) (hpre0 f hf).2.1
    · obtain ⟨cs', rfl⟩ := hCP f hf
      exact plainF_of (.inl rfl) (fun _ _ _ h => nomatch h)
  have hfr : FreshAt s (.clause i op cs ex) (F0 ++ [.withBody i]) :=
    ⟨i, op, cs, ex, b, c, rfl, hsusp, hb, hbc, hcF⟩
  obtain ⟨LF, Lrest, rfl, hEF, hEr, hA⟩ := expand_cons_fresh hE2 hfr
  obtain ⟨LF0, rfl⟩ := expand_concat (f := .withBody i) (fun _ _ _ _ h => nomatch h) hEF F0 rfl
  obtain ⟨cellb, hcb1, hcb2⟩ := hcb
  have hsusp' : ∀ j op', SuspAt s'.insts j op' ↔ SuspAt s.insts j op' := fun j op' => by
    rw [hi]; exact suspAt_upd fun _ => rfl
  have hlen' : s.cells.length ≤ s'.cells.length := hlen ▸ Nat.le_refl _
  have hback : ∀ f F', ClauseAlloc s f → FreshAt s' f F' → FreshAt s f F' := by
    rintro f F' - ⟨j, op', cs', ex', b', c', rfl, hs, hb', ⟨cell, hc, hv⟩, hF'⟩
    by_cases hbb : b' = b
    · subst hbb; rw [hcb1] at hc; cases hc; rw [hcb2] at hv; cases hv
    rw [hcells b' hbb] at hc
    by_cases hcc : c' = c
    · subst hcc; exact absurd hF' (hnf F' j)
    rw [hnc c' hcc] at hF'
    exact ⟨j, op', cs', ex', b', c', rfl, (hsusp' j op').mp hs, hb', ⟨cell, hc, hv⟩, hF'⟩
  -- a clause of the continuation's instance below the resumed clause would break receiver-loan
  have hfwd : ∀ f F', f ∈ (LF0 ++ [.withBody i]) ++ Lrest → FreshAt s f F' → FreshAt s' f F' := by
    rintro f F' hm ⟨j, op', cs', ex', b', c', rfl, hs, hb', ⟨cell, hc, hv⟩, hF'⟩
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
  have hnfr : ∀ F', ¬ FreshAt s' (.clause i op cs ex) F' := by
    rintro F' ⟨_, _, cs'', _, b'', c'', he, -, hb'', ⟨cell, hc, hv⟩, -⟩
    simp only [Frame.clause.injEq] at he
    obtain ⟨-, -, rfl, -⟩ := he
    rw [hb] at hb''; cases hb''
    rw [hcb1] at hc; cases hc; rw [hcb2] at hv; cases hv
  refine ⟨(LF0 ++ [.withBody i]) ++ .resumeRet i l cn :: .withBody i :: Lrest, ?_, ?_,
    fun c' F' j h => ?_, fun b' cell c' hc hv => ?_⟩
  · rw [hk', show (F0 ++ [Frame.withBody i]) ++ Frame.resumeRet i l cn :: CP ++
      Frame.clause i op cs ex :: rest = (F0 ++ [Frame.withBody i]) ++
      (Frame.resumeRet i l cn :: (CP ++ Frame.clause i op cs ex :: rest)) by simp]
    refine expand_append (.bridge hCP hnfr (hA.mono hlen')
      (expand_transfer hlen' hback (fun f F' hf => hfwd f F' (List.mem_append_right _ hf)) hEr))
      (expand_transfer hlen' hback (fun f F' hf => hfwd f F' (List.mem_append_left _ hf)) hEF)
  · exact invV_resume (s := { s with k := _ }) (s' := { s' with k := _ }) (op := op) (cs := cs)
      (ex := ex) (l := l) (cn := cn) (LF0 := LF0) (Lrest := Lrest) hV (by simp)
      (fun f hf => (hpre0 f hf).2.2) hCP hi (by simp) hmode (hkept.virt _ _)
  · rw [hi, length_upd]
    by_cases hcc : c' = c
    · subst hcc; exact absurd h (hnf F' j)
    · exact hci c' F' j (by rw [← hnc c' hcc]; exact h)
  · rw [hnlen]
    by_cases hbb : b' = b
    · subst hbb; rw [hcb1] at hc; cases hc; rw [hcb2] at hv; cases hv
    · rw [hcells b' hbb] at hc; exact hG b' cell c' hc hv

end KW.Soundness
