/-
The no-stale-name lemma's cases (decision 1722) other than calls, performs, variants, matches
(`NStCall.lean`) and `with` (`NStWith.lean`): a leaf names its local through `checkDeps`
(`checkVar`, `ownedValue`), which reports a local of a dead frame node (`DeadSt.report`); the
wrappers and compound forms take each operand's fact back to their start state (`NoStale.stk`),
a `let` past its binder (`DeadSt.seqDecl`), `x on_abort { g }` from the guard's state
(`guardSt` keeps the flow, the bindings and the frame).
-/
module

public import KW.Refine.Stale
public import KW.Refine.ConsSCases
public import KW.Refine.SimConsume
public import KW.Refine.Deref

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo Eff Cause Summary CTy Flow)

/-! ## Moving a local of a dead frame node -/

/-- `DeadSt` moves to a state that binds the name to the same local, has the same frame and more
locals, and keeps the node dead in its origins. -/
theorem DeadSt.of {s s' : St} {x : String} {id f : Nat}
    (hb : ((binds s'.ctx).find? (·.1 == x)).map (·.2) = ((binds s.ctx).find? (·.1 == x)).map (·.2))
    (hfr : s'.ctx.frame = s.ctx.frame) (hl : LocExt s s')
    (hs : StaleAll s f id → StaleAll s' f id) (h : DeadSt s x id f) : DeadSt s' x id f := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, hb.trans h2, hfr.trans h3, h4, Nat.lt_of_lt_of_le h5 hl.size,
    by rw [LocExt.getD hl h5]; exact h6, Nat.lt_of_lt_of_le h7 hl.size, hs h8⟩

theorem StaleF.setOwner {F : Flow} {f id i : Nat} {o : Check.Owner} (h : StaleF F f id) :
    StaleF (F.setOwner i o) f id := h

theorem StaleF.recordStores {F : Flow} {f id i : Nat} {os : List Nat} {l : Nat} {r : Bool}
    (h : StaleF F f id) : StaleF (F.recordStores i os l r) f id := h

/-- A `let`'s binder of another name keeps a local of a dead frame node. -/
theorem DeadSt.seqDecl {s : St} {x y : String} {t : CTy} {l : Nat} {os : List Nat}
    {o : Check.Owner} {id f : Nat} (hy : y ≠ x) (h : DeadSt s y id f) :
    DeadSt (seqDecl s x t l os o) y id f := by
  have hf : f < s.ctx.locals.size := h.2.2.2.2.1
  have hid : id < s.ctx.locals.size := h.2.2.2.2.2.2.1
  refine DeadSt.of (s := s) ?_ rfl seqDecl_locExt (fun hs => ⟨?_, hs.2⟩) h
  · rw [seqDecl_binds, find_cons_ne hy]
  · exact ((((hs.1.set (j := s.ctx.locals.size) (b := true) (by omega)).setOrig (o := [])
      (by omega)).recordStores).setOrig (by omega)).setOwner

/-! ## The post-condition's shape -/

theorem nst_const {α} {m : Check.M α} {s : St} {Q : Prop} (h : Q) : QS m s fun _ _ => Q :=
  fun _ => h

/-- A run that reports wherever the name is a local of a dead frame node names none. -/
theorem nst_name {α} {m : Check.M α} {s : St} {x : String}
    (h : ∀ id f, DeadSt s x id f → QS m s fun _ _ => False) : QS m s fun _ _ => NoStale s [x] :=
  fun hq y hy id f hd => by
    rw [List.mem_singleton] at hy
    subst hy
    exact h id f hd hq

/-! ## The leaves -/

theorem nst_checkVar {x : String} {l id f : Nat} {s : St} (hm : s.mute = 0) (hd : DeadSt s x id f) :
    QS (Check.checkVar x l) s fun _ _ => False := by
  unfold Check.checkVar
  have hx : (x == "self") = false := by simpa using hd.1
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  qs_bindc; apply qs_lookup; intro _ _
  rw [hd.2.1]
  dsimp only
  qs_bindc; apply qs_local; intro _ _
  qs_bindc; apply qs_origins; intro _ _
  exact qs_bind (fr_checkDeps _ _) (fun _ => by fr_tac) (DeadSt.report hm hd)

theorem nst_ownedValue {x : String} {l id f : Nat} {s : St} (hm : s.mute = 0)
    (hd : DeadSt s x id f) : QS (Check.ownedValue x l) s fun _ _ => False := by
  unfold Check.ownedValue
  qs_bindc
  refine cons_qs_lookupLocal ?_ fun hn => absurd hd.2.1 (hn id)
  intro id' hb _ _
  rw [hd.2.1] at hb
  simp only [Option.some.injEq, Binding.loc.injEq] at hb
  subst hb
  dsimp only
  qs_bindc
  apply qs_owned
  intro _ _
  split
  · qs_bindc
    apply qs_local
    intro _ _
    exact qs_bind (fr_movedUse _ _ _) (fun _ => fr_pure _) (qs_movedUse hm)
  · exact qs_bind (fr_checkDeps _ _) (fun _ => by fr_tac) (DeadSt.report hm hd)

/-- `regionReach`'s walk keeps what it has seen. -/
theorem regionReach_go_seen {c : Check.Ctx} {F : Flow} {o : Nat} :
    ∀ (k : Nat) (front seen : List Nat), o ∈ seen → o ∈ Check.regionReach.go c F k front seen
  | 0, _, _, h => by simpa [Check.regionReach.go] using h
  | k + 1, front, seen, h => by
    unfold Check.regionReach.go
    dsimp only
    split
    · exact h
    · exact regionReach_go_seen k _ _ (List.mem_append_left _ h)

/-- `regionReach` holds every origin it starts from but the local itself. -/
theorem mem_regionReach {c : Check.Ctx} {F : Flow} {t : CTy} {os : List Nat} {id o : Nat}
    (ho : o ∈ os) (hne : o ≠ id) : o ∈ Check.regionReach c F t os (some id) := by
  unfold Check.regionReach
  simp only [Option.toList_some]
  unfold Check.regionReach.go
  dsimp only
  have hn : o ∈ Check.uniq ((os ++ Check.regionReach.owners c t).filter
      fun x => !([id] : List Nat).contains x) := by
    simp only [Check.uniq, List.mem_eraseDups, List.mem_filter, List.mem_append]
    exact ⟨.inl ho, by simpa using hne⟩
  split
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [he] at hn
    exact absurd hn (List.not_mem_nil)
  · exact regionReach_go_seen _ _ _ (List.mem_append_right _ hn)

/-- `destroy`'s release check reports such a local whichever check it runs: `checkDeps`
(`DeadSt.report`), or `releaseDeps`, whose `regionReach` holds the dead frame node, no loan
generation (`FrameNode`). -/
theorem DeadSt.reportRelease {p : Program} {s : St} {x : String} {id f l : Nat} {t : CTy}
    {P : Unit → St → Prop} (hm : s.mute = 0) (h : DeadSt s x id f)
    (hn : s.ctx.endedLoan f = none) : QS (Check.releaseCheck p id t l) s P := by
  unfold Check.releaseCheck
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc
  split
  · exact DeadSt.report hm h
  · obtain ⟨-, -, -, h4, -, h6, -, h8⟩ := h
    unfold Check.releaseDeps
    qs_bindc; apply qs_getCtx; intro _ _
    qs_bindc; apply qs_getFlow; intro _ _
    qs_bindc; apply qs_prog; intro _ _
    have h6' : (s.ctx.locals.getD f default).kind.isNode = true := by rw [h6]; rfl
    have hg : (Check.regionReach s.ctx s.flow (s.ctx.locals.getD id default).ty (s.flow.orig id)
        (some id)).any (fun o => some o != some id && !s.flow.get o &&
          ((s.ctx.locals.getD o default).kind.isNode ||
            !Check.isCopy s.prog (s.ctx.locals.getD o default).ty) &&
          (s.ctx.endedLoan o).isNone) = true := by
      refine List.any_eq_true.mpr ⟨f, mem_regionReach h8.1.2 h4, ?_⟩
      simp only [h8.1.1, h6', hn, Option.isNone_none, Bool.not_false, Bool.true_or, Bool.and_true]
      simpa using h4
    exact qs_ite (fun _ => qs_err hm) (fun hc => absurd hg hc)

section
variable {p : Program} {n : Nat}

theorem nstK_read (l : Nat) (x : String) : NStAt p (Check.chkKind (n + 1)) (.read l (.var x)) := by
  intro s _ _ _ hw _ _
  have hfv : W2.fv (.read l (.var x)) = [x] := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  exact nst_name fun _ _ hd => qs_bind (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (nst_checkVar hw.mute hd) fun _ _ h => h.elim)

/-- The read `*…*x` names `x` through `placeTy`'s `checkDeps` (decision 3400). -/
theorem nstK_deref (l : Nat) (q : Place) : NStAt p (Check.chkKind (n + 1)) (.read l (.deref q)) := by
  intro s _ hc _ hw _ _
  have hd : derefVar q = true := by simpa [codeS1] using hc
  have hfv : W2.fv (.read l (.deref q)) = [W2.placeName q] := by simp [W2.fv, W2.placeName]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [hw.prog ▸ hw.mutFree.prog, Bool.false_eq_true, ↓reduceIte]
  exact nst_name fun _ _ hdd => qs_bind (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (nst_placeTy hw.mute hdd (.deref q) hd rfl) fun _ _ h => h.elim)

/-- `&x` names `x` through `placeTy`'s `checkDeps` (S1b). -/
theorem nstK_borrow (l : Nat) (x : String) :
    NStAt p (Check.chkKind (n + 1)) (.borrow l (.var x)) := by
  intro s _ hc _ hw _ _
  have hd : derefVar (.var x) = true := by simpa [codeS1, derefVar] using hc
  have hfv : W2.fv (.borrow l (.var x)) = [x] := by simp [W2.fv, W2.placeName]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [hw.prog ▸ hw.mutFree.prog, Bool.false_eq_true, ↓reduceIte]
  exact nst_name fun _ _ hdd => qs_bind (by fr_tac) (fun _ => by fr_tac)
    (qs_mono (nst_placeTy hw.mute hdd (.var x) hd rfl) fun _ _ h => h.elim)

set_option maxHeartbeats 4000000 in
theorem nstK_destroy (l : Nat) (x : String) : NStAt p (Check.chkKind (n + 1)) (.destroy l x) := by
  intro s _ _ _ hw _ _
  have hfv : W2.fv (.destroy l x) = [x] := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  unfold Check.chkDestroy
  qs_bindc; apply qs_prog; intro _ _
  exact nst_name fun id f hd => qs_bind (by fr_tac) (fun _ => by fr_tac)
    (cons_qs_ownedLocal hw.mute fun id' hb _ _ => by
      rw [hd.2.1] at hb
      simp only [Option.some.injEq, Binding.loc.injEq] at hb
      subst hb
      obtain ⟨-, -, -, hfn⟩ := hw.frame f hd.2.2.1
      exact qs_bind (by fr_tac) (fun _ => by fr_tac) (DeadSt.reportRelease hw.mute hd hfn.2.2.2.2.1))

theorem nstK_discard (l : Nat) (x : String) : NStAt p (Check.chkKind (n + 1)) (.discard l x) := by
  intro s _ _ _ hw _ _
  have hfv : W2.fv (.discard l x) = [x] := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  exact nst_name fun _ _ hd => qs_bind (fr_ownedValue _ _) (fun _ => by fr_tac)
    (qs_mono (nst_ownedValue hw.mute hd) fun _ _ h => h.elim)

theorem nstK_forget (l : Nat) (x : String) : NStAt p (Check.chkKind (n + 1)) (.forget l x) := by
  intro s _ _ _ hw _ _
  have hfv : W2.fv (.forget l x) = [x] := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine nst_name fun id f hd => ?_
  qs_bindc; apply qs_lookup; intro _ _
  rw [hd.2.1]
  dsimp only
  exact qs_bind (fr_ownedValue _ _) (fun _ => by fr_tac)
    (qs_mono (nst_ownedValue hw.mute hd) fun _ _ h => h.elim)

/-- An expression that names nothing. -/
theorem nst_nil {run : Expr → Check.M Check.Info} {e : Expr} (h : W2.fv e = []) :
    NStAt p run e := fun s _ _ _ _ _ _ => by rw [h]; exact nst_const (NoStale.nil s)

/-- An assignment to a local assigns something: vacuous. -/
theorem nstK_assign (l : Nat) (x : String) (rhs : Expr) :
    NStAt p (Check.chkKind (n + 1)) (.assign l (.var x) rhs) := by
  intro s _ _ ha
  simp [asgs] at ha

/-! ## The wrappers -/

theorem nstE_succ (hK : NStK p n) : NStE p (n + 1) := by
  intro e hk s hp hw ha hwi hq hgs
  refine sseq_qs_chkExpr hwi.kb fun s1 h1 => qs_mono (hK e hk s1 hp hw ha (h1.winv hwi)
    (hq.ctl (h1.ctl (p := p))) (hgs.mv h1.guards)) fun _ _ hc _ _ _ _ => ?_
  have h := hc.stk (SeqEq.ctl (p := p) h1) h1.stk
  exact ⟨h, fun _ => h⟩

theorem nstB_succ (hE : NStE p n) : NStB p (n + 1) := by
  intro e hk s hp hw ha hwi hq hgs
  exact seq_qs_chkBlock (qs_mono (hE e (by omega) s hp hw ha hwi hq hgs) fun _ _ h => ⟨h, fun _ => h⟩)

/-- Through `chkKind`: `chkChain`'s state between its `modifyCtx` and `chkExpr`'s prelude keeps
the block (`keepBlock`), where no invariant holds (`WInv0.kb`). -/
theorem nstC_succ (hK : NStK p n) : NStC p (n + 2) := by
  intro e blk hk s hp hw ha hwi hq hgs
  refine sseq_qs_chkChain hwi.kb fun s1 h1 => qs_mono (hK e (by omega) s1 hp hw ha (h1.winv hwi)
    (hq.ctl (h1.ctl (p := p))) (hgs.mv h1.guards)) fun _ _ hc _ _ _ _ => ?_
  have h := hc.stk (SeqEq.ctl (p := p) h1) h1.stk
  exact ⟨h, fun _ => h⟩

/-- `chkChain 1` meets no expression small enough. -/
theorem nstC_one : NStC p 1 := by
  intro e blk hk; omega

/-! ## `event(x)`, `a ⊕ b`, `a; b` -/

theorem nstK_event (hE : NStE p n) : ∀ (l : Nat) (x : Expr), 3 * wd (.event l x) < n + 2 →
    NStAt p (Check.chkKind (n + 1)) (.event l x) := by
  intro l x hk s hp hw ha hwi hq hgs
  have hkx : 3 * wd x < n := by simp only [wd] at hk; omega
  have hfv : W2.fv (.event l x) = W2.fv x := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  exact qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE x hkx s hp (by simpa [codeS1] using hw) (by simpa [asgs] using ha) hwi hq
      (hgs.sub rfl (by gpart) (by gpart))) fun _ _ hc _ _ => nst_const hc)

/-- An operand run between two `SeqEq` steps keeps what older locals' origins hold of the dead
frame node. -/
theorem nst_seqStk {s s1 s2 s3 : St} (h1 : SeqEq s s1) (hc2 : Ctl p s1 s2) (hst2 : StaleK s1 s2)
    (h3 : SeqEq s2 s3) : StaleK s s3 :=
  (h1.stk.trans (SeqEq.ctl (p := p) h1) hst2).trans ((SeqEq.ctl (p := p) h1).trans hc2) h3.stk

theorem nstK_bin (hCE : CtlE p n) (hE : NStE p n) :
    ∀ (l : Nat) (op : BinOp) (a b : Expr), 3 * wd (.bin l op a b) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.bin l op a b) := by
  intro l op a b hk s hp hw ha hwi hq hgs
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [asgs, List.append_eq_nil_iff] at ha
  have hfv : W2.fv (.bin l op a b) = W2.fv a ++ W2.fv b := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1.1) (h1.winv hwi) hga)
    (hE a hka s1 hp hw.1.1 ha.1 (h1.winv hwi) (hq.ctl (h1.ctl (p := p))) hga))
    fun ia s2 ⟨⟨hc2, hw2, _, hst2⟩, hna⟩ s3 h3 _ _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hst3 : StaleK s s3 := nst_seqStk h1 hc2 (hst2 ha.1 (hq.ctl (h1.ctl (p := p)))) h3
  refine qs_bind' (fr_chkExpr' _ _) (fun _ => by fr_tac)
    (qs_mono (hE b hkb s3 hp hw.1.2 ha.2 (h3.winv hw2) (hq.ctl hc3)
      (hgs.sub hc3.guards (by gpart) (by gpart)))
      fun ib s4 hnb _ _ => nst_const ((hna.stk (SeqEq.ctl (p := p) h1) h1.stk).append
        (hnb.stk hc3 hst3)))

theorem nstK_seq (hCE : CtlE p n) (hE : NStE p n) (hC : NStC p n) :
    ∀ (l : Nat) (a b : Expr), 3 * wd (.seq l a b) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.seq l a b) := by
  intro l a b hk s hp hw ha hwi hq hgs
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [asgs, List.append_eq_nil_iff] at ha
  have hfv : W2.fv (.seq l a b) = W2.fv a ++ W2.fv b := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  simp only [Check.stmtRelease_free (hwi.prog ▸ hwi.mutFree.prog)]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1.1) (h1.winv hwi) hga)
    (hE a hka s1 hp hw.1.1 ha.1 (h1.winv hwi) (hq.ctl (h1.ctl (p := p))) hga))
    fun ia s2 ⟨⟨hc2, hw2, _, hst2⟩, hna⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hst3 : StaleK s s3 := nst_seqStk h1 hc2 (hst2 ha.1 (hq.ctl (h1.ctl (p := p)))) h3
  refine seq_qs_mid (hm3.trans hm) (by fr_tac) fun s3' hs3' => seq_qs_tail ?_
  obtain ⟨hc3', hw3', -⟩ := seq_mid_ctl (N := []) hs3' (h3.winv hw2)
  have hst3' : StaleK s3 s3' := by
    rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
    · exact seq_stk_dead _
    · exact StaleK.refl _
  have hcc := hc3.trans hc3'
  exact qs_mono (hC b _ hkb s3' hp hw.1.2 ha.2 hw3' (hq.ctl hcc)
    (hgs.sub hcc.guards (by gpart) (by gpart)))
    fun _ _ hnb _ _ _ => (hna.stk (SeqEq.ctl (p := p) h1) h1.stk).append
      (hnb.stk hcc (hst3.trans hc3 hst3'))

/-! ## `if` -/

theorem nstK_if (hCE : CtlE p n) (hE : NStE p n) (hCB : CtlB p n) (hB : NStB p n) :
    ∀ (l : Nat) (c t f : Expr), 3 * wd (.if_ l c t f) < n + 2 →
      NStAt p (Check.chkKind (n + 1)) (.if_ l c t f) := by
  intro l c t f hk s hp hw ha hwi hq hgs
  have hm := hwi.mute
  have hkc : 3 * wd c < n := by simp only [wd] at hk; omega
  have hkt : 3 * wd t + 1 < n := by simp only [wd] at hk; omega
  have hkf : 3 * wd f + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [asgs, List.append_eq_nil_iff] at ha
  have hfv : W2.fv (.if_ l c t f) = W2.fv c ++ W2.fv t ++ W2.fv f := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hgc : GSyn s1 c := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE c s1 (w2T hw.1.1.1) (h1.winv hwi) hgc)
    (hE c hkc s1 hp hw.1.1.1 ha.1.1 (h1.winv hwi) (hq.ctl (h1.ctl (p := p))) hgc))
    fun ic s2 ⟨⟨hc2, hw2, _, hst2⟩, hnc⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hst3 : StaleK s s3 := nst_seqStk h1 hc2 (hst2 ha.1.1 (hq.ctl (h1.ctl (p := p)))) h3
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
    (qs_mono (qs_expectTy hm3') fun _ s3' ⟨hs4, _⟩ _ _ => ?_)
  subst s3'
  qs_bindc; apply qs_getFlow; intro _ _
  have hgt : GSyn s3 t := hgs.sub hc3.guards (by gpart) (by gpart)
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB t s3 (w2T hw.1.1.2) hw3 hgt)
      (hB t hkt s3 hp hw.1.1.2 ha.1.2 hw3 (hq.ctl hc3) hgt))
      fun ti s4 ⟨⟨hc4, hw4, _, hst4⟩, hnt⟩ _ _ => ?_)
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  have hc4' := hc3.trans (seq_reset_ctl hc4)
  have hst4' : StaleK s (seqReset s4 s3.flow) :=
    hst3.trans hc3 fun fr id hf hid h => ⟨h.1, (hst4 ha.1.2 (hq.ctl hc3) fr id hf hid h).2⟩
  refine qs_bind' (fr_chkBlock _ _) (fun _ => by fr_tac)
    (qs_mono (hB f hkf (seqReset s4 s3.flow) hp hw.1.2 ha.2 (seq_reset_winv hw3 hc4 hw4)
      (show GuardsQ s4 from hq.ctl (hc3.trans hc4))
      (hgs.sub hc4'.guards (by gpart) (by gpart)))
      fun fi s5 hnf _ _ => nst_const
        (((hnc.stk (SeqEq.ctl (p := p) h1) h1.stk).append (hnt.stk hc3 hst3)).append
          (hnf.stk hc4' hst4')))

/-! ## `let` -/

set_option maxHeartbeats 4000000 in
theorem nstK_let (hCE : CtlE p n) (hCC : CtlC p n) (hE : NStE p n) (hC : NStC p n) :
    ∀ (l : Nat) (x : String) (ann : Option Ty) (a b : Expr),
      3 * wd (.let_ l x ann a b) < n + 2 → NStAt p (Check.chkKind (n + 1)) (.let_ l x ann a b) := by
  intro l x ann a b hk s hp hw ha hwi hq hgs
  have hm := hwi.mute
  have hka : 3 * wd a < n := by simp only [wd] at hk; omega
  have hkb : 3 * wd b + 1 < n := by simp only [wd] at hk; omega
  simp only [codeS1, Bool.and_eq_true] at hw
  simp only [asgs, List.append_eq_nil_iff] at ha
  have hfv : W2.fv (.let_ l x ann a b) = W2.fv a ++ (W2.fv b).filter (· != x) := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  have hprog : Check.usesMut s.prog = false := hwi.prog ▸ hwi.mutFree.prog
  simp -zeta only [Check.letAnn_free hprog, Check.brandOwner_free hprog,
    Check.letRegionEnd_free hprog, pure_bind, bind_assoc]
  refine qs_bind' (fr_withLater _ (fr_chkExpr' _ _)) (fun _ => by fr_tac)
    (seq_qs_withLater (fr_chkExpr' _ _) fun s1 h1 => ?_)
  have hga : GSyn s1 a := hgs.sub h1.guards (by gpart) (by gpart)
  refine qs_mono (qs_and (hCE a s1 (w2T hw.1.1.2) (h1.winv hwi) hga)
    (hE a hka s1 hp hw.1.1.2 ha.1 (h1.winv hwi) (hq.ctl (h1.ctl (p := p))) hga))
    fun ia s2 ⟨⟨hc2, hw2, _, hst2⟩, hna⟩ s3 h3 hm3 _ => ?_
  have hc3 : Ctl p s s3 := (h1.ctl.trans hc2).trans h3.ctl
  have hst3 : StaleK s s3 := nst_seqStk h1 hc2 (hst2 ha.1 (hq.ctl (h1.ctl (p := p)))) h3
  have hw3 : WInv p s3 := h3.winv hw2
  have hm3' : s3.mute = 0 := hm3.trans hm
  have hgb : GSyn s3 b := hgs.sub hc3.guards (by gpart) (by gpart)
  have hna' := hna.stk (SeqEq.ctl (p := p) h1) h1.stk
  -- `b`, past the binder
  have hrest : ∀ (t : CTy) s3', (t = .never ∧ s3' = seqDead s3) ∨ (t ≠ .never ∧ s3' = s3) →
      QS (Check.chkChain n (s3'.ctx.block ++ [s3'.ctx.locals.size]) b)
        (seqDecl s3' x t l ia.origins ia.owner) fun _ s7 =>
          s7.ctx.scopes = (seqDecl s3' x t l ia.origins ia.owner).ctx.scopes ∧
          NoStale s (W2.fv a ++ (W2.fv b).filter (· != x)) := by
    intro t s3' hs3'
    obtain ⟨hc3', hw3', -⟩ := seq_dead_ctl (N := []) hs3' hw3
    have hst3' : StaleK s3 s3' := by
      rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact seq_stk_dead _
      · exact StaleK.refl _
    have hgd : GSyn (seqDecl s3' x t l ia.origins ia.owner) b :=
      hgb.mv (by rcases hs3' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
    refine qs_mono (qs_and (hCC b _ _ (w2T hw.1.2) (seqDecl_winv hw3') hgd)
      (hC b _ hkb _ hp hw.1.2 ha.2 (seqDecl_winv hw3')
        (show GuardsQ s3' from hq.ctl (hc3.trans hc3')) hgd))
      fun _ _ ⟨⟨hc7, _, _, _⟩, hnb⟩ => ⟨hc7.scopes, ?_⟩
    refine hna'.append fun y hy id f hd => ?_
    obtain ⟨hy, hyx⟩ := List.mem_filter.mp hy
    exact hnb y hy id f (((hd.stk hc3 hst3).stk hc3' hst3').seqDecl (by simpa using hyx))
  cases ann with
  | none =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (hrest _ s3' hs3')
      fun _ _ h => ⟨h.1, fun _ _ _ => h.2⟩
  | some want =>
    dsimp only
    refine seq_qs_ifErr hm3' (by fr_tac) fun _ => ?_
    refine qs_bind' (fr_expectTy _ _ _) (fun _ => by fr_tac)
      (qs_mono (qs_expectTy hm3') fun _ s4 ⟨hs4, _⟩ _ _ => ?_)
    subst hs4
    exact seq_qs_letRest hm3' hw3.mutFree.muts fun s3' hs3' => qs_mono (hrest _ s3' hs3')
      fun _ _ h => ⟨h.1, fun _ _ _ => h.2⟩

/-! ## `x on_abort { g }` and `abort(v)` -/

/-- `x` runs in the guard's context with the flow and abort paths from before it. -/
theorem DeadSt.guardSt {p : Program} {s s1 : St} {tch : List Nat} {g : Expr} {xs : List String}
    {y : String} {id f : Nat} (hc1 : Ctl p s s1) (h : DeadSt s y id f) :
    DeadSt (call_rl (guardSt s s1 tch g) xs) y id f :=
  DeadSt.of (s := s)
    (by rw [show binds (call_rl (KW.Refine.guardSt s s1 tch g) xs).ctx = binds s1.ctx from rfl,
      guard_binds_ctl hc1])
    hc1.frame ⟨hc1.locals.size, hc1.locals.same⟩ (StaleAll.of_eq rfl rfl) h

set_option maxHeartbeats 4000000 in
theorem nstK_onAbort (hCB : CtlB p n) (hB : NStB p n) (hE : NStE p n) :
    ∀ l x g, 3 * wd (.onAbort l x g) < n + 2 → NStAt p (Check.chkKind (n + 1)) (.onAbort l x g) := by
  intro l x g hd s hp hw2 ha hw hq hgs
  obtain ⟨hdx, hdg⟩ := guard_wd_onAbort hd
  simp only [codeS1, guardSide, Bool.and_eq_true] at hw2
  have hw2' := hw2
  replace hw2 := And.intro hw2.1.1 hw2.1.2
  simp only [asgs, List.append_eq_nil_iff] at ha
  have hgsg : GSyn (inGSt s true) g := hgs.sub rfl (by gpart) (by gpart)
  have hfv : W2.fv (.onAbort l x g) = W2.fv x ++ W2.fv g := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind, guard_apart hgs.syn hw2.1 hw2.2, Check.heldStart_apart, bind_assoc, pure_bind]
  qs_bindc; apply qs_prog; intro _ _
  rw [guard_shapeNodesFor (by simpa using hw2'.2.1.1.2), pure_bind]
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_get; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s true) _
  refine qs_bind' (fr_chkBlock n g) (fun _ => by fr_tac)
    (qs_mono (qs_and (hCB g _ (w2T hw2.2) (winv_inGSt true hw) hgsg)
      (hB g hdg _ hp hw2.2 ha.2 (winv_inGSt true hw) hq hgsg))
      fun gi s1 ⟨⟨hc1, hw1, _, _⟩, hng⟩ hm1 hk1 => ?_)
  replace hng : NoStale s (W2.fv g) := hng
  qs_bindc; apply qs_modifyCtx; intro _ _
  show QS _ (inGSt s1 s.ctx.inGuard) _
  replace hc1 := ((ctl_inGSt s true).trans hc1).trans (ctl_inGSt s1 s.ctx.inGuard)
  replace hw1 := winv_inGSt s.ctx.inGuard hw1
  replace hm1 : (inGSt s1 s.ctx.inGuard).mute = s.mute := hm1
  generalize inGSt s1 s.ctx.inGuard = s1 at hc1 hw1 hm1 ⊢
  have hqx : ∀ tch, GuardsQ (guardSt s s1 tch g) := fun tch g' hg' => by
    simp only [guardSt, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact ha.2
    · rw [hc1.guards, hgs.oa.1] at hg'; cases hg'
  have hm0' : (guardRes s s1).mute = 0 := by rw [← hw.mute, ← hm1]; rfl
  qs_bindc; apply qs_getFlow; intro _ _
  qs_bindc; apply qs_modifyFlow; intro _ _
  qs_bindc; apply qs_modify; intro _ _
  change QS _ (guardRes s s1) _
  qs_bindc
  refine qs_mono (qs_guardBlockCheck hm0') fun _ s' ⟨hs', _, _⟩ _ _ => ?_
  subst hs'
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; qs_noopc; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  qs_bindc; apply qs_modifyCtx; intro _ _
  change QS _ (guardSt s s1 _ g) _
  refine qs_bind' (fr_withLater _ (fr_chkExpr' n x)) (fun _ => by fr_tac)
    (call_qs_withLater (fr_chkExpr' n x) (qs_mono (hE x hdx _ hp hw2.1 ha.1
      (call_winv_rl (guard_winv_st _ hw hc1 hw1 hgs.oa.1 hgs.oa.2 hw2.2))
      ((hqx _).ctl (call_ctl_to (p := p)))
      ((guard_gsyn_x hgs).mv rfl))
      fun i s3 hnx => ?_))
  · intro _ _
    exact nst_const (NoStale.append (fun y hy id f hd => hnx y hy id f (hd.guardSt hc1)) hng)

set_option maxHeartbeats 4000000 in
theorem nstK_abort (hE : NStE p n) :
    ∀ l v, 3 * wd (.abort l v) < n + 2 → NStAt p (Check.chkKind (n + 1)) (.abort l v) := by
  intro l v hd s hp hw2 ha hw hq hgs
  have hdv := guard_wd_abort hd
  have hm0 := hw.mute
  simp only [codeS1] at hw2
  simp only [asgs] at ha
  have hfv : W2.fv (.abort l v) = W2.fv v := by simp [W2.fv]
  rw [hfv]
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  qs_bindc; apply qs_getCtx; intro _ _
  split
  rotate_left
  · qs_bindc; exact qs_err hm0
  split
  · qs_bindc; exact qs_err hm0
  exact qs_bind' (fr_chkExpr' n v) (fun _ => by fr_tac)
    (qs_mono (hE v hdv s hp hw2 ha hw hq (hgs.sub rfl (by gpart) (by gpart)))
      fun _ _ hnv _ _ => nst_const hnv)

end

end KW.Refine
