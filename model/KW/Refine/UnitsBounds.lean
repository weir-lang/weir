/-
The bounds a converged round's body instances settled (`KnownOK`), `main`'s root signatures
(`W2.mainOk`), and the handler-name and clause facts `checkDecls p = []` gives.
-/
module

public import KW.Refine.UnitsSide
public import KW.Refine.UnitsDecls

@[expose] public section

namespace KW.Refine
open KW.Check

/-- Side condition: the prelude declares each root effect `main` takes as weir's root serves it
(its ops, in order, are the root's rows), and a root effect served by returning has ops returning
`Unit`. The model's AST declares effects per program; weir takes them from its prelude. -/
def RootStd (p : Program) : Prop :=
  ∀ m, Check.fnDecl p "main" = some m → ∀ cp ∈ m.caps, ∀ sg, Check.rootSig cp.effect = some sg →
    toSig sg = W2.rootSig p cp.effect ∧
    (W2.rootKind cp.effect = some .tail → ∀ od ∈ W2.effOps p cp.effect, od.ret = .unit)

/-- Side condition: no handler capability, `finally` capability or clause parameter is named
`self` (weir's parser reserves it; the model's AST and `checkDecls` do not). -/
def HandlerSelf (p : Program) : Prop :=
  ∀ h ∈ p.handlers, (∀ c ∈ h.caps, c.name ≠ "self") ∧ h.finallyCap ≠ some "self" ∧
    ∀ cl ∈ h.clauses, ∀ q ∈ cl.params, q.name ≠ "self"

set_option maxHeartbeats 4000000 in
theorem unit_clauseParams {p : Program} (h : checkDecls p = []) :
    ∀ hd ∈ p.handlers, ∀ cl ∈ hd.clauses, (cl.params.map (·.name)).Nodup := by
  unfold checkDecls at h
  simp only [Id.run, unit_ite_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    bind_pure] at h
  replace h := (h : _ = [])
  -- R-FrameAlloc over the clauses' non-tail `resume`s: not read here.
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  -- W-Name over each unit's binders (drop glue, handlers, functions).
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨-, hH2⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  intro hd hh cl hcl
  obtain ⟨-, hP⟩ := unit_foldl_nil (by intros; unit_mono) _ (hH2 hd hh)
  exact (List.nodup_append.mp (unit_repeats_nil (unit_foldl_repeats (hP cl hcl)))).1

theorem unit_handlerNames {p : Program} (h : checkDecls p = []) (hs : HandlerSelf p) :
    HandlerNames p := fun hd hh =>
  ⟨(unit_declsOK h).hCaps hd hh, (hs hd hh).1, (hs hd hh).2.1,
    fun cl hcl => ⟨unit_clauseParams h hd hh cl hcl, (hs hd hh).2.2 cl hcl⟩⟩

theorem unit_seen_nodup {β} (k : β → String) (D : β → Diag) :
    ∀ (l : List β) (d : List Diag) (seen : List String), seen.Nodup →
      (l.foldl (fun b a => if b.2.contains (k a) then (b.1 ++ [D a], b.2 ++ [k a])
        else (b.1, b.2 ++ [k a])) (d, seen)).1 = [] → (seen ++ l.map k).Nodup
  | [], _, _, hs, _ => by simpa using hs
  | a :: l, d, seen, hs, h => by
    rw [List.foldl_cons] at h
    split at h
    · exfalso
      have := unit_pre_foldl_fst (G := fun (b : List Diag × List String) a =>
        if b.2.contains (k a) then (b.1 ++ [D a], b.2 ++ [k a]) else (b.1, b.2 ++ [k a]))
        (fun _ _ => by split <;> simp) l (b := d ++ [D a]) (init := (d ++ [D a], seen ++ [k a])) (List.prefix_refl _)
      rw [h] at this
      simpa using List.prefix_nil.mp this
    · rename_i hc
      have hs' : (seen ++ [k a]).Nodup :=
        List.nodup_append.mpr ⟨hs, by simp, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; rintro rfl; exact hc (by simpa using hx)⟩
      simpa using unit_seen_nodup k D l d _ hs' h

set_option maxHeartbeats 4000000 in
/-- What `checkDecls p = []` says of a program's clauses (W-Name, W-Cont): each handler's clauses
handle distinct declared ops, and exactly the suspending ones bind a continuation. -/
theorem unit_clauseOps {p : Program} (h : checkDecls p = []) : ClauseOps p := by
  unfold checkDecls at h
  simp only [Id.run, unit_ite_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    bind_pure] at h
  replace h := (h : _ = [])
  -- R-FrameAlloc over the clauses' non-tail `resume`s: not read here.
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, hH⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  -- W-Name over each unit's binders (drop glue, handlers, functions).
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨h, -⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  obtain ⟨-, hH2⟩ := unit_foldl_nil (by intros; unit_mono) _ h
  intro hd hh
  refine ⟨?_, fun cl hcl => ?_⟩
  · have h0 := (unit_foldl_nil (by intros; unit_mono) _ (hH2 hd hh)).1
    simpa using unit_seen_nodup (·.op) _ hd.clauses _ [] List.nodup_nil h0
  · have h1 := hH hd hh
    split at h1
    · simp at h1
    · have h2 := (unit_foldl_nil (by intros; unit_mono) _ h1).2 cl hcl
      have hs : suspends cl.kind = W2.kindS cl.kind := by cases cl.kind <;> rfl
      cases e : opDecl p hd.effect cl.op with
      | none =>
        exfalso; simp only [e] at h2
        by_cases hc : suspends cl.kind = cl.cont.isSome <;> simp [hc] at h2
      | some od =>
        simp only [e] at h2
        have hc : suspends cl.kind = cl.cont.isSome :=
          Classical.byContradiction fun hc => by simp [hc] at h2
        exact ⟨show (opDecl p hd.effect cl.op).isSome = true by rw [e]; rfl, by rw [← hs, hc]⟩

/-! ## Bounds -/

/-- A bound of a capability parameter of effect `e`: of that effect, over exactly its ops. -/
def BoundOK (p : Program) (e : String) (b : Bound) : Prop :=
  b.sig.effect = e ∧ (b.sig.kinds.map (·.1)).Perm ((W2.effOps p e).map (·.name))

theorem unit_narrow {p : Program} {e : String} {b : Bound} (h : BoundOK p e b) :
    ∀ n, BoundOK p e (b.narrow n) := by
  obtain ⟨h1, h2⟩ := h
  intro n
  cases n with
  | kind op k =>
    refine ⟨h1, ?_⟩
    have : (b.sig.kinds.map fun (o, x) => (o, if o == op && kindConforms x k then k else x)).map
        (·.1) = b.sig.kinds.map (·.1) := by
      rw [List.map_map]; exact List.map_congr_left (by rintro ⟨o, x⟩ -; rfl)
    simp only [Bound.narrow]; rw [this]; exact h2
  | attr a => cases a <;> exact ⟨h1, h2⟩
  | row r => exact ⟨h1, h2⟩

theorem unit_foldl_inv {α β} {P : β → Prop} {f : β → α → β} (hf : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => unit_foldl_inv hf l (f b a) (hf b a h)

theorem unit_row {p : Program} {e : String} {b : Bound} (h : BoundOK p e b) :
    ∀ r : Option (List String), BoundOK p e (match r with
      | some r => b.narrow (.row (sortStrings r))
      | none => b)
  | some _ => unit_narrow h _
  | none => h

theorem unit_pub {p : Program} {e : String} {b : Bound} (h : BoundOK p e b) (ns : List Narrowing) :
    ∀ q : Bool, BoundOK p e (if q = true then ns.foldl Bound.narrow b else b)
  | true => unit_foldl_inv (P := BoundOK p e) (fun _b n hb => unit_narrow hb n) ns b h
  | false => h

theorem unit_start {p : Program} (cps : List CapParam) (isPub : Bool)
    (i : Nat) (h1 : i < (startBounds p cps isPub).length) (h2 : i < cps.length) :
    BoundOK p cps[i].effect (startBounds p cps isPub)[i] := by
  simp only [startBounds, List.getElem_map]
  generalize cps[i] = cp
  have hfe : W2.findEffect p cp.effect = effectDecl p cp.effect := rfl
  have top : BoundOK p cp.effect (Bound.top cp.effect
      (((effectDecl p cp.effect).map (·.ops.map fun o => (o.name, o.kind))).getD [])) := by
    refine ⟨rfl, ((List.mergeSort_perm _ _).map _).trans ?_⟩
    simp only [W2.effOps, hfe]
    cases effectDecl p cp.effect <;> simp [Function.comp_def]
  have hk : ∀ b (x : String × Kind), BoundOK p cp.effect b →
      BoundOK p cp.effect (if ((((effectDecl p cp.effect).map (·.ops.map fun o => (o.name, o.kind))).getD
        []).lookup x.1).any (kindConforms · x.2) = true then b.narrow (.kind x.1 x.2) else b) := by
    intro b x hb; split
    · exact unit_narrow hb _
    · exact hb
  have h3 := unit_foldl_inv (P := BoundOK p cp.effect) (fun b a hb => unit_narrow hb (.attr a))
    cp.bound.attrs _ (unit_foldl_inv (P := BoundOK p cp.effect) hk cp.bound.kinds _ top)
  exact unit_pub (unit_row h3 cp.bound.row) (pubDefaults cp) isPub

/-- Bounds for capability parameters `cps`, one each, of its effect, over its ops, at W₂ kinds. -/
def BoundsOK (p : Program) (cps : List CapParam) (bs : List Bound) : Prop :=
  bs.length = cps.length ∧ ∀ i (h1 : i < bs.length) (h2 : i < cps.length),
    BoundOK p cps[i].effect bs[i]

theorem unit_meet {p : Program} {cps : List CapParam} :
    ∀ (b : UnitBounds) ns, BoundsOK p cps b.caps → BoundsOK p cps (b.meet ns).caps := by
  intro b ns hb
  unfold UnitBounds.meet
  refine unit_foldl_inv (P := fun b : UnitBounds => BoundsOK p cps b.caps) (fun b n hb => ?_) _ _ hb
  cases n with
  | cap i m =>
    obtain ⟨h1, h2⟩ := hb
    refine ⟨by simp [h1], fun j hj1 hj2 => ?_⟩
    simp only [List.getElem_mapIdx]
    split
    · exact unit_narrow (h2 j (by simpa using hj1) hj2) _
    · exact h2 j (by simpa using hj1) hj2
  | iface s =>
    dsimp only
    split
    · exact hb
    · exact hb

theorem unit_meetOf {p : Program} {cps : List CapParam} {isPub : Bool}
    {b : UnitBounds} (h : MeetOf { caps := startBounds p cps isPub } b) : BoundsOK p cps b.caps := by
  induction h with
  | base =>
    exact ⟨by simp [startBounds], fun i h1 h2 => unit_start cps isPub i h1 h2⟩
  | step ns _ ih => exact unit_meet _ ns ih

/-- A function's bounds in full, as its body instance settled them in `K`. -/
def fullBounds (p : Program) (K : List (Check.Inst × Summary)) : List (String × List W2.Sig) :=
  p.fns.map fun fd => (fd.name,
    ((K.lookup (.body fd.name)).map fun sm => sm.bounds.map fun b => toSig b.sig).getD [])

/-- The certificate's bounds: each function's without the suspending ops its summary never pauses
through (`pauseB`; a body is checked at them). After them, where no lookup reaches, the full ones:
the signatures `KW.check`'s own run of a body names, at which the certificate lists pairs too
(`SigU`). -/
def unitBounds (p : Program) (K : List (Check.Inst × Summary)) : List (String × List W2.Sig) :=
  p.fns.map (fun fd => (fd.name, ((K.lookup (.body fd.name)).map pauseB).getD [])) ++ fullBounds p K

/-- The bounds a call takes abort points by: each function's without the aborting ops its summary
never aborts through either (`narrowB`, decision 341). -/
def unitCalls (p : Program) (K : List (Check.Inst × Summary)) : List (String × List W2.Sig) :=
  p.fns.map fun fd => (fd.name, ((K.lookup (.body fd.name)).map narrowB).getD [])

theorem unit_lookup_map {α β} (k : α → String) (v : α → β) :
    ∀ {l : List α}, (l.map k).Nodup → ∀ {x}, x ∈ l → (l.map fun a => (k a, v a)).lookup (k x) = some (v x)
  | [], _, _, h => nomatch h
  | a :: l, hn, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.lookup]
    by_cases hax : a = x
    · subst hax; simp
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hne : k a ≠ k x := fun e => hn.1 (e ▸ List.mem_map_of_mem hx')
      have hb : (k x == k a) = false := by simp [Ne.symm hne]
      simp only [hb]
      exact unit_lookup_map k v hn.2 hx'

theorem unit_lookup_map_left {α β} (k : α → String) (v : α → β) {l : List α} (hn : (l.map k).Nodup)
    (r : List (String × β)) {x : α} (hx : x ∈ l) :
    ((l.map fun a => (k a, v a)) ++ r).lookup (k x) = some (v x) := by
  have h := unit_lookup_map k v hn hx
  generalize l.map (fun a => (k a, v a)) = m at h ⊢
  induction m with
  | nil => cases h
  | cons a m ih =>
    obtain ⟨y, b⟩ := a
    simp only [List.cons_append, List.lookup] at h ⊢
    split
    · rename_i he; simpa only [he] using h
    · rename_i he; simp only [he] at h; exact ih h

theorem unit_lookup_some {l : List (String × Kind)} {x : String} {k : Kind} (h : (x, k) ∈ l) :
    (l.lookup x).isSome = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨y, j⟩ := a
    simp only [List.lookup]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hne
      · exact ih h

theorem unit_lookup_mem {l : List (String × Kind)} {x : String} {k : Kind} (h : l.lookup x = some k) :
    (x, k) ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨y, j⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [eq_of_beq he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem unit_boundOK_cap {p : Program} {e : String} {b : Bound} (h : BoundOK p e b) :
    b.sig.effect = e ∧ CapOK p b.sig ∧
      ∀ op ∈ b.sig.kinds.map (·.1), op ∈ (W2.effOps p e).map (·.name) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun od hod => ?_, fun op hop => h2.mem_iff.mp hop⟩
  rw [h1] at hod
  obtain ⟨⟨x, k⟩, hm, hx⟩ := List.mem_map.mp (h2.mem_iff.mpr (List.mem_map_of_mem hod))
  dsimp only at hx
  subst hx
  exact unit_lookup_some hm

theorem unit_rootKind {e : String} {sg : CapSig} (h : Check.rootSig e = some sg) :
    ∃ k, W2.rootKind e = some k := by
  unfold Check.rootSig at h
  split at h <;> (try simp at h) <;> simp [W2.rootKind, W2.rootOp]

/-- `main`'s bounds are the root's signatures. -/
theorem unit_main_sigs {p : Program} {l : List CapParam}
    (hroot : ∀ cp ∈ l, ∃ sg, Check.rootSig cp.effect = some sg ∧
      toSig sg = W2.rootSig p cp.effect) :
    l.map (W2.rootSig p ·.effect) =
      ((l.filterMap (Check.rootSig ·.effect)).map Bound.exact).map (fun b => toSig b.sig) ∧
    ((l.filterMap (Check.rootSig ·.effect)).map Bound.exact).length = l.length ∧
    ∀ cb ∈ l.zip ((l.filterMap (Check.rootSig ·.effect)).map Bound.exact),
      cb.2.sig.effect = cb.1.effect ∧ CapOK p cb.2.sig ∧
      ∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name) := by
  induction l with
  | nil => simp
  | cons cp l ih =>
    obtain ⟨sg, hsg, ht⟩ := hroot cp List.mem_cons_self
    obtain ⟨i1, i2, i3⟩ := ih fun c hc => hroot c (List.mem_cons_of_mem _ hc)
    simp only [List.filterMap_cons, hsg, List.map_cons, List.zip_cons_cons, List.length_cons,
      List.mem_cons, forall_eq_or_imp]
    have he : sg.effect = cp.effect := congrArg W2.Sig.effect ht
    have hk : sg.kinds = (W2.effOps p cp.effect).map fun od =>
        (od.name, (W2.rootKind cp.effect).getD .tail) := congrArg W2.Sig.kinds ht
    refine ⟨by rw [i1, ← ht]; rfl, by rw [i2], ⟨he, fun od hod => ?_, ?_⟩, i3⟩
    · show (sg.kinds.lookup od.name).isSome = true
      change od ∈ W2.effOps p sg.effect at hod
      rw [he] at hod
      rw [hk]
      exact unit_lookup_some (List.mem_map_of_mem (f := fun od : OpDecl =>
        (od.name, (W2.rootKind cp.effect).getD Kind.tail)) hod)
    · intro op hop
      change op ∈ sg.kinds.map (·.1) at hop
      rw [hk, List.map_map] at hop
      simpa [Function.comp_def] using hop

/-- A converged round's facts about one function, for `KnownOK` and `mainOk`. -/
theorem unit_fd_facts {p : Program} {K : List (Check.Inst × Summary)}
    (hn : NamesUnique p) (hmain : MainOk p) (hroot : RootStd p) {fd : FnDecl} (hfd : fd ∈ p.fns)
    {sm : Summary} (hbody : BodyOK p K fd sm) :
    sm.bounds.length = fd.caps.length ∧
    (∀ cb ∈ fd.caps.zip sm.bounds, cb.2.sig.effect = cb.1.effect ∧ CapOK p cb.2.sig ∧
      ∀ op ∈ cb.2.sig.kinds.map (·.1), op ∈ (W2.effOps p cb.1.effect).map (·.name)) ∧
    (fd.name = "main" → sm.bounds.map (fun b => toSig b.sig) = fd.caps.map (W2.rootSig p ·.effect)) := by
  by_cases hm : fd.name = "main"
  · obtain ⟨m, hmd, -, hcaps⟩ := hmain
    have hfd' : fnDecl p fd.name = some fd := find_name FnDecl.name hn.1 hfd
    rw [hm, hmd] at hfd'
    cases hfd'
    rw [hbody.1 hm]
    have := unit_main_sigs (p := p) (l := fd.caps) fun cp hcp => by
      obtain ⟨sg, hsg⟩ := Option.isSome_iff_exists.mp (hcaps cp hcp)
      exact ⟨sg, hsg, (hroot fd hmd cp hcp sg hsg).1⟩
    exact ⟨this.2.1, this.2.2, fun _ => this.1.symm⟩
  · obtain ⟨b, hmb, hsb⟩ := hbody.2.1 hm
    obtain ⟨h1, h2⟩ := unit_meetOf hmb
    rw [← hsb] at h1 h2
    refine ⟨h1, fun cb hcb => ?_, fun h => absurd h hm⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcb
    simp only [List.length_zip] at hi
    simp only [List.getElem_zip]
    exact unit_boundOK_cap (h2 i (by omega) (by omega))

/-- The known summaries of a converged round give the certificate's bounds (`unitBounds`) and
calls (`unitCalls`). -/
theorem unit_knownOK {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hn : NamesUnique p) (hmain : MainOk p) (hroot : RootStd p)
    (hfns : ∀ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ BodyOK p K fd sm)
    (hb : C.bounds = unitBounds p K) (hc : C.calls = unitCalls p K) : KnownOK p C K := by
  refine ⟨fun fd hfd => ?_, fun e he sg hsg op hop => ?_⟩
  · obtain ⟨sm, hl, hbody⟩ := hfns fd hfd
    obtain ⟨h1, h2, -⟩ := unit_fd_facts hn hmain hroot hfd hbody
    have hsig : W2.fnSigs p C fd = pauseB sm := by
      simp only [W2.fnSigs, hb, unitBounds]
      rw [unit_lookup_map_left FnDecl.name _ hn.1 _ hfd, hl]
      rfl
    refine ⟨sm, hl, hsig, ?_, h1, h2⟩
    simp only [W2.fnCalls, hc, unitCalls]
    rw [unit_lookup_map FnDecl.name _ hn.1 hfd, hl]
    rfl
  · -- each is a bound's signature, or one without some of its ops
    have hkey : ∃ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ ∃ b ∈ sm.bounds,
        sg.effect = b.sig.effect ∧ ∀ x ∈ sg.kinds, x ∈ b.sig.kinds := by
      rw [hb, unitBounds] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨fd, hfd, rfl⟩ := List.mem_map.mp he
        obtain ⟨sm, hl, -⟩ := hfns fd hfd
        simp only [hl, Option.map_some, Option.getD_some] at hsg
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsg
        obtain ⟨b, hb', rfl⟩ := pauseB_get hj
        exact ⟨fd, hfd, sm, hl, b, List.mem_of_getElem? hb', rfl, fun x hx => (mem_sigPause.mp hx).1⟩
      · obtain ⟨fd, hfd, rfl⟩ := List.mem_map.mp he
        obtain ⟨sm, hl, -⟩ := hfns fd hfd
        simp only [hl, Option.map_some, Option.getD_some] at hsg
        obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hsg
        exact ⟨fd, hfd, sm, hl, b, hb', rfl, fun _ h => h⟩
    obtain ⟨fd, hfd, sm, hl, b, hb', he1, hk1⟩ := hkey
    obtain ⟨sm', hl', hbody⟩ := hfns fd hfd
    rw [hl] at hl'; cases hl'
    obtain ⟨h1, h2, -⟩ := unit_fd_facts hn hmain hroot hfd hbody
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb'
    have hz : (fd.caps[i]'(by omega), sm.bounds[i]) ∈ fd.caps.zip sm.bounds :=
      List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
    obtain ⟨he2, -, hops⟩ := h2 _ hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hop
    rw [he1, he2]; exact hops x.1 (List.mem_map_of_mem (hk1 x hx))

/-- `W2.mainOk` from weir's W-Root checks and the root effects as the prelude declares them:
`main`'s certificate signatures are the root's. -/
theorem unit_mainOk {p : Program} {C : W2.Cert} {K : List (Check.Inst × Summary)}
    (hn : NamesUnique p) (hmain : MainOk p) (hroot : RootStd p)
    (hfns : ∀ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ BodyOK p K fd sm)
    (hb : C.bounds = unitBounds p K) : W2.mainOk p C = true := by
  obtain ⟨m, hmd, hp, hcaps⟩ := hmain
  have hf : findFn p "main" = some m := hmd
  have hmm : m ∈ p.fns := List.mem_of_find?_eq_some hmd
  have hname : m.name = "main" := by have := List.find?_some hmd; simpa using this
  obtain ⟨sm, hl, hbody⟩ := hfns m hmm
  obtain ⟨-, -, h3⟩ := unit_fd_facts hn ⟨m, hmd, hp, hcaps⟩ hroot hmm hbody
  have hsig : W2.fnSigs p C m = m.caps.map (W2.rootSig p ·.effect) := by
    simp only [W2.fnSigs, hb, unitBounds]
    rw [unit_lookup_map_left FnDecl.name _ hn.1 _ hmm, hl]
    rw [← h3 hname]
    -- no root op may suspend, so none is left out
    refine List.ext_getElem? fun j => ?_
    show (pauseB sm)[j]? = _
    cases hj : (pauseB sm)[j]? with
    | none =>
      rw [List.getElem?_eq_none_iff, pauseB_length] at hj
      exact (List.getElem?_eq_none (by simpa using hj)).symm
    | some b =>
      obtain ⟨bd, hbd, rfl⟩ := pauseB_get hj
      have hr : (sm.bounds.map (fun b => toSig b.sig))[j]? = some (toSig bd.sig) := by simp [hbd]
      rw [hr, sigPause_none]
      intro x hx
      have hm := List.mem_of_getElem? hr
      rw [h3 hname] at hm
      obtain ⟨cp, hcp, he⟩ := List.mem_map.mp hm
      obtain ⟨sgr, hsgr⟩ := Option.isSome_iff_exists.mp (hcaps cp hcp)
      obtain ⟨k, hk⟩ := unit_rootKind hsgr
      rw [← he] at hx
      simp only [W2.rootSig, hk, Option.getD_some, List.mem_map] at hx
      obtain ⟨od, -, rfl⟩ := hx
      unfold W2.rootKind at hk
      split at hk <;> cases hk <;> rfl
  unfold W2.mainOk
  simp only [hf, hp, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by rw [hsig, List.length_map], ?_⟩
  intro ⟨cp, sg⟩ hz
  rw [hsig] at hz
  obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
  have hj1 : j < m.caps.length := by simp at hj; omega
  have hcj : m.caps[j] = cp := by simpa using congrArg Prod.fst hjz
  have hsg : W2.rootSig p cp.effect = sg := by
    have := congrArg Prod.snd hjz; simp only [List.getElem_zip, List.getElem_map] at this
    rw [← this, hcj]
  obtain ⟨sgr, hsgr⟩ := Option.isSome_iff_exists.mp (hcaps cp (hcj ▸ List.getElem_mem hj1))
  have htail := (hroot m hmd cp (hcj ▸ List.getElem_mem hj1) sgr hsgr).2
  obtain ⟨k, hk⟩ := unit_rootKind hsgr
  rw [hk]
  dsimp only
  subst hsg
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨?_, rfl⟩, fun x hx => ?_⟩
  · by_cases ht : k = .tail
    · subst ht
      have := htail hk
      simp_all [List.all_eq_true]
    · cases k <;> simp_all
  · simp only [W2.rootSig, hk, Option.getD_some, List.mem_map] at hx
    obtain ⟨od, -, rfl⟩ := hx
    cases k <;> rfl

end KW.Refine
