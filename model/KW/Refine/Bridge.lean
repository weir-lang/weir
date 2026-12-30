/-
The refinement proof's only contact with R-Bound inference and the instance worklist
(`Check.checkProgram`, `runInstances`, `rounds`, `runRound`, `chkInst`, `infer`): `check p = []`
means that, in the round whose summaries are final, every function's and every drop glue's body
instance ran its last check (under the bounds that round settled) without reporting anything.
Everything else about the checker is read through the units' runs (`KW.Refine.Units`).
-/
module

public import KW.Refine.FrameInst

@[expose] public section

namespace KW.Refine
open KW.Check

/-! ## What inference keeps: `Keeps` without the report, which `infer` clears -/

structure KeepsI (s s' : St) : Prop where
  mute : s'.mute = s.mute
  prog : s'.prog = s.prog
  known : s'.known = s.known
  reached : s.reached <+: s'.reached

theorem KeepsI.refl (s : St) : KeepsI s s := ⟨rfl, rfl, rfl, List.prefix_refl _⟩

theorem KeepsI.trans {a b c : St} (h1 : KeepsI a b) (h2 : KeepsI b c) : KeepsI a c :=
  ⟨h2.mute.trans h1.mute, h2.prog.trans h1.prog, h2.known.trans h1.known,
    h1.reached.trans h2.reached⟩

theorem Keeps.toI {s s' : St} (h : Keeps s s') : KeepsI s s' :=
  ⟨h.mute, h.prog, h.known, h.reached⟩

def FrI {α} (m : M α) : Prop := ∀ s, KeepsI s (m.run s).2

theorem frI_of_fr {α} {m : M α} (h : Fr m) : FrI m := fun s => (h s).toI

theorem frI_bind {α β} {x : M α} {f : α → M β} (hx : FrI x) (hf : ∀ a, FrI (f a)) :
    FrI (x >>= f) := fun s => (hx s).trans (hf (x.run s).1 (x.run s).2)

theorem frI_pure {α} (a : α) : FrI (pure a : M α) := fun s => KeepsI.refl s

theorem run_bind {α β} (x : M α) (f : α → M β) (s : St) :
    (x >>= f).run s = (f (x.run s).1).run (x.run s).2 := rfl

theorem run_modify (f : St → St) (s : St) : (modify f : M Unit).run s = ((), f s) := rfl

theorem keepsI_clear (s : St) : KeepsI s { s with diags := [] } :=
  ⟨rfl, rfl, rfl, List.prefix_refl _⟩

theorem fr_constraints (b : UnitBounds) : Fr (constraints b) := by
  unfold constraints; fr_tac
fr_register fr_constraints

theorem frI_infer {iface : Bool} {body : UnitBounds → M Summary} (hb : ∀ b, Fr (body b)) :
    ∀ n b, FrI (infer iface body n b) := by
  intro n
  induction n with
  | zero =>
    intro b; rw [infer]
    exact frI_of_fr (fr_bind (by fr_tac) fun _ => fr_bind (hb b) fun _ => by fr_tac)
  | succ n ih =>
    intro b; rw [infer]
    refine frI_bind (frI_of_fr (by fr_tac)) fun _ => frI_bind (frI_of_fr (hb b)) fun _ =>
      frI_bind (frI_of_fr (fr_constraints b)) fun cs => frI_bind (frI_of_fr (by fr_tac)) fun _ => ?_
    dsimp only
    split
    · exact frI_pure _
    · exact frI_bind (fun s => ⟨rfl, rfl, rfl, List.prefix_refl _⟩) fun _ => ih _

theorem keeps_unit (s : St) (u : Option (List Nat × Bool)) : Keeps s { s with unit := u } :=
  ⟨List.prefix_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, List.prefix_refl _⟩

/-- `infer`'s result is the last check's, run from a state with an empty report (inference
clears it before each re-check); what follows that check only adds to the report. -/
theorem infer_last {iface : Bool} {body : UnitBounds → M Summary} (hb : ∀ b, Fr (body b))
    (I : UnitBounds → Prop) (hI : ∀ b ns, I b → I (b.meet ns)) :
    ∀ n b s, I b → s.diags = [] →
      I ((infer iface body n b).run s).1.1 ∧ ∃ s1, KeepsI s s1 ∧ s1.diags = [] ∧
        ((infer iface body n b).run s).1.2 = ((body ((infer iface body n b).run s).1.1).run s1).1 ∧
        Keeps ((body ((infer iface body n b).run s).1.1).run s1).2 ((infer iface body n b).run s).2 := by
  intro n
  induction n with
  | zero =>
    intro b s hb0 hd
    rw [infer]
    simp only [run_bind]
    exact ⟨hb0, { s with unit := some ([], iface) }, ⟨rfl, rfl, rfl, List.prefix_refl _⟩, hd, rfl,
      (fr_constraints b _).trans (keeps_unit _ _)⟩
  | succ n ih =>
    intro b s hb0 hd
    rw [infer]
    simp only [run_bind, run_modify]
    generalize hcs : ((constraints b).run ((body b).run { s with unit := some ([], iface) }).2).1 = cs
    have kb := hb b { s with unit := some ([], iface) }
    have kc := fr_constraints b ((body b).run { s with unit := some ([], iface) }).2
    split
    · exact ⟨hb0, { s with unit := some ([], iface) }, ⟨rfl, rfl, rfl, List.prefix_refl _⟩, hd, rfl,
        kc.trans (keeps_unit _ _)⟩
    · simp only [run_bind, run_modify]
      have k3 := kc.trans (keeps_unit _ none)
      obtain ⟨h1, s1, k1, h2, h4, h5⟩ := ih (b.meet cs)
        { ((constraints b).run ((body b).run { s with unit := some ([], iface) }).2).2 with
          unit := none, diags := [] } (hI b cs hb0) rfl
      exact ⟨h1, s1, ((((keeps_unit s _).trans (kb.trans k3)).toI.trans (keepsI_clear _))).trans k1,
        h2, h4, h5⟩

theorem frI_chkInst (n : Nat) (u : Inst) : FrI (chkInst n u) := by
  unfold chkInst
  refine frI_bind (frI_of_fr fr_prog) fun _ => ?_
  cases u with
  | body f =>
    dsimp only; split
    · exact frI_pure _
    · split
      · exact frI_of_fr (fr_chkFnInst _ _ _)
      · split
        · exact frI_of_fr (fr_chkFnInst _ _ _)
        · refine frI_bind (frI_infer (fun _ => fr_chkFnInst _ _ _) _ _) fun _ => ?_
          split <;> exact frI_of_fr (by fr_tac)
  | handler hn =>
    dsimp only; split
    · exact frI_pure _
    · refine frI_bind (frI_infer (fun _ => fr_chkHandlerBody _ _ _) _ _) fun _ => ?_
      exact frI_of_fr (by fr_tac)
  | drop sn =>
    dsimp only; split
    · exact frI_pure _
    · split
      · exact frI_pure _
      · split
        · exact frI_of_fr (fr_chkDropInst _ _ _ _)
        · refine frI_bind (frI_infer (fun _ => fr_chkDropInst _ _ _ _) _ _) fun _ => ?_
          exact frI_pure _

/-! ## The bounds inference settles -/

/-- The bounds inference may reach from `b0`: `b0` met with constraints, any number of times. -/
inductive MeetOf (b0 : UnitBounds) : UnitBounds → Prop
  | base : MeetOf b0 b0
  | step {b : UnitBounds} (ns : List Need) : MeetOf b0 b → MeetOf b0 (b.meet ns)

/-! ## A body instance whose round reports nothing -/

/-- The state a unit's instance starts from in a round with summaries `K`. -/
structure StartOK (p : Program) (K : List (Inst × Summary)) (s : St) : Prop where
  prog : s.prog = p
  mute : s.mute = 0
  known : s.known = K
  diags : s.diags = []

structure Silent (s : St) : Prop where
  diags : s.diags = []

theorem Silent.of_keeps {s s' : St} (k : Keeps s s') (h : Silent s') : Silent s :=
  ⟨List.prefix_nil.mp (h.1 ▸ k.diags)⟩

theorem StartOK.quiet {p : Program} {K : List (Inst × Summary)} {s s' : St} (hs : StartOK p K s)
    (h : Silent s') : Quiet s s' := h.1.trans hs.diags.symm

/-- If the run of `m` from `s` ends having reported nothing, `P` holds of its value and state. -/
def Sil {α} (m : M α) (s : St) (P : α → St → Prop) : Prop :=
  Silent (m.run s).2 → P (m.run s).1 (m.run s).2

theorem sil_bind {α β} {x : M α} {f : α → M β} {s : St} {P : β → St → Prop}
    (hf : ∀ a, Fr (f a)) (h : Sil x s fun a s1 => Sil (f a) s1 P) : Sil (x >>= f) s P :=
  fun hq => h (hq.of_keeps (hf _ _)) hq

theorem sil_const {α} {m : M α} {s : St} {P : α → St → Prop} (h : ∀ a s', P a s') : Sil m s P :=
  fun _ => h _ _

theorem sil_prog {α} {k : Program → M α} {s : St} {P : α → St → Prop}
    (h : Sil (k s.prog) s P) : Sil (prog >>= k) s P := h

/-- Every value `m` returns satisfies `P`. -/
def Ret {α} (m : M α) (P : α → Prop) : Prop := ∀ s, P (m.run s).1

theorem ret_bind {α β} {x : M α} {f : α → M β} {P : β → Prop} (h : ∀ a, Ret (f a) P) :
    Ret (x >>= f) P := fun s => h (x.run s).1 (x.run s).2

theorem ret_pure {α} {a : α} {P : α → Prop} (h : P a) : Ret (pure a : M α) P := fun _ => h

theorem chkFnInst_bounds (n : Nat) (fd : FnDecl) (sigs : List CapSig) :
    Ret (chkFnInst n fd sigs) (·.bounds = sigs.map Bound.exact) := by
  unfold chkFnInst
  repeat'
    first
    | with_reducible apply ret_bind
    | with_reducible exact ret_pure rfl
    | split
    | dsimp only
    | intro

theorem map_sig_exact (sigs : List CapSig) : (sigs.map Bound.exact).map (·.sig) = sigs := by
  induction sigs <;> simp_all [Bound.exact]

/-- What a body instance's quiet last check is: `main`'s under the root's signatures, any other
function's under bounds inference reached from the declared ones. -/
def BodyOK (p : Program) (K : List (Inst × Summary)) (fd : FnDecl) (sm : Summary) : Prop :=
  (fd.name = "main" → sm.bounds = (fd.caps.filterMap (rootSig ·.effect)).map Bound.exact) ∧
  (fd.name ≠ "main" → ∃ b, MeetOf { caps := declaredBounds p fd } b ∧ sm.bounds = b.caps) ∧
  ∃ s, StartOK p K s ∧ Quiet s ((chkFnInst fuel fd (sm.bounds.map (·.sig))).run s).2 ∧
    sm.aborts = ((chkFnInst fuel fd (sm.bounds.map (·.sig))).run s).1.aborts ∧
    sm.pauses = ((chkFnInst fuel fd (sm.bounds.map (·.sig))).run s).1.pauses

theorem sil_body {p : Program} {K : List (Inst × Summary)} {t : St} {fd : FnDecl}
    (hs : StartOK p K t) (hfd : fnDecl p fd.name = some fd) :
    Sil (chkInst fuel (.body fd.name)) t fun sm _ => BodyOK p K fd sm := by
  unfold chkInst
  refine sil_prog ?_
  dsimp only
  rw [hs.prog, hfd]
  dsimp only
  split
  · rename_i hm
    intro hq
    have hb := chkFnInst_bounds fuel fd (fd.caps.filterMap (rootSig ·.effect)) t
    refine ⟨fun _ => hb, fun h => absurd (by simpa using hm) h, t, hs, ?_⟩
    rw [hb, map_sig_exact]
    exact ⟨hs.quiet hq, rfl, rfl⟩
  · rename_i hm
    have hm' : fd.name ≠ "main" := by simpa using hm
    split
    · rename_i hc
      intro hq
      have hb := chkFnInst_bounds fuel fd [] t
      have hc' : fd.caps = [] := List.isEmpty_iff.mp hc
      refine ⟨fun e => absurd e hm', fun _ => ⟨_, .base, ?_⟩, t, hs, ?_⟩
      · rw [hb]; simp [declaredBounds, startBounds, hc']
      · rw [hb]; exact ⟨hs.quiet hq, rfl, rfl⟩
    · rw [show UnitBounds.start (declaredBounds p fd) [] = { caps := declaredBounds p fd } from rfl]
      refine sil_bind (fun _ => by fr_tac) ?_
      intro hq
      obtain ⟨hI, s1, k1, hd1, he, hk⟩ := infer_last (iface := false)
        (body := fun b => chkFnInst fuel fd (b.caps.map (·.sig))) (fun _ => fr_chkFnInst _ _ _)
        (MeetOf { caps := declaredBounds p fd }) (fun _ ns h => .step ns h) maxNarrowings
        { caps := declaredBounds p fd } t .base hs.diags
      generalize hR : (infer false (fun b => chkFnInst fuel fd (b.caps.map (·.sig)))
        maxNarrowings { caps := declaredBounds p fd }).run t = R at hI he hk hq ⊢
      have key : BodyOK p K fd { R.1.2 with bounds := R.1.1.caps } := by
        refine ⟨fun e => absurd e hm', fun _ => ⟨_, hI, rfl⟩, s1,
          ⟨hs.prog ▸ k1.prog, hs.mute ▸ k1.mute, hs.known ▸ k1.known, hd1⟩, ?_⟩
        exact ⟨((hq.of_keeps hk).1).trans hd1.symm, by have := congrArg Summary.aborts he; exact this,
          by have := congrArg Summary.pauses he; exact this⟩
      split
      · exact sil_bind (fun _ => fr_pure _) (sil_const fun _ _ _ => key)
      · exact fun _ => key

set_option maxHeartbeats 800000 in
theorem sil_drop {p : Program} {K : List (Inst × Summary)} {t : St} {sd : StructDecl}
    {body : Expr} (hs : StartOK p K t) (hsd : structDecl p sd.name = some sd)
    (hb : sd.drop = some body) (hc : sd.dropCaps = []) :
    Sil (chkInst fuel (.drop sd.name)) t fun _ _ =>
      ∃ s, StartOK p K s ∧ Quiet s ((chkDropInst fuel sd body []).run s).2 := by
  unfold chkInst
  refine sil_prog ?_
  dsimp only
  rw [hs.prog, hsd]
  dsimp only
  rw [hb]
  dsimp only
  rw [hc]
  intro hq
  exact ⟨t, hs, hs.quiet hq⟩

/-- What a handler's body instance's quiet last check is: under bounds inference from the top
bounds, its summary the last check's with the answer bound and resume envelope inference reached. -/
def HandlerOK (p : Program) (K : List (Inst × Summary)) (h : HandlerDecl) (sm : Summary) : Prop :=
  ∃ b, MeetOf { caps := startBounds p h.caps } b ∧ ∃ s, StartOK p K s ∧
    Quiet s ((chkHandlerBody fuel h b).run s).2 ∧ sm.bounds = b.caps ∧
    sm.handler = ((chkHandlerBody fuel h b).run s).1.handler.map fun hi =>
      { hi with answer := (match hi.answer with | .open_ _ => .open_ b.answer | a => a),
                resume := b.resume }

theorem sil_handler {p : Program} {K : List (Inst × Summary)} {t : St} {h : HandlerDecl}
    (hs : StartOK p K t) (hh : handlerDecl p h.name = some h) :
    Sil (chkInst fuel (.handler h.name)) t fun sm _ => HandlerOK p K h sm := by
  unfold chkInst
  refine sil_prog ?_
  dsimp only
  rw [hs.prog, hh]
  dsimp only
  refine sil_bind (fun _ => by fr_tac) ?_
  intro hq
  obtain ⟨hI, s1, k1, hd1, he, hk⟩ := infer_last (iface := true)
    (body := chkHandlerBody fuel h) (fun _ => fr_chkHandlerBody _ _ _)
    (MeetOf { caps := startBounds p h.caps }) (fun _ ns h => .step ns h) maxNarrowings
    { caps := startBounds p h.caps } t .base hs.diags
  intro _
  refine ⟨_, hI, s1, ⟨hs.prog ▸ k1.prog, hs.mute ▸ k1.mute, hs.known ▸ k1.known, hd1⟩,
    ((hq.of_keeps hk).1).trans hd1.symm, rfl, ?_⟩
  rw [← he]
  rfl

/-! ## One round -/

theorem run_get_bind {α} (g : St → M α) (s : St) : ((get : M St) >>= g).run s = (g s).run s := rfl

theorem run'_forIn {l : List Nat} {out : List Res} {f : Nat → List Res → M (ForInStep (List Res))}
    {s : St} : StateT.run' (forIn l out f >>= fun a => pure a : M (List Res)) s =
      ((forIn l out f).run s).1 := rfl

/-- A loop over `range' a n` whose step `f i` either stops (only at `i ≥ N`) or appends an entry
`r` with `G i r` has, for each `j < N` in range, such an entry. -/
theorem round_loop {f : Nat → List Res → M (ForInStep (List Res))} {Inv : St → Prop}
    {G : Nat → Res → Prop} {N : Nat}
    (hf : ∀ i out s, Inv s → ((f i out).run s = (.done out, s) ∧ N ≤ i) ∨
      ∃ r, ((f i out).run s).1 = .yield (out ++ [r]) ∧ Inv ((f i out).run s).2 ∧ G i r) :
    ∀ n a out s, Inv s → (∀ x ∈ out, x ∈ ((forIn (List.range' a n) out f).run s).1) ∧
      ∀ j, a ≤ j → j < a + n → j < N → ∃ r ∈ ((forIn (List.range' a n) out f).run s).1, G j r := by
  intro n
  induction n with
  | zero => exact fun a out s _ => ⟨fun x hx => hx, fun j h1 h2 _ => by omega⟩
  | succ n ih =>
    intro a out s hs
    rw [List.range'_succ, List.forIn_cons, run_bind]
    rcases hf a out s hs with ⟨he, hN⟩ | ⟨r, he, hi, hg⟩
    · rw [he]
      exact ⟨fun x hx => hx, fun j h1 _ h3 => by omega⟩
    · rw [he]
      obtain ⟨ih1, ih2⟩ := ih (a + 1) (out ++ [r]) _ hi
      refine ⟨fun x hx => ih1 x (List.mem_append_left _ hx), fun j h1 h2 h3 => ?_⟩
      by_cases hj : j = a
      · subst hj; exact ⟨r, ih1 r (by simp), hg⟩
      · exact ih2 j (by omega) (by omega) h3

/-- Root `i`'s entry `r` in a round with summaries `K`: its instance, run from a fresh start. -/
def Ran (p : Program) (K : List (Inst × Summary)) (roots : List Inst) (i : Nat) (r : Res) : Prop :=
  ∀ h : i < roots.length, r.1 = roots[i] ∧ ∃ t, StartOK p K t ∧
    ((chkInst fuel r.1).run t).1 = r.2.1 ∧ ((chkInst fuel r.1).run t).2.diags = r.2.2

theorem runRound_ran {p : Program} {K : List (Inst × Summary)} {roots : List Inst}
    (hN : roots.length ≤ maxInsts) :
    ∀ j < roots.length, ∃ r ∈ runRound p (diverging p) K roots, Ran p K roots j r := by
  intro j hj
  unfold runRound
  dsimp only
  rw [run'_forIn, List.range_eq_range']
  refine (round_loop (Inv := fun s => s.prog = p ∧ s.mute = 0 ∧ s.known = K ∧ roots <+: s.reached)
    (N := roots.length) ?_ maxInsts 0 [] _ ⟨rfl, rfl, rfl, List.prefix_refl _⟩).2 j
    (Nat.zero_le _) (by omega) hj
  intro i out s ⟨hp, hm, hk, hr⟩
  rw [run_get_bind]
  split
  · rename_i u hu
    right
    let s0 : St := { s with diags := [], checking := u.key }
    have k := frI_chkInst fuel u s0
    refine ⟨(u, ((chkInst fuel u).run s0).1, ((chkInst fuel u).run s0).2.diags), rfl,
      ⟨k.prog.trans hp, k.mute.trans hm, k.known.trans hk, hr.trans k.reached⟩, ?_⟩
    intro hi
    refine ⟨?_, s0, ⟨hp, hm, hk, rfl⟩, rfl, rfl⟩
    rw [hr.getElem hi]
    exact (Option.some.inj (((List.getElem?_eq_getElem _).symm.trans hu))).symm
  · rename_i hu
    left
    refine ⟨rfl, ?_⟩
    have := hr.length_le
    have hn : s.reached[i]? = none := by
      cases h : s.reached[i]? with
      | none => rfl
      | some u => exact (hu u h).elim
    have := List.getElem?_eq_none_iff.mp hn
    omega

theorem finish_quiet {res : List Res} (h : finish res = []) {u : Inst} {sm : Summary}
    {ds : List Diag} (hr : (u, sm, ds) ∈ res) : ds = [] := by
  unfold finish at h
  rw [List.flatMap_eq_nil_iff] at h
  exact h _ hr

theorem stable_lookup {a b : List (Inst × Summary)} (h : stable a b = true) {u : Inst}
    {s : Summary} (hm : (u, s) ∈ a) : b.lookup u = some s := by
  unfold stable at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact eq_of_beq (h.2 _ hm)

/-! ## The program -/

/-- The roots `checkProgram` hands the worklist when `main` is well-formed (W-Root). -/
def rootsOf (p : Program) : List Inst :=
  (p.fns.map (·.name)).eraseDups.map Inst.body ++ unitRoots p

/-- Side condition: the rounds converge within `maxRounds`, to summaries `K` the last round was
checked against and reproduced (`stable`); it is that round's results that `runInstances`
reports. Otherwise the model starts the rounds over from narrower bounds (`settle`), or gives up. -/
def Converged (p : Program) (K : List (Inst × Summary)) : Prop :=
  rounds p (rootsOf p) = (runRound p (diverging p) K (rootsOf p), none) ∧
  stable ((runRound p (diverging p) K (rootsOf p)).map fun r => (r.1, r.2.1)) K = true

/-- Rounds that converge are not started over. -/
theorem settle_converged {p : Program} {roots : List Inst} {res : List Res}
    (h : rounds p roots [] = (res, none)) : ∀ n, settle p roots n [] = res
  | 0 => congrArg Prod.fst h
  | n + 1 => by
    change settleFrom p roots (settle p roots n) [] = res
    delta settleFrom
    rw [h]

/-- Item names are unique (`checkDecls`' W-Name): `find?` by name finds each item. -/
def NamesUnique (p : Program) : Prop :=
  (p.fns.map (·.name)).Nodup ∧ (p.structs.map (·.name)).Nodup

def MainOk (p : Program) : Prop :=
  ∃ m, fnDecl p "main" = some m ∧ m.params = [] ∧ ∀ cp ∈ m.caps, (rootSig cp.effect).isSome

/-- What `check p = []` says of every unit, read in the converged round. -/
structure UnitsQuiet (p : Program) (K : List (Inst × Summary)) : Prop where
  main : MainOk p
  fns : ∀ fd ∈ p.fns, ∃ sm, K.lookup (.body fd.name) = some sm ∧ BodyOK p K fd sm
  glue : ∀ sd ∈ p.structs, ∀ body, sd.drop = some body → sd.dropCaps = [] →
    ∃ s, StartOK p K s ∧ Quiet s ((chkDropInst fuel sd body []).run s).2
  handlers : ∀ h ∈ p.handlers, ∃ sm, K.lookup (.handler h.name) = some sm ∧ HandlerOK p K h sm

theorem checkProgram_nil {p : Program} (h : check p = []) : checkProgram p = [] := by
  unfold check at h
  cases hc : checkProgram p with
  | nil => rfl
  | cons d ds =>
    rw [hc] at h
    -- `loanOnce` keeps the first report (decision 7207).
    cases he : loanOnce (d :: ds) with
    | nil => exact absurd he loanOnce_ne_nil
    | cons e es => rw [he] at h; simp [List.eraseDups_cons] at h

theorem find_name {α} {l : List α} (f : α → String) (h : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun y => f y == f x) = some x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.find?_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hne : f a ≠ f x := fun e => h.1 (e ▸ List.mem_map_of_mem hx')
      have hb : (f a == f x) = false := by simp [hne]
      simp [hb, ih h.2 hx']

theorem checkProgram_parts {p : Program} (h : checkProgram p = []) :
    checkDecls p = [] ∧ MainOk p ∧ runInstances p (rootsOf p) = [] := by
  unfold checkProgram at h
  cases hm : fnDecl p "main" with
  | none => simp [hm] at h
  | some m =>
    cases hf : m.caps.find? (fun (cp : CapParam) => (rootSig cp.effect).isNone) with
    | some cp => simp [hm, hf] at h
    | none =>
      have hcaps : ∀ cp ∈ m.caps, (rootSig cp.effect).isSome := fun cp hcp => by
        have := List.find?_eq_none.mp hf cp hcp
        cases h : rootSig cp.effect <;> simp_all
      simp only [hm, hf] at h
      simp only [List.append_eq_nil_iff] at h
      obtain ⟨⟨hd, hp⟩, hr⟩ := h
      refine ⟨hd, ⟨m, hm, ?_, hcaps⟩, ?_⟩
      · cases hq : m.params <;> simp_all
      · unfold rootsOf
        have e : ∀ l : List String, l.filterMap (fun f =>
            if (f == "main" && !true) = true then none else some (Inst.body f)) = l.map Inst.body :=
          fun l => by simp
        rw [← e]; exact hr

theorem body_mem_roots {p : Program} {fd : FnDecl} (hfd : fd ∈ p.fns) :
    Inst.body fd.name ∈ rootsOf p := by
  unfold rootsOf
  simp only [List.mem_append, List.mem_map, List.mem_eraseDups]
  exact Or.inl ⟨fd.name, ⟨fd, hfd, rfl⟩, rfl⟩

theorem drop_mem_roots {p : Program} {sd : StructDecl} {body : Expr} (hsd : sd ∈ p.structs)
    (hb : sd.drop = some body) : Inst.drop sd.name ∈ rootsOf p := by
  unfold rootsOf unitRoots
  simp only [List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr (Or.inr ⟨sd, ⟨hsd, by simp [hb]⟩, rfl⟩)

theorem handler_mem_roots {p : Program} {h : HandlerDecl} (hh : h ∈ p.handlers) :
    Inst.handler h.name ∈ rootsOf p := by
  unfold rootsOf unitRoots
  simp only [List.mem_append, List.mem_map, List.mem_eraseDups]
  exact Or.inr (Or.inl ⟨h.name, ⟨h, hh, rfl⟩, rfl⟩)

/-- **The bridge.** Under convergence, with the roots within `maxInsts` and unique item names,
`check p = []` gives every function's, drop glue's and handler's quiet last check. -/
theorem check_unitsQuiet {p : Program} {K : List (Inst × Summary)} (hn : NamesUnique p)
    (hhn : (p.handlers.map (·.name)).Nodup) (hlen : (rootsOf p).length ≤ maxInsts) (hc : Converged p K)
    (h : check p = []) :
    UnitsQuiet p K := by
  obtain ⟨-, hmain, hrun⟩ := checkProgram_parts (checkProgram_nil h)
  obtain ⟨heq, hst⟩ := hc
  have hfin : finish (runRound p (diverging p) K (rootsOf p)) = [] :=
    (congrArg finish (settle_converged heq maxStarts)).symm.trans hrun
  have ran := runRound_ran (p := p) (K := K) hlen
  -- Root `j`, read in the round: quiet, started fresh, with `K`'s summary.
  have root : ∀ j (hj : j < (rootsOf p).length), ∃ t, K.lookup (rootsOf p)[j] =
        some ((chkInst fuel (rootsOf p)[j]).run t).1 ∧ StartOK p K t ∧
        Silent ((chkInst fuel (rootsOf p)[j]).run t).2 := by
    intro j hj
    obtain ⟨⟨u, sm, ds⟩, hr, hran⟩ := ran j hj
    obtain ⟨hr1, t, hs, e1, e2⟩ := hran hj
    dsimp only at hr1 e1 e2
    subst hr1
    refine ⟨t, ?_, hs, ⟨by rw [e2, finish_quiet hfin hr]⟩⟩
    rw [e1]
    exact stable_lookup hst (List.mem_map.mpr ⟨_, hr, rfl⟩)
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro fd hfd
    obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp (body_mem_roots hfd)
    obtain ⟨t, hk, hs, hq⟩ := root j hj
    rw [hjr] at hk hq
    exact ⟨_, hk, sil_body hs (find_name FnDecl.name hn.1 hfd) hq⟩
  · intro sd hsd body hb hcaps
    obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp (drop_mem_roots hsd hb)
    obtain ⟨t, -, hs, hq⟩ := root j hj
    rw [hjr] at hq
    exact sil_drop hs (find_name StructDecl.name hn.2 hsd) hb hcaps hq
  · intro h hh
    obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.mp (handler_mem_roots hh)
    obtain ⟨t, hk, hs, hq⟩ := root j hj
    rw [hjr] at hk hq
    exact ⟨_, hk, sil_handler hs (find_name HandlerDecl.name hhn hh) hq⟩

end KW.Refine
