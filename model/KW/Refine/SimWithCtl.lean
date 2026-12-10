/-
The frame of the `with` case: a quiet run of `chkWith` restores the context shape and keeps the
frame invariant, from the body's frame and the trace of the run (`with_ctl_core`).
-/
module

public import KW.Refine.SimWithTrace
public import KW.Refine.BWConsWithTr
public import KW.Refine.GuardCut

@[expose] public section

set_option linter.deprecated false

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `Keep` against a fixed reference state's bindings: composes without `Ctl`. -/
structure KP (s0 : St) (N : List String) (a b : St) : Prop where
  flow : ∀ id ∈ locIds (binds s0.ctx), Unnamed s0 N id → a.flow.get id = true → b.flow.get id = true
  paths : ∀ u F, b.aborted.lookup u = some F → a.aborted.lookup u = none →
    ∀ id ∈ locIds (binds s0.ctx), lvlOf s0 id ≤ u → Unnamed s0 N id → ¬ Crossed s0.ctx u id →
    a.flow.get id = true → F.get id = true
  old : ∀ u F F', a.aborted.lookup u = some F → b.aborted.lookup u = some F' →
    ∀ id ∈ locIds (binds s0.ctx), lvlOf s0 id ≤ u → Unnamed s0 N id → ¬ Crossed s0.ctx u id →
    a.flow.get id = true → F.get id = true → F'.get id = true

theorem KP.trans {s0 a b c : St} {N : List String} (h1 : KP s0 N a b) (h2 : KP s0 N b c) :
    KP s0 N a c := by
  refine ⟨fun id hid hn h => h2.flow id hid hn (h1.flow id hid hn h),
    fun u F hF hn id hid hle hun hcr hown => ?_, fun u F F' hF hF' id hid hle hun hcr hown hFi => ?_⟩
  · cases e : b.aborted.lookup u with
    | none => exact h2.paths u F hF e id hid hle hun hcr (h1.flow id hid hun hown)
    | some F2 =>
      exact h2.old u F2 F e hF id hid hle hun hcr (h1.flow id hid hun hown)
        (h1.paths u F2 e hn id hid hle hun hcr hown)
  · cases e : b.aborted.lookup u with
    | none => exact h2.paths u F' hF' e id hid hle hun hcr (h1.flow id hid hun hown)
    | some F2 =>
      exact h2.old u F2 F' e hF' id hid hle hun hcr (h1.flow id hid hun hown)
        (h1.old u F F2 hF e id hid hle hun hcr hown hFi)

theorem KP.of_flow {s0 a b : St} {N : List String}
    (hf : ∀ id ∈ locIds (binds s0.ctx), a.flow.get id = true → b.flow.get id = true)
    (hab : b.aborted = a.aborted) : KP s0 N a b :=
  ⟨fun id hid _ h => hf id hid h, fun u F hF hn => (by rw [hab] at hF; rw [hF] at hn; cases hn),
   fun u F F' hF hF' _ _ _ _ _ _ hFi => (by rw [hab, hF] at hF'; cases hF'; exact hFi)⟩

theorem KP.of_keep {s0 a b : St} {N N' : List String} (h : Keep N' a b)
    (hl : ∀ id ∈ locIds (binds s0.ctx), id ∈ locIds (binds a.ctx))
    (hu : ∀ id ∈ locIds (binds s0.ctx), Unnamed s0 N id → Unnamed a N' id)
    (hlv : ∀ id ∈ locIds (binds s0.ctx), lvlOf a id = lvlOf s0 id)
    (hg : a.ctx.guards = s0.ctx.guards) (hs : a.ctx.scopes = s0.ctx.scopes) : KP s0 N a b := by
  have hx : ∀ u id, Crossed a.ctx u id ↔ Crossed s0.ctx u id := fun _ _ => Crossed.of_ctx hg hs
  exact ⟨fun id hid hn h' => h.flow id (hl id hid) (hu id hid hn) h',
    fun u F hF hn id hid hle hun hcr hown => h.paths u F hF hn id (hl id hid)
      (by rw [hlv id hid]; exact hle) (hu id hid hun) (fun e => hcr ((hx u id).mp e)) hown,
    fun u F F' hF hF' id hid hle hun hcr hown hFi => h.old u F F' hF hF' id (hl id hid)
      (by rw [hlv id hid]; exact hle) (hu id hid hun) (fun e => hcr ((hx u id).mp e)) hown hFi⟩

theorem KP.keep {s b : St} {N : List String} (h : KP s N s b) : Keep N s b := ⟨h.flow, h.paths, h.old⟩

theorem with_push_get {a : Array Local} {x : Local} {id : Nat} {l : Local} (h : a[id]? = some l) :
    (a.push x)[id]? = some l := by
  have hlt : id < a.size := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push]; rw [if_neg (by omega)]; exact h

theorem with_push_getD {a : Array Local} {x : Local} {id : Nat} (h : id < a.size) :
    (a.push x).getD id default = a.getD id default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg (show id ≠ a.size by omega)]

theorem with_set_get_ne (f : Flow) (i j : Nat) (b : Bool) (os : List Nat) (h : j ≠ i) :
    ((f.set i b).setOrig i os).get j = f.get j := by
  rw [Flow.get_setOrig, Flow.get_set, if_neg h]

theorem wp_forIn_bind_inv {γ δ β : Type} {xs : List γ} {init : δ} {f : γ → δ → Check.M (ForInStep δ)}
    {g : δ → Check.M β} {s : St} {Q : β → St → Prop} (I : δ → Prop)
    (hf : ∀ a ∈ xs, ∀ b t, I b → WP (f a b) t fun r _ => I r.value) (hi : I init)
    (hg : ∀ b t, I b → WP (g b) t Q) : WP (forIn xs init f >>= g) s Q := by
  induction xs generalizing init s with
  | nil => exact hg init s hi
  | cons a xs ih =>
    rw [List.forIn_cons, bind_assoc]
    apply wp_bind
    refine wp_mono (hf a List.mem_cons_self init s hi) fun r t hr => ?_
    cases r with
    | done b => exact hg b t hr
    | yield b => exact ih (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hr

theorem with_lookup_filter_ne (xs : List (Int × Flow)) (L u : Int) (h : u ≠ L) :
    (xs.filter (·.1 != L)).lookup u = xs.lookup u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, f⟩ := x
    by_cases hk : k = L
    · subst hk
      have : (u == k) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · have hk' : (k != L) = true := by simpa using hk
      simp only [List.filter_cons, hk', ite_true, List.lookup_cons]
      split <;> simp_all

theorem with_lookup_filter_eq (xs : List (Int × Flow)) (L : Int) :
    (xs.filter (·.1 != L)).lookup L = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, f⟩ := x
    by_cases hk : k = L
    · subst hk; simp [ih]
    · have hk' : (k != L) = true := by simpa using hk
      have : (L == k) = false := by simpa using fun e => hk e.symm
      simp only [List.filter_cons, hk', ite_true, List.lookup_cons, this, ih]

/-- `WInv0.genU` across a step that extends the locals, binds no older local anew and pushes no
generation: the step's flow and abort records keep each older generation unowned. -/
theorem with_genU {p : Program} {s t : St} (hw : WInv p s) (hl : LocExt s t)
    (hb : ∀ j < s.ctx.locals.size, j ∈ locIds (binds t.ctx) → j ∈ locIds (binds s.ctx))
    (hnew : ∀ j, s.ctx.locals.size ≤ j → j < t.ctx.locals.size →
      (t.ctx.locals.getD j default).kind ≠ .generation)
    (hf : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind = .generation →
      s.flow.get j = false → t.flow.get j = false)
    (ha : ∀ j < s.ctx.locals.size, (s.ctx.locals.getD j default).kind = .generation →
      (∀ u F, s.aborted.lookup u = some F → F.get j = false) →
      ∀ u F, t.aborted.lookup u = some F → F.get j = false) :
    ∀ j < t.ctx.locals.size, (t.ctx.locals.getD j default).kind = .generation →
      j ∉ locIds (binds t.ctx) ∧ t.flow.get j = false ∧
      ∀ u F, t.aborted.lookup u = some F → F.get j = false := by
  intro j hj hk
  by_cases hs : j < s.ctx.locals.size
  · rw [hl.getD hs] at hk
    obtain ⟨a, c, d⟩ := hw.genU j hs hk
    exact ⟨fun m => a (hb j hs m), hf j hs hk c, ha j hs hk d⟩
  · exact absurd hk (hnew j (by omega) hj)

/-- Unowning a local that is not pending keeps the frame invariant. -/
theorem with_winv_setFree {p : Program} {t : St} {id : Nat} (hw : WInv p t)
    (hp : id ∉ t.ctx.pending) (hsz : id < t.ctx.locals.size) :
    WInv p { t with flow := t.flow.set id false } := by
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, hw.pendFresh,
    hw.pendNG, ?_, hw.guardIds, ?_, hw.bindSz, hw.bindLe, hw.guardLe, hw.abSz, hw.outer, hw.capsLe, hw.frame,
    hw.selfIds, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    with_genU hw ⟨Nat.le_refl _, fun _ _ h => h⟩ (fun _ _ m => m)
      (fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) (fun j _ _ c => by
      change (t.flow.set id false).get j = false
      rw [Flow.get_set]; split
      · rfl
      · exact c) (fun _ _ _ d => d)⟩,
    hw.stack.of_ctx rfl⟩
  · intro u F hF id' hid' hl
    have hne : id' ≠ id := fun e => hp (e ▸ hid')
    change F.get id' = (t.flow.set id false).get id'
    rw [Flow.get_set, if_neg hne]; exact hw.abPend u F hF id' hid' hl
  · exact setAt_size_le _ _ _ _ _ hw.flowSz hsz


theorem with_winv_scopes {p : Program} {t : St} {sc : List (List (String × Binding))} (hw : WInv p t)
    (hl : locIds (binds { t.ctx with scopes := sc }) = locIds (binds t.ctx))
    (hcl : CapsLe { t with ctx := { t.ctx with scopes := sc } })
    (hst : GStack p { t with ctx := { t.ctx with scopes := sc } }) :
    WInv p { t with ctx := { t.ctx with scopes := sc } } := by
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, hw.pendLe, hw.pendSz, ?_, hw.pendNG,
    hw.abPend, hw.guardIds, hw.flowSz, ?_, ?_, hw.guardLe, hw.abSz, hw.outer, hcl, ?_, ?_, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    with_genU hw ⟨Nat.le_refl _, fun _ _ h => h⟩
      (fun _ _ m => by change _ ∈ locIds (binds { t.ctx with scopes := sc }) at m; rw [hl] at m; exact m)
      (fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) (fun _ _ _ c => c) (fun _ _ _ d => d)⟩, hst⟩
  · intro id hid; change id ∉ locIds (binds { t.ctx with scopes := sc }); rw [hl]; exact hw.pendFresh id hid
  · intro id hid; change id ∈ locIds (binds { t.ctx with scopes := sc }) at hid; rw [hl] at hid
    exact hw.bindSz id hid
  · intro id hid; change id ∈ locIds (binds { t.ctx with scopes := sc }) at hid; rw [hl] at hid
    exact hw.bindLe id hid
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    exact ⟨h1, by change f ∉ locIds (binds { t.ctx with scopes := sc }); rw [hl]; exact h2, h3, h4⟩
  · intro ws hws x id hm
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws x id hm
    exact ⟨h1, by change id ∉ locIds (binds { t.ctx with scopes := sc }); rw [hl]; exact h2, h3, h4⟩


theorem with_winv_held {p : Program} {t : St} (ty : CTy) (os : List Nat) (l : Nat) (hw : WInv p t) :
    WInv p (with_held ty os l t) := by
  unfold with_held
  split
  · exact hw
  · have hN := t.ctx.locals.size
    have hlvN : lvlOf { t with ctx := { t.ctx with locals := t.ctx.locals.push ⟨"pending", .pending, ty, t.ctx.level, l⟩, pending := t.ctx.locals.size :: t.ctx.pending }, flow := (t.flow.set t.ctx.locals.size true).setOrig t.ctx.locals.size os } t.ctx.locals.size = t.ctx.level := by
      unfold lvlOf; simp
    have hlvO : ∀ id, id < t.ctx.locals.size → lvlOf { t with ctx := { t.ctx with locals := t.ctx.locals.push ⟨"pending", .pending, ty, t.ctx.level, l⟩, pending := t.ctx.locals.size :: t.ctx.pending }, flow := (t.flow.set t.ctx.locals.size true).setOrig t.ctx.locals.size os } id = lvlOf t id := by
      intro id h; unfold lvlOf; dsimp only; rw [with_push_getD h]
    refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw.guardLe,
      fun u F hF => by have := hw.abSz u F hF; simp; omega, hw.outer, hw.capsLe.of_ctx rfl rfl, ?_, ?_, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb,
      loanK_ext hw.loanK (LocExt.push rfl) rfl, varK_ext hw.varK (LocExt.push rfl) rfl,
      with_genU hw (LocExt.push rfl) (fun _ _ m => m)
        (fun j h1 h2 => by
          have e : j = t.ctx.locals.size := by simp at h2; omega
          subst e; simp [Array.getD_eq_getD_getElem?])
        (fun j hj _ c => by
        change ((t.flow.set t.ctx.locals.size true).setOrig t.ctx.locals.size os).get j = false
        rw [with_set_get_ne _ _ _ _ _ (by omega)]; exact c) (fun _ _ _ d => d)⟩,
      hw.stack.extend (xs := []) (ws := []) (ps := [t.ctx.locals.size]) rfl rfl rfl
        (fun _ _ _ h => nomatch h) rfl
        (fun id h => ⟨⟨"pending", .pending, ty, t.ctx.level, l⟩, by
          rw [List.mem_singleton] at h; subst h; simp, Int.le_refl _⟩)
        (Int.le_refl _) (LocExt.push rfl) rfl rfl⟩
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid
      · rw [hlvN]; exact Int.le_refl _
      · rw [hlvO id (hw.pendSz id hid)]; exact hw.pendLe id hid
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid
      · simp
      · have := hw.pendSz id hid; simp; omega
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid
      · intro hb; have := hw.bindSz _ hb; omega
      · exact hw.pendFresh id hid
    · intro id hid
      rcases List.mem_cons.mp hid with rfl | hid
      · rintro ⟨g, hg, hc⟩; have := hw.guardIds g hg _ hc; omega
      · exact hw.pendNG id hid
    · intro u F hF id hid hle
      have hu := hw.withsLt u (hw.abKeys u F hF)
      rcases List.mem_cons.mp hid with rfl | hid
      · rw [hlvN] at hle; omega
      · have hlt := hw.pendSz id hid
        rw [hlvO id hlt] at hle
        change F.get id = ((t.flow.set t.ctx.locals.size true).setOrig t.ctx.locals.size os).get id
        rw [with_set_get_ne _ _ _ _ _ (by omega)]
        exact hw.abPend u F hF id hid hle
    · intro g hg id hid; have := hw.guardIds g hg id hid; simp; omega
    · simp only [Flow.setOrig, Flow.set, Array.size_push]
      exact setAt_size_le _ _ _ _ _ (by have := hw.flowSz; omega) (by omega)
    · intro id hid; have := hw.bindSz id hid; simp; omega
    · intro id hid; rw [hlvO id (hw.bindSz id hid)]; exact hw.bindLe id hid
    · intro f hf
      obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
      refine ⟨by simp; omega, h2, fun hm => ?_, h4.of_ctx (by simp) (fun _ hn => with_push_getD hn)
        rfl rfl rfl (fun t ht => .inl ht) rfl⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · exact h3 hm
    · intro ws hws x id hm
      obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws x id hm
      refine ⟨by simp; omega, h2, fun hm' => ?_, h4⟩
      rcases List.mem_cons.mp hm' with rfl | hm'
      · omega
      · exact h3 hm'


/-- `release` of the one value a `with` holds: unowned, it holds nothing more. -/
theorem with_release_cons {t : St} {x : Nat} {xs : List Nat} (h : t.ctx.pending = x :: xs) :
    ((Check.release xs.length).run t).2 =
      { t with flow := (t.flow.set x false).setOrig x [], ctx := { t.ctx with pending := xs } } := by
  have e : WP (Check.release xs.length) t fun _ t' =>
      t' = { t with
        flow := (t.flow.set x false).setOrig x [],
        ctx := { t.ctx with pending := t.ctx.pending.drop 1 } } := by
    unfold Check.release
    apply wp_getCtx
    have hn : t.ctx.pending.length - xs.length = 1 := by rw [h]; simp
    have ht : t.ctx.pending.take 1 = [x] := by rw [h]; rfl
    wp_leq; intro n hn'
    rw [hn] at hn'; subst hn'
    rw [ht]
    simp only [List.forIn_cons, List.forIn_nil]
    rfl
  have e' : ((Check.release xs.length).run t).2 = _ := e
  rw [e', h]; rfl

theorem with_winv_release {p : Program} {t : St} {x : Nat} {xs : List Nat} (hw : WInv p t)
    (h : t.ctx.pending = x :: xs) (hx : x ∉ xs)
    (hst : GStack p { t with flow := (t.flow.set x false).setOrig x [], ctx := { t.ctx with pending := xs } }) :
    WInv p { t with flow := (t.flow.set x false).setOrig x [], ctx := { t.ctx with pending := xs } } := by
  have hsub : ∀ id ∈ xs, id ∈ t.ctx.pending := fun id hid => by rw [h]; exact List.mem_cons_of_mem _ hid
  refine ⟨⟨hw.prog, hw.mute, hw.abKeys, hw.withsLt, fun id hid => hw.pendLe id (hsub id hid),
    fun id hid => hw.pendSz id (hsub id hid), fun id hid => hw.pendFresh id (hsub id hid),
    fun id hid => hw.pendNG id (hsub id hid), ?_, hw.guardIds, ?_, hw.bindSz, hw.bindLe, hw.guardLe,
    hw.abSz, hw.outer, hw.capsLe.of_ctx rfl rfl, ?_, ?_, hw.ownW, MutFree.of_ctx hw.mutFree, hw.kb, hw.loanK, hw.varK,
    with_genU hw ⟨Nat.le_refl _, fun _ _ h => h⟩ (fun _ _ m => m)
      (fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) (fun j _ _ c => by
      change ((t.flow.set x false).setOrig x []).get j = false
      rw [Flow.get_setOrig, Flow.get_set]; split
      · rfl
      · exact c) (fun _ _ _ d => d)⟩, hst⟩
  · intro u F hF id hid hle
    have hne : id ≠ x := fun e => hx (e ▸ hid)
    change F.get id = ((t.flow.set x false).setOrig x []).get id
    rw [Flow.get_setOrig]
    rw [Flow.get_set, if_neg hne]
    exact hw.abPend u F hF id (hsub id hid) hle
  · exact setAt_size_le _ _ _ _ _ hw.flowSz (hw.pendSz x (by rw [h]; exact List.mem_cons_self))
  · intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    exact ⟨h1, h2, fun hm => h3 (hsub f hm), h4⟩
  · intro ws hws x id hm
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws x id hm
    exact ⟨h1, h2, fun hm => h3 (hsub id hm), h4⟩


theorem with_held_ctx (ty : CTy) (os : List Nat) (l : Nat) (t : St) :
    (with_held ty os l t).ctx.scopes = t.ctx.scopes ∧ (with_held ty os l t).ctx.level = t.ctx.level ∧
    (with_held ty os l t).ctx.withs = t.ctx.withs ∧ (with_held ty os l t).ctx.guards = t.ctx.guards ∧
    (with_held ty os l t).ctx.clause = t.ctx.clause ∧ (with_held ty os l t).aborted = t.aborted ∧
    Keeps t (with_held ty os l t) ∧ LocExt t (with_held ty os l t) ∧
    (∀ id, id < t.ctx.locals.size → (with_held ty os l t).flow.get id = t.flow.get id) ∧
    ((ty.plain = true ∧ with_held ty os l t = t) ∨
     (with_held ty os l t).ctx.pending = t.ctx.locals.size :: t.ctx.pending) := by
  unfold with_held
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Keeps.refl _, LocExt.refl _, fun _ _ => rfl, .inl ⟨‹_›, rfl⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, keeps_triv rfl rfl rfl rfl rfl rfl rfl,
      ⟨by simp, fun id lo h => with_push_get h⟩, fun id h => with_set_get_ne _ _ _ _ _ (by omega), .inr rfl⟩

section
variable {m l : Nat} {c hn : String} {caps : List String} {body : Expr} {s : St} {i : Check.Info}
  {s' : St}

theorem with_binds3C (tr : WithTrC m l c hn caps body s i s') :
    binds tr.s3.ctx = (c, .cap tr.info) :: binds s.ctx := by
  rw [tr.ctx3]; simp [binds]

theorem with_locIds3C (tr : WithTrC m l c hn caps body s i s') :
    locIds (binds tr.s3.ctx) = locIds (binds s.ctx) := by
  rw [with_binds3C tr]; rfl

theorem with_size3C (tr : WithTrC m l c hn caps body s i s') :
    tr.s3.ctx.locals.size = s.ctx.locals.size + 2 := by
  rw [tr.ctx3]; simp

theorem with_locals3C (tr : WithTrC m l c hn caps body s i s') :
    ∀ (id : Nat) (lo : Local), s.ctx.locals[id]? = some lo → tr.s3.ctx.locals[id]? = some lo := by
  intro id lo h; rw [tr.ctx3]; exact with_push_get (with_push_get h)

theorem with_lvl3C (tr : WithTrC m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    lvlOf tr.s3 id = lvlOf s id := by
  unfold lvlOf; rw [tr.ctx3]; dsimp only
  rw [with_push_getD (by simp; omega), with_push_getD h]

theorem with_flow3C (tr : WithTrC m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    tr.s3.flow.get id = s.flow.get id := by
  obtain ⟨os, e⟩ := tr.flow3
  rw [e, with_set_get_ne _ _ _ _ _ (by omega), with_set_get_ne _ _ _ _ _ (by omega)]

/-- The two new nodes keep an older local's origins (decision 2482). -/
theorem with_orig3C (tr : WithTrC m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    tr.s3.flow.orig id = s.flow.orig id := by
  obtain ⟨os, e⟩ := tr.flow3
  rw [e, Flow.orig_setOrig, Flow.orig_set, Flow.orig_setOrig, Flow.orig_set, if_neg (by omega),
    if_neg (by omega)]

theorem with_flowSz3C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s) :
    tr.s3.flow.owned.size ≤ tr.s3.ctx.locals.size := by
  obtain ⟨os, e⟩ := tr.flow3
  rw [e, with_size3C tr]
  simp only [Flow.setOrig, Flow.set]
  exact setAt_size_le _ _ _ _ _ (setAt_size_le _ _ _ _ _ (by have := hw.flowSz; omega) (by omega)) (by omega)

theorem with_winv3C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s) :
    WInv p tr.s3 := by
  have hb := with_binds3C tr
  have hli := with_locIds3C tr
  have hsz := with_size3C tr
  have hc := tr.ctx3
  have hk := tr.keeps3
  refine ⟨⟨by rw [hk.prog]; exact hw.prog, by rw [hk.mute]; exact hw.mute, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    loanK_ext hw.loanK ⟨by rw [hsz]; omega, with_locals3C tr⟩ (by rw [hc]),
    varK_ext hw.varK ⟨by rw [hsz]; omega, with_locals3C tr⟩ (by rw [hc]),
    with_genU hw ⟨by rw [hsz]; omega, with_locals3C tr⟩ (fun _ _ m => by rw [hli] at m; exact m)
      (fun j h1 h2 => by
        rw [hsz] at h2
        rw [hc]; dsimp only
        rcases (by omega : j = s.ctx.locals.size ∨ j = s.ctx.locals.size + 1) with rfl | rfl
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push, with_node]; simp
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push, with_node]; simp)
      (fun j hj _ c => by rw [with_flow3C tr hj]; exact c)
      (fun _ _ _ d u F hF => by rw [tr.ab3] at hF; exact d u F hF)⟩,
    hw.stack.extend (s' := tr.s3) (xs := [[(c, .cap tr.info)]]) (ws := [s.ctx.level]) (ps := [])
      (by rw [hc]) (by rw [hc]; rfl) (by rw [hc]; rfl)
      (fun g hg t ht => by rw [List.mem_singleton] at ht; rw [ht]; exact hw.guardLe g hg)
      (by rw [hc]; rfl) (fun _ h => nomatch h) (by rw [hc]; dsimp only; omega) ⟨by rw [hsz]; omega, with_locals3C tr⟩
      (by rw [hc]) (by rw [hc])⟩
  · intro u F hF; rw [tr.ab3] at hF; rw [hc]; exact List.mem_cons_of_mem _ (hw.abKeys u F hF)
  · intro t ht; rw [hc] at ht ⊢; dsimp only at ht ⊢
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := hw.withsLt t ht; omega
  · intro id hid; rw [hc] at hid; dsimp only at hid
    rw [with_lvl3C tr (hw.pendSz id hid), hc]; dsimp only
    have := hw.pendLe id hid; omega
  · intro id hid; rw [hc] at hid; dsimp only at hid; rw [hsz]; have := hw.pendSz id hid; omega
  · intro id hid; rw [hc] at hid; dsimp only at hid; rw [hli]; exact hw.pendFresh id hid
  · intro id hid; rw [hc] at hid; dsimp only at hid
    unfold Guarded; rw [hc]; exact hw.pendNG id hid
  · intro u F hF id hid hle
    rw [tr.ab3] at hF; rw [hc] at hid; dsimp only at hid
    have hlt := hw.pendSz id hid
    rw [with_lvl3C tr hlt] at hle
    rw [with_flow3C tr hlt]; exact hw.abPend u F hF id hid hle
  · intro g hg id hid; rw [hc] at hg; dsimp only at hg; rw [hsz]
    have := hw.guardIds g hg id hid; omega
  · exact with_flowSz3C tr hw
  · intro id hid; rw [hli] at hid; rw [hsz]; have := hw.bindSz id hid; omega
  · intro id hid; rw [hli] at hid
    rw [with_lvl3C tr (hw.bindSz id hid), hc]; dsimp only
    have := hw.bindLe id hid; omega
  · intro g hg; rw [hc] at hg ⊢; dsimp only at hg ⊢
    have := hw.guardLe g hg; omega
  · intro u F hF; rw [tr.ab3] at hF; rw [hsz]; have := hw.abSz u F hF; omega
  · rw [hc]; dsimp only; have := hw.outer; omega
  · refine hw.capsLe.cons hb ?_ ?_ <;> rw [hc] <;> dsimp only
    · rw [tr.info_.2.1]; omega
    · omega
  · intro f hf
    rw [hc] at hf; dsimp only at hf
    obtain ⟨h1, h2, h3, h4⟩ := hw.frame f hf
    refine ⟨by rw [hsz]; omega, by rw [hli]; exact h2, by rw [hc]; exact h3, ?_⟩
    rw [hc]
    refine h4.of_ctx (by dsimp only; simp only [Array.size_push]; omega) (fun _ hn => by
        dsimp only; rw [with_push_getD (by simp; omega), with_push_getD hn]) rfl rfl
      rfl (fun t ht => ?_) rfl
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inr hw.outer
    · exact .inl ht
  · intro ws hws x id hm
    rw [hc] at hws; dsimp only at hws
    obtain ⟨h1, h2, h3, h4⟩ := hw.selfIds ws hws x id hm
    refine ⟨by rw [hsz]; omega, by rw [hli]; exact h2, by rw [hc]; exact h3, by rw [hc]; exact h4⟩
  · rw [hc]; exact hw.ownW
  · rw [hc]; exact MutFree.of_ctx hw.mutFree
  · rw [hc]; exact hw.kb


theorem with_mergeC {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw4 : WInv p tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    tr.s6.ctx = { tr.s4.ctx with level := tr.s4.ctx.level - 1, withs := tr.s4.ctx.withs.drop 1 } ∧
    (∀ u, u ≠ s.ctx.level → tr.s6.aborted.lookup u = tr.s4.aborted.lookup u) ∧
    tr.s6.aborted.lookup s.ctx.level = none ∧ Keeps tr.s4 tr.s6 ∧
    tr.s6.flow.owned.size ≤ tr.s4.ctx.locals.size ∧
    (∀ id, (∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.get id = tr.s4.flow.get id) →
      tr.s6.flow.get id = tr.s4.flow.get id) ∧
    (∀ id, tr.s4.flow.get id = true → (∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.get id = true) →
      tr.s6.flow.get id = true) := by
  rcases tr.merge with ⟨h1, h2⟩ | ⟨fa, j, h1, h2, h3⟩
  · rw [h2]
    refine ⟨rfl, fun _ _ => rfl, h1, keeps_triv rfl rfl rfl rfl rfl rfl rfl, hw4.flowSz,
      fun _ _ => rfl, fun _ h _ => h⟩
  · rw [h3]
    have hj := seq_merge_run h2 hw4.mute
    refine ⟨rfl, fun u hu => with_lookup_filter_ne _ _ _ hu, with_lookup_filter_eq _ _,
      keeps_triv rfl rfl rfl rfl rfl rfl rfl, ?_, fun id hid => ?_, fun id hown hfa => ?_⟩
    · have h4 := hw4.flowSz
      have h5 := hsz fa h1
      have hsz' := hj.size
      dsimp only at hsz' ⊢
      omega
    · exact (hj.eq (hid fa h1).symm).trans (hid fa h1)
    · exact hj.and hown (hfa _ h1)

/-- The body's end, read back at the `with`'s level. -/
structure With4C (p : Program) (tr : WithTrC m l c hn caps body s i s') : Prop where
  scopes : tr.s4.ctx.scopes = [(c, .cap tr.info)] :: s.ctx.scopes
  level : tr.s4.ctx.level = s.ctx.level + 1
  withs : tr.s4.ctx.withs = s.ctx.level :: s.ctx.withs
  guards : tr.s4.ctx.guards = s.ctx.guards
  pending : tr.s4.ctx.pending = s.ctx.pending
  clause : tr.s4.ctx.clause = s.ctx.clause
  locals : LocExt s tr.s4
  binds : binds tr.s4.ctx = (c, .cap tr.info) :: binds s.ctx
  lvl : ∀ id, id < s.ctx.locals.size → lvlOf tr.s4 id = lvlOf s id
  frame : tr.s4.ctx.frame = s.ctx.frame

theorem with4_ofC {p : Program} (tr : WithTrC m l c hn caps body s i s') (hc4 : Ctl p tr.s3 tr.s4) :
    With4C p tr := by
  have hc := tr.ctx3
  have hl03 : LocExt s tr.s3 := ⟨by rw [with_size3C tr]; omega, with_locals3C tr⟩
  have hl := hl03.trans hc4.locals
  have hsc : tr.s4.ctx.scopes = [(c, .cap tr.info)] :: s.ctx.scopes := by rw [hc4.scopes, hc]
  refine ⟨hsc, by rw [hc4.level, hc], by rw [hc4.withs, hc], by rw [hc4.guards, hc],
    by rw [hc4.pending, hc], by rw [hc4.clause, hc], hl, by unfold binds; rw [hsc]; simp,
    fun id h => LocExt.lvl hl h, by rw [hc4.frame, hc]⟩

theorem with_winv6C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (h4 : With4C p tr) (hw4 : WInv p tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    WInv p tr.s6 := by
  obtain ⟨hctx6, hab6, habL, hk46, hsz6, hP1, -⟩ := with_mergeC tr hw4 hsz
  have hb6 : binds tr.s6.ctx = binds tr.s4.ctx := by unfold binds; rw [hctx6]
  have hli : locIds (binds tr.s6.ctx) = locIds (binds s.ctx) := by rw [hb6, h4.binds]; rfl
  have hlv6 : ∀ id, lvlOf tr.s6 id = lvlOf tr.s4 id := fun id => by unfold lvlOf; rw [hctx6]
  have hne : ∀ u F, tr.s6.aborted.lookup u = some F → u ≠ s.ctx.level := by
    intro u F hF e; subst e; rw [habL] at hF; cases hF
  refine ⟨⟨by rw [hk46.prog]; exact hw4.prog, by rw [hk46.mute]; exact hw4.mute, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hctx6]; exact hw4.loanK,
    by rw [hctx6]; exact hw4.varK,
    with_genU hw4 ⟨by rw [hctx6]; exact Nat.le_refl _, fun _ _ h => by rw [hctx6]; exact h⟩
      (fun _ _ m => by rw [hb6] at m; exact m)
      (fun _ h1 h2 => by rw [hctx6] at h2; exact absurd h2 (Nat.not_lt.mpr h1))
      (fun j hj hk c => by
        have hfa : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.get j = tr.s4.flow.get j :=
          fun fa hfa => by rw [c]; exact (hw4.genU j hj hk).2.2 _ fa hfa
        rw [hP1 j hfa]; exact c)
      (fun _ _ _ d u F hF => by rw [hab6 u (hne u F hF)] at hF; exact d u F hF)⟩,
    hw.stack.extend (s' := tr.s6) (xs := [[(c, .cap tr.info)]]) (ws := []) (ps := [])
      (by rw [hctx6]; exact h4.guards) (by rw [hctx6]; exact h4.scopes)
      (by rw [hctx6]; dsimp only; rw [h4.withs]; rfl) (fun _ _ _ h => nomatch h)
      (by rw [hctx6]; exact h4.pending) (fun _ h => nomatch h) (by rw [hctx6]; dsimp only; rw [h4.level]; omega)
      (h4.locals.trans ⟨by rw [hctx6]; exact Nat.le_refl _, fun _ _ h => by rw [hctx6]; exact h⟩)
      (by rw [hctx6]; exact h4.frame) (by rw [hctx6]; exact h4.clause)⟩
  · intro u F hF
    have hu := hne u F hF
    rw [hab6 u hu] at hF
    have := hw4.abKeys u F hF
    rw [h4.withs] at this
    rw [hctx6]; dsimp only; rw [h4.withs]
    rcases List.mem_cons.mp this with e | e
    · exact absurd e hu
    · exact e
  · intro t ht; rw [hctx6] at ht ⊢; dsimp only at ht ⊢; rw [h4.withs] at ht; rw [h4.level]
    have := hw.withsLt t ht; omega
  · intro id hid; rw [hctx6] at hid; dsimp only at hid; rw [h4.pending] at hid
    rw [hlv6, h4.lvl id (hw.pendSz id hid), hctx6]; dsimp only; rw [h4.level]
    have := hw.pendLe id hid; omega
  · intro id hid; rw [hctx6] at hid ⊢; exact hw4.pendSz id hid
  · intro id hid; rw [hctx6] at hid; rw [hb6]; exact hw4.pendFresh id hid
  · intro id hid; rw [hctx6] at hid; unfold Guarded; rw [hctx6]; exact hw4.pendNG id hid
  · intro u F hF id hid hle
    have hu := hne u F hF
    rw [hab6 u hu] at hF
    rw [hctx6] at hid; dsimp only at hid
    rw [hlv6] at hle
    rw [hw4.abPend u F hF id hid hle]
    refine (hP1 id fun fa hfa => hw4.abPend _ fa hfa id hid ?_).symm
    rw [h4.pending] at hid
    rw [h4.lvl id (hw.pendSz id hid)]; exact hw.pendLe id hid
  · intro g hg id hid; rw [hctx6] at hg ⊢; exact hw4.guardIds g hg id hid
  · rw [hctx6]; exact hsz6
  · intro id hid; rw [hb6] at hid; rw [hctx6]; exact hw4.bindSz id hid
  · intro id hid; rw [hli] at hid
    rw [hlv6, h4.lvl id (hw.bindSz id hid), hctx6]; dsimp only; rw [h4.level]
    have := hw.bindLe id hid; omega
  · intro g hg; rw [hctx6] at hg ⊢; dsimp only at hg ⊢; rw [h4.guards] at hg; rw [h4.level]
    have := hw.guardLe g hg; omega
  · intro u F hF; rw [hab6 u (hne u F hF)] at hF; rw [hctx6]; exact hw4.abSz u F hF
  · rw [hctx6]; dsimp only; rw [h4.level]; have := hw.outer; omega
  · refine hw.capsLe.cons (hb6.trans h4.binds) ?_ ?_ <;> rw [hctx6] <;> dsimp only <;> rw [h4.level]
    · rw [tr.info_.2.1]; omega
    · omega
  · intro f hf
    rw [hctx6] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hw4.frame f hf
    refine ⟨by rw [hctx6]; exact h1, by rw [hb6]; exact h2, by rw [hctx6]; exact h3, ?_⟩
    rw [hctx6]
    exact h4.of_ctx (Nat.le_refl _) (fun _ _ => rfl) rfl rfl rfl
      (fun t ht => .inl (List.mem_of_mem_drop ht)) rfl
  · intro ws hws x id hm
    rw [hctx6] at hws
    obtain ⟨h1, h2, h3, h4⟩ := hw4.selfIds ws hws x id hm
    exact ⟨by rw [hctx6]; exact h1, by rw [hb6]; exact h2, by rw [hctx6]; exact h3, by rw [hctx6]; exact h4⟩
  · rw [hctx6]; exact hw4.ownW
  · rw [hctx6]; exact MutFree.of_ctx hw4.mutFree
  · rw [hctx6]; exact hw4.kb


theorem with_unnamed3C (tr : WithTrC m l c hn caps body s i s') {id : Nat}
    (h : Unnamed s ((W2.fv body).filter (· != c)) id) : Unnamed tr.s3 (W2.fv body) id := by
  intro x hx
  unfold Unnamed at h
  rw [with_binds3C tr]
  by_cases hxc : x = c
  · subst hxc; simp
  · have hcx : (c == x) = false := by simpa using fun e => hxc e.symm
    simp only [List.find?_cons, hcx]
    exact h x (List.mem_filter.mpr ⟨hx, by simpa using hxc⟩)

theorem with_kp36C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (_h4 : With4C p tr) (hw4 : WInv p tr.s4) (hk4 : Keep (W2.fv body) tr.s3 tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    KP s ((W2.fv body).filter (· != c)) tr.s3 tr.s6 := by
  obtain ⟨_, hab6, habL, _, _, _, hP2⟩ := with_mergeC tr hw4 hsz
  have hli := with_locIds3C tr
  have hc := tr.ctx3
  have hx : ∀ u id, Crossed tr.s3.ctx u id ↔ Crossed s.ctx u id := fun _ _ =>
    Crossed.push (sc := [[(c, .cap tr.info)]]) (by rw [hc]) (by rw [hc]; rfl) hw.depthLe
      (fun b hb y hy => by
        simp only [List.mem_singleton] at hb; subst hb
        simp at hy)
  have hlt : ∀ u F, tr.s3.aborted.lookup u = some F → u < s.ctx.level := by
    intro u F hF; rw [tr.ab3] at hF; exact hw.withsLt u (hw.abKeys u F hF)
  have hl3 : ∀ id ∈ locIds (binds s.ctx), id ∈ locIds (binds tr.s3.ctx) := fun id h => by rw [hli]; exact h
  have hlv : ∀ id ∈ locIds (binds s.ctx), lvlOf tr.s3 id = lvlOf s id :=
    fun id h => with_lvl3C tr (hw.bindSz id h)
  refine ⟨fun id hid hn hown => ?_, fun u F hF hn id hid hle hun hcr hown => ?_,
    fun u F F' hF hF' id hid hle hun hcr hown hFi => ?_⟩
  · refine hP2 id (hk4.flow id (hl3 id hid) (with_unnamed3C tr hn) hown) fun fa hfa => ?_
    refine hk4.paths _ fa hfa ?_ id (hl3 id hid) ?_ (with_unnamed3C tr hn) ?_ hown
    · cases e : tr.s3.aborted.lookup s.ctx.level with
      | none => rfl
      | some F => have := hlt _ F e; omega
    · rw [hlv id hid]; exact hw.bindLe id hid
    · rw [hx]; rintro ⟨g, hg, hgl, _⟩; have := hw.guardLe g hg; omega
  · have hu : u ≠ s.ctx.level := by intro e; subst e; rw [habL] at hF; cases hF
    rw [hab6 u hu] at hF
    exact hk4.paths u F hF hn id (hl3 id hid) (by rw [hlv id hid]; exact hle) (with_unnamed3C tr hun)
      (fun e => hcr ((hx u id).mp e)) hown
  · have hu : u ≠ s.ctx.level := by have := hlt u F hF; omega
    rw [hab6 u hu] at hF'
    exact hk4.old u F F' hF hF' id (hl3 id hid) (by rw [hlv id hid]; exact hle) (with_unnamed3C tr hun)
      (fun e => hcr ((hx u id).mp e)) hown hFi

theorem with_held_frame (ty : CTy) (os : List Nat) (l : Nat) (t : St) :
    (with_held ty os l t).ctx.frame = t.ctx.frame := by
  unfold with_held; split <;> rfl

theorem with_held_resumeTy (ty : CTy) (os : List Nat) (l : Nat) (t : St) :
    (with_held ty os l t).ctx.resumeTy = t.ctx.resumeTy := by
  unfold with_held; split <;> rfl

theorem with_held_hdr (ty : CTy) (os : List Nat) (l : Nat) (t : St) :
    HdrEq t.ctx (with_held ty os l t).ctx := by
  unfold with_held; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A dead frame node through a `with` up to `finally`'s point (`s8`): the two new nodes, the
body, the join with the abort paths recorded at the `with`'s level, the held value. -/
theorem with_stale8C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4) (hst4 : StaleK tr.s3 tr.s4) {fr id : Nat}
    (hfr : s.ctx.frame = some fr) (hid : id < s.ctx.locals.size) (hs : StaleAll s fr id) :
    StaleAll tr.s8 fr id ∧ tr.s8.ctx.frame = some fr := by
  have hfs : fr < s.ctx.locals.size := (hw.frame fr hfr).1
  have h4 := with4_ofC tr hc4
  have hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size :=
    fun fa hfa => hw4.abSz _ fa hfa
  obtain ⟨hctx6, -, -, -, -, -, -⟩ := with_mergeC tr hw4 hsz
  have hSA : Same tr.sA tr.sA' := by
    have := inert_answerCheck (with_hi s tr.h) hn tr.bi.ty l tr.sA
    rw [tr.ans.2.1] at this; exact this
  have hS67 : Same tr.s6 tr.s7 := tr.ans.1.trans (hSA.trans tr.site_.1)
  have h3 : StaleAll tr.s3 fr id := by
    obtain ⟨os, hf3⟩ := tr.flow3
    refine ⟨?_, fun u F hF => hs.2 u F (by rw [← tr.ab3]; exact hF)⟩
    rw [hf3]
    exact (((hs.1.set (by omega)).setOrig (by omega)).set (by omega)).setOrig (by omega)
  have h4' := hst4 fr id (by rw [tr.ctx3]; exact hfr) (by rw [with_size3C tr]; omega) h3
  have h6 : StaleAll tr.s6 fr id := by
    rcases tr.merge with ⟨_, h2⟩ | ⟨fa, j, h1, h2, h3'⟩
    · rw [h2]; exact h4'
    · rw [h3']
      have hj := seq_merge_run h2 hw4.mute
      refine ⟨hj.stale h4'.1 (h4'.2 _ fa h1), fun u F hF => ?_⟩
      by_cases hu : u = s.ctx.level
      · subst hu; rw [with_lookup_filter_eq] at hF; cases hF
      · rw [with_lookup_filter_ne _ _ _ hu] at hF; exact h4'.2 u F hF
  have hN7 : s.ctx.locals.size + 2 ≤ tr.s7.ctx.locals.size := by
    rw [hS67.ctx, hctx6]; dsimp only
    have := hc4.locals.size; rw [with_size3C tr] at this; exact this
  have h7 : StaleAll { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } } fr id :=
    StaleAll.of_eq hS67.flow hS67.aborted h6
  have hH : StaleAll (with_held tr.withTy tr.bi.origins l
      { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } }) fr id := by
    unfold with_held; split
    · exact h7
    · exact ⟨(h7.1.set (by dsimp only; omega)).setOrig (by dsimp only; omega), h7.2⟩
  refine ⟨StaleAll.of_join tr.hold_.flow tr.hold_.aborted hH, ?_⟩
  rw [tr.hold_.ctx, with_held_frame]; dsimp only; rw [hS67.ctx, hctx6]; dsimp only
  rw [hc4.frame, tr.ctx3]; exact hfr

/-- The frame node in an older local's origins through a `with` up to `finally`'s point (`s8`):
the two new nodes, the body, the join with the path recorded at the `with`'s level (new since
`s`, so it holds them when the body's flow is dead), the held value (decision 2482). -/
theorem with_orig8C {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4) {fr id : Nat} (hfr : s.ctx.frame = some fr)
    (hid : id < s.ctx.locals.size) (hu : Unbound s id) (ho : fr ∈ s.flow.orig id) :
    OrigOn s tr.s8 fr id := by
  have hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size :=
    fun fa hfa => hw4.abSz _ fa hfa
  obtain ⟨hctx6, hab6, habL, -, -, -, -⟩ := with_mergeC tr hw4 hsz
  have hSA : Same tr.sA tr.sA' := by
    have := inert_answerCheck (with_hi s tr.h) hn tr.bi.ty l tr.sA
    rw [tr.ans.2.1] at this; exact this
  have hS67 : Same tr.s6 tr.s7 := tr.ans.1.trans (hSA.trans tr.site_.1)
  have h3 : fr ∈ tr.s3.flow.orig id := by rw [with_orig3C tr hid]; exact ho
  have hu3 : Unbound tr.s3 id := by
    have h4 := with4_ofC tr hc4
    have e : binds tr.s3.ctx = (c, .cap tr.info) :: binds s.ctx := by
      unfold binds; rw [← hc4.scopes, h4.scopes]; simp
    unfold Unbound; rw [e]; exact hu
  have o4 : OrigOn tr.s3 tr.s4 fr id :=
    hc4.forig fr id (by rw [tr.ctx3]; exact hfr) (by rw [with_size3C tr]; omega) hu3 h3
  have hnl : ∀ F, tr.s3.aborted.lookup s.ctx.level ≠ some F := fun F hF => by
    rw [tr.ab3] at hF
    have := hw.withsLt _ (hw.abKeys _ F hF); omega
  have o6 : OrigOn s tr.s6 fr id := by
    refine ⟨?_, fun u F hF hne hn => ?_⟩
    · rcases tr.merge with ⟨_, h2⟩ | ⟨fa, j, h1, h2, h3'⟩
      · rw [h2]; exact o4.1
      · rw [h3']
        have hj := seq_merge_run h2 hw4.mute
        cases hd4 : tr.s4.flow.dead
        · exact hj.orig_l hd4 id fr o4.1
        · rw [hj.eq_of_dead hd4]
          exact o4.2 _ fa h1 (hnl fa) fun F h => absurd h (hnl F)
    · have hu : u ≠ s.ctx.level := fun e => by subst e; rw [habL] at hF; cases hF
      rw [hab6 u hu] at hF
      exact o4.2 u F hF (by rw [tr.ab3]; exact hne) fun F' h => hn F' (by rw [tr.ab3] at h; exact h)
  have hN7 : s.ctx.locals.size + 2 ≤ tr.s7.ctx.locals.size := by
    rw [hS67.ctx, hctx6]; dsimp only
    have := hc4.locals.size; rw [with_size3C tr] at this; exact this
  have h7 : OrigOn s { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } } fr id :=
    ⟨by show fr ∈ tr.s7.flow.orig id; rw [hS67.flow]; exact o6.1,
      fun u F hF => o6.2 u F (by rw [← hS67.aborted]; exact hF)⟩
  have hH : OrigOn s (with_held tr.withTy tr.bi.origins l
      { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } }) fr id := by
    unfold with_held; split
    · exact h7
    · exact ⟨by dsimp only; rw [Flow.orig_setOrig, if_neg (by omega)]; exact h7.1, h7.2⟩
  exact ⟨(tr.hold_.flow.orig id).subset hH.1, fun u F hF => hH.2 u F (by rw [← tr.hold_.aborted]; exact hF)⟩

set_option maxHeartbeats 4000000 in
/-- The frame of a quiet `with` run, from its body's frame and the size of the abort paths the
body records at the `with`'s level; `finally`'s and the clause edges' points may run the guard in
force (`qs_pointCheck_ctl`, its block checked by `chkBlock m`). -/
theorem with_ctl_coreC {p : Program} (tr : WithTrC m l c hn caps body s i s') (hw : WInv p s)
    (hB : CtlB p m) (hb : Ctl p tr.s3 tr.s4 ∧ WInv p tr.s4 ∧ Keep (W2.fv body) tr.s3 tr.s4 ∧
      (asgs body = [] → GuardsQ tr.s3 → StaleK tr.s3 tr.s4)) :
    Ctl p s s' ∧ WInv p s' ∧ Keep ((W2.fv body).filter (· != c)) s s' ∧
      (asgs body = [] → GuardsQ s → StaleK s s') := by
  obtain ⟨hc4, hw4, hk4, hst4⟩ := hb
  have hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size :=
    fun fa hfa => hw4.abSz _ fa hfa
  have h4 := with4_ofC tr hc4
  obtain ⟨hctx6, hab6, habL, hk46, hsz6, hP1, -⟩ := with_mergeC tr hw4 hsz
  have hw6 := with_winv6C tr hw h4 hw4 hsz
  have hkp36 := with_kp36C tr hw h4 hw4 hk4 hsz
  have hSA : Same tr.sA tr.sA' := by
    have := inert_answerCheck (with_hi s tr.h) hn tr.bi.ty l tr.sA
    rw [tr.ans.2.1] at this; exact this
  have hS67 : Same tr.s6 tr.s7 := tr.ans.1.trans (hSA.trans tr.site_.1)
  have hc7 : tr.s7.ctx = tr.s6.ctx := hS67.ctx
  have hsc7 : tr.s7.ctx.scopes = [(c, .cap tr.info)] :: s.ctx.scopes := by
    rw [hc7, hctx6]; exact h4.scopes
  obtain ⟨s7', hs7'⟩ : ∃ s7' : St, s7' = { tr.s7 with ctx := { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } } :=
    ⟨_, rfl⟩
  have hold := tr.hold_
  rw [← hs7'] at hold
  have hb7' : binds s7'.ctx = binds s.ctx := by rw [hs7']; unfold binds; dsimp only; rw [hsc7]; rfl
  have hw7 : WInv p tr.s7 := WInv.of_same hw6 hS67
  have hw7' : WInv p s7' := by
    rw [hs7']
    refine with_winv_scopes hw7 ?_ ?_ ?_
    have : binds tr.s7.ctx = (c, .cap tr.info) :: binds s.ctx := by unfold binds; rw [hsc7]; simp
    have e1 : binds { tr.s7.ctx with scopes := tr.s7.ctx.scopes.tail } = binds s.ctx := by
      unfold binds; dsimp only; rw [hsc7]; rfl
    · rw [e1, this]; rfl
    · exact hw.capsLe.of_ctx (by dsimp only; rw [hsc7]; rfl)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega)
    · exact hw.stack.lex (by dsimp only; rw [hc7, hctx6]; exact h4.guards) (by dsimp only; rw [hsc7]; rfl)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.withs]; rfl)
        (by dsimp only; rw [hc7, hctx6]; exact h4.pending)
        (by dsimp only; rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega)
        (h4.locals.trans ⟨by dsimp only; rw [hc7, hctx6]; exact Nat.le_refl _,
          fun _ _ h => by dsimp only; rw [hc7, hctx6]; exact h⟩)
        (by dsimp only; rw [hc7, hctx6]; exact h4.frame) (by dsimp only; rw [hc7, hctx6]; exact h4.clause)
  obtain ⟨hHsc, hHlv, hHws, hHg, hHcl, hHab, hHk, hHloc, hHflow, hHcase⟩ :=
    with_held_ctx tr.withTy tr.bi.origins l s7'
  have hw8 : WInv p tr.s8 := WInv.of_sameJ (with_winv_held _ _ _ hw7') hold
  have hgw7 : tr.s7.ctx.guards = s.ctx.guards ∧ tr.s7.ctx.withs = s.ctx.withs := by
    rw [hc7, hctx6]; exact ⟨h4.guards, by dsimp only; rw [h4.withs]; rfl⟩
  have hpc := qs_pointCheck_ctl (here := tr.fin) (site := "finally") (line := l) hB hw8
  unfold QS at hpc; rw [tr.pfin.1] at hpc; dsimp only at hpc
  obtain ⟨hc89, hw9, hk89, hf89⟩ := hpc tr.pfin.2
  -- `release` drops the held value
  have hp7 : tr.s7.ctx.pending = s.ctx.pending := by rw [hc7, hctx6]; exact h4.pending
  have hp7' : s7'.ctx.pending = s.ctx.pending := by rw [hs7']; exact hp7
  have hsz7' : s7'.ctx.locals.size = tr.s7.ctx.locals.size := by rw [hs7']
  have hN7 : s.ctx.locals.size + 2 ≤ s7'.ctx.locals.size := by
    rw [hsz7', hc7, hctx6]; dsimp only
    have := hc4.locals.size; rw [with_size3C tr] at this; exact this
  have hrel : tr.s10 = { tr.s9 with
      flow := (if tr.withTy.plain then tr.s9.flow else
        (tr.s9.flow.set s7'.ctx.locals.size false).setOrig s7'.ctx.locals.size []),
      ctx := { tr.s9.ctx with pending := s.ctx.pending } } ∧
      WInv p tr.s10 := by
    have hr := tr.release
    rcases hHcase with ⟨hpl, he⟩ | hpend
    · rw [he] at hold
      have hp9 : tr.s9.ctx.pending = tr.s7.ctx.pending := by rw [hc89.pending, hold.ctx, hs7']
      have e : WP (Check.release tr.s9.ctx.pending.length) tr.s9 fun _ t' => t' = tr.s9 :=
        with_release_self tr.s9
      rw [hp9] at e
      unfold WP at e; rw [hr] at e
      dsimp only at e
      rw [e, if_pos hpl]
      refine ⟨?_, hw9⟩
      have : tr.s9.ctx.pending = s.ctx.pending := by rw [hp9, hp7]
      rw [← this]
    · have hp9 : tr.s9.ctx.pending = s7'.ctx.locals.size :: tr.s7.ctx.pending := by
        rw [hc89.pending, hold.ctx, hpend, hs7']
      have e := with_release_cons hp9
      rw [hr] at e
      dsimp only at e
      have hpl : tr.withTy.plain = false := by
        cases hpl : tr.withTy.plain
        · rfl
        · exfalso
          have e0 : with_held tr.withTy tr.bi.origins l s7' = s7' := by unfold with_held; rw [if_pos hpl]
          rw [e0] at hpend
          have := congrArg List.length hpend; simp at this
      rw [e, hpl]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by rw [hp7], ?_⟩
      rw [hp7]
      refine hp7 ▸ with_winv_release hw9 hp9 ?_ ?_
      · intro hm; rw [hp7] at hm
        have := hw.pendSz _ hm; omega
      · exact hw7'.stack.lex (by show tr.s9.ctx.guards = _; rw [hc89.guards, hold.ctx, hHg])
          (by show tr.s9.ctx.scopes = _; rw [hc89.scopes, hold.ctx, hHsc])
          (by show tr.s9.ctx.withs = _; rw [hc89.withs, hold.ctx, hHws])
          (by show tr.s7.ctx.pending = _; rw [hs7'])
          (Int.le_of_eq (by show s7'.ctx.level = tr.s9.ctx.level; rw [hc89.level, hold.ctx, hHlv]))
          (hHloc.trans ((⟨by rw [hold.ctx]; exact Nat.le_refl _, fun _ _ h => by rw [hold.ctx]; exact h⟩ :
            LocExt _ tr.s8).trans ⟨hc89.locals.1, hc89.locals.2⟩))
          (by show tr.s9.ctx.frame = _; rw [hc89.frame, hold.ctx, with_held_frame])
          (by show tr.s9.ctx.clause = _; rw [hc89.clause, hold.ctx, hHcl])
  obtain ⟨hrel10, hw10⟩ := hrel
  have hS1011 : Same tr.s10 tr.s10 := Same.refl _
  have hw11 : WInv p tr.s10 := WInv.of_same hw10 hS1011
  have hpc2 := qs_pointCheck_ctl
    (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
    (site := "clause edges") (line := l) hB hw11
  unfold QS at hpc2; rw [tr.pesc.1] at hpc2; dsimp only at hpc2
  obtain ⟨hc1112, hw12, hk1112, hf1112⟩ := hpc2 tr.pesc.2
  obtain ⟨hS1213, hS13'⟩ := tr.final
  -- contexts along the way
  have hcH : (with_held tr.withTy tr.bi.origins l s7').ctx.scopes = s.ctx.scopes := by
    rw [hHsc, hs7']; dsimp only; rw [hsc7]; rfl
  have hc10 : tr.s10.ctx = { tr.s9.ctx with pending := s.ctx.pending } := by rw [hrel10]
  have hc' : s'.ctx = tr.s13.ctx := hS13'.ctx
  have hlv7 : tr.s7.ctx.level = s.ctx.level := by rw [hc7, hctx6]; dsimp only; rw [h4.level]; omega
  have hws7 : tr.s7.ctx.withs = s.ctx.withs := by rw [hc7, hctx6]; dsimp only; rw [h4.withs]; rfl
  have hg7 : tr.s7.ctx.guards = s.ctx.guards := by rw [hc7, hctx6]; exact h4.guards
  have hcl7 : tr.s7.ctx.clause = s.ctx.clause := by rw [hc7, hctx6]; exact h4.clause
  have hlocs : LocExt s tr.s4 := h4.locals
  have hl46 : LocExt tr.s4 tr.s6 := ⟨by rw [hctx6]; exact Nat.le_refl _, fun id lo h => by rw [hctx6]; exact h⟩
  have hl67 : LocExt tr.s6 tr.s7 := ⟨by rw [hc7]; exact Nat.le_refl _, fun id lo h => by rw [hc7]; exact h⟩
  have hl77' : LocExt tr.s7 s7' := ⟨by rw [hs7']; exact Nat.le_refl _, fun id lo h => by rw [hs7']; exact h⟩
  have hlH8 : LocExt (with_held tr.withTy tr.bi.origins l s7') tr.s8 :=
    ⟨by rw [hold.ctx]; exact Nat.le_refl _, fun id lo h => by rw [hold.ctx]; exact h⟩
  have hl910 : LocExt tr.s9 tr.s10 := ⟨by rw [hc10]; exact Nat.le_refl _, fun id lo h => by rw [hc10]; exact h⟩
  have hl1011 : LocExt tr.s10 tr.s10 := ⟨by rw [hS1011.ctx]; exact Nat.le_refl _, fun id lo h => by rw [hS1011.ctx]; exact h⟩
  have hl1213 : LocExt tr.s12 tr.s13 := ⟨by rw [hS1213.ctx]; exact Nat.le_refl _, fun id lo h => by rw [hS1213.ctx]; exact h⟩
  have hl13' : LocExt tr.s13 s' := ⟨by rw [hc']; exact Nat.le_refl _, fun id lo h => by rw [hc']; exact h⟩
  have hl08 : LocExt s tr.s8 := hlocs.trans (hl46.trans (hl67.trans (hl77'.trans (hHloc.trans hlH8))))
  have hl011 : LocExt s tr.s10 := hl08.trans (hc89.locals.trans (hl910.trans hl1011))
  have hl0' : LocExt s s' := hl011.trans (hc1112.locals.trans (hl1213.trans hl13'))
  have hN13 : s.ctx.locals.size + 2 ≤ tr.s13.ctx.locals.size := by
    have h1 := hl011.size; have h2 := hc1112.locals.size; have h3 := hl1213.size
    have h4' : s.ctx.locals.size + 2 ≤ tr.s4.ctx.locals.size := by
      have := hc4.locals.size; rw [with_size3C tr] at this; exact this
    have h5 := hl46.size; have h6 := hl67.size; have h7 := hl77'.size; have h8 := hHloc.size
    have h9 := hlH8.size; have h10 := hc89.locals.size; have h11 := hl910.size; have h12 := hl1011.size
    omega
  -- flows at the locals the unit had
  have hflow : ∀ id, id < s.ctx.locals.size → s'.flow.get id = tr.s6.flow.get id := by
    intro id hid
    rw [hS13'.flow]
    change ((tr.s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false).get id = _
    rw [Flow.get_set, if_neg (by omega), Flow.get_set, if_neg (by omega), hS1213.flow, hf1112,
      hS1011.flow, hrel10]
    dsimp only
    have e9 : (if tr.withTy.plain then tr.s9.flow else
        (tr.s9.flow.set s7'.ctx.locals.size false).setOrig s7'.ctx.locals.size []).get id =
        tr.s9.flow.get id := by
      split
      · rfl
      · rw [Flow.get_setOrig, Flow.get_set, if_neg (by omega)]
    rw [e9, hf89, hold.flow.get, hHflow id (by omega), hs7', hS67.flow]
  have hp13 : tr.s13.ctx.pending = s.ctx.pending := by rw [hS1213.ctx, hc1112.pending, hS1011.ctx, hc10]
  -- the frame invariant at the end
  have hw13 : WInv p tr.s13 := WInv.of_same hw12 hS1213
  have hnp : ∀ k, s.ctx.locals.size ≤ k → k ∉ tr.s13.ctx.pending := by
    intro k hk hm; rw [hp13] at hm; have := hw.pendSz k hm; omega
  have hwf1 := with_winv_setFree (id := s.ctx.locals.size) hw13 (hnp _ (Nat.le_refl _)) (by omega)
  have hwf2 := with_winv_setFree (id := s.ctx.locals.size + 1) hwf1 (hnp _ (by omega)) (by dsimp only; omega)
  have hw' : WInv p s' := WInv.of_same hwf2 hS13'
  -- the context shape
  have hctxH : (with_held tr.withTy tr.bi.origins l s7').ctx.level = s.ctx.level ∧
      (with_held tr.withTy tr.bi.origins l s7').ctx.withs = s.ctx.withs ∧
      (with_held tr.withTy tr.bi.origins l s7').ctx.guards = s.ctx.guards ∧
      (with_held tr.withTy tr.bi.origins l s7').ctx.clause = s.ctx.clause := by
    rw [hHlv, hHws, hHg, hHcl, hs7']; exact ⟨hlv7, hws7, hg7, hcl7⟩
  have hk0' : Keeps s s' := by
    have k1 := tr.keeps3.trans (hc4.keeps.trans (hk46.trans hS67.keeps))
    have k2 : Keeps tr.s7 s7' := by rw [hs7']; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
    have k3 : Keeps tr.s9 tr.s10 := by rw [hrel10]; exact keeps_triv rfl rfl rfl rfl rfl rfl rfl
    have k4 : Keeps tr.s13 { tr.s13 with flow := (tr.s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false } :=
      keeps_triv rfl rfl rfl rfl rfl rfl rfl
    exact k1.trans (k2.trans (hHk.trans (hold.keeps.trans (hc89.keeps.trans (k3.trans (hS1011.keeps.trans
      (hc1112.keeps.trans (hS1213.keeps.trans (k4.trans hS13'.keeps)))))))))
  have hab0 : AbExt p s tr.s6 := by
    have a4 : AbExt p s tr.s4 := (AbExt.of_eq tr.ab3).trans hc4.ab ⟨by rw [with_size3C tr]; omega, with_locals3C tr⟩
    intro t F hF
    obtain ⟨F', hF', k⟩ := a4 t F hF
    have ht : t ≠ s.ctx.level := by have := hw.withsLt t (hw.abKeys t F hF); omega
    exact ⟨F', by rw [hab6 t ht]; exact hF', k⟩
  have hab' : AbExt p s s' := by
    have a1 : AbExt p tr.s6 tr.s8 := by
      refine AbExt.of_eq ?_
      rw [hold.aborted, hHab, hs7']; exact hS67.aborted
    have a2 : AbExt p tr.s9 tr.s10 := AbExt.of_eq (by rw [hS1011.aborted, hrel10])
    have a3 : AbExt p tr.s12 s' := AbExt.of_eq (by rw [hS13'.aborted, hS1213.aborted])
    have l06 : LocExt s tr.s6 := hlocs.trans hl46
    have l68 : LocExt tr.s6 tr.s8 := hl67.trans (hl77'.trans (hHloc.trans hlH8))
    have l911 : LocExt tr.s9 tr.s10 := hl910.trans hl1011
    exact (((hab0.trans a1 l06).trans hc89.ab (l06.trans l68)).trans a2
      ((l06.trans l68).trans hc89.locals)).trans hc1112.ab (((l06.trans l68).trans hc89.locals).trans l911)
      |>.trans a3 (hl011.trans hc1112.locals)
  refine ⟨⟨hk0', ?_, ?_, ?_, ?_, ?_, ?_, hl0', ?_, hab', ?_, ?_, ?_, ?_⟩, hw', ?_, ?_⟩
  · rw [hc', hS1213.ctx, hc1112.scopes, hc10]; dsimp only
    rw [hc89.scopes, hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; rfl
  · rw [hc', hS1213.ctx, hc1112.level, hc10]; dsimp only; rw [hc89.level, hold.ctx]; exact hctxH.1
  · rw [hc', hS1213.ctx, hc1112.withs, hc10]; dsimp only; rw [hc89.withs, hold.ctx]; exact hctxH.2.1
  · rw [hc', hS1213.ctx, hc1112.guards, hc10]; dsimp only; rw [hc89.guards, hold.ctx]; exact hctxH.2.2.1
  · rw [hc']; exact hp13
  · rw [hc', hS1213.ctx, hc1112.clause, hc10]; dsimp only; rw [hc89.clause, hold.ctx]; exact hctxH.2.2.2
  · intro id hid
    have hlt := hw.pendSz id hid
    rw [hflow id hlt]
    have hp4 : id ∈ tr.s3.ctx.pending := by rw [tr.ctx3]; exact hid
    have hlv4 : lvlOf tr.s4 id ≤ s.ctx.level := by rw [h4.lvl id hlt]; exact hw.pendLe id hid
    rw [hP1 id (fun fa hfa => hw4.abPend _ fa hfa id (by rw [h4.pending]; exact hid) hlv4),
      hc4.pend id hp4, with_flow3C tr hlt]
  · rw [hc', hS1213.ctx, hc1112.frame, hc10]; dsimp only; rw [hc89.frame, hold.ctx]
    show (with_held tr.withTy tr.bi.origins l s7').ctx.frame = _
    rw [with_held_frame, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only; rw [hc4.frame, tr.ctx3]
  · rw [hc', hS1213.ctx, hc1112.resumeTy, hc10]; dsimp only; rw [hc89.resumeTy, hold.ctx]
    show (with_held tr.withTy tr.bi.origins l s7').ctx.resumeTy = _
    rw [with_held_resumeTy, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only; rw [hc4.resumeTy, tr.ctx3]
  · intro fr id hfr hid hu ho
    have o8 := with_orig8C tr hw hc4 hw4 hfr hid hu ho
    have hu8 : Unbound tr.s8 id := by
      unfold Unbound binds; rw [hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; exact hu
    have hu10 : Unbound tr.s10 id := by
      unfold Unbound binds; rw [hc10]; dsimp only; rw [hc89.scopes, hold.ctx, hHsc, hs7']; dsimp only
      rw [hsc7]; exact hu
    have hfr8 : tr.s8.ctx.frame = some fr := by
      rw [hold.ctx, with_held_frame, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
      rw [hc4.frame, tr.ctx3]; exact hfr
    have o9 := o8.trans (hc89.forig fr id hfr8 (Nat.lt_of_lt_of_le hid hl08.size) hu8 o8.1) hc89.ab
    have h10 : fr ∈ tr.s10.flow.orig id := by
      rw [hrel10]; dsimp only; split
      · exact o9.1
      · rw [Flow.orig_setOrig, if_neg (by omega), Flow.orig_set]; exact o9.1
    have o10 := o9.trans (OrigOn.of_eq h10 (by rw [hrel10])) (AbExt.of_eq (p := p) (by rw [hrel10]))
    have o12 := o10.trans (hc1112.forig fr id (by rw [hc10]; dsimp only; rw [hc89.frame]; exact hfr8)
      (Nat.lt_of_lt_of_le hid hl011.size) hu10 o10.1) hc1112.ab
    have ha' : s'.aborted = tr.s12.aborted := by rw [hS13'.aborted, hS1213.aborted]
    refine o12.trans (OrigOn.of_eq ?_ ha') (AbExt.of_eq (p := p) ha')
    rw [hS13'.flow]
    show fr ∈ ((tr.s13.flow.set _ false).set _ false).orig id
    rw [Flow.orig_set, Flow.orig_set, hS1213.flow]; exact o12.1
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc', hS1213.ctx, hc1112.hdr.1, hc10]; dsimp only; rw [hc89.hdr.1, hold.ctx]
      rw [(with_held_hdr tr.withTy tr.bi.origins l s7').1, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
      rw [hc4.hdr.1, tr.ctx3]
    · rw [hc', hS1213.ctx, hc1112.hdr.2.1, hc10]; dsimp only; rw [hc89.hdr.2.1, hold.ctx]
      rw [(with_held_hdr tr.withTy tr.bi.origins l s7').2.1, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
      rw [hc4.hdr.2.1, tr.ctx3]
    · rw [hc', hS1213.ctx, hc1112.hdr.2.2.1, hc10]; dsimp only; rw [hc89.hdr.2.2.1, hold.ctx]
      rw [(with_held_hdr tr.withTy tr.bi.origins l s7').2.2.1, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
      rw [hc4.hdr.2.2.1, tr.ctx3]
    · rw [hc', hS1213.ctx, hc1112.hdr.2.2.2, hc10]; dsimp only; rw [hc89.hdr.2.2.2, hold.ctx]
      rw [(with_held_hdr tr.withTy tr.bi.origins l s7').2.2.2, hs7']; dsimp only; rw [hc7, hctx6]; dsimp only
      rw [hc4.hdr.2.2.2, tr.ctx3]
  · -- names the body does not use keep their ownership on every path
    have kp03 : KP s ((W2.fv body).filter (· != c)) s tr.s3 :=
      KP.of_flow (fun id hid h => by rw [with_flow3C tr (hw.bindSz id hid)]; exact h) tr.ab3
    have kp68 : KP s ((W2.fv body).filter (· != c)) tr.s6 tr.s8 := by
      refine KP.of_flow (fun id hid h => ?_) ?_
      · have hlt := hw.bindSz id hid
        rw [hold.flow.get, hHflow id (by omega), hs7']
        show tr.s7.flow.get id = true
        rw [hS67.flow]; exact h
      · rw [hold.aborted, hHab, hs7']; exact hS67.aborted
    have hb8 : binds tr.s8.ctx = binds s.ctx := by
      unfold binds; rw [hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; rfl
    have hb11 : binds tr.s10.ctx = binds s.ctx := by
      unfold binds; rw [hc10]; dsimp only; rw [hc89.scopes, hold.ctx, hHsc, hs7']; dsimp only; rw [hsc7]; rfl
    have kp89 : KP s ((W2.fv body).filter (· != c)) tr.s8 tr.s9 :=
      KP.of_keep hk89 (fun id h => by rw [hb8]; exact h) (fun _ _ _ x hx => nomatch hx)
        (fun id h => LocExt.lvl hl08 (hw.bindSz id h))
        (by rw [hold.ctx, hHg, hs7']; exact hg7) (by rw [hold.ctx]; exact hcH)
    have kp911 : KP s ((W2.fv body).filter (· != c)) tr.s9 tr.s10 := by
      refine KP.of_flow (fun id hid h => ?_) (by rw [hS1011.aborted, hrel10])
      have hlt := hw.bindSz id hid
      rw [hS1011.flow, hrel10]; dsimp only
      split
      · exact h
      · rw [Flow.get_setOrig, Flow.get_set, if_neg (by omega)]; exact h
    have kp1112 : KP s ((W2.fv body).filter (· != c)) tr.s10 tr.s12 :=
      KP.of_keep hk1112 (fun id h => by rw [hb11]; exact h) (fun _ _ _ x hx => nomatch hx)
        (fun id h => LocExt.lvl hl011 (hw.bindSz id h))
        (by rw [hc10]; dsimp only; rw [hc89.guards, hold.ctx, hHg, hs7']; exact hg7)
        (by rw [hc10]; dsimp only; rw [hc89.scopes, hold.ctx]; exact hcH)
    have kp12' : KP s ((W2.fv body).filter (· != c)) tr.s12 s' := by
      refine KP.of_flow (fun id hid h => ?_) (by rw [hS13'.aborted, hS1213.aborted])
      have hlt := hw.bindSz id hid
      rw [hS13'.flow]
      change ((tr.s13.flow.set s.ctx.locals.size false).set (s.ctx.locals.size + 1) false).get id = true
      rw [Flow.get_set, if_neg (by omega), Flow.get_set, if_neg (by omega), hS1213.flow]; exact h
    exact (kp03.trans (hkp36.trans (kp68.trans (kp89.trans (kp911.trans (kp1112.trans kp12')))))).keep
  · intro ha hq fr id hfr hid hs
    have hfs : fr < s.ctx.locals.size := (hw.frame fr hfr).1
    have hq3 : GuardsQ tr.s3 := fun g hg => hq g (by rw [← h4.guards, hc4.guards]; exact hg)
    have hg8 : tr.s8.ctx.guards = s.ctx.guards := by rw [hold.ctx, hHg, hs7']; exact hg7
    have hg10 : tr.s10.ctx.guards = s.ctx.guards := by
      rw [hc10]; dsimp only; rw [hc89.guards, hold.ctx, hHg, hs7']; exact hg7
    have hpcS := qs_pointCheck_stk (here := tr.fin) (site := "finally") (line := l) hB hw8
      (fun g hg => hq g (hg8 ▸ hg))
    unfold QS at hpcS; rw [tr.pfin.1] at hpcS; dsimp only at hpcS
    have hst89 := hpcS tr.pfin.2
    have hpc2S := qs_pointCheck_stk
      (here := { tr.esc with aborts := tr.esc.aborts.filter (·.1 < s.ctx.level) })
      (site := "clause edges") (line := l) hB hw11 (fun g hg => hq g (hg10 ▸ hg))
    unfold QS at hpc2S; rw [tr.pesc.1] at hpc2S; dsimp only at hpc2S
    have hst1112 := hpc2S tr.pesc.2
    obtain ⟨h8, hfr8⟩ := with_stale8C tr hw hc4 hw4 (hst4 ha hq3) hfr hid hs
    have h9 := hst89 fr id hfr8 (Nat.lt_of_lt_of_le hid hl08.size) h8
    have h10 : StaleAll tr.s10 fr id := by
      rw [hrel10]; dsimp only
      refine ⟨?_, h9.2⟩
      split
      · exact h9.1
      · exact (h9.1.set (by omega)).setOrig (by omega)
    have h12 := hst1112 fr id (by rw [hc10]; dsimp only; rw [hc89.frame]; exact hfr8)
      (Nat.lt_of_lt_of_le hid hl011.size) h10
    have h13 : StaleAll tr.s13 fr id := StaleAll.of_eq hS1213.flow hS1213.aborted h12
    refine StaleAll.of_eq hS13'.flow hS13'.aborted ⟨?_, h13.2⟩
    exact (h13.1.set (by omega)).set (by omega)

/-! The lemmas above for a `[]` trace (`WithTr.toC`). -/

/-- The body's end, read back at the `with`'s level. -/
structure With4 (p : Program) (tr : WithTr m l c hn caps body s i s') : Prop where
  scopes : tr.s4.ctx.scopes = [(c, .cap tr.info)] :: s.ctx.scopes
  level : tr.s4.ctx.level = s.ctx.level + 1
  withs : tr.s4.ctx.withs = s.ctx.level :: s.ctx.withs
  guards : tr.s4.ctx.guards = s.ctx.guards
  pending : tr.s4.ctx.pending = s.ctx.pending
  clause : tr.s4.ctx.clause = s.ctx.clause
  locals : LocExt s tr.s4
  binds : binds tr.s4.ctx = (c, .cap tr.info) :: binds s.ctx
  lvl : ∀ id, id < s.ctx.locals.size → lvlOf tr.s4 id = lvlOf s id
  frame : tr.s4.ctx.frame = s.ctx.frame

theorem With4.toC {p : Program} {tr : WithTr m l c hn caps body s i s'} (h : With4 p tr) :
    With4C p tr.toC :=
  ⟨h.scopes, h.level, h.withs, h.guards, h.pending, h.clause, h.locals, h.binds, h.lvl, h.frame⟩

theorem With4C.toW {p : Program} {tr : WithTr m l c hn caps body s i s'} (h : With4C p tr.toC) :
    With4 p tr :=
  ⟨h.scopes, h.level, h.withs, h.guards, h.pending, h.clause, h.locals, h.binds, h.lvl, h.frame⟩

theorem with_binds3 (tr : WithTr m l c hn caps body s i s') :
    binds tr.s3.ctx = (c, .cap tr.info) :: binds s.ctx :=
  with_binds3C tr.toC

theorem with_locIds3 (tr : WithTr m l c hn caps body s i s') :
    locIds (binds tr.s3.ctx) = locIds (binds s.ctx) :=
  with_locIds3C tr.toC

theorem with_size3 (tr : WithTr m l c hn caps body s i s') :
    tr.s3.ctx.locals.size = s.ctx.locals.size + 2 :=
  with_size3C tr.toC

theorem with_locals3 (tr : WithTr m l c hn caps body s i s') :
    ∀ (id : Nat) (lo : Local), s.ctx.locals[id]? = some lo → tr.s3.ctx.locals[id]? = some lo :=
  with_locals3C tr.toC

theorem with_lvl3 (tr : WithTr m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    lvlOf tr.s3 id = lvlOf s id :=
  with_lvl3C tr.toC h

theorem with_flow3 (tr : WithTr m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    tr.s3.flow.get id = s.flow.get id :=
  with_flow3C tr.toC h

theorem with_orig3 (tr : WithTr m l c hn caps body s i s') {id : Nat} (h : id < s.ctx.locals.size) :
    tr.s3.flow.orig id = s.flow.orig id :=
  with_orig3C tr.toC h

theorem with_flowSz3 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s) :
    tr.s3.flow.owned.size ≤ tr.s3.ctx.locals.size :=
  with_flowSz3C tr.toC hw

theorem with_winv3 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s) :
    WInv p tr.s3 :=
  with_winv3C tr.toC hw

theorem with_merge {p : Program} (tr : WithTr m l c hn caps body s i s') (hw4 : WInv p tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    tr.s6.ctx = { tr.s4.ctx with level := tr.s4.ctx.level - 1, withs := tr.s4.ctx.withs.drop 1 } ∧
    (∀ u, u ≠ s.ctx.level → tr.s6.aborted.lookup u = tr.s4.aborted.lookup u) ∧
    tr.s6.aborted.lookup s.ctx.level = none ∧ Keeps tr.s4 tr.s6 ∧
    tr.s6.flow.owned.size ≤ tr.s4.ctx.locals.size ∧
    (∀ id, (∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.get id = tr.s4.flow.get id) →
      tr.s6.flow.get id = tr.s4.flow.get id) ∧
    (∀ id, tr.s4.flow.get id = true → (∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.get id = true) →
      tr.s6.flow.get id = true) :=
  with_mergeC tr.toC hw4 hsz

theorem with4_of {p : Program} (tr : WithTr m l c hn caps body s i s') (hc4 : Ctl p tr.s3 tr.s4) :
    With4 p tr :=
  (with4_ofC tr.toC hc4).toW

theorem with_winv6 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (h4 : With4 p tr) (hw4 : WInv p tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    WInv p tr.s6 :=
  with_winv6C tr.toC hw h4.toC hw4 hsz

theorem with_unnamed3 (tr : WithTr m l c hn caps body s i s') {id : Nat}
    (h : Unnamed s ((W2.fv body).filter (· != c)) id) : Unnamed tr.s3 (W2.fv body) id :=
  with_unnamed3C tr.toC h

theorem with_kp36 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (h4 : With4 p tr) (hw4 : WInv p tr.s4) (hk4 : Keep (W2.fv body) tr.s3 tr.s4)
    (hsz : ∀ fa, tr.s4.aborted.lookup s.ctx.level = some fa → fa.owned.size ≤ tr.s4.ctx.locals.size) :
    KP s ((W2.fv body).filter (· != c)) tr.s3 tr.s6 :=
  with_kp36C tr.toC hw h4.toC hw4 hk4 hsz

theorem with_stale8 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4) (hst4 : StaleK tr.s3 tr.s4) {fr id : Nat}
    (hfr : s.ctx.frame = some fr) (hid : id < s.ctx.locals.size) (hs : StaleAll s fr id) :
    StaleAll tr.s8 fr id ∧ tr.s8.ctx.frame = some fr :=
  with_stale8C tr.toC hw hc4 hw4 hst4 hfr hid hs

theorem with_orig8 {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (hc4 : Ctl p tr.s3 tr.s4) (hw4 : WInv p tr.s4) {fr id : Nat} (hfr : s.ctx.frame = some fr)
    (hid : id < s.ctx.locals.size) (hu : Unbound s id) (ho : fr ∈ s.flow.orig id) :
    OrigOn s tr.s8 fr id :=
  with_orig8C tr.toC hw hc4 hw4 hfr hid hu ho

theorem with_ctl_core {p : Program} (tr : WithTr m l c hn caps body s i s') (hw : WInv p s)
    (hB : CtlB p m) (hb : Ctl p tr.s3 tr.s4 ∧ WInv p tr.s4 ∧ Keep (W2.fv body) tr.s3 tr.s4 ∧
      (asgs body = [] → GuardsQ tr.s3 → StaleK tr.s3 tr.s4)) :
    Ctl p s s' ∧ WInv p s' ∧ Keep ((W2.fv body).filter (· != c)) s s' ∧
      (asgs body = [] → GuardsQ s → StaleK s s') :=
  with_ctl_coreC tr.toC hw hB hb


/-- Frame of a `with` with arguments: the arguments' run (`CtlA`), then the install, body and exit
as for `[]` from the state they leave (`with_ctl_coreC`). -/
theorem ctlK_with_cons {p : Program} {n : Nat} (hA : ∀ m ≤ n, CtlA p m) (hB : ∀ m ≤ n, CtlB p m) :
    ∀ l c hn caps a as body, CtlAt p (Check.chkKind (n + 1)) (.with_ l c hn caps (a :: as) body) := by
  intro l c hn caps a as body s he hw hgs
  obtain ⟨has, hasA, -, hbody, -⟩ := codeS1_with.mp (by simpa only [codeT] using he)
  have hfv : W2.fv (.with_ l c hn caps (a :: as) body) =
      W2.fvs (a :: as) ++ (W2.fv body).filter (· != c) := by simp only [W2.fv]
  have hasg : asgs (.with_ l c hn caps (a :: as) body) = asgs body := by simp [asgs, hasA]
  rw [hfv, hasg]
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  cases n with
  | zero =>
    rw [Check.chkWith]
    exact qs_pure ⟨Ctl.refl p s, hw, Keep.of_same (Same.refl s), fun _ _ => StaleK.refl s⟩
  | succ m =>
    refine fun hq => ?_
    rcases with_traceA (m := m) (l := l) (c := c) (hn := hn) (caps := caps) (a := a) (as := as)
      (body := body) hw.mute (hw.prog ▸ hw.mutFree.prog) hq with ⟨_, hS⟩ | htr
    · exact ⟨Ctl.of_same hS, WInv.of_same hw hS, Keep.of_same hS, fun _ _ => StaleK.of_sameJ hS.sameJ⟩
    · obtain ⟨tr⟩ := htr
      have hcB : Ctl p s tr.sB := Ctl.of_same tr.pre
      have hwB := hw.of_same tr.pre
      have ha := hA m (by omega) (tr.h.fields.map fun fp => CTy.of fp.ty) (a :: as)
          (caps ++ Check.exprNames body) l tr.sB has hwB
        (hgs.subL hcB.guards (by gpart) (by gpart))
      unfold QS at ha; rw [tr.args.1] at ha
      obtain ⟨hcA, hwY, hkA, hstA⟩ := ha tr.args.2
      have hcY := hcB.trans hcA
      have hw3 := with_winv3C tr.core hwY
      have hb := hB m (by omega) body tr.core.s3 (w2T hbody) hw3
        (with_gsyn3C tr.core (hgs.mv hcY.guards))
      unfold QS at hb; rw [tr.core.body_.1] at hb
      obtain ⟨hc, hw', hk, hst⟩ := with_ctl_coreC tr.core hwY (hB m (by omega)) (hb tr.core.body_.2)
      refine ⟨hcY.trans hc, hw', ?_, fun hab hgq => ?_⟩
      · exact (((Keep.of_same tr.pre).trans (hkA.mono fun x hx => List.mem_append_left _ hx) hcB hw).trans
          (hk.mono fun x hx => List.mem_append_right _ hx) hcY hw)
      · have hgB := hgq.ctl hcB
        exact ((StaleK.of_sameJ tr.pre.sameJ).trans hcB (hstA hasA hgB)).trans hcY
          (hst hab (hgB.ctl hcA))

/-- Frame of `with`: any quiet run from a `WInv` state restores the context shape, keeps the
invariant, and changes the ownership only of locals the code names. -/
theorem ctlK_with {p : Program} {n : Nat} (hA : ∀ m ≤ n, CtlA p m) (hB : ∀ m ≤ n, CtlB p m) :
    ∀ l c hn caps args body, CtlAt p (Check.chkKind (n + 1)) (.with_ l c hn caps args body) := by
  intro l c hn caps args body s he hw hgs
  cases args with
  | cons a as => exact ctlK_with_cons hA hB l c hn caps a as body s he hw hgs
  | nil =>
  have hbody : codeS1 body = true := (codeS1_with_nil.mp (by simpa only [codeT] using he)).1
  have hfv : W2.fv (.with_ l c hn caps [] body) = (W2.fv body).filter (· != c) := by
    simp [W2.fv, W2.fvs]
  have hasg : asgs (.with_ l c hn caps [] body) = asgs body := by simp [asgs, asgsL]
  rw [hfv, hasg]
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  cases n with
  | zero =>
    rw [Check.chkWith]
    exact qs_pure ⟨Ctl.refl p s, hw, Keep.of_same (Same.refl s), fun _ _ => StaleK.refl s⟩
  | succ m =>
    refine fun hq => ?_
    rcases with_trace (m := m) (l := l) (c := c) (hn := hn) (caps := caps) (body := body) hw.mute
      hw.mutFree.footing (hw.prog ▸ hw.mutFree.prog) hq with
      ⟨_, hS⟩ | htr
    · exact ⟨Ctl.of_same hS, WInv.of_same hw hS, Keep.of_same hS, fun _ _ => StaleK.of_sameJ hS.sameJ⟩
    · obtain ⟨tr⟩ := htr
      have hw3 := with_winv3 tr hw
      have hb := hB m (by omega) body tr.s3 (w2T hbody) hw3 (with_gsyn3 tr hgs)
      unfold QS at hb; rw [tr.body_.1] at hb
      exact with_ctl_core tr hw (hB m (by omega)) (hb tr.body_.2)

end

end KW.Refine
