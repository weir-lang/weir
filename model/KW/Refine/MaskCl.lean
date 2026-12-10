/-
The mask closure through `check₂` (G2 (a)): `check₂` of S1 code whose free names are unmasked
(`Vis`) keeps `MaskCl` (an unmasked borrow reaches only unmasked levels) on its output context and
abort records, and its value's origins are unmasked (`ValCl`). The shape follows `chk_gen`
(Imm.lean): every push is unmasked (`MaskCl.push`), `&x` borrows an unmasked `x`, reads and
derefs use `maskCl_reach`, kills give `[.stale]`, joins union origins, and `restore`/`hold`/`prune`
keep the closure.
-/
module

public import KW.Refine.SimDefs
public import KW.Refine.Imm

@[expose] public section

namespace KW.Refine

variable {p : Program} {C : W2.Cert}

namespace MCl

/-! ### Masks: an unmasked prefix changes no level's bit -/

theorem maskAt_false_cons (mk : List Bool) : maskAt (false :: mk) = maskAt mk := by
  funext n
  unfold maskAt
  rw [List.reverse_cons, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (l := mk.reverse) (by omega)]
    cases n - mk.reverse.length <;> simp

theorem maskAt_rep (k : Nat) (mk : List Bool) :
    maskAt (List.replicate k false ++ mk) = maskAt mk := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, maskAt_false_cons, ih]

theorem cl_rep {Γ : W2.Ctx} {k : Nat} {mk : List Bool} :
    MaskCl Γ (List.replicate k false ++ mk) ↔ MaskCl Γ mk := by
  simp only [MaskCl, maskAt_rep]

theorem cl_cons {Γ : W2.Ctx} {mk : List Bool} : MaskCl Γ (false :: mk) ↔ MaskCl Γ mk := by
  simp only [MaskCl, maskAt_false_cons]

theorem val_rep {os : List W2.Node} {k : Nat} {mk : List Bool} :
    ValCl (List.replicate k false ++ mk) os ↔ ValCl mk os := by
  simp only [ValCl, maskAt_rep]

theorem val_cons {os : List W2.Node} {mk : List Bool} : ValCl (false :: mk) os ↔ ValCl mk os := by
  simp only [ValCl, maskAt_false_cons]

/-! ### Origins -/

theorem val_nil {mk : List Bool} : ValCl mk [] := fun _ h => nomatch h

theorem val_kill {mk : List Bool} (r : W2.RefE) : ValCl mk r.kill.os := fun _ h => by
  simp [W2.RefE.kill] at h

theorem val_append {mk : List Bool} {a b : List W2.Node} (ha : ValCl mk a) (hb : ValCl mk b) :
    ValCl mk (a ++ b) := fun m hm => (List.mem_append.mp hm).elim (ha m) (hb m)

theorem val_tyOs {mk : List Bool} {t : Ty} {os : List W2.Node} (h : ValCl mk os) :
    ValCl mk (W2.tyOs t os) := fun m hm => h m (tyOs_sub hm)

theorem val_opOrigins {mk : List Bool} (Γ : W2.Ctx) (i : W2.InstE) (l : Nat) (op : String)
    (k : Kind) : ValCl mk (W2.opOrigins Γ i l op k) := by
  intro m hm
  unfold W2.opOrigins at hm
  split at hm
  · split at hm
    · simp at hm
    · simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · split at hm <;> simp at hm
      · split at hm <;> simp at hm
  · simp at hm

theorem val_callBorrows {mk : List Bool} (C : W2.Cert) (f : String) (caps : List String)
    (Γ : W2.Ctx) : ValCl mk (W2.callBorrows C f caps Γ) := by
  intro m hm
  unfold W2.callBorrows at hm
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hm
  split at hj <;> simp at hj

/-! ### Contexts -/

theorem mcons {Γ : W2.Ctx} {mk : List Bool} {y : String} {e : W2.Entry} (h : MaskCl Γ mk)
    (he : ∀ r, e = .ref r → maskAt mk Γ.length = false → ValCl mk r.os) :
    MaskCl ((y, e) :: Γ) mk := by
  intro n r hn hk m hm
  rcases Nat.lt_or_ge n Γ.length with hlt | hge
  · rw [ent_cons_lt hlt] at hn; exact h n r hn hk m hm
  · have := ent_lt hn
    obtain rfl : n = Γ.length := by simp at this; omega
    rw [ent_cons_top] at hn
    exact he r (Option.some.inj hn) hk m hm

theorem mtl {Γ : W2.Ctx} {mk : List Bool} {a : String × W2.Entry} (h : MaskCl (a :: Γ) mk) :
    MaskCl Γ mk :=
  fun n r hn hk m hm => h n r (by rw [ent_cons_lt (ent_lt hn)]; exact hn) hk m hm

theorem mtop {Γ : W2.Ctx} {mk : List Bool} {y : String} {e : W2.Entry} {r : W2.RefE}
    (h : MaskCl ((y, e) :: Γ) mk) (he : e = .ref r) (hk : maskAt mk Γ.length = false) :
    ValCl mk r.os :=
  fun m hm => h Γ.length r (by rw [ent_cons_top]; simp [he]) hk m hm

theorem mltail {Γ : W2.Ctx} {mk : List Bool} (h : MaskCl Γ mk) : MaskCl Γ.tail mk := by
  cases Γ with
  | nil => exact h
  | cons a Γ => exact mtl h

theorem mdrop : ∀ (k : Nat) {Γ : W2.Ctx} {mk : List Bool}, MaskCl Γ mk → MaskCl (Γ.drop k) mk
  | 0, _, _, h => h
  | _ + 1, [], _, h => h
  | k + 1, _ :: _, _, h => mdrop k (mtl h)

theorem mstep {Γ Γ' : W2.Ctx} {mk : List Bool} {y y' : String} {e e' : W2.Entry}
    (h : MaskCl ((y, e) :: Γ) mk) (h' : MaskCl Γ' mk) (hl : Γ'.length = Γ.length)
    (he : ∀ r', e' = .ref r' → ValCl mk r'.os ∨ e = .ref r') : MaskCl ((y', e') :: Γ') mk :=
  mcons h' fun r' hr' hk => (he r' hr').elim id fun hr => mtop h hr (hl ▸ hk)

theorem mapp : ∀ (M : W2.Ctx) {Γ : W2.Ctx} {mk : List Bool},
    (∀ y r, (y, W2.Entry.ref r) ∈ M → ValCl mk r.os) → MaskCl Γ mk → MaskCl (M ++ Γ) mk
  | [], _, _, _, h => h
  | (y, e) :: M, _, _, hM, h =>
    mcons (mapp M (fun z r hz => hM z r (List.mem_cons_of_mem _ hz)) h)
      fun r hr _ => hM y r (by subst hr; exact List.mem_cons_self ..)

theorem pushBinds_cl {Γ : W2.Ctx} {mk : List Bool} (bs : List (String × Ty)) (h : MaskCl Γ mk) :
    MaskCl (W2.pushBinds bs Γ) mk := by
  rw [KW.Soundness.pushBinds_eq]
  refine mapp _ (fun y r hy => ?_) h
  obtain ⟨b, -, hb⟩ := List.mem_map.mp hy
  simp at hb

theorem pushRefs_cl {Γ : W2.Ctx} {mk : List Bool} {sos : List W2.Node} (mt : Bool)
    (bs : List (String × Ty)) (hs : ValCl mk sos) (h : MaskCl Γ mk) :
    MaskCl (W2.pushRefs mt sos bs Γ) mk := by
  rw [KW.Soundness.pushRefs_eq]
  refine mapp _ (fun y r hy => ?_) h
  obtain ⟨b, -, hb⟩ := List.mem_map.mp hy
  simp only [Prod.mk.injEq, W2.Entry.ref.injEq] at hb
  obtain ⟨-, rfl⟩ := hb
  exact hs

theorem disown_len (x : String) : ∀ Γ : W2.Ctx, (Γ.disown x).length = Γ.length
  | [] => rfl
  | (y, e) :: Γ => by simp only [W2.Ctx.disown]; split <;> simp [disown_len x Γ]

theorem mdisown (x : String) : ∀ {Γ : W2.Ctx} {mk : List Bool}, MaskCl Γ mk →
    MaskCl (Γ.disown x) mk
  | [], _, h => h
  | (y, e) :: Γ, _, h => by
    simp only [W2.Ctx.disown]
    split
    · refine mstep h (mtl h) rfl fun r' hr' => ?_
      cases e with
      | ref r =>
        simp only [W2.Entry.disown] at hr'
        split at hr'
        · exact .inr hr'
        · cases hr'; exact .inl (val_kill r)
      | selfS hn own => cases own <;> simp [W2.Entry.disown] at hr'
      | _ => simp [W2.Entry.disown] at hr'
    · exact mstep h (mdisown x (mtl h)) (disown_len x Γ) fun r' hr' => .inr hr'

theorem setOs_len (x : String) (os : List W2.Node) : ∀ Γ : W2.Ctx, (Γ.setOs x os).length = Γ.length
  | [] => rfl
  | (y, e) :: Γ => by simp only [W2.Ctx.setOs]; split <;> simp [setOs_len x os Γ]

theorem msetOs (x : String) {os : List W2.Node} {mk : List Bool} (hos : ValCl mk os) :
    ∀ {Γ : W2.Ctx}, MaskCl Γ mk → MaskCl (Γ.setOs x os) mk
  | [], h => h
  | (y, e) :: Γ, h => by
    simp only [W2.Ctx.setOs]
    split
    · refine mstep h (mtl h) rfl fun r' hr' => ?_
      cases e with
      | ref r =>
        simp only [W2.Entry.ref.injEq] at hr'
        subst hr'; exact .inl hos
      | _ => simp at hr'
    · exact mstep h (msetOs x hos (mtl h)) (setOs_len x os Γ) fun r' hr' => .inr hr'

theorem reown_len (x : String) : ∀ Γ : W2.Ctx, (Γ.reown x).length = Γ.length
  | [] => rfl
  | (y, e) :: Γ => by simp only [W2.Ctx.reown]; split <;> simp [reown_len x Γ]

theorem mreown (x : String) : ∀ {Γ : W2.Ctx} {mk : List Bool}, MaskCl Γ mk →
    MaskCl (Γ.reown x) mk
  | [], _, h => h
  | (y, e) :: Γ, _, h => by
    simp only [W2.Ctx.reown]
    split
    · exact mstep h (mtl h) rfl fun r' hr' => .inr (by cases e <;> simp_all [W2.Entry.reown])
    · exact mstep h (mreown x (mtl h)) (reown_len x Γ) fun r' hr' => .inr hr'

theorem mkillIn {Δ : W2.Ctx} {bad : W2.Node → Bool} : ∀ {Γ Γ' : W2.Ctx} {mk : List Bool},
    W2.Ctx.killIn Δ bad Γ = some Γ' → MaskCl Γ mk → MaskCl Γ' mk ∧ Γ'.length = Γ.length
  | [], Γ', _, h, hm => by
    simp only [W2.Ctx.killIn, Option.some.injEq] at h; subst h; exact ⟨hm, rfl⟩
  | (y, e) :: Γ, Γ', _, h, hm => by
    cases e with
    | ref r =>
      simp only [W2.Ctx.killIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨c, l⟩ := mkillIn hL (mtl hm)
          exact ⟨mstep hm c l fun r' hr' => .inl (by cases hr'; exact val_kill r), by simp [l]⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨c, l⟩ := mkillIn hL (mtl hm)
        exact ⟨mstep hm c l fun r' hr' => .inr hr', by simp [l]⟩
    | _ =>
      simp only [W2.Ctx.killIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, l⟩ := mkillIn hL (mtl hm)
      exact ⟨mstep hm c l fun r' hr' => .inr hr', by simp [l]⟩

theorem mkill {Γ Γ' : W2.Ctx} {mk : List Bool} {bad : W2.Node → Bool}
    (h : W2.Ctx.kill Γ bad = some Γ') (hm : MaskCl Γ mk) : MaskCl Γ' mk := (mkillIn h hm).1

theorem mkillSharedIn {Δ : W2.Ctx} {bad : W2.Node → Bool} : ∀ {Γ Γ' : W2.Ctx} {mk : List Bool},
    W2.Ctx.killSharedIn Δ bad Γ = some Γ' → MaskCl Γ mk → MaskCl Γ' mk ∧ Γ'.length = Γ.length
  | [], Γ', _, h, hm => by
    simp only [W2.Ctx.killSharedIn, Option.some.injEq] at h; subst h; exact ⟨hm, rfl⟩
  | (y, e) :: Γ, Γ', _, h, hm => by
    cases e with
    | ref r =>
      simp only [W2.Ctx.killSharedIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨c, l⟩ := mkillSharedIn hL (mtl hm)
          exact ⟨mstep hm c l fun r' hr' => .inl (by cases hr'; exact val_kill r), by simp [l]⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨c, l⟩ := mkillSharedIn hL (mtl hm)
        exact ⟨mstep hm c l fun r' hr' => .inr hr', by simp [l]⟩
    | _ =>
      simp only [W2.Ctx.killSharedIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, l⟩ := mkillSharedIn hL (mtl hm)
      exact ⟨mstep hm c l fun r' hr' => .inr hr', by simp [l]⟩

theorem muse {Γ Γ' : W2.Ctx} {mk : List Bool} {E : List Nat} {hs : List W2.Node}
    (hu : Γ.use p E hs = some Γ') (hm : MaskCl Γ mk) : MaskCl Γ' mk := by
  unfold W2.Ctx.use at hu
  split at hu
  · cases hu
  · exact mkill hu hm

theorem mcallUse {Γ Γ' : W2.Ctx} {mk : List Bool} {f : String} {caps : List String}
    {hs : List W2.Node} (hu : W2.callUse p C Γ f caps hs = some Γ') (hm : MaskCl Γ mk) :
    MaskCl Γ' mk := by
  dsimp only [W2.callUse] at hu
  split at hu
  · cases hu
  · exact muse hu hm

theorem mfinUse {hd : HandlerDecl} {caps : List String} {Γ Γ' : W2.Ctx} {mk : List Bool}
    {hs : List W2.Node} (hu : W2.finUse p hd caps Γ hs = some Γ') (hm : MaskCl Γ mk) :
    MaskCl Γ' mk := by
  unfold W2.finUse at hu
  split at hu
  · cases hu; exact hm
  · exact muse hu hm

theorem mfinArrs {hd : HandlerDecl} {caps : List String} {mk : List Bool} :
    ∀ {rs rs' : List W2.Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, MaskCl r.ctx mk) →
      ∀ r ∈ rs', MaskCl r.ctx mk
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mfinUse hL (ha r List.mem_cons_self)
      · exact mfinArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

theorem arrsApp {A B : List W2.Arr} {mk : List Bool} (ha : ∀ r ∈ A, MaskCl r.ctx mk)
    (hb : ∀ r ∈ B, MaskCl r.ctx mk) : ∀ r ∈ A ++ B, MaskCl r.ctx mk :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem popBinds_drop {t : Ty} : ∀ {L : List (String × Ty)} {Δ Γ' : W2.Ctx},
    W2.popBinds p t L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', h => by simp only [W2.popBinds, Option.some.injEq] at h; subst h; rfl
  | (y, u) :: L, Δ, Γ', h => by
    cases Δ with
    | nil => simp [W2.popBinds] at h
    | cons e Δ =>
      obtain ⟨z, en⟩ := e
      cases en with
      | loc v own =>
        simp only [W2.popBinds] at h
        split at h
        · rw [popBinds_drop h]; rfl
        · cases h
      | _ => simp [W2.popBinds] at h

theorem popRefs_drop : ∀ {L : List (String × Ty)} {Δ Γ' : W2.Ctx},
    W2.popRefs L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', h => by simp only [W2.popRefs, Option.some.injEq] at h; subst h; rfl
  | (y, u) :: L, Δ, Γ', h => by
    cases Δ with
    | nil => simp [W2.popRefs] at h
    | cons e Δ =>
      obtain ⟨z, en⟩ := e
      cases en with
      | ref r =>
        simp only [W2.popRefs] at h
        split at h
        · rw [popRefs_drop h]; rfl
        · cases h
      | _ => simp [W2.popRefs] at h

/-- The context a `with` leaves joins contexts that keep the closure. -/
theorem joined_cl {T : Ty} {Γb Γa : W2.Ctx} {own : List W2.Ctx} {mk : List Bool}
    (h : (if T = .never then (match own with | [] => some Γb | L :: Ls => W2.joinAll p L Ls)
      else W2.joinAll p Γb own) = some Γa) (hb : MaskCl Γb mk) (ho : ∀ L ∈ own, MaskCl L mk) :
    MaskCl Γa mk := by
  split at h
  · cases own with
    | nil => simp only [Option.some.injEq] at h; subst h; exact hb
    | cons L Ls =>
      simp only at h
      exact MaskCl.joinAll h (ho L List.mem_cons_self) fun L' h' => ho L' (List.mem_cons_of_mem _ h')
  · exact MaskCl.joinAll h hb ho

/-- What an outcome keeps: the closure on its context and abort records, its origins unmasked. -/
abbrev OutCl (mk : List Bool) (o : W2.Out) : Prop :=
  MaskCl o.ctx mk ∧ ValCl mk o.os ∧ ∀ r ∈ o.arr, MaskCl r.ctx mk

theorem joinOut_cl {a b j : W2.Out} {mk : List Bool} (ha : OutCl mk a) (hb : OutCl mk b)
    (h : W2.joinOut p a b = some j) : OutCl mk j := by
  unfold W2.joinOut at h
  have harr := arrsApp ha.2.2 hb.2.2
  split at h
  · cases h; exact ⟨hb.1, hb.2.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, ha.2.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨MaskCl.join hJ ha.1 hb.1, val_append ha.2.1 hb.2.1, harr⟩

theorem joinArms_cl {mk : List Bool} : ∀ {o : W2.Out} {os : List W2.Out} {j : W2.Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, OutCl mk x) → OutCl mk j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_cl h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_cl (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

/-! ### Names and masks -/

theorem maskOf_names : ∀ {Γ Δ : W2.Ctx} {mk : List Bool} {x : String},
    Γ.map Prod.fst = Δ.map Prod.fst → maskOf Γ mk x = maskOf Δ mk x
  | [], [], _, _, _ => rfl
  | (y, a) :: Γ, (z, b) :: Δ, mk, x, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases mk with
    | nil => simp [maskOf]
    | cons m mk => simp only [maskOf]; rw [maskOf_names h]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h

theorem len_of_names {Γ Δ : W2.Ctx} (h : Γ.map Prod.fst = Δ.map Prod.fst) :
    Γ.length = Δ.length := by
  simpa using congrArg List.length h

theorem hold_names (Γ : W2.Ctx) (H : List String) : (Γ.hold H).map Prod.fst = Γ.map Prod.fst := by
  simp [W2.Ctx.hold]

theorem restore_names : ∀ (A Γ : W2.Ctx), (W2.Ctx.restore A Γ).map Prod.fst = A.map Prod.fst
  | [], _ => by simp [W2.Ctx.restore]
  | _ :: _, [] => by simp [W2.Ctx.restore]
  | (y, a) :: A, (_, b) :: Γ => by
    simp only [W2.Ctx.restore, List.map_cons]; rw [restore_names A Γ]

theorem maskOf_app : ∀ (M Γ : W2.Ctx) (mk : List Bool) (y : String),
    maskOf (M ++ Γ) (List.replicate M.length false ++ mk) y =
      if M.any (·.1 == y) then false else maskOf Γ mk y
  | [], Γ, mk, y => by simp
  | (z, e) :: M, Γ, mk, y => by
    simp only [List.cons_append, List.length_cons, List.replicate_succ, maskOf, List.any_cons,
      maskOf_app M]
    by_cases h : (z == y) = true <;> by_cases h2 : (M.any fun x => x.fst == y) = true <;>
      simp [h, h2]

theorem maskOf_push (bs : List (String × Ty)) (f : String × Ty → W2.Entry) (Γ : W2.Ctx)
    (mk : List Bool) (y : String) :
    maskOf ((bs.reverse.map fun b => (b.1, f b)) ++ Γ) (List.replicate bs.length false ++ mk) y =
      if bs.any (·.1 == y) then false else maskOf Γ mk y := by
  have h := maskOf_app (bs.reverse.map fun b => (b.1, f b)) Γ mk y
  simp only [List.length_map, List.length_reverse, List.any_map, List.any_reverse] at h
  rw [h]
  rfl

theorem pushBinds_maskOf (Γ : W2.Ctx) (mk : List Bool) (bs : List (String × Ty)) (y : String) :
    maskOf (W2.pushBinds bs Γ) (List.replicate bs.length false ++ mk) y =
      if bs.any (·.1 == y) then false else maskOf Γ mk y := by
  rw [KW.Soundness.pushBinds_eq]; exact maskOf_push bs _ Γ mk y

theorem pushRefs_maskOf (mt : Bool) (sos : List W2.Node) (Γ : W2.Ctx) (mk : List Bool)
    (bs : List (String × Ty)) (y : String) :
    maskOf (W2.pushRefs mt sos bs Γ) (List.replicate bs.length false ++ mk) y =
      if bs.any (·.1 == y) then false else maskOf Γ mk y := by
  rw [KW.Soundness.pushRefs_eq]; exact maskOf_push bs _ Γ mk y

/-- The names `e` uses free are unmasked (`Vis`'s mask part). -/
def VisM (Γ : W2.Ctx) (mk : List Bool) (e : Expr) : Prop := ∀ x ∈ W2.fv e, maskOf Γ mk x = false

theorem visG {Γ Γ' : W2.Ctx} {mk : List Bool} {e e' : Expr} (hg : KW.Soundness.Ctx.GLe p Γ' Γ)
    (h : VisM Γ mk e) (hs : ∀ x ∈ W2.fv e', x ∈ W2.fv e) : VisM Γ' mk e' :=
  fun y hy => (maskOf_names (KW.Soundness.Ctx.GLe.names hg)).trans (h y (hs y hy))

theorem hlG {Γ Γ' : W2.Ctx} {mk : List Bool} (hg : KW.Soundness.Ctx.GLe p Γ' Γ)
    (hl : mk.length = Γ.length) : mk.length = Γ'.length :=
  hl.trans (KW.Soundness.Ctx.GLe.length hg).symm

theorem visPush {Γ : W2.Ctx} {mk : List Bool} {e : Expr} (z : String) (en : W2.Entry)
    (h : VisM Γ mk e) : VisM ((z, en) :: Γ) (false :: mk) e := fun y hy => by
  by_cases hzy : (z == y) = true
  · simp [maskOf, hzy]
  · rw [maskOf_cons_ne (by simpa using hzy)]; exact h y hy

theorem mem_fvs {a : Expr} {y : String} : ∀ {es : List Expr}, a ∈ es → y ∈ W2.fv a → y ∈ W2.fvs es
  | e :: es, ha, hy => by
    simp only [W2.fvs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl hy
    · exact .inr (mem_fvs ha hy)

theorem lvl_cons (y : String) (e : W2.Entry) (Γ : W2.Ctx) (x : String) :
    W2.Ctx.lvl ((y, e) :: Γ) x = if y = x then some Γ.length else Γ.lvl x := by
  unfold W2.Ctx.lvl
  rw [List.findIdx?_cons]
  by_cases h : y = x
  · simp [h]
  · simp only [h, beq_iff_eq, ite_false, List.length_cons]
    cases Γ.findIdx? (·.1 == x) with
    | none => rfl
    | some i => simp; omega

theorem lvl_of_find : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ n, Γ.lvl x = some n
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    rw [lvl_cons]
    by_cases hyx : y = x
    · exact ⟨Γ.length, by simp [hyx]⟩
    · simp only [hyx, ↓reduceIte]
      exact lvl_of_find (by simpa [W2.Ctx.find, hyx] using h)

theorem ent_of_find_lvl {x : String} {e : W2.Entry} {l : Nat} :
    ∀ {Γ : W2.Ctx}, Γ.find x = some e → Γ.lvl x = some l → Γ.ent l = some e
  | [], h, _ => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, h, hl => by
    rw [lvl_cons] at hl
    by_cases hyx : y = x
    · subst hyx
      simp only [W2.Ctx.find, beq_self_eq_true, ite_true, Option.some.injEq] at h
      simp only [ite_true, Option.some.injEq] at hl
      subst h hl
      rw [ent_cons_top]
    · have hf : W2.Ctx.find Γ x = some e := by simpa [W2.Ctx.find, hyx] using h
      simp only [hyx, ite_false] at hl
      have hn := ent_of_find_lvl hf hl
      rw [ent_cons_lt (ent_lt hn)]; exact hn

theorem val_find {Γ : W2.Ctx} {mk : List Bool} {x : String} {r : W2.RefE} (hm : MaskCl Γ mk)
    (hl : mk.length = Γ.length) (hf : Γ.find x = some (.ref r)) (hx : maskOf Γ mk x = false) :
    ValCl mk r.os := by
  obtain ⟨n, hn⟩ := lvl_of_find hf
  exact hm n r (ent_of_find_lvl hf hn) (by rw [← maskOf_maskAt hl hn]; exact hx)

theorem val_deref {Γ : W2.Ctx} {mk : List Bool} (hm : MaskCl Γ mk) (hl : mk.length = Γ.length) :
    ∀ {q : Place} {t : Ty} {os : List W2.Node}, W2.derefPlace p Γ q = some (t, os) →
      maskOf Γ mk (W2.placeName q) = false → ValCl mk os
  | .var x, t, os, h, hx => by
    simp only [W2.derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · cases h; exact val_find hm hl hf hx
      · contradiction
    · contradiction
  | .deref q, t, os, h, hx => by
    simp only [W2.derefPlace] at h
    split at h
    · rename_i u os0 hq
      cases h
      exact maskCl_reach hm (val_deref hm hl hq hx)
    · contradiction
  | .selfField _, _, _, h, _ => by simp [W2.derefPlace] at h
  | .field .., _, _, h, _ => by simp [W2.derefPlace] at h

theorem val_lvl {Γ : W2.Ctx} {mk : List Bool} {x : String} {n : Nat} (hl : mk.length = Γ.length)
    (hn : Γ.lvl x = some n) (hx : maskOf Γ mk x = false) : maskAt mk n = false := by
  rw [← maskOf_maskAt hl hn]; exact hx

theorem val_borrow {Γ : W2.Ctx} {mk : List Bool} {x : String} {t : Ty} {os : List W2.Node}
    (hm : MaskCl Γ mk) (hl : mk.length = Γ.length) (h : W2.borrowPlace p Γ (.var x) = some (t, os))
    (hx : maskOf Γ mk x = false) : ValCl mk os := by
  simp only [W2.borrowPlace] at h
  split at h
  · rename_i n _ _ hn _
    split at h
    · cases h; intro m hm'; simp at hm'; subst hm'; exact val_lvl hl hn hx
    · contradiction
  · rename_i n _ hn _
    split at h
    · contradiction
    · cases h; intro m hm'; simp at hm'; subst hm'; exact val_lvl hl hn hx
  · rename_i n r hn hf
    split at h
    · cases h
      intro m hm'
      rcases List.mem_cons.mp hm' with hm' | hm'
      · cases hm'; exact val_lvl hl hn hx
      · exact val_find hm hl hf hx m hm'
    · contradiction
  · contradiction

/-! ### Arms -/

/-- Each arm's body sees its names unmasked, with its binders pushed (`push`) unmasked. -/
def ArmsVis (en : EnumDecl) (mk : List Bool) (push : List (String × Ty) → W2.Ctx) :
    List Pat → List Expr → Prop
  | pat :: pats, body :: bodies =>
    (∀ bs, W2.armBinds en pat = some bs →
      VisM (push bs) (List.replicate bs.length false ++ mk) body) ∧ ArmsVis en mk push pats bodies
  | _, _ => True

theorem armsVis_of {en : EnumDecl} {mk : List Bool} {Γ : W2.Ctx}
    {push : List (String × Ty) → W2.Ctx}
    (hp : ∀ bs y, maskOf (push bs) (List.replicate bs.length false ++ mk) y =
      if bs.any (·.1 == y) then false else maskOf Γ mk y) :
    ∀ (pats : List Pat) (bodies : List Expr), (∀ y ∈ W2.armsFv pats bodies, maskOf Γ mk y = false) →
      ArmsVis en mk push pats bodies
  | pat :: pats, body :: bodies, hv => by
    refine ⟨fun bs hbs y hy => ?_, armsVis_of hp pats bodies fun y hy => hv y (by simp [W2.armsFv, hy])⟩
    rw [hp]
    split
    · rfl
    · rename_i hn
      refine hv y ?_
      have := armBinds_filter hbs (W2.fv body) y (List.mem_filter.mpr ⟨hy, by simpa using hn⟩)
      simp only [W2.armsFv]
      exact List.mem_append_left _ this
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

theorem armsVis_all {en : EnumDecl} {mk : List Bool} {push : List (String × Ty) → W2.Ctx} :
    ∀ (pats : List Pat) (bodies : List Expr), (∀ pat ∈ pats, ∀ body ∈ bodies, ∀ bs,
      W2.armBinds en pat = some bs → VisM (push bs) (List.replicate bs.length false ++ mk) body) →
      ArmsVis en mk push pats bodies
  | pat :: pats, body :: bodies, h =>
    ⟨fun bs hbs => h pat List.mem_cons_self body List.mem_cons_self bs hbs,
      armsVis_all pats bodies fun pat' hp body' hb =>
        h pat' (List.mem_cons_of_mem _ hp) body' (List.mem_cons_of_mem _ hb)⟩
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial

/-! ### The induction -/

set_option maxHeartbeats 1000000 in
mutual
theorem chk_mcl : ∀ (e : Expr) {Γ : W2.Ctx} {mk : List Bool} {o : W2.Out},
    codeS1 e = true → mk.length = Γ.length → VisM Γ mk e → MaskCl Γ mk →
      W2.chk p C Γ e = some o → OutCl mk o
  | .unit _, Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
  | .int .., Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
  | .bool .., Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
  | .str .., Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
  | .coin _, Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
  | .read _ (.var x), Γ, mk, _, _, hl, hv, hm, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, val_nil, by simp⟩
      split
      · exact hm
      · exact mdisown x hm
    · split at h
      · cases h; exact ⟨hm, val_nil, by simp⟩
      · contradiction
    · rename_i r hf
      split at h
      · cases h; exact ⟨hm, val_find hm hl hf (hv x (by simp [W2.fv])), by simp⟩
      · contradiction
    · contradiction
  | .read _ (.deref q), Γ, mk, _, _, hl, hv, hm, h => by
    obtain ⟨u, os, hd, -, rfl⟩ := chk_deref h
    exact ⟨hm, val_tyOs (maskCl_reach hm (val_deref hm hl hd
      (hv _ (by simp [W2.fv, W2.placeName])))), by simp⟩
  | .let_ _ x ann init body, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have hgi := KW.Soundness.chk_gle init hi
    obtain ⟨i1, i2, i3⟩ := chk_mcl init hw.1.1.2 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm hi
    split at h
    · cases h; exact ⟨i1, val_nil, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        have hpush : MaskCl ((x, W2.bindE oi.ty oi.os) :: oi.ctx) (false :: mk) := by
          rw [cl_cons]
          exact mcons i1 fun r hr _ => by
            unfold W2.bindE at hr; split at hr <;> cases hr; exact i2
        have hvb : VisM ((x, W2.bindE oi.ty oi.os) :: oi.ctx) (false :: mk) body := fun z hz => by
          by_cases hxz : x = z
          · subst hxz; simp [maskOf]
          · rw [maskOf_cons_ne (by simpa using hxz)]
            exact (maskOf_names (KW.Soundness.Ctx.GLe.names hgi)).trans
              (hv z (by simp [W2.fv, hz, Ne.symm hxz]))
        obtain ⟨b1, b2, b3⟩ := chk_mcl body hw.1.2
          (by simp [hl, KW.Soundness.Ctx.GLe.length hgi]) hvb hpush hb
        refine ⟨MaskCl.prune (mtl (cl_cons.mp b1)), val_tyOs (val_cons.mp b2),
          arrsApp i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact mltail (cl_cons.mp (b3 r' hr'))
      · contradiction
    · contradiction
  | .seq _ a b, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have hga := KW.Soundness.chk_gle a ha
    obtain ⟨a1, -, a3⟩ := chk_mcl a hw.1.1 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm ha
    split at h
    · cases h; exact ⟨a1, val_nil, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨b1, b2, b3⟩ := chk_mcl b hw.1.2 (hlG hga hl)
        (visG hga hv fun y hy => by simp [W2.fv, hy]) a1 hb
      cases h
      exact ⟨b1, b2, arrsApp a3 b3⟩
  | .if_ _ c t e, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have hgc := KW.Soundness.chk_gle c hc
    obtain ⟨c1, -, c3⟩ := chk_mcl c hw.1.1.1 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm hc
    split at h
    · cases h; exact ⟨c1, val_nil, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨t1, t2, t3⟩ := chk_mcl t hw.1.1.2 (hlG hgc hl)
        (visG hgc hv fun y hy => by simp [W2.fv, hy]) c1 hot
      obtain ⟨e1, e2, e3⟩ := chk_mcl e hw.1.2 (hlG hgc hl)
        (visG hgc hv fun y hy => by simp [W2.fv, hy]) c1 hoe
      have ha := arrsApp (arrsApp c3 t3) e3
      split at h
      · cases h; exact ⟨e1, e2, ha⟩
      split at h
      · cases h; exact ⟨t1, t2, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨MaskCl.join hj t1 e1, val_append t2 e2, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have hga := KW.Soundness.chk_gle a ha
    obtain ⟨a1, -, a3⟩ := chk_mcl a hw.1.1 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm ha
    split at h
    · cases h; exact ⟨a1, val_nil, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, -, b3⟩ := chk_mcl b hw.1.2 (hlG hga hl)
      (visG hga hv fun y hy => by simp [W2.fv, hy]) a1 hb
    split at h
    · cases h; exact ⟨b1, val_nil, arrsApp a3 b3⟩
    split at h
    · contradiction
    · cases h; exact ⟨b1, val_nil, arrsApp a3 b3⟩
  | .structLit .., Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk] at h
    split at h
    · cases h; exact ⟨hm, val_nil, by simp⟩
    · contradiction
  | .destroy _ x, Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, val_nil, by simp⟩
        split
        · exact hm
        · exact mdisown x hm
    · cases h; exact ⟨hm, val_nil, by simp⟩
    · contradiction
  | .discard _ x, Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · cases h; exact ⟨mdisown x hm, val_nil, by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, _, _, hm, h => by
    simp only [W2.chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, val_nil, by simp⟩
        split
        · exact hm
        · exact mdisown x hm
      · contradiction
    · cases h; exact ⟨hm, val_nil, by simp⟩
    · cases h; exact ⟨hm, val_nil, by simp⟩
    · cases h; exact ⟨hm, val_nil, by simp⟩
    · contradiction
  | .event _ a, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, -, a3⟩ := chk_mcl a hw hl (fun y hy => hv y (by simp [W2.fv, hy])) hm ha
    split at h
    · cases h; exact ⟨a1, val_nil, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, val_nil, a3⟩
  | .assign _ (.var x) e, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oa ha
    obtain ⟨a1, a2, a3⟩ := chk_mcl e hw.1.1.2 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm ha
    split at h
    · cases h; exact ⟨a1, val_nil, a3⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨msetOs x a2 (mkill hk a1), val_nil, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨mkill hk a1, val_nil, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨Γ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨mreown x (mkill h1 a1), val_nil, a3⟩
    · contradiction
  | .call _ f _ caps args, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [W2.chk] at h
    generalize hF : findFn p f = F at h
    cases F with
    | none => split at h <;> contradiction
    | some fd =>
      split at h <;> try contradiction
      split at h
      · split at h
        · contradiction
        rename_i Γ' arr dead aos hargs
        obtain ⟨h1, h2, h3⟩ := chkArgs_mcl args hw hl
          (fun a ha y hy => hv y (by simpa [W2.fv] using mem_fvs ha hy)) hm hargs
        split at h
        · cases h; exact ⟨h1, val_nil, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := mcallUse hk h1
        split at h
        · cases h
          exact ⟨hk1, val_tyOs (val_append (maskCl_reach hk1 h2) (val_callBorrows _ _ _ _)),
            arrsApp h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    have hva : ∀ a ∈ args, VisM Γ mk a :=
      fun a ha y hy => hv y (by simpa [W2.fv] using mem_fvs ha hy)
    simp only [W2.chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_mcl args hw hl hva hm hargs
          have hro : ∀ (u : Ty), ValCl mk (W2.tyOs u (Γ'.reach aos)) :=
            fun _ => val_tyOs (maskCl_reach h1 h2)
          split at h
          · cases h; exact ⟨h1, val_nil, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, hro _, arrsApp h3 fun r hr => by
                rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, hro _, h3⟩
      · contradiction
    · rename_i i hi
      split at h
      · rename_i k od l _ hod _
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_mcl args hw hl hva hm hargs
          split at h
          · cases h; exact ⟨h1, val_nil, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := muse hk h1
          have hos := val_tyOs (t := W2.opTy k od)
            (val_append (maskCl_reach hk1 h2) (val_opOrigins (mk := mk) Γk i l op k))
          split at h
          · split at h
            · cases h
              exact ⟨hk1, hos, arrsApp h3 fun r hr => by
                rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, hos, h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        have hvx : VisM (Γ.hold (W2.fv g)) mk x := fun y hy =>
          (maskOf_names (hold_names Γ _)).trans (hv y (by simp [W2.fv, hy]))
        obtain ⟨x1, x2, x3⟩ := chk_mcl x hw.1.1
          (hl.trans (len_of_names (hold_names Γ _)).symm) hvx (MaskCl.hold _ hm) hx
        refine ⟨MaskCl.restore Γ x1, x2, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        have hgr := (KW.Soundness.chk_gle' x hx).2 r hr
        have hn : ((W2.Ctx.restore r.ctx Γ).prune).map Prod.fst = Γ.map Prod.fst := by
          rw [KW.Soundness.Ctx.GLe.names (KW.Soundness.Ctx.GLe.prune (p := p) _), restore_names,
            KW.Soundness.Ctx.GLe.names hgr, hold_names]
        exact (chk_mcl g hw.1.2 (hl.trans (len_of_names hn).symm)
          (fun y hy => (maskOf_names hn).trans (hv y (by simp [W2.fv, hy])))
          (MaskCl.prune (MaskCl.restore Γ (x3 r hr))) hog').1
  | .with_ _ c hn caps args body, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    have hargsw : codesS1 args = true := hw.1.1.1.1
    simp only [W2.chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          have hg0 := KW.Soundness.chkArgs_gle args hargs
          obtain ⟨h0, -, a0⟩ := chkArgs_mcl args hargsw hl
            (fun a ha y hy => hv y (by simpa [W2.fv] using Or.inl (mem_fvs ha hy))) hm hargs
          split at h
          · cases h; exact ⟨h0, val_nil, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            have hpush : MaskCl ((c, we) :: Γ0) (false :: mk) := by
              rw [cl_cons]
              exact mcons h0 fun r hr _ => by
                rcases withEntry_cases hwe with rfl | ⟨-, i, rfl⟩ <;> cases hr
            have hvb : VisM ((c, we) :: Γ0) (false :: mk) body := fun z hz => by
              by_cases hcz : c = z
              · subst hcz; simp [maskOf]
              · rw [maskOf_cons_ne (by simpa using hcz)]
                exact (maskOf_names (KW.Soundness.Ctx.GLe.names hg0)).trans
                  (hv z (by simp [W2.fv, hz, Ne.symm hcz]))
            obtain ⟨b1, b2, b3⟩ := chk_mcl body hw.1.2
              (by simp [hl, KW.Soundness.Ctx.GLe.length hg0]) hvb hpush hb
            have hb1 : MaskCl Γb mk := mtl (cl_cons.mp b1)
            have hown : ∀ r ∈ arr, MaskCl r.ctx.tail mk := fun r hr => mltail (cl_cons.mp (b3 r hr))
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map W2.Arr.tail, MaskCl r.ctx mk :=
              fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, MaskCl r.ctx mk :=
              fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
                rw [W2.escArrs_ctx hr]
                exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : MaskCl Γj mk := joined_cl hj hb1 fun L hL => by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact hown r (List.mem_filter.mp hr).1
              have hos : ValCl mk (W2.tyOs T bos) := val_tyOs (val_cons.mp b2)
              split at h
              · rename_i Γa pe hfu hfa
                have ha : MaskCl Γa mk := mfinUse hfu (MaskCl.prune hΓj)
                have hpe : ∀ r ∈ pe, MaskCl r.ctx mk := mfinArrs hfa (arrsApp hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, MaskCl r.ctx mk :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, hos, arrsApp (arrsApp a0 hpe) (hfin _)⟩
                  | exact ⟨ha, hos, arrsApp (arrsApp a0 hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [W2.chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    obtain ⟨h1, -, h3⟩ := chkArgs_mcl args hw hl
      (fun a ha y hy => hv y (by simpa [W2.fv] using mem_fvs ha hy)) hm hr
    exact ⟨h1, val_nil, h3⟩
  | .match_ _ none x pats bodies, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have hgx := KW.Soundness.chk_gle x hx
    obtain ⟨x1, -, x3⟩ := chk_mcl x hw.1.1.2 hl (fun y hy => hv y (by simp [W2.fv, hy])) hm hx
    split at h
    · cases h; exact ⟨x1, val_nil, x3⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : W2.armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨x1, val_nil, x3⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hav : ArmsVis en mk (fun bs => W2.pushBinds bs ox.ctx) pats bodies :=
            armsVis_of (pushBinds_maskOf ox.ctx mk) pats bodies fun y hy =>
              (maskOf_names (KW.Soundness.Ctx.GLe.names hgx)).trans (hv y (by simp [W2.fv, hy]))
          have hj' := joinArms_cl hj (armOuts_mcl pats bodies hw.1.2 (hlG hgx hl) hav x1 hA)
          exact ⟨hj'.1, hj'.2.1, arrsApp x3 hj'.2.2⟩
    · contradiction
  | .abort _ x, Γ, mk, _, hw, hl, hv, hm, h => by
    simp only [codeS1] at hw
    simp only [W2.chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, -, x3⟩ := chk_mcl x hw hl (fun y hy => hv y (by simp [W2.fv, hy])) hm hx
      split at h
      · cases h; exact ⟨x1, val_nil, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, val_nil, arrsApp x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .borrow _ (.var x), Γ, mk, _, _, hl, hv, hm, h => by
    simp only [W2.chk] at h
    split at h
    · rename_i t os hb
      cases h
      exact ⟨hm, val_borrow hm hl hb (hv x (by simp [W2.fv, W2.placeName])), by simp⟩
    · contradiction
  | .assign _ (.deref q) e, Γ, mk, _, hw, hl, hv, hm, h => by
    -- `*b = e` (S2b): the value's context, unchanged
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i oe hoe
    have I := chk_mcl e he hl (fun y hy => hv y (by simp [W2.fv, W2.placeName, hy])) hm hoe
    split at h
    · cases h; exact ⟨I.1, val_nil, I.2.2⟩
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact ⟨I.1, val_nil, I.2.2⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨(mkillSharedIn hk I.1).1, val_nil, I.2.2⟩)
  | .read _ (.selfField f), Γ, mk, _, _, _, _, hm, h => by
    obtain ⟨_, _, _, -, -, -, harr, hos, hc⟩ := chk_selfField h
    refine ⟨?_, by rw [hos]; intro m hm; simp at hm, by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hm
    · refine MaskCl.pw (KW.Soundness.Ctx.Pw.of_map (fun y e => ?_) Γ) hm
      cases e with
      | selfS hn o => cases o <;> exact ⟨rfl, RefSubE.of_eq fun r hr => by cases hr⟩
      | _ => exact ⟨rfl, RefSubE.refl _⟩
  | .borrow _ (.selfField _), _, _, _, hw, _, _, _, _
  | .borrow _ (.deref _), _, _, _, hw, _, _, _, _
  | .borrow _ (.field ..), _, _, _, hw, _, _, _, _ | .borrowMut .., _, _, _, hw, _, _, _, _
  | .assign _ (.selfField _) _, _, _, _, hw, _, _, _, _
  | .assign _ (.field ..) _, _, _, _, hw, _, _, _, _
  | .resume .., _, _, _, hw, _, _, _, _
  | .cancel .., _, _, _, hw, _, _, _, _
  | .queue .., _, _, _, hw, _, _, _, _ | .push .., _, _, _, hw, _, _, _, _
  | .pop .., _, _, _, hw, _, _, _, _
  | .dropEmpty .., _, _, _, hw, _, _, _, _ => by simp [codeS1] at hw
  | .match_ _ (some m) x pats bodies, Γ, mk, _, hw, hl, hv, hm, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [W2.chk] at h
    split at h
    · contradiction
    rename_i n sos nu hmp
    obtain ⟨k, hk, rfl⟩ := matchPlace_var_os hmp
    have hy : maskOf Γ mk y = false := hv y (by simp [W2.fv])
    have hs : ValCl mk [.loc k, .variant k none] := fun m hm' => by
      simp at hm'; subst hm'; exact val_lvl hl hk hy
    split at h
    · contradiction
    rename_i en hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Γ en m [.loc k, .variant k none] pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hm, val_nil, by simp⟩
      | cons o os =>
        have hav : ArmsVis en mk (fun bs => W2.pushRefs m [.loc k, .variant k none] bs Γ)
            pats bodies :=
          armsVis_of (pushRefs_maskOf m _ Γ mk) pats bodies fun z hz =>
            hv z (by simp [W2.fv, hz])
        exact joinArms_cl h (armRefs_mcl pats bodies hbw hl hav hm hs hA)

theorem chkArgs_mcl : ∀ (es : List Expr) {Γ : W2.Ctx} {mk : List Bool} {done ts : List Ty}
    {r : W2.Ctx × List W2.Arr × Bool × List W2.Node},
    codesS1 es = true → mk.length = Γ.length → (∀ a ∈ es, VisM Γ mk a) → MaskCl Γ mk →
      W2.chkArgs p C Γ done ts es = some r →
      MaskCl r.1 mk ∧ ValCl mk r.2.2.2 ∧ ∀ a ∈ r.2.1, MaskCl a.ctx mk
  | [], Γ, _, _, ts, _, _, _, _, hm, h => by
    cases ts with
    | nil =>
      simp only [W2.chkArgs, Option.some.injEq] at h; subst h; exact ⟨hm, val_nil, by simp⟩
    | cons => simp [W2.chkArgs] at h
  | e :: es, Γ, mk, _, ts, _, hw, hl, hv, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    cases ts with
    | nil => simp [W2.chkArgs] at h
    | cons t ts =>
      simp only [W2.chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have hgo := KW.Soundness.chk_gle e ho
      obtain ⟨h1, h2, h3⟩ := chk_mcl e hw.1 hl (hv e List.mem_cons_self) hm ho
      have hv' : ∀ a ∈ es, VisM o.ctx mk a :=
        fun a ha => visG hgo (hv a (List.mem_cons_of_mem _ ha)) fun _ h => h
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, val_nil, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          have hg' := KW.Soundness.chkArgs_gle es hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_mcl es hw.2
            (by simp [hl, KW.Soundness.Ctx.GLe.length hgo]) (fun a ha => visPush _ _ (hv' a ha))
            (cl_cons.mpr (mcons h1 fun r' hr' _ => by cases hr'; exact h2)) hr
          split at h
          · cases h
            have hlen : Γ'.length = mk.length := by
              have e1 := KW.Soundness.Ctx.GLe.length hg'
              have e2 := KW.Soundness.Ctx.GLe.length hgo
              simp only [List.length_cons] at e1
              omega
            refine ⟨mtl (cl_cons.mp g1),
              val_append (val_cons.mp (mtop g1 rfl (by rw [hlen]; exact maskAt_cons_top false mk)))
                (val_cons.mp g2), arrsApp h3 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact mltail (cl_cons.mp (g3 x' hx'))
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_mcl es hw.2 (hlG hgo hl) hv' h1 hr
          cases h
          exact ⟨g1, g2, arrsApp h3 g3⟩

theorem armOuts_mcl : ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {mk : List Bool}
    {en : EnumDecl} {os : List W2.Out},
    codesS1 bodies = true → mk.length = Γ.length →
      ArmsVis en mk (fun bs => W2.pushBinds bs Γ) pats bodies → MaskCl Γ mk →
      W2.armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, OutCl mk x
  | [], [], Γ, _, en, os, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, mk, en, os, hw, hl, hv, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    obtain ⟨b1, b2, b3⟩ := chk_mcl body hw.1
      (by show _ = (W2.pushBinds bs Γ).length; rw [KW.Soundness.pushBinds_eq]; simp [hl])
      (hv.1 bs hbs)
      (cl_rep.mpr (pushBinds_cl bs hm)) hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨MaskCl.prune (by rw [popBinds_drop hΓ']; exact mdrop _ (cl_rep.mp b1)),
        val_tyOs (val_rep.mp b2), fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact mdrop _ (cl_rep.mp (b3 r0 hr0))
    · exact armOuts_mcl pats bodies hw.2 hl hv.2 hm hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_mcl : ∀ (pats : List Pat) (bodies : List Expr) {Γ : W2.Ctx} {mk : List Bool}
    {en : EnumDecl} {mt : Bool} {sos : List W2.Node} {os : List W2.Out},
    codesS1 bodies = true → mk.length = Γ.length →
      ArmsVis en mk (fun bs => W2.pushRefs mt sos bs Γ) pats bodies → MaskCl Γ mk →
      ValCl mk sos → W2.armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, OutCl mk x
  | [], [], Γ, _, en, _, sos, os, _, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, mk, en, mt, sos, os, hw, hl, hv, hm, hs, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    obtain ⟨b1, b2, b3⟩ := chk_mcl body hw.1
      (by show _ = (W2.pushRefs mt sos bs Γ).length; rw [KW.Soundness.pushRefs_eq]; simp [hl])
      (hv.1 bs hbs)
      (cl_rep.mpr (pushRefs_cl mt bs hs hm)) hob
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨MaskCl.prune (by rw [popRefs_drop hΓ']; exact mdrop _ (cl_rep.mp b1)),
        val_tyOs (val_rep.mp b2), fun r hr => ?_⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact mdrop _ (cl_rep.mp (b3 r0 hr0))
    · exact armRefs_mcl pats bodies hw.2 hl hv.2 hm hs hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

end MCl

theorem chk_maskCl (_hf : KW.Soundness.Frag p) : ∀ (e : Expr) {Γ : W2.Ctx} {mk : List Bool} {o : W2.Out},
    codeS1 e = true → mk.length = Γ.length → Vis Γ mk e → MaskCl Γ mk → W2.chk p C Γ e = some o →
    MaskCl o.ctx mk ∧ ValCl mk o.os ∧ ∀ r ∈ o.arr, MaskCl r.ctx mk :=
  fun e _ _ _ hw hl hv hm h => MCl.chk_mcl e hw hl (fun x hx => (hv x hx).1) hm h

theorem chkArgs_maskCl (_hf : KW.Soundness.Frag p) : ∀ (es : List Expr) {Γ : W2.Ctx} {mk : List Bool}
    {done ts : List Ty} {r : W2.Ctx × List W2.Arr × Bool × List W2.Node},
    codesS1 es = true → mk.length = Γ.length → (∀ a ∈ es, Vis Γ mk a) → MaskCl Γ mk →
    W2.chkArgs p C Γ done ts es = some r → MaskCl r.1 mk ∧ ValCl mk r.2.2.2 ∧ ∀ a ∈ r.2.1, MaskCl a.ctx mk :=
  fun es _ _ _ _ _ hw hl hv hm h =>
    MCl.chkArgs_mcl es hw hl (fun a ha x hx => (hv a ha x hx).1) hm h

/-- `armOuts` keeps the closure: each arm runs with its binders pushed unmasked. -/
theorem armOuts_maskCl (_hf : KW.Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr)
    {Γ : W2.Ctx} {mk : List Bool} {en : EnumDecl} {os : List W2.Out},
    codesS1 bodies = true → mk.length = Γ.length →
    (∀ pat ∈ pats, ∀ body ∈ bodies, ∀ bs, W2.armBinds en pat = some bs →
      Vis (W2.pushBinds bs Γ) (List.replicate bs.length false ++ mk) body) →
    MaskCl Γ mk → W2.armOuts p C Γ en pats bodies = some os →
    ∀ x ∈ os, MaskCl x.ctx mk ∧ ValCl mk x.os ∧ ∀ r ∈ x.arr, MaskCl r.ctx mk :=
  fun pats bodies _ _ _ _ hw hl hv hm h =>
    MCl.armOuts_mcl pats bodies hw hl
      (MCl.armsVis_all pats bodies fun pat hp body hb bs hbs x hx => (hv pat hp body hb bs hbs x hx).1)
      hm h

/-- `armRefs` keeps the closure: each arm runs with its binders pushed unmasked, borrowing the
scrutinee's unmasked origins `sos`. -/
theorem armRefs_maskCl (_hf : KW.Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr)
    {Γ : W2.Ctx} {mk : List Bool} {en : EnumDecl} {sos : List W2.Node} {os : List W2.Out},
    codesS1 bodies = true → mk.length = Γ.length →
    (∀ pat ∈ pats, ∀ body ∈ bodies, ∀ bs, W2.armBinds en pat = some bs →
      Vis (W2.pushRefs false sos bs Γ) (List.replicate bs.length false ++ mk) body) →
    MaskCl Γ mk → ValCl mk sos → W2.armRefs p C Γ en false sos pats bodies = some os →
    ∀ x ∈ os, MaskCl x.ctx mk ∧ ValCl mk x.os ∧ ∀ r ∈ x.arr, MaskCl r.ctx mk :=
  fun pats bodies _ _ _ _ _ hw hl hv hm hs h =>
    MCl.armRefs_mcl pats bodies hw hl
      (MCl.armsVis_all pats bodies fun pat hp body hb bs hbs x hx => (hv pat hp body hb bs hbs x hx).1)
      hm hs h

/-- `W2.guardSelfOk` holds where the guard's names `H` name no `self` whose fields the context
owns (slice B). -/
theorem guardSelfOk_of {Γ : W2.Ctx} {H : List String}
    (hs : ∀ y hn fs, (y, W2.Entry.selfS hn (some fs)) ∈ Γ → H.contains y = false) :
    W2.guardSelfOk Γ H = true := by
  unfold W2.guardSelfOk
  rw [List.all_eq_true]
  intro ye hye
  obtain ⟨y, e⟩ := ye
  cases e with
  | selfS hn o =>
    cases o with
    | none => rfl
    | some fs => simpa using hs y hn fs hye
  | _ => rfl

end KW.Refine
