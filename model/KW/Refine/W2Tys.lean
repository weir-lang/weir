/-
The types `check₂` gives a value and an `abort(v)` operand are W₄ result types (`retW4`: a local's
type, a borrow, or `!`) and a borrow value borrows nothing (`chk_tys`), when the context's locals
have W₂ types or are borrows, the names the expression uses finding no borrow but one that borrows
nothing alive (`NoRefs`, decisions 1161, 2480), and the certificate's `with` types are result
types: a call or perform returns what its operands reach, and a call's result borrows no
capability (`callBorrows = []`); a borrow operand's pending entry only dies while the later operands
run (`chkArgs_shrinks`).
-/
module

public import KW.Soundness.Static
public import KW.Refine.FragFacts
public import KW.Refine.Shrinks

@[expose] public section

namespace KW.Refine
open KW.W2

/-- A context entry's type, if it has one, is a W₂ local type, unless the entry is a borrow (one the
code does not name, `NoRefs`). -/
def entTyOk : Entry → Bool
  | .loc t _ | .held t => tyW2 t
  | _ => true

/-- Every local of the context has a W₂ type or is a borrow. -/
def ctxTyOk (Γ : Ctx) : Bool := Γ.all fun e => entTyOk e.2

/-- Every `with` type of the certificate is a result type (a borrow included, decision 2480). -/
def CertTys (C : Cert) : Prop := ∀ ce ∈ C.handlers, W4.retW4 ce.wty = true

theorem ctxTyOk_cons {x : String} {e : Entry} {Γ : Ctx} :
    ctxTyOk ((x, e) :: Γ) = (entTyOk e && ctxTyOk Γ) := by
  simp [ctxTyOk]

theorem ctxTyOk_find_loc : ∀ {Γ : Ctx} {x : String} {t : Ty} {o : Bool}, ctxTyOk Γ = true →
    Γ.find x = some (.loc t o) → tyW2 t = true
  | [], _, _, _, _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, x, t, o, hok, h => by
    rw [ctxTyOk_cons, Bool.and_eq_true] at hok
    simp only [Ctx.find] at h
    split at h
    · cases h; exact hok.1
    · exact ctxTyOk_find_loc hok.2 h

theorem ctxTyOk_find_held : ∀ {Γ : Ctx} {x : String} {t : Ty}, ctxTyOk Γ = true →
    Γ.find x = some (.held t) → tyW2 t = true
  | [], _, _, _, h => by simp [Ctx.find] at h
  | (y, e) :: Γ, x, t, hok, h => by
    rw [ctxTyOk_cons, Bool.and_eq_true] at hok
    simp only [Ctx.find] at h
    split at h
    · cases h; exact hok.1
    · exact ctxTyOk_find_held hok.2 h

theorem ctxTyOk_gle : ∀ {Δ Γ : Ctx}, Soundness.Ctx.GLe p Δ Γ → ctxTyOk Γ = true → ctxTyOk Δ = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id
  | (x, a) :: Δ, (y, b) :: Γ, ⟨_, hab, hr⟩, hok => by
    rw [ctxTyOk_cons, Bool.and_eq_true] at hok ⊢
    refine ⟨?_, ctxTyOk_gle hr hok.2⟩
    have h1 := hok.1
    cases a <;> cases b <;> simp only [Soundness.Entry.GLe] at hab <;>
      first | rfl | (simp [entTyOk] at h1; done) |
        (simp only [entTyOk] at h1 ⊢; first | (rw [hab.1]; exact h1) | (rw [hab]; exact h1))

theorem seq_ref_find_gle : ∀ {Δ Γ : W2.Ctx} {x : String} {r : W2.RefE}, Soundness.Ctx.GLe p Δ Γ →
    W2.Ctx.find Δ x = some (.ref r) → ∃ r', W2.Ctx.find Γ x = some (.ref r')
  | [], [], _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, r, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h
      cases b with
      | ref r' => exact ⟨r', by simp_all⟩
      | _ => simp only [Soundness.Entry.GLe] at hab
    · obtain ⟨r', h'⟩ := seq_ref_find_gle hr h
      exact ⟨r', by simp_all⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

theorem find_gle_ent : ∀ {Δ Γ : W2.Ctx} {x : String} {e : Entry}, Soundness.Ctx.GLe p Δ Γ →
    Δ.find x = some e → ∃ e', Γ.find x = some e' ∧ Soundness.Entry.GLe p e e'
  | [], [], _, _, _, h => by simp [W2.Ctx.find] at h
  | (y, a) :: Δ, (z, b) :: Γ, x, e, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [W2.Ctx.find] at h ⊢
    split at h
    · cases h; exact ⟨b, by simp_all, hab⟩
    · obtain ⟨e', h1, h2⟩ := find_gle_ent hr h
      exact ⟨e', by simp_all, h2⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- The entry of a name `xs` keeps: a W₂ local, a borrow that borrows nothing alive, or no
local. -/
def EntOK (e : Entry) : Prop := entTyOk e = true ∧ ∀ r, e = .ref r → RefNone r

/-- Every name of `xs` finds an `EntOK` entry of `Γ` (decisions 1162, 2480): the names a `raise`
clause's body uses, which find no borrow (decision 1722). -/
def NoRefs (Γ : Ctx) (xs : List String) : Prop :=
  ∀ x ∈ xs, ∀ e, Γ.find x = some e → EntOK e

theorem NoRefs.sub {Γ : Ctx} {xs ys : List String} (h : NoRefs Γ xs) (hs : ∀ x ∈ ys, x ∈ xs) :
    NoRefs Γ ys := fun x hx => h x (hs x hx)

theorem NoRefs.left {Γ : Ctx} {xs ys : List String} (h : NoRefs Γ (xs ++ ys)) : NoRefs Γ xs :=
  h.sub fun _ hx => List.mem_append_left _ hx

theorem NoRefs.right {Γ : Ctx} {xs ys : List String} (h : NoRefs Γ (xs ++ ys)) : NoRefs Γ ys :=
  h.sub fun _ hx => List.mem_append_right _ hx

/-- An entry later than an `EntOK` one in `chk`'s abort order (`GLe`, same kind and type) that
borrows nothing it did not but what is dead (`Shrinks`). -/
theorem EntOK.later {e e' : Entry} (hge : Soundness.Entry.GLe p e e') (hs : Shrinks e' e)
    (h : EntOK e') : EntOK e := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun r he => ?_⟩
  · cases e <;> cases e' <;> simp_all [Soundness.Entry.GLe, entTyOk]
  · subst he
    cases e' with
    | ref r' =>
      obtain ⟨hty, -, -⟩ := hge
      obtain ⟨h3, h4⟩ := h2 r' rfl
      refine ⟨by rw [hty]; exact h3, fun n hn => ?_⟩
      rcases hs r rfl n hn with hst | ⟨r0, h0, hn0⟩
      · exact hst
      · cases h0; exact h4 n hn0
    | _ => simp [Soundness.Entry.GLe] at hge

theorem find_pw {R : Entry → Entry → Prop} : ∀ {Γ Δ : Ctx} {x : String} {b : Entry},
    Soundness.Ctx.Pw R Γ Δ → Δ.find x = some b → ∃ a, Γ.find x = some a ∧ R a b
  | [], [], _, _, _, h => by simp [Ctx.find] at h
  | (y, a) :: Γ, (z, b) :: Δ, x, e, ⟨hyz, hab, hr⟩, h => by
    subst hyz
    simp only [Ctx.find] at h ⊢
    split at h
    · cases h; exact ⟨a, by simp_all, hab⟩
    · obtain ⟨a', h1, h2⟩ := find_pw hr h
      exact ⟨a', by simp_all, h2⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => absurd h id

/-- What `chk` leaves of a context (`chk_gle'`, `chk_shrinks`) keeps `NoRefs`. -/
theorem NoRefs.later {Δ Γ : Ctx} {xs : List String} (hg : Soundness.Ctx.GLe p Δ Γ)
    (hs : CtxShr Γ Δ) (h : NoRefs Γ xs) : NoRefs Δ xs := by
  intro x hx e hf
  obtain ⟨e', hf', hge⟩ := find_gle_ent hg hf
  obtain ⟨e'', hf'', hs'⟩ := find_pw hs hf
  rw [hf'] at hf''
  cases hf''
  exact (h x hx e' hf').later hge hs'

theorem NoRefs.cons {Γ : Ctx} {xs : List String} {y : String} {e : Entry} (he : EntOK e)
    (h : NoRefs Γ (xs.filter (· != y))) : NoRefs ((y, e) :: Γ) xs := by
  intro x hx e' hf
  simp only [Ctx.find] at hf
  split at hf
  · cases hf; exact he
  · rename_i hne
    refine h x (List.mem_filter.mpr ⟨hx, ?_⟩) e' hf
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    simp at hne

/-- A name of a context with some locals held finds what it found, or that held. -/
theorem find_hold_of (H : List String) (Γ : Ctx) (x : String) (e : Entry)
    (hf : (Γ.hold H).find x = some e) : ∃ e', Γ.find x = some e' ∧ (e = e' ∨ e = e'.hold) := by
  induction Γ with
  | nil => simp [Ctx.hold, Ctx.find] at hf
  | cons ye Γ ih =>
    obtain ⟨y, e'⟩ := ye
    simp only [Ctx.hold, List.map_cons, Ctx.find] at hf ih ⊢
    by_cases hy : (y == x) = true
    · simp only [hy, ite_true, Option.some.injEq] at hf ⊢
      refine ⟨e', rfl, ?_⟩
      by_cases hc : H.contains y = true
      · simp only [hc, ite_true] at hf; exact .inr hf.symm
      · simp only [hc, Bool.false_eq_true, ite_false] at hf; exact .inl hf.symm
    · simp only [hy, Bool.false_eq_true, ite_false] at hf ⊢
      exact ih hf

theorem NoRefs.hold {Γ : Ctx} {xs : List String} (H : List String) (h : NoRefs Γ xs) :
    NoRefs (Γ.hold H) xs := by
  intro x hx e hf
  obtain ⟨e', hf', he⟩ := find_hold_of H Γ x e hf
  obtain ⟨h1, h2⟩ := h x hx e' hf'
  rcases he with rfl | rfl
  · exact ⟨h1, h2⟩
  · cases e' with
    | loc t o => cases o <;> exact ⟨by simpa [Entry.hold, entTyOk] using h1, fun r hr => by
        simp [Entry.hold] at hr⟩
    | ref r' => exact ⟨h1, h2⟩
    | held t => exact ⟨by simpa [Entry.hold, entTyOk] using h1, fun r hr => by simp [Entry.hold] at hr⟩
    | _ => exact ⟨by simp [Entry.hold, entTyOk], fun r hr => by simp [Entry.hold] at hr⟩

/-- Binders pushed on top: a name none of them binds finds what it found below. -/
theorem NoRefs.pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx} {xs : List String},
    (∀ b ∈ bs, tyW2 b.2 = true) →
    NoRefs Γ (xs.filter fun y => !(bs.map (·.1)).contains y) → NoRefs (W2.pushBinds bs Γ) xs
  | [], Γ, xs, _, h => h.sub fun x hx => List.mem_filter.mpr ⟨hx, by simp⟩
  | b :: bs, Γ, xs, hb, h => by
    show NoRefs (W2.pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ)) xs
    refine NoRefs.pushBinds bs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (NoRefs.cons ⟨by simpa [entTyOk] using hb b List.mem_cons_self, fun _ h => by cases h⟩
        (h.sub fun x hx => ?_))
    simp only [List.mem_filter] at hx ⊢
    refine ⟨hx.1.1, ?_⟩
    have h1 := hx.1.2
    have h2 := hx.2
    simp only [bne_iff_ne, ne_eq] at h2
    simp only [List.map_cons, List.contains_cons, Bool.not_or, Bool.and_eq_true]
    exact ⟨by simp [h2], h1⟩

/-- A context of W₂ locals and no borrow its names find. -/
theorem NoRefs.of_ctx {Γ : Ctx} {xs : List String} (hok : ctxTyOk Γ = true)
    (hr : ∀ x ∈ xs, ∀ r, Γ.find x ≠ some (.ref r)) : NoRefs Γ xs := by
  intro x hx e hf
  refine ⟨?_, fun r he => absurd (he ▸ hf) (hr x hx r)⟩
  cases e with
  | loc t o => exact ctxTyOk_find_loc hok hf
  | held t => exact ctxTyOk_find_held hok hf
  | _ => rfl

theorem ctxTyOk_map {f : Entry → Entry} (hf : ∀ e, entTyOk e = true → entTyOk (f e) = true)
    (H : List String) : ∀ {Γ : Ctx}, ctxTyOk Γ = true →
      ctxTyOk (Γ.map fun (y, e) => (y, if H.contains y then f e else e)) = true
  | [], _ => rfl
  | (y, e) :: Γ, hok => by
    rw [ctxTyOk_cons, Bool.and_eq_true] at hok
    simp only [List.map_cons, ctxTyOk_cons, Bool.and_eq_true]
    refine ⟨?_, ctxTyOk_map hf H hok.2⟩
    split
    · exact hf e hok.1
    · exact hok.1

theorem ctxTyOk_hold (H : List String) {Γ : Ctx} (h : ctxTyOk Γ = true) : ctxTyOk (Γ.hold H) = true :=
  ctxTyOk_map (fun e he => by
    cases e with
    | loc t o => cases o <;> simpa [Entry.hold, entTyOk] using he
    | held t => simpa [Entry.hold, entTyOk] using he
    | _ => simp [Entry.hold, entTyOk]) H h

theorem retW2_of_tyW2 {t : Ty} (h : tyW2 t = true) : retW2 t = true := by
  simp [retW2, h]

/-- The values of a list of abort points are result types (borrows included, decision 2480). -/
abbrev ArrTys (A : List Arr) : Prop := ∀ r ∈ A, W4.retW4 r.val = true

theorem ArrTys.append {A B : List Arr} (ha : ArrTys A) (hb : ArrTys B) : ArrTys (A ++ B) :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem ArrTys.nil : ArrTys [] := fun _ h => nomatch h

theorem retW4_of_tyW2 {t : Ty} (h : tyW2 t = true) : W4.retW4 t = true := by
  simp [W4.retW4, W4.tyW4_of_tyW2 h]

theorem retW4_never : W4.retW4 .never = true := rfl

theorem tyW4_of_ret {t : Ty} (h : W4.retW4 t = true) (hn : t ≠ .never) : W4.tyW4 t = true :=
  tyW4_of_retW4 h hn

theorem tys_opTy (k : Kind) {od : OpDecl} (h : W4.retW4 od.ret = true) :
    W4.retW4 (opTy k od) = true := by
  cases k <;> first | exact h | rfl

theorem tys_binTy (op : BinOp) : W4.retW4 (binTy op) = true := by
  cases op <;> rfl

theorem tyOs_tyOs (t : Ty) (os : List Node) : tyOs t (tyOs t os) = tyOs t os := by
  unfold tyOs; split <;> simp_all

theorem tyOs_append {t : Ty} {a b : List Node} (ha : tyOs t a = []) (hb : tyOs t b = []) :
    tyOs t (a ++ b) = [] := by
  unfold tyOs at *; split <;> simp_all

theorem reachF_nil (Γ : Ctx) : ∀ k : Nat, Γ.reachF k [] = []
  | 0 => rfl
  | _ + 1 => by simp [Ctx.reachF]

theorem reach_nil (Γ : Ctx) : Γ.reach [] = [] := reachF_nil Γ _

/-- Origins alive in a context and all dead are none. -/
theorem alive_stale {p : Program} {Γ : Ctx} {os : List Node} (h : Γ.alive p os = true)
    (hs : ∀ n ∈ os, n = .stale) : os = [] := by
  cases os with
  | nil => rfl
  | cons n os =>
    exfalso
    have hn := hs n List.mem_cons_self
    subst hn
    have hmem : Node.stale ∈ Γ.reach (.stale :: os) := by
      unfold Ctx.reach
      cases Γ.length with
      | zero => exact List.mem_cons_self
      | succ k => simp [Ctx.reachF]
    unfold Ctx.alive at h
    have := List.all_eq_true.mp h _ hmem
    simp [Ctx.nodeOk] at this

/-- A read `*…*x` through a borrow local that borrows nothing alive (`NoRefs`): what it finds is of
a W₄ type and borrows nothing. -/
theorem derefPlace_noRefs {p : Program} {Γ : Ctx} :
    ∀ (q : Place) {t : Ty} {os : List Node}, NoRefs Γ [placeName q] →
      derefPlace p Γ q = some (t, os) → W4.tyW4 t = true ∧ os = []
  | .var x, t, os, hn, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · rename_i ha
        cases h
        obtain ⟨hty, hst⟩ := (hn x (by simp [placeName]) _ hf).2 r rfl
        exact ⟨hty, alive_stale ha hst⟩
      · contradiction
    · contradiction
  | .deref q, t, os, hn, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i u os' hd
      cases h
      obtain ⟨hty, rfl⟩ := derefPlace_noRefs q hn hd
      exact ⟨by simpa [W4.tyW4] using hty, reach_nil Γ⟩
    · contradiction
  | .selfField _, _, _, _, h | .field .., _, _, _, h => by simp [derefPlace] at h

/-- What a value of a W₄ result type that borrows nothing leaves: its outcome's type, origins and
abort points' values. -/
def TyOut (o : Out) : Prop := W4.retW4 o.ty = true ∧ tyOs o.ty o.os = [] ∧ ArrTys o.arr

theorem tyW2_of_ret : ∀ {t : Ty}, retW2 t = true → t ≠ .never → tyW2 t = true
  | .never, _, h => absurd rfl h
  | .unit, _, _ | .int, _, _ | .bool, _, _ | .str, _, _ | .struct _, _, _ | .enum _, _, _ => rfl
  | .ref _, h, _ | .cont .., h, _ | .queue .., h, _ => by
    simp only [retW2, tyW2, Bool.or_false] at h; cases h

theorem tyW2_of_payload {t : Ty} (h : payloadW2 t = true) : tyW2 t = true := by
  cases t <;> simp_all [payloadW2, tyW2]

theorem joinOut_tys {p : Program} {o o' j : Out} (h : W2.joinOut p o o' = some j)
    (ho : TyOut o) (ho' : TyOut o') : TyOut j := by
  have hA : ArrTys (o.arr ++ o'.arr) := ArrTys.append ho.2.2 ho'.2.2
  unfold W2.joinOut at h
  dsimp only at h
  split at h
  · cases h; exact ⟨ho'.1, ho'.2.1, hA⟩
  split at h
  · cases h; exact ⟨ho.1, ho.2.1, hA⟩
  split at h
  · contradiction
  · rename_i heq
    cases hj : W2.Ctx.join p o.ctx o'.ctx with
    | none => simp [hj] at h
    | some c =>
      simp [hj] at h; subst h
      have hty : o.ty = o'.ty := Classical.byContradiction heq
      exact ⟨ho.1, tyOs_append ho.2.1 (hty ▸ ho'.2.1), hA⟩

theorem joinArms_tys {p : Program} : ∀ (os : List Out) {o j : Out}, TyOut o →
    (∀ x ∈ os, TyOut x) → W2.joinArms p o os = some j → TyOut j
  | [], _, _, ho, _, h => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho
  | o' :: os, o, j, ho, hos, h => by
    simp only [W2.joinArms] at h
    obtain ⟨j1, hm, h⟩ := Option.bind_eq_some_iff.mp h
    have hj1 := joinOut_tys hm ho (hos o' (by simp))
    exact joinArms_tys os hj1 (fun x hx => hos x (by simp [hx])) h

theorem armBinds_tyW2 {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)}
    (hpay : ∀ v ∈ en.variants, ∀ t ∈ v.payload, payloadW2 t = true)
    (h : W2.armBinds en pat = some bs) : ∀ b ∈ bs, tyW2 b.2 = true := by
  unfold W2.armBinds at h
  dsimp only at h
  split at h
  · contradiction
  rename_i vd hvd
  split at h
  · contradiction
  cases h
  intro b hb
  obtain ⟨⟨⟨n, _⟩, t⟩, hx, hb'⟩ := List.mem_filterMap.mp hb
  split at hb'
  · contradiction
  · cases hb'
    have ht := (List.of_mem_zip hx).2
    exact tyW2_of_payload (hpay vd (List.mem_of_find?_eq_some hvd) t ht)

theorem ctxTyOk_pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx}, ctxTyOk Γ = true →
    (∀ b ∈ bs, tyW2 b.2 = true) → ctxTyOk (W2.pushBinds bs Γ) = true
  | [], _, h, _ => h
  | b :: bs, Γ, h, hb => by
    have h' : ctxTyOk ((b.1, Entry.loc b.2 true) :: Γ) = true := by
      rw [ctxTyOk_cons]; simp [entTyOk, hb b (by simp), h]
    exact ctxTyOk_pushBinds bs h' fun x hx => hb x (by simp [hx])

theorem tys_variantDecl_mem : ∀ (l : List EnumDecl) {v : String} {en : EnumDecl} {vd : VariantDecl},
    l.findSome? (fun e => (e.variants.find? (·.name == v)).map (e, ·)) = some (en, vd) →
    en ∈ l ∧ vd ∈ en.variants
  | [], _, _, _, h => by simp at h
  | e :: l, v, en, vd, h => by
    simp only [List.findSome?_cons] at h
    cases he : e.variants.find? (·.name == v) with
    | some w =>
      rw [he] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self .., List.mem_of_find?_eq_some he⟩
    | none =>
      rw [he] at h
      simp only [Option.map_none] at h
      obtain ⟨h1, h2⟩ := tys_variantDecl_mem l h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem tys_finArrs {p : Program} {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' → ArrTys rs → ArrTys rs'
  | [], rs', hf, _ => by simp only [finArrs, Option.some.injEq] at hf; subst hf; exact ArrTys.nil
  | r :: rs, rs', hf, ha => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs0 _ hrs
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha r (List.mem_cons_self ..)
      · exact tys_finArrs hrs (fun y hy => ha y (List.mem_cons_of_mem _ hy)) x hx
    · cases hf

theorem zip_filter_mem (b : String × Nat) : ∀ (bl : List (String × Nat)) (ts : List Ty),
    bl.length = ts.length → b ∈ bl → b.1 ≠ "_" →
    b.1 ∈ ((bl.zip ts).filterMap fun ((x, _), t) => if x = "_" then none else some (x, t)).map (·.1)
  | [], _, _, hb, _ => nomatch hb
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: bl, t :: ts, hl, hb, hn => by
    simp only [List.zip_cons_cons, List.filterMap_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [hn]
    · have ih := zip_filter_mem b bl ts (by simpa using hl) hb' hn
      split
      · exact ih
      · exact List.mem_cons_of_mem _ ih

theorem armBinds_mem {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)}
    (h : armBinds en pat = some bs) (b : String × Nat) (hb : b ∈ pat.binders) (hn : b.1 ≠ "_") :
    b.1 ∈ bs.map (·.1) := by
  unfold armBinds at h
  cases hv : en.variants.find? (·.name == pat.variant) with
  | none => rw [hv] at h; cases h
  | some vd =>
    rw [hv] at h
    simp only at h
    split at h
    · cases h
    · rename_i hg
      have hlen : pat.binders.length = vd.payload.length :=
        Decidable.byContradiction fun hne => hg (by simp [hne])
      have h' := Option.some.inj h
      subst h'
      exact zip_filter_mem b pat.binders vd.payload hlen hb hn

/-- The arm binders `armBinds` pushes are the pattern's but `_`: a name none of them binds is one
`armsFv` keeps. -/
theorem armBinds_filter {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)}
    (h : armBinds en pat = some bs) (l : List String) :
    ∀ x ∈ l.filter (fun y => !(bs.map (·.1)).contains y),
      x ∈ l.filter (fun y => y == "_" || !pat.binders.any (·.1 == y)) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
  refine List.mem_filter.mpr ⟨hx1, ?_⟩
  have hnb : x ∉ bs.map (·.1) := by simpa using hx2
  by_cases hu : x = "_"
  · simp [hu]
  · have : pat.binders.any (·.1 == x) = false := List.any_eq_false.mpr fun b hb hbx => by
      have hb1 : b.1 = x := by simpa using hbx
      exact hnb (by rw [← hb1]; exact armBinds_mem h b hb (by rw [hb1]; exact hu))
    simp [this]

/-- A capability instance appears only in a program with handler state (decision 2483): only
`withEntry`, `capsCtxW` and `finCtxW` make one, each under `stateful`. -/
def InstIn (p : Program) (Γ : Ctx) : Prop := ∀ e ∈ Γ, ∀ i, e.2 = .inst i → stateful p = true

/-- An instance a name finds is one of a program with handler state (decision 2483). -/
theorem InstIn.find {Γ : Ctx} (h : InstIn p Γ) : ∀ {x : String} {i : InstE},
    Γ.find x = some (.inst i) → stateful p = true := by
  induction Γ with
  | nil => intro x i hf; simp [Ctx.find] at hf
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    intro x i hf
    simp only [Ctx.find] at hf
    split at hf
    · cases hf; exact h _ List.mem_cons_self i rfl
    · exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) hf

/-- `InstIn` of fewer entries (decision 2483). -/
theorem InstIn.sub {Γ Δ : Ctx} (h : InstIn p Γ) (hs : ∀ x ∈ Δ, x ∈ Γ) : InstIn p Δ :=
  fun e he => h e (hs e he)

/-- `InstIn` of a context with an entry pushed (decision 2483). -/
theorem InstIn.cons {Γ : Ctx} {y : String} {e : Entry} (he : ∀ i, e = .inst i → stateful p = true)
    (h : InstIn p Γ) : InstIn p ((y, e) :: Γ) := by
  intro e' he' i hi
  rcases List.mem_cons.mp he' with rfl | he'
  · exact he i hi
  · exact h e' he' i hi

/-- `InstIn` of the context's tail (decision 2483). -/
theorem InstIn.tail {Γ : Ctx} (h : InstIn p Γ) : InstIn p Γ.tail :=
  h.sub fun _ hx => List.mem_of_mem_tail hx

/-- `InstIn` of an entry that is no instance (decision 2483). -/
theorem InstIn.cons_old {Γ : Ctx} {y : String} {e : Entry} (he : e.old = true) (h : InstIn p Γ) :
    InstIn p ((y, e) :: Γ) :=
  h.cons fun i hi => by subst hi; simp [Entry.old] at he

/-- What `chk` leaves of a context keeps `InstIn` (`GLe` keeps every instance, decision 2483). -/
theorem InstIn.later : ∀ {Δ Γ : Ctx}, Soundness.Ctx.GLe p Δ Γ → InstIn p Γ → InstIn p Δ
  | [], [], _, _ => fun _ h => nomatch h
  | (y, a) :: Δ, (z, b) :: Γ, ⟨_, hab, hr⟩, h => by
    refine InstIn.cons (fun i hi => ?_) (InstIn.later hr (h.sub fun _ hx => List.mem_cons_of_mem _ hx))
    subst hi
    cases b <;> simp only [Soundness.Entry.GLe] at hab
    exact h _ List.mem_cons_self _ rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

/-- The hold keeps `InstIn` (decision 2483). -/
theorem InstIn.hold (H : List String) {Γ : Ctx} (h : InstIn p Γ) : InstIn p (Γ.hold H) := by
  intro e he i hi
  obtain ⟨⟨y, e0⟩, he0, rfl⟩ := List.mem_map.mp he
  refine h _ he0 i ?_
  dsimp only at hi ⊢
  split at hi
  · cases e0 with
    | loc t o => cases o <;> simp [Entry.hold] at hi
    | inst _ => simpa [Entry.hold] using hi
    | _ => simp [Entry.hold] at hi
  · exact hi

/-- Ending scopes keeps `InstIn` (decision 2483). -/
theorem InstIn.prune {Γ : Ctx} (h : InstIn p Γ) : InstIn p Γ.prune := by
  intro e he i hi
  unfold Ctx.prune at he
  obtain ⟨⟨y, e0⟩, he0, rfl⟩ := List.mem_map.mp he
  refine h _ he0 i ?_
  cases e0 with
  | ref r => dsimp only at hi; split at hi <;> cases hi
  | _ => exact hi

/-- Giving a guard's locals back keeps `InstIn` (decision 2483). -/
theorem InstIn.restore : ∀ {A : Ctx}, InstIn p A → ∀ Γ : Ctx, InstIn p (Ctx.restore A Γ)
  | [], _, Γ => by cases Γ <;> exact fun _ h => nomatch h
  | (y, a) :: A, h, [] => by simpa [Ctx.restore] using h
  | (y, a) :: A, h, (_, b) :: Γ => by
    simp only [Ctx.restore]
    refine InstIn.cons (fun i hi => ?_)
      (InstIn.restore (h.sub fun _ hx => List.mem_cons_of_mem _ hx) Γ)
    unfold Entry.restore at hi
    split at hi
    · cases hi
    · exact h _ List.mem_cons_self i hi

/-- Binding a pattern's locals keeps `InstIn` (decision 2483). -/
theorem InstIn.pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx}, InstIn p Γ →
    InstIn p (W2.pushBinds bs Γ)
  | [], _, h => h
  | b :: bs, Γ, h => by
    show InstIn p (W2.pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ))
    exact InstIn.pushBinds bs (h.cons_old rfl)

/-- With handler state every context has `InstIn` (decision 2483). -/
theorem InstIn.of_stateful {Γ : Ctx} (hs : stateful p = true) : InstIn p Γ := fun _ _ _ _ => hs

/-- The entry a `with` binds: the handler's signature, or in a program with handler state an
instance (decision 2483). -/
theorem withEntry_cases {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hwe : withEntry p ce h caps Γ = some we) :
    we = .cap (handlerSig p h) ∨ (stateful p = true ∧ ∃ i, we = .inst i) := by
  unfold withEntry at hwe
  split at hwe
  · cases hwe; exact .inl rfl
  · rename_i hs
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hs
    dsimp only at hwe
    split at hwe
    · cases hwe
    · cases hwe; exact .inr ⟨hs, _, rfl⟩

/-- The entry a `with` binds is an instance only where there is handler state (decision 2483). -/
theorem withEntry_inst {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hwe : withEntry p ce h caps Γ = some we) : ∀ i, we = .inst i → stateful p = true := by
  intro i hi
  rcases withEntry_cases hwe with rfl | ⟨hs, -⟩
  · cases hi
  · exact hs

section
variable {p : Program} {C : Cert} (hw : DeclW3 p) (hC : CertTys C) (hfR : FragW4R p)
  (hB : C.borrows = [])
include hw

theorem tys_findFn {f : String} {fd : FnDecl} (h : findFn p f = some fd) : W4.retW4 fd.ret = true :=
  (hw.fnSig fd (List.mem_of_find?_eq_some h)).2

theorem tys_findOp {e op : String} {od : OpDecl} (h : findOp p e op = some od) :
    W4.retW4 od.ret = true := by
  simp only [findOp, Option.bind_eq_some_iff] at h
  obtain ⟨ed, hed, hod⟩ := h
  exact (hw.opSig ed (List.mem_of_find?_eq_some hed) od (List.mem_of_find?_eq_some hod)).2

include hC hfR hB

omit hw hfR hB in
set_option maxHeartbeats 4000000 in
/-- Slice B stub: `chk_tys` of a `with` with arguments (the handler's fields), given the statement
for its body and for its arguments (`chkArgs_tys`). -/
theorem chk_tys_with_cons {l : Nat} {c hn : String} {caps : List String} {a : Expr}
    {as : List Expr} {body : Expr} {Γ : Ctx} {o : Out}
    (ihb : ∀ {Γ : Ctx} {o : Out}, codeS1 body = true → bfree body = true → asgs body = [] →
      InstIn p Γ → NoRefs Γ (fv body) → chk p C Γ body = some o → TyOut o)
    (iha : ∀ {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      codesS1 (a :: as) = true → bfreeL (a :: as) = true → asgsL (a :: as) = [] → InstIn p Γ →
      NoRefs Γ (fvs (a :: as)) → chkArgs p C Γ done ts (a :: as) = some r →
        ArrTys r.2.1 ∧ (r.2.2.1 = false → r.2.2.2 = []))
    (hw2 : codeS1 (.with_ l c hn caps (a :: as) body) = true)
    (hbf : bfree (.with_ l c hn caps (a :: as) body) = true)
    (hA : asgs (.with_ l c hn caps (a :: as) body) = []) (hI : InstIn p Γ)
    (hfv : NoRefs Γ (fv (.with_ l c hn caps (a :: as) body)))
    (h : chk p C Γ (.with_ l c hn caps (a :: as) body) = some o) : TyOut o := by
  obtain ⟨has, hasA, -, hwb, -⟩ := codeS1_with.mp hw2
  simp only [bfree, Bool.and_eq_true] at hbf
  simp only [asgs, List.append_eq_nil_iff] at hA
  simp only [fv] at hfv
  simp only [chk] at h
  split at h
  · rename_i hd sigs hhd _
    split at h
    · contradiction
    · rename_i ce hce
      split at h
      · split at h
        · contradiction
        rename_i Γ0 aarr adead aos hargs
        have ta := iha has hbf.1 hA.1 hI hfv.left hargs
        have g0 := Soundness.chkArgs_gle (p := p) (C := C) _ hargs
        have s0 := (chkArgs_shrinks (p := p) (C := C) _ has hA.1 hargs).1
        have hI0 : InstIn p Γ0 := hI.later g0
        have hfv0 := hfv.right.later g0 s0
        split at h
        · cases h; exact ⟨rfl, rfl, ta.1⟩
        split at h
        · contradiction
        rename_i we hwe
        have hwI := withEntry_inst hwe
        have hwE : EntOK we := by
          rcases withEntry_cases hwe with rfl | ⟨-, i, rfl⟩ <;> exact ⟨rfl, fun _ h => by cases h⟩
        split at h
        · rename_i hb
          have t1 := ihb hwb hbf.2 hA.2 (hI0.cons hwI) (NoRefs.cons hwE hfv0) hb
          have hwty : W4.retW4 ce.wty = true :=
            hC ce (List.mem_of_find?_eq_some hce)
          have hpass : ∀ arr : List Arr, ArrTys arr →
              ArrTys ((arr.filter (·.cap != c)).map Arr.tail) := fun arr ha r hr => by
            obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
            exact ha r' (List.mem_filter.mp hr').1
          have hfin : ∀ (E : Nat → List String) (L : Ctx), ArrTys (escArrs E caps L) :=
            fun _ _ r hr => by rw [escArrs_val hr]; rfl
          have hesc : ∀ (A : List Arr), ArrTys (withEscs hd ce caps c A) := fun A r hr => by
            obtain ⟨_, -, -, hr⟩ := withEscs_mem hr
            rw [escArrs_val hr]; rfl
          have hpe : ∀ (A : List Arr) (pe : List Arr), ArrTys A →
              finArrs p hd caps ((A.filter (·.cap != c)).map Arr.tail ++
                withEscs hd ce caps c A) = some pe → ArrTys pe :=
            fun A pe hA hf => tys_finArrs hf ((hpass A hA).append (hesc A))
          repeat' (split at h)
          all_goals first
            | contradiction
            | (cases h
               refine ⟨?_, ?_, ?_⟩
               · dsimp only; first | rfl | exact hwty | exact t1.1 |
                   (split <;> (try split) <;> first | rfl | exact hwty | exact t1.1)
               · dsimp only; rw [t1.2.1]; exact tyOs_nil _
               · first
                 | exact (ta.1.append (hpe _ _ t1.2.2 (by assumption))).append (hfin _ _)
                 | exact (ta.1.append (hpe _ _ t1.2.2 (by assumption))).append ArrTys.nil)
        · contradiction
      · contradiction
  · contradiction

-- Lean includes a section variable in every member of a mutual block, and `omit` cannot reach
-- inside one: `chkArgs_tys` and `armOuts_tys` carry `hw`, which only `chk_tys` uses.
set_option linter.unusedSectionVars false in
mutual
/-- `check₂`'s values and `abort(v)` operands have W₄ result types and borrow nothing (S1a code
assigning nothing whose names find only W₂ locals and borrows of nothing alive, `NoRefs`, in a
context binding no capability instance, decision 2480; a `raise` clause's body, which assigns
nothing, `DeclW3.raiseBody`). -/
theorem chk_tys : ∀ (e : Expr) {Γ : Ctx} {o : Out}, codeS1 e = true → bfree e = true → asgs e = [] → InstIn p Γ →
    NoRefs Γ (fv e) → chk p C Γ e = some o → TyOut o
  | .unit _, Γ, _, _, _, _, _, _, h | .int .., Γ, _, _, _, _, _, _, h | .bool .., Γ, _, _, _, _, _, _, h
  | .str .., Γ, _, _, _, _, _, _, h | .coin _, Γ, _, _, _, _, _, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
  | .read _ q, Γ, _, hw2, _, _, _, hfv, h => by
    cases q with
    | var x =>
      simp only [chk] at h
      split at h
      · split at h
        · cases h
        · cases h
          exact ⟨retW4_of_tyW2 (hfv x (by simp [fv]) (.loc _ true) ‹_›).1, tyOs_nil _, ArrTys.nil⟩
      · split at h
        · cases h
          exact ⟨retW4_of_tyW2 (hfv x (by simp [fv]) (.held _) ‹_›).1, tyOs_nil _, ArrTys.nil⟩
        · contradiction
      · rename_i r hf
        split at h
        · rename_i hc
          cases h
          obtain ⟨hty, hst⟩ := (hfv x (by simp [fv]) _ hf).2 r rfl
          simp only [Bool.and_eq_true] at hc
          have hos := alive_stale hc.2 hst
          exact ⟨by simp [W4.retW4, hty], by simp [hos, tyOs_nil], ArrTys.nil⟩
        · contradiction
      · contradiction
    | deref q =>
      obtain ⟨u, os, hd, -, rfl⟩ := chk_deref h
      obtain ⟨hty, rfl⟩ := derefPlace_noRefs q hfv hd
      exact ⟨by simp [W4.retW4, show W4.tyW4 u = true by simpa [W4.tyW4] using hty],
        by simp [reach_nil, tyOs_nil], ArrTys.nil⟩
    | selfField f =>
      obtain ⟨hn, own, t, -, ht, hty, harr, hos, -⟩ := chk_selfField h
      unfold fieldTy at ht
      obtain ⟨hd, hfh, hq⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      have hmem : hd ∈ p.handlers := by
        unfold findHandler at hfh; exact List.mem_of_find?_eq_some hfh
      have hq := List.mem_of_find?_eq_some hq'
      rw [TyOut, hty, harr, hos]
      exact ⟨retW4_of_tyW2 (fragR_fields hfR hmem q hq), tyOs_nil _, ArrTys.nil⟩
    | _ => simp [codeS1] at hw2
  | .let_ _ x ann init body, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have t1 := chk_tys init hw2.1.1.2 hbf.1 hA.1 hI hfv.left hi
    have g1 := (Soundness.chk_gle' (p := p) (C := C) init hi).1
    have s1 := (chk_shrinks (p := p) (C := C) init hw2.1.1.2 hA.1 hi).1
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
    rename_i hn
    split at h
    · contradiction
    split at h
    · rename_i hb
      split at h
      · cases h
        -- the local borrows nothing: a W₂ local, or a borrow of nothing alive
        have hbe : EntOK (bindE oi.ty oi.os) := by
          unfold bindE
          split
          · rename_i hr
            have hos : oi.os = [] := by simpa [tyOs, hr] using t1.2.1
            have hsh : shareTy oi.ty = oi.ty := by
              have := t1.1; cases h' : oi.ty <;> simp_all [shareTy, W4.retW4, W4.tyW4, tyW2] <;>
                exact absurd this Bool.false_ne_true
            exact ⟨rfl, fun r he => by
              cases he; exact ⟨by simpa [hsh] using tyW4_of_ret t1.1 hn,
                fun n hn' => by simp [hos] at hn'⟩⟩
          · rename_i hr
            exact ⟨by simpa [entTyOk] using tyW2_of_tyW4 (tyW4_of_ret t1.1 hn) (Bool.eq_false_iff.mpr hr),
              fun r he => by cases he⟩
        have hbi : ∀ i, bindE oi.ty oi.os = .inst i → stateful p = true := fun i he => by
          unfold bindE at he; split at he <;> cases he
        have t2 := chk_tys body hw2.1.2 hbf.2 hA.2 ((hI.later g1).cons hbi)
          (NoRefs.cons hbe (hfv.right.later g1 s1)) hb
        refine ⟨t2.1, by rw [tyOs_tyOs]; exact t2.2.1, t1.2.2.append fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact t2.2.2 r' hr'
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have t1 := chk_tys a hw2.1.1 hbf.1 hA.1 hI hfv.left ha
    have g1 := (Soundness.chk_gle' (p := p) (C := C) a ha).1
    have s1 := (chk_shrinks (p := p) (C := C) a hw2.1.1 hA.1 ha).1
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      have t2 := chk_tys b hw2.1.2 hbf.2 hA.2 (hI.later g1) (hfv.right.later g1 s1) hb
      cases h
      exact ⟨t2.1, t2.2.1, t1.2.2.append t2.2.2⟩
  | .if_ _ c t e, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have t1 := chk_tys c hw2.1.1.1 hbf.1.1 hA.1.1 hI hfv.left.left hc
    have g1 := (Soundness.chk_gle' (p := p) (C := C) c hc).1
    have s1 := (chk_shrinks (p := p) (C := C) c hw2.1.1.1 hA.1.1 hc).1
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have t2 := chk_tys e hw2.1.2 hbf.2 hA.2 (hI.later g1) (hfv.right.later g1 s1) hoe
      have t3 := chk_tys t hw2.1.1.2 hbf.1.2 hA.1.2 (hI.later g1) (hfv.left.right.later g1 s1) hot
      have ha := (t1.2.2.append t3.2.2).append t2.2.2
      split at h
      · cases h; exact ⟨t2.1, t2.2.1, ha⟩
      split at h
      · cases h; exact ⟨t3.1, t3.2.1, ha⟩
      split at h
      · contradiction
      rename_i hne
      have hty : ot.ty = oe.ty := Classical.byContradiction hne
      split at h
      · cases h
        exact ⟨t3.1, tyOs_append t3.2.1 (by rw [hty]; exact t2.2.1), ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have t1 := chk_tys a hw2.1.1 hbf.1 hA.1 hI hfv.left ha
    have g1 := (Soundness.chk_gle' (p := p) (C := C) a ha).1
    have s1 := (chk_shrinks (p := p) (C := C) a hw2.1.1 hA.1 ha).1
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have t2 := chk_tys b hw2.1.2 hbf.2 hA.2 (hI.later g1) (hfv.right.later g1 s1) hb
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2.append t2.2.2⟩
    split at h
    · contradiction
    · cases h; exact ⟨tys_binTy op, tyOs_nil _, t1.2.2.append t2.2.2⟩
  | .structLit .., Γ, _, _, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨by simp [W4.retW4, W4.tyW4, tyW2], tyOs_nil _, ArrTys.nil⟩
    · contradiction
  | .destroy _ x, Γ, _, _, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
    · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
    · contradiction
  | .discard _ x, Γ, _, _, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
      · contradiction
    · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
    · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
    · cases h; exact ⟨rfl, tyOs_nil _, ArrTys.nil⟩
    · contradiction
  | .event _ a, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1] at hw2
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have t1 := chk_tys a hw2 hbf hA hI hfv ha
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
    split at h
    · contradiction
    · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
  | .variant _ v bare args, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2; replace hw2 := hw2.1
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en vd hvd
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i hr
    have a1 := (chkArgs_tys args hw2 hbf hA hI hfv hr).1
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, a1⟩
    · cases h; exact ⟨by simp [W4.retW4, W4.tyW4, tyW2], tyOs_nil _, a1⟩
  | .match_ _ none x pats bodies, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have g1 := (Soundness.chk_gle' (p := p) (C := C) x hx).1
    have s1 := (chk_shrinks (p := p) (C := C) x hw2.1.1.2 hA.1 hx).1
    have ax := (chk_tys x hw2.1.1.2 hbf.1 hA.1 hI hfv.left hx).2.2
    split at h
    · cases h; exact ⟨rfl, tyOs_nil _, ax⟩
    split at h
    · split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hos : W2.armOuts p C ox.ctx en pats bodies = oo at h
      rcases oo with _ | ⟨_ | ⟨o, os'⟩⟩
      · cases h
      · cases h; exact ⟨rfl, tyOs_nil _, ax⟩
      · cases hjA : W2.joinArms p o os' with
        | none => simp only [hjA] at h; cases h
        | some j =>
          simp only [hjA] at h
          cases h
          have hm : en ∈ p.enums := by
            unfold Check.enumDecl at hen; exact List.mem_of_find?_eq_some hen
          have hpay : ∀ v ∈ en.variants, ∀ t ∈ v.payload, payloadW2 t = true :=
            (fragR_enum hfR en hm).2
          have hA := armOuts_tys bodies pats hw2.1.2 hbf.2 hA.2 hpay (hI.later g1) (hfv.right.later g1 s1) hos
          have hjt := joinArms_tys os' (hA o (by simp)) (fun x hx => hA x (by simp [hx])) hjA
          exact ⟨hjt.1, hjt.2.1, ax.append hjt.2.2⟩
    · contradiction
  | .call _ f _ caps args, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2; replace hw2 := hw2.1.2
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    split at h
    · split at h
      · contradiction
      rename_i Γ' arr dead aos hargs
      obtain ⟨a1, hnd⟩ := chkArgs_tys args hw2 hbf hA hI hfv hargs
      split at h
      · cases h; exact ⟨rfl, tyOs_nil _, a1⟩
      rename_i hd
      split at h
      · contradiction
      split at h
      · cases h
        -- the operands borrow nothing, and the certificate names no capability a result borrows
        have haos : aos = [] := hnd (Bool.eq_false_iff.mpr hd)
        have hcb : ∀ g cs (Δ : Ctx), W2.callBorrows C g cs Δ = [] := fun _ _ _ => by
          simp [W2.callBorrows, hB]
        refine ⟨tys_findFn hw ‹findFn p f = some _›, by rw [haos, reach_nil, hcb]; simp [tyOs],
          a1.append fun r hr => ?_⟩
        rw [callArrs_val hr]; rfl
      · contradiction
    · contradiction
  | .perform _ c op args, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2; replace hw2 := hw2.1
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · split at h
      · rename_i k od _ hod
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨a1, hnd⟩ := chkArgs_tys args hw2 hbf hA hI hfv hargs
          split at h
          · cases h; exact ⟨rfl, tyOs_nil _, a1⟩
          rename_i hd
          have hr := tys_opTy k (tys_findOp hw hod)
          have haos : aos = [] := hnd (Bool.eq_false_iff.mpr hd)
          have hos : tyOs (opTy k od) (tyOs (opTy k od) (Ctx.reach Γ' aos)) = [] := by
            rw [tyOs_tyOs, haos, reach_nil]; exact tyOs_nil _
          split at h
          · split at h
            · cases h
              exact ⟨hr, hos, a1.append fun r hr' => by
                rcases List.mem_singleton.mp hr' with rfl; rfl⟩
            · contradiction
          · cases h; exact ⟨hr, hos, a1⟩
      · contradiction
    · rename_i i hi
      have hs := hI.find hi
      split at h
      · rename_i k od l _ hod _
        split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨a1, -⟩ := chkArgs_tys args hw2 hbf hA hI hfv hargs
          split at h
          · cases h; exact ⟨rfl, tyOs_nil _, a1⟩
          have hr := tys_opTy k (tys_findOp hw hod)
          have hnr := hw.inert.opTy hs hod k
          split at h
          · contradiction
          split at h
          · split at h
            · cases h
              exact ⟨hr, by simp [tyOs, hnr], a1.append fun r hr' => by
                rcases List.mem_singleton.mp hr' with rfl; rfl⟩
            · contradiction
          · cases h; exact ⟨hr, by simp [tyOs, hnr], a1⟩
      · contradiction
    · contradiction
  | .with_ l c hn caps (a :: as) body, Γ, _, hw2, hbf, hA, hI, hfv, h =>
    chk_tys_with_cons hC (chk_tys body) (chkArgs_tys (a :: as)) hw2 hbf hA hI hfv h
  | .with_ _ c hn caps [] body, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    obtain ⟨hwb, -⟩ := codeS1_with_nil.mp hw2
    simp only [asgs, asgsL, List.nil_append] at hA
    simp only [fv, fvs, List.nil_append] at hfv
    simp only [chk] at h
    split at h
    · rename_i hd sigs hhd _
      split at h
      · contradiction
      · rename_i ce hce
        split at h
        · rcases hfl : hd.fields with _ | ⟨q, qs⟩
          rotate_left
          · simp [hfl, chkArgs] at h
          rw [hfl] at h
          simp only [List.map_nil, chkArgs, Bool.false_eq_true, ite_false] at h
          split at h
          · contradiction
          rename_i we hwe
          have hwI := withEntry_inst hwe
          have hwE : EntOK we := by
            rcases withEntry_cases hwe with rfl | ⟨-, i, rfl⟩ <;> exact ⟨rfl, fun _ h => by cases h⟩
          split at h
          · rename_i hb
            have t1 := chk_tys body hwb (by simpa [bfree, bfreeL] using hbf) hA (hI.cons hwI) (NoRefs.cons hwE hfv) hb
            have hwty : W4.retW4 ce.wty = true :=
              hC ce (List.mem_of_find?_eq_some hce)
            have hpass : ∀ arr : List Arr, ArrTys arr →
                ArrTys ((arr.filter (·.cap != c)).map Arr.tail) := fun arr ha r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact ha r' (List.mem_filter.mp hr').1
            have hfin : ∀ (E : Nat → List String) (L : Ctx), ArrTys (escArrs E caps L) :=
              fun _ _ r hr => by rw [escArrs_val hr]; rfl
            have hesc : ∀ (A : List Arr), ArrTys (withEscs hd ce caps c A) := fun A r hr => by
              obtain ⟨_, -, -, hr⟩ := withEscs_mem hr
              rw [escArrs_val hr]; rfl
            have hpe : ∀ (A : List Arr) (pe : List Arr), ArrTys A →
                finArrs p hd caps ((A.filter (·.cap != c)).map Arr.tail ++
                  withEscs hd ce caps c A) = some pe → ArrTys pe :=
              fun A pe hA hf => tys_finArrs hf ((hpass A hA).append (hesc A))
            repeat' (split at h)
            all_goals first
              | contradiction
              | (cases h
                 refine ⟨?_, ?_, ?_⟩
                 · dsimp only; first | rfl | exact hwty | exact t1.1 |
                     (split <;> (try split) <;> first | rfl | exact hwty | exact t1.1)
                 · dsimp only; rw [t1.2.1]; exact tyOs_nil _
                 · first
                   | exact (ArrTys.nil.append (hpe _ _ t1.2.2 (by assumption))).append (hfin _ _)
                   | exact (ArrTys.nil.append (hpe _ _ t1.2.2 (by assumption))).append ArrTys.nil)
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw2
    simp only [bfree, Bool.and_eq_true] at hbf
    simp only [asgs, List.append_eq_nil_iff] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i og hg
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ox hx
      have t1 := chk_tys x hw2.1.1 hbf.1 hA.1 (hI.hold _)
        (NoRefs.hold _ hfv.left) hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        refine ⟨t1.1, t1.2.1, fun r' hr' => ?_⟩
        obtain ⟨r, hr, -, -, -, rfl⟩ := guardArrs_mem harr r' hr'
        exact t1.2.2 r hr
  | .abort _ x, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codeS1] at hw2
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    all_goals first
      | contradiction
      | (split at h
         · contradiction
         rename_i ox hx
         have t1 := chk_tys x hw2 hbf hA hI hfv hx
         split at h
         · cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩
         split at h
         · contradiction
         split at h
         · cases h
           exact ⟨rfl, tyOs_nil _, t1.2.2.append fun r hr => by
             rcases List.mem_singleton.mp hr with rfl; exact t1.1⟩
         · contradiction)
  | .resume _ k _, Γ, _, _, _, _, _, hfv, h | .cancel _ k, Γ, _, _, _, _, _, hfv, h => by
    simp only [chk] at h
    split at h
    · exact absurd (hfv k (by simp [fv]) _ ‹_›).1 (by simp [entTyOk, tyW2])
    · contradiction
  | .assign _ (.var _) _, _, _, _, _, hA, _, _, _ => by simp [asgs] at hA
  | .borrow .., _, _, _, hbf, _, _, _, _ | .borrowMut .., _, _, _, hbf, _, _, _, _
  | .match_ _ (some _) .., _, _, _, hbf, _, _, _, _ => by simp [bfree] at hbf
  | .assign _ (.selfField _) _, _, _, hw2, _, _, _, _, _ => by simp [codeS1] at hw2
  | .assign _ (.field ..) _, _, _, hw2, _, _, _, _, _ => by simp [codeS1] at hw2
  | .assign _ (.deref q) e, Γ, _, hw2, hbf, hA, hI, hfv, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw2
    simp only [bfree] at hbf
    simp only [asgs] at hA
    simp only [fv] at hfv
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have t1 := chk_tys e he hbf hA hI (hfv.sub fun _ hy => List.mem_cons_of_mem _ hy) hx
    repeat' (split at h)
    all_goals first | contradiction | (cases h; exact ⟨rfl, tyOs_nil _, t1.2.2⟩) | (
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, tyOs_nil _, t1.2.2⟩)
  | .queue .., _, _, _, _, _, _, _, h | .push .., _, _, _, _, _, _, _, h
  | .pop .., _, _, _, _, _, _, _, h | .dropEmpty .., _, _, _, _, _, _, _, h => by simp [chk] at h

/-- Operands of W₂ code borrow nothing (decision 2480): a borrow operand's pending entry only dies
while the later operands run (`chkArgs_shrinks`), so where every operand completes it is alive and
borrows nothing. -/
theorem chkArgs_tys : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, codesS1 es = true → bfreeL es = true → asgsL es = [] → InstIn p Γ →
    NoRefs Γ (fvs es) → chkArgs p C Γ done ts es = some r →
      ArrTys r.2.1 ∧ (r.2.2.1 = false → r.2.2.2 = [])
  | [], Γ, _, ts, _, _, _, _, _, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨ArrTys.nil, fun _ => rfl⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, hw2, hbf, hA, hI, hfv, h => by
    simp only [codesS1, Bool.and_eq_true] at hw2
    simp only [bfreeL, Bool.and_eq_true] at hbf
    simp only [asgsL, List.append_eq_nil_iff] at hA
    simp only [fvs] at hfv
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have t1 := chk_tys e hw2.1 hbf.1 hA.1 hI hfv.left ho
      have g1 := (Soundness.chk_gle' (p := p) (C := C) e ho).1
      have s1 := (chk_shrinks (p := p) (C := C) e hw2.1 hA.1 ho).1
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨t1.2.2, fun h => by cases h⟩
      rename_i hn
      split at h
      · contradiction
      rename_i hne
      have hot : o.ty = t := Classical.byContradiction hne
      split at h
      · rename_i hrt
        -- the borrow operand, pending while the later ones run, borrows nothing
        have hos : o.os = [] := by simpa [tyOs, hot, hrt] using t1.2.1
        have hpe : EntOK (Entry.ref ⟨t, o.os, false, true⟩) := ⟨rfl, fun r he => by
          cases he; exact ⟨by rw [← hot]; exact tyW4_of_ret t1.1 hn, fun n hn' => by simp [hos] at hn'⟩⟩
        split at h
        · rename_i y r Γ' arr dead os hr
          have a2 := chkArgs_tys es hw2.2 hbf.2 hA.2 ((hI.later g1).cons fun _ h => by cases h)
            (NoRefs.cons hpe ((hfv.right.later g1 s1).sub fun x hx => (List.mem_filter.mp hx).1)) hr
          have hsh := (chkArgs_shrinks (p := p) (C := C) es hw2.2 hA.2 hr).1
          split at h
          · rename_i hda
            cases h
            refine ⟨t1.2.2.append fun x hx => ?_, fun hd => ?_⟩
            · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
              exact a2.1 x' hx'
            · have hr0 : ∀ n ∈ r.os, n = .stale := fun n hn' => by
                rcases hsh.2.1 r rfl n hn' with hs | ⟨r0, h0, hn0⟩
                · exact hs
                · cases h0; simp [hos] at hn0
              have hal : Ctx.alive p Γ' r.os = true := by simpa [show dead = false from hd] using hda
              show r.os ++ os = []
              rw [alive_stale hal hr0, show os = [] from a2.2 hd]; rfl
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have a2 := chkArgs_tys es hw2.2 hbf.2 hA.2 (hI.later g1) (hfv.right.later g1 s1) hr
          cases h
          exact ⟨t1.2.2.append a2.1, a2.2⟩

/-- The arms' outcomes have W₄ result types, borrow nothing, and abort points of result types
(`armOuts`). -/
theorem armOuts_tys : ∀ (bodies : List Expr) (pats : List Pat) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, codesS1 bodies = true → bfreeL bodies = true → asgsL bodies = [] →
    (∀ v ∈ en.variants, ∀ t ∈ v.payload, payloadW2 t = true) →
    InstIn p Γ → NoRefs Γ (armsFv pats bodies) → W2.armOuts p C Γ en pats bodies = some os →
    ∀ o ∈ os, TyOut o
  | [], pats, _, _, _, _, _, _, _, _, _, h => by
    cases pats with
    | nil => simp only [W2.armOuts, Option.some.injEq] at h; subst h; intro o ho; simp at ho
    | cons => simp [W2.armOuts] at h
  | body :: bodies, pats, Γ, en, os, hw2, hbf, hA, hpay, hI, hfv, h => by
    simp only [codesS1, Bool.and_eq_true] at hw2
    simp only [bfreeL, Bool.and_eq_true] at hbf
    simp only [asgsL, List.append_eq_nil_iff] at hA
    cases pats with
    | nil => simp [W2.armOuts] at h
    | cons pat pats =>
      simp only [armsFv] at hfv
      simp only [W2.armOuts] at h
      split at h
      · contradiction
      rename_i bs hbs
      split at h
      · contradiction
      rename_i ob hob
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      rename_i os' hos'
      cases h
      have hb := chk_tys body hw2.1 hbf.1 hA.1 (hI.pushBinds bs)
        (NoRefs.pushBinds bs (armBinds_tyW2 hpay hbs) (hfv.left.sub (armBinds_filter hbs _))) hob
      have hr' := armOuts_tys bodies pats hw2.2 hbf.2 hA.2 hpay hI hfv.right hos'
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · refine ⟨hb.1, by rw [tyOs_tyOs]; exact hb.2.1, fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact hb.2.2 r' hr'
      · exact hr' o ho
end

end

end KW.Refine
