/-
The outer part of a `with` body's contexts stays bounded (slice G, S1b restriction 3 narrowed to
`outerAsg`): `check₂` of code that gives a local declared outside the region (its outer part, the
`L` bottom entries) only values naming no local declared inside it leaves every output and abort
record context with its outer borrows naming only outer levels (`chk_outerBnd`). So the records an
abort to a `with` arrives with name no level the body popped below the `with`'s own, and a
variant only of a level whose outer entry is a local's.

The value of an assignment to an outer local is the one place the bound is earned: its free names
resolve outside the region's inner part `[L, M)` (here `M` is the whole context), so it names no
level there (`VOk`), and none above the context (`chk_bnd`).
-/
module

public import KW.Refine.Shrinks
public import KW.Refine.Rel
public import KW.Soundness.Bnd

@[expose] public section

namespace KW.Refine
open KW.W2

/-- A local's entry: a local, a held one, a borrow (what `&x`/`match &x` borrow by level). -/
def locK : Entry → Bool
  | .loc .. | .held _ | .ref _ => true
  | _ => false

theorem locK_gle {p : Program} : ∀ {a b : Entry}, KW.Soundness.Entry.GLe p a b → locK a = locK b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h id

theorem locK_hold (e : Entry) : locK e.hold = locK e := by
  cases e with
  | loc t o => cases o <;> rfl
  | _ => rfl

/-- What a borrow at level `n` may hold, in a region whose outer part is the bottom `L` levels and
whose levels `[L, M)` are not to be named above `M`: an outer borrow names outer levels only, one
at `M` or above none in `[L, M)`, and a variant of an outer level is a local's (in `Γ0`, the
region's outer part). -/
def NOk (L M : Nat) (Γ0 : Ctx) (n : Nat) (o : Node) : Prop :=
  (∀ k, (o = .loc k ∨ o = .variant k none) → (n < L → k < L) ∧ (M ≤ n → k < L ∨ M ≤ k)) ∧
  (∀ m, o = .variant m none → m < L → ∃ a, Γ0.ent m = some a ∧ locK a = true)

/-- What a value may hold: no level in `[L, M)`, a variant of an outer level only of a local's. -/
def VOk (L M : Nat) (Γ0 : Ctx) (o : Node) : Prop :=
  (∀ k, (o = .loc k ∨ o = .variant k none) → k < L ∨ M ≤ k) ∧
  (∀ m, o = .variant m none → m < L → ∃ a, Γ0.ent m = some a ∧ locK a = true)

/-- Every borrow of the context holds `NOk` nodes at its own level. -/
def OBC (L M : Nat) (Γ0 : Ctx) : Ctx → Prop
  | [] => True
  | (_, e) :: Γ => (∀ r, e = .ref r → ∀ o ∈ r.os, NOk L M Γ0 Γ.length o) ∧ OBC L M Γ0 Γ

/-- The outer levels hold entries of the classes (`locK`) the region's outer part `Γ0` has. -/
def ClsEq (L : Nat) (Γ0 Δ : Ctx) : Prop :=
  ∀ k < L, ∀ b, Δ.ent k = some b → ∃ a, Γ0.ent k = some a ∧ locK a = locK b

/-- The names `xs` resolve to no local's entry in `[L, M)`. -/
def Hfv (L M : Nat) (Δ : Ctx) (xs : List String) : Prop :=
  ∀ y ∈ xs, ∀ k, Δ.lvl y = some k → L ≤ k → k < M → ∀ a, Δ.ent k = some a → locK a = false

/-- `B` names the region's inner locals: a name resolving to an inner local's entry is in `B`, and
every name of `B` resolves inside. -/
def HBn (B : List String) (L : Nat) (Δ : Ctx) : Prop :=
  (∀ y k, Δ.lvl y = some k → L ≤ k → ∀ a, Δ.ent k = some a → locK a = true → y ∈ B) ∧
  (∀ y ∈ B, ∃ k, Δ.lvl y = some k ∧ L ≤ k)

/-- A name's level is one the context has. -/
theorem lvl_lt {Γ : Ctx} {x : String} {n : Nat} (h : Γ.lvl x = some n) : n < Γ.length := by
  simp only [Ctx.lvl, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  omega

theorem setOs_length (x : String) (os : List Node) : ∀ Γ : Ctx, (Γ.setOs x os).length = Γ.length
  | [] => rfl
  | (y, e) :: Γ => by
    simp only [Ctx.setOs]; split
    · rfl
    · simp [setOs_length x os Γ]

section basics
variable {L M : Nat} {Γ0 : Ctx}

theorem nok_stale (n : Nat) : NOk L M Γ0 n .stale :=
  ⟨fun k h => (by rcases h with h | h <;> cases h), fun m h => (by cases h)⟩

theorem NOk.toL {n : Nat} {o : Node} (h : NOk L M Γ0 n o) : NOk L L Γ0 n o :=
  ⟨fun k hk => ⟨(h.1 k hk).1, fun _ => by omega⟩, h.2⟩

theorem VOk.nok {n : Nat} {o : Node} (hLM : L ≤ M) (hn : M ≤ n) (h : VOk L M Γ0 o) :
    NOk L M Γ0 n o :=
  ⟨fun k hk => ⟨fun h' => by omega, fun _ => h.1 k hk⟩, h.2⟩

theorem OBC.tail {y : String} {e : Entry} {Γ : Ctx} (h : OBC L M Γ0 ((y, e) :: Γ)) : OBC L M Γ0 Γ :=
  h.2

theorem OBC.cons {y : String} {e : Entry} {Γ : Ctx}
    (he : ∀ r, e = .ref r → ∀ o ∈ r.os, NOk L M Γ0 Γ.length o) (h : OBC L M Γ0 Γ) :
    OBC L M Γ0 ((y, e) :: Γ) := ⟨he, h⟩

theorem OBC.drop : ∀ (k : Nat) {Γ : Ctx}, OBC L M Γ0 Γ → OBC L M Γ0 (Γ.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, (_, _) :: _, h => OBC.drop k h.2

theorem OBC.toL : ∀ {Γ : Ctx}, OBC L M Γ0 Γ → OBC L L Γ0 Γ
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨fun r hr o ho => (h1 r hr o ho).toL, OBC.toL h2⟩

theorem OBC.ent : ∀ {Γ : Ctx}, OBC L M Γ0 Γ → ∀ {n : Nat} {r : RefE}, Γ.ent n = some (.ref r) →
    ∀ o ∈ r.os, NOk L M Γ0 n o
  | [], _, n, r, hn => by simp [Ctx.ent] at hn
  | (y, e) :: Γ, ⟨h1, h2⟩, n, r, hn => by
    rw [KW.Soundness.Ctx.ent_cons] at hn
    split at hn
    · exact OBC.ent h2 hn
    · split at hn
      · rename_i h; subst h; cases hn; exact h1 r rfl
      · cases hn

/-- A suffix of a context bounded below `L` names only levels below `L`. -/
theorem OBC.lvIn_lt {L : Nat} {Γ0 : Ctx} : ∀ {Γ : Ctx}, OBC L L Γ0 Γ → Γ.length ≤ L →
    ∀ y r, (y, Entry.ref r) ∈ Γ → ∀ k, LvIn k r.os → k < L
  | [], _, _, _, _, hy, _, _ => by simp at hy
  | (_, e) :: Γ, ⟨h1, h2⟩, hl, y, r, hy, k, hk => by
    simp only [List.length_cons] at hl
    rcases List.mem_cons.mp hy with hy | hy
    · cases hy
      rcases hk with hk | hk
      · exact ((h1 r rfl _ hk).1 k (.inl rfl)).1 (by omega)
      · exact ((h1 r rfl _ hk).1 k (.inr rfl)).1 (by omega)
    · exact OBC.lvIn_lt h2 (by omega) y r hy k hk

/-- A context bounded at its own length names only its own levels (G2 (a): `CutOK`'s `ABnd`). -/
theorem ABnd.of_obc {L : Nat} {Γ0 A : W2.Ctx} (hl : A.length = L) (h : OBC L L Γ0 A) : ABnd A :=
  fun y r hy k hk => by rw [hl]; exact OBC.lvIn_lt h (by omega) y r hy k hk

/-- A context that only kills or keeps borrows keeps `OBC`. -/
theorem OBC.shr : ∀ {Γ Γ' : Ctx}, CtxShr Γ Γ' → OBC L M Γ0 Γ → OBC L M Γ0 Γ'
  | [], [], _, _ => trivial
  | (_, a) :: Γ, (_, b) :: Γ', ⟨_, hs, hp⟩, ⟨h1, h2⟩ => by
    refine ⟨fun r' hb o ho => ?_, OBC.shr hp h2⟩
    rw [← KW.Soundness.Ctx.Pw.length hp]
    rcases hs r' hb o ho with rfl | ⟨r, rfl, hr⟩
    · exact nok_stale _
    · exact h1 r rfl o hr
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem join_len {p : Program} : ∀ {A B J : Ctx}, Ctx.join p A B = some J →
    J.length = A.length ∧ J.length = B.length
  | [], [], J, h => by simp only [Ctx.join, Option.some.injEq] at h; subst h; simp
  | (y, a) :: A, (z, b) :: B, J, h => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e J' _ hJ
        cases h
        have := join_len hJ
        simp only [List.length_cons]; omega
      · cases h
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Ctx.join] at h

theorem OBC.join {p : Program} : ∀ {A B J : Ctx}, Ctx.join p A B = some J → OBC L M Γ0 A →
    OBC L M Γ0 B → OBC L M Γ0 J
  | [], [], J, h, _, _ => by simp only [Ctx.join, Option.some.injEq] at h; subst h; trivial
  | (y, a) :: A, (z, b) :: B, J, h, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e J' he hJ
        cases h
        obtain ⟨hl1, hl2⟩ := join_len hJ
        refine ⟨fun r' hr o ho => ?_, OBC.join hJ ha2 hb2⟩
        subst hr
        obtain ⟨ra, rb, rfl, rfl, hab⟩ := join_ref he
        rcases hab o ho with hm | hm
        · rw [hl1]; exact ha1 ra rfl o hm
        · rw [hl2]; exact hb1 rb rfl o hm
      · cases h
    · cases h
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [Ctx.join] at h

theorem OBC.joinAll {p : Program} : ∀ {Γ J : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J →
    OBC L M Γ0 Γ → (∀ L' ∈ Ls, OBC L M Γ0 L') → OBC L M Γ0 J
  | Γ, J, [], h, hΓ, _ => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, J, L' :: Ls, h, hΓ, hL => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact OBC.joinAll h (hΓ.join hJ' (hL L' List.mem_cons_self))
        (fun L'' h' => hL L'' (List.mem_cons_of_mem _ h'))
    · cases h

/-- An assignment's write keeps `OBC` when the value holds `NOk` nodes at the local's level. -/
theorem OBC.setOs (x : String) {os : List Node} : ∀ {Γ : Ctx},
    (∀ n, Γ.lvl x = some n → ∀ o ∈ os, NOk L M Γ0 n o) → OBC L M Γ0 Γ → OBC L M Γ0 (Γ.setOs x os)
  | [], _, _ => trivial
  | (y, e) :: Γ, hv, ⟨h1, h2⟩ => by
    simp only [Ctx.setOs]
    split
    · rename_i hy
      have hy : y = x := by simpa using hy
      refine ⟨fun r' hr o ho => ?_, h2⟩
      cases e with
      | ref r =>
        simp only [Entry.ref.injEq] at hr; subst hr
        exact hv Γ.length (by rw [KW.Soundness.Ctx.lvl_cons, ite_eq_left hy]) o ho
      | _ => exact h1 r' hr o ho
    · rename_i hy
      have hy : y ≠ x := by simpa using hy
      exact ⟨by rw [setOs_length]; exact h1,
        OBC.setOs x (fun n hn => hv n (by rw [KW.Soundness.Ctx.lvl_cons, ite_eq_right hy]; exact hn)) h2⟩

/-- Entries pushed on top by a fold of cons. -/
theorem OBC.pushF {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) {Γ : Ctx},
    (∀ b ∈ bs, ∀ r, f b = .ref r → ∀ o ∈ r.os, ∀ n, Γ.length ≤ n → NOk L M Γ0 n o) →
    OBC L M Γ0 Γ → OBC L M Γ0 (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Γ)
  | [], _, _, h => h
  | b :: bs, Γ, hf, h => by
    simp only [List.foldl_cons]
    refine OBC.pushF bs (fun b' hb' r hr o ho n hn => hf b' (List.mem_cons_of_mem _ hb') r hr o ho n
      (by simp only [List.length_cons] at hn; omega)) ⟨fun r hr o ho => hf b List.mem_cons_self r hr o ho _
        (Nat.le_refl _), h⟩

theorem OBC.pushBinds (bs : List (String × Ty)) {Γ : Ctx} (h : OBC L M Γ0 Γ) :
    OBC L M Γ0 (pushBinds bs Γ) :=
  OBC.pushF (f := fun b => Entry.loc b.2 true) bs (fun _ _ _r hr => nomatch hr) h

theorem OBC.pushRefs (mt : Bool) {os : List Node} (bs : List (String × Ty)) {Γ : Ctx}
    (hLM : L ≤ M) (hM : M ≤ Γ.length) (ho : ∀ o ∈ os, VOk L M Γ0 o) (h : OBC L M Γ0 Γ) :
    OBC L M Γ0 (pushRefs mt os bs Γ) :=
  OBC.pushF (f := fun b => Entry.ref ⟨.ref b.2, os, mt, false⟩) bs
    (fun _ _ r hr o hm n hn => by
      simp only [Entry.ref.injEq] at hr; subst hr
      exact (ho o hm).nok hLM (by omega)) h

/-- What a value reaches through a context holding `OBC` borrows is `VOk` when the value is. -/
theorem vok_reach {Γ : Ctx} {os : List Node} (h : OBC L M Γ0 Γ) (ho : ∀ o ∈ os, VOk L M Γ0 o) :
    ∀ o ∈ Γ.reach os, VOk L M Γ0 o :=
  KW.Soundness.Ctx.reachF_ind (VOk L M Γ0) (fun m r hm he o hor => by
    have hn := h.ent he o hor
    refine ⟨fun k hk => ?_, hn.2⟩
    rcases hm.1 m (.inl rfl) with hlt | hge
    · exact .inl ((hn.1 k hk).1 hlt)
    · exact (hn.1 k hk).2 hge) _ _ ho

/-! ### Classes, names -/

theorem names_of_pw {R : Entry → Entry → Prop} : ∀ {Γ Δ : Ctx}, KW.Soundness.Ctx.Pw R Γ Δ →
    Γ.map Prod.fst = Δ.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨h1, _, h3⟩ => by simp [h1, names_of_pw h3]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

/-- Contexts entry by entry of the same names and classes. -/
abbrev ClsPw (Δ Δ' : Ctx) : Prop := KW.Soundness.Ctx.Pw (fun a b => locK a = locK b) Δ Δ'

theorem ClsPw.of_gle {p : Program} {Δ Δ' : Ctx} (h : KW.Soundness.Ctx.GLe p Δ' Δ) : ClsPw Δ Δ' :=
  KW.Soundness.Ctx.Pw.mono (fun _ _ h => (locK_gle h).symm)
    (KW.Soundness.Ctx.Pw.mono (R := fun a b => KW.Soundness.Entry.GLe p b a) (fun _ _ h => h)
      (pw_flip (KW.Soundness.Ctx.GLe.toPw h)))
where
  pw_flip {R : Entry → Entry → Prop} : ∀ {Γ Δ : Ctx}, KW.Soundness.Ctx.Pw R Γ Δ →
      KW.Soundness.Ctx.Pw (fun a b => R b a) Δ Γ
    | [], [], _ => trivial
    | (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, pw_flip h3⟩
    | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem ClsPw.hold (H : List String) (Δ : Ctx) : ClsPw Δ (Δ.hold H) :=
  KW.Soundness.Ctx.Pw.of_map (fun y e => ⟨rfl, by
    dsimp only; split
    · exact (locK_hold e).symm
    · rfl⟩) Δ

theorem ClsEq.pw {Δ Δ' : Ctx} (hp : ClsPw Δ Δ') (h : ClsEq L Γ0 Δ) : ClsEq L Γ0 Δ' := by
  intro k hk b hb
  obtain ⟨a, ha, hab⟩ := (KW.Soundness.Ctx.Pw.ent hp).2 b hb
  obtain ⟨a0, ha0, h0⟩ := h k hk a ha
  exact ⟨a0, ha0, h0.trans hab⟩

theorem ClsEq.cons {y : String} {e : Entry} {Δ : Ctx} (hL : L ≤ Δ.length) (h : ClsEq L Γ0 Δ) :
    ClsEq L Γ0 ((y, e) :: Δ) := fun k hk b hb => by
  rw [ent_cons_lt (by omega)] at hb; exact h k hk b hb

theorem ClsEq.pushF {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) {Δ : Ctx},
    L ≤ Δ.length → ClsEq L Γ0 Δ → ClsEq L Γ0 (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Δ)
  | [], _, _, h => h
  | b :: bs, Δ, hL, h => by
    simp only [List.foldl_cons]
    exact ClsEq.pushF bs (by simp only [List.length_cons]; omega) (h.cons hL)

theorem lvl_pw {R : Entry → Entry → Prop} {Δ Δ' : Ctx} (hp : KW.Soundness.Ctx.Pw R Δ Δ') (x : String) :
    Δ'.lvl x = Δ.lvl x :=
  (KW.Soundness.Ctx.lvl_of_names (names_of_pw hp) x).symm

theorem Hfv.sub {Δ : Ctx} {xs ys : List String} (h : Hfv L M Δ xs) (hs : ∀ y ∈ ys, y ∈ xs) :
    Hfv L M Δ ys := fun y hy => h y (hs y hy)

theorem Hfv.pw {Δ Δ' : Ctx} {xs : List String} (hp : ClsPw Δ Δ') (h : Hfv L M Δ xs) :
    Hfv L M Δ' xs := by
  intro y hy k hk h1 h2 a ha
  obtain ⟨b, hb, hba⟩ := (KW.Soundness.Ctx.Pw.ent hp).2 a ha
  rw [lvl_pw hp] at hk
  rw [← hba]; exact h y hy k hk h1 h2 b hb

/-- A name pushed at `M` or above leaves the others resolving where they did. -/
theorem Hfv.cons {x : String} {e : Entry} {Δ : Ctx} {xs ys : List String} (hM : M ≤ Δ.length)
    (h : Hfv L M Δ xs) (hs : ∀ y ∈ ys, y = x ∨ y ∈ xs) : Hfv L M ((x, e) :: Δ) ys := by
  intro y hy k hk h1 h2 a ha
  rw [KW.Soundness.Ctx.lvl_cons] at hk
  split at hk
  · cases hk; omega
  · rename_i hxy
    rcases hs y hy with rfl | hy'
    · exact absurd rfl hxy
    · rw [ent_cons_lt (by omega)] at ha
      exact h y hy' k hk h1 h2 a ha

theorem Hfv.pushF {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) {Δ : Ctx}
    {xs ys : List String}, M ≤ Δ.length → Hfv L M Δ xs →
    (∀ y ∈ ys, y ∈ bs.map (·.1) ∨ y ∈ xs) → Hfv L M (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Δ) ys
  | [], _, _, ys, _, h, hs => h.sub fun y hy => by simpa using hs y hy
  | b :: bs, Δ, xs, ys, hM, h, hs => by
    simp only [List.foldl_cons]
    refine Hfv.pushF bs (xs := b.1 :: xs) (by simp only [List.length_cons]; omega)
      (h.cons hM fun y hy => by simpa using hy) fun y hy => ?_
    rcases hs y hy with h' | h'
    · simp only [List.map_cons, List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact .inr List.mem_cons_self
      · exact .inl h'
    · exact .inr (List.mem_cons_of_mem _ h')

theorem HBn.pw {B : List String} {Δ Δ' : Ctx} (hp : ClsPw Δ Δ') (h : HBn B L Δ) : HBn B L Δ' := by
  refine ⟨fun y k hk h1 a ha hl => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, hba⟩ := (KW.Soundness.Ctx.Pw.ent hp).2 a ha
    rw [lvl_pw hp] at hk
    exact h.1 y k hk h1 b hb (hba.trans hl)
  · rw [lvl_pw hp]; exact h.2 y hy

theorem HBn.cons {B B' : List String} {y0 : String} {e : Entry} {Δ : Ctx} (hL : L ≤ Δ.length)
    (h : HBn B L Δ) (he : locK e = true → y0 ∈ B') (hB : ∀ y ∈ B, y ∈ B')
    (hB' : ∀ y ∈ B', y = y0 ∨ y ∈ B) : HBn B' L ((y0, e) :: Δ) := by
  refine ⟨fun y k hk h1 a ha hl => ?_, fun y hy => ?_⟩
  · rw [KW.Soundness.Ctx.lvl_cons] at hk
    split at hk
    · rename_i hy; subst hy; cases hk
      rw [ent_cons_top] at ha; cases ha; exact he hl
    · rw [ent_cons_lt (lvl_lt hk)] at ha
      exact hB y (h.1 y k hk h1 a ha hl)
  · rw [KW.Soundness.Ctx.lvl_cons]
    by_cases hy0 : y0 = y
    · rw [ite_eq_left hy0]; exact ⟨_, rfl, hL⟩
    · rw [ite_eq_right hy0]
      rcases hB' y hy with rfl | hy'
      · exact absurd rfl hy0
      · exact h.2 y hy'

theorem HBn.pushF {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) {B B' : List String}
    {Δ : Ctx}, L ≤ Δ.length → HBn B L Δ → (∀ y, y ∈ B' ↔ y ∈ bs.map (·.1) ∨ y ∈ B) →
    HBn B' L (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Δ)
  | [], B, B', _, _, h, hB => by
    refine ⟨fun y k hk h1 a ha hl => (hB y).2 (.inr (h.1 y k hk h1 a ha hl)), fun y hy => ?_⟩
    rcases (hB y).1 hy with h' | h'
    · simp at h'
    · exact h.2 y h'
  | b :: bs, B, B', Δ, hL, h, hB => by
    simp only [List.foldl_cons]
    refine HBn.pushF bs (B := b.1 :: B) (by simp only [List.length_cons]; omega)
      (h.cons hL (fun _ => List.mem_cons_self) (fun y hy => List.mem_cons_of_mem _ hy)
        (fun y hy => by simpa using hy)) fun y => ?_
    rw [hB y]
    simp only [List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h' => h'.elim (fun e => .inr (.inl e)) .inl) (fun e => .inr (.inr e)),
      fun h => h.elim (fun e => .inl (.inr e)) (fun h' => h'.elim (fun e => .inl (.inl e)) .inr)⟩

theorem NOk.vok {n : Nat} {o : Node} (hn : n < L ∨ M ≤ n) (h : NOk L M Γ0 n o) : VOk L M Γ0 o :=
  ⟨fun k hk => hn.elim (fun h' => .inl ((h.1 k hk).1 h')) (fun h' => (h.1 k hk).2 h'), h.2⟩

/-- Every level of a context is below its length: the excluded band may end there. -/
theorem OBC.lift : ∀ {Γ : Ctx} {M' : Nat}, OBC L M Γ0 Γ → Γ.length ≤ M' → OBC L M' Γ0 Γ
  | [], _, _, _ => trivial
  | (_, _) :: Γ, M', ⟨h1, h2⟩, hl => by
    simp only [List.length_cons] at hl
    exact ⟨fun r hr o ho => ⟨fun k hk => ⟨((h1 r hr o ho).1 k hk).1, fun h => by omega⟩,
      (h1 r hr o ho).2⟩, OBC.lift h2 (by omega)⟩

theorem find_lvl : ∀ {Γ : Ctx} {x : String} {e : Entry}, Γ.find x = some e →
    ∃ k, Γ.lvl x = some k ∧ Γ.ent k = some e
  | [], _, _, h => by simp [Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    simp only [Ctx.find] at h
    rw [KW.Soundness.Ctx.lvl_cons]
    split at h
    · rename_i hy
      cases h
      have hy : y = x := by simpa using hy
      exact ⟨Γ.length, by rw [ite_eq_left hy], ent_cons_top _ _⟩
    · rename_i hy
      have hy : ¬ y = x := by simpa using hy
      obtain ⟨k, hk, he⟩ := find_lvl h
      exact ⟨k, by rw [ite_eq_right hy]; exact hk, by rw [ent_cons_lt (lvl_lt hk)]; exact he⟩

/-- A level outside `[L, M)` or holding no local's entry. -/
theorem lvl_band {Δ : Ctx} {x : String} {k : Nat} {a : Entry} (hfv : Hfv L M Δ [x])
    (hk : Δ.lvl x = some k) (he : Δ.ent k = some a) (hl : locK a = true) : k < L ∨ M ≤ k := by
  by_cases h1 : k < L
  · exact .inl h1
  · by_cases h2 : k < M
    · have := hfv x List.mem_cons_self k hk (by omega) h2 a he; rw [hl] at this; cases this
    · exact .inr (by omega)

/-- What a name's borrow holds is `VOk`, where the name resolves to no local in `[L, M)`. -/
theorem vok_find {Δ : Ctx} {x : String} {r : RefE} (h : OBC L M Γ0 Δ) (hfv : Hfv L M Δ [x])
    (hf : Δ.find x = some (.ref r)) : ∀ o ∈ r.os, VOk L M Γ0 o := by
  obtain ⟨k, hk, he⟩ := find_lvl hf
  intro o ho
  exact (h.ent he o ho).vok (lvl_band hfv hk he rfl)

theorem ClsPw.refl : ∀ Γ : Ctx, ClsPw Γ Γ := KW.Soundness.Ctx.Pw.refl (fun _ => rfl)

theorem ClsPw.trans : ∀ {A B D : Ctx}, ClsPw A B → ClsPw B D → ClsPw A D
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩ =>
    ⟨h1.trans g1, h2.trans g2, ClsPw.trans h3 g3⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => absurd h id

theorem ClsPw.prune (Γ : Ctx) : ClsPw Γ Γ.prune :=
  KW.Soundness.Ctx.Pw.of_map (fun y e => by
    cases e with
    | ref r => dsimp only; split <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩) Γ

theorem ClsPw.restore : ∀ (Γ Δ : Ctx), ClsPw Γ (Ctx.restore Γ Δ)
  | [], Δ => by cases Δ <;> trivial
  | (_, a) :: Γ, [] => by simp only [Ctx.restore]; exact ClsPw.refl _
  | (_, a) :: Γ, (_, b) :: Δ => by
    refine ⟨rfl, ?_, ClsPw.restore Γ Δ⟩
    cases a <;> cases b <;> rfl

theorem restore_length : ∀ (Γ Δ : Ctx), (Ctx.restore Γ Δ).length = Γ.length
  | (_, _) :: Γ, (_, _) :: Δ => by simp [Ctx.restore, restore_length Γ Δ]
  | [], _ => by simp [Ctx.restore]
  | _ :: _, [] => by simp [Ctx.restore]

theorem CtxShr.reown (x : String) : ∀ Γ : Ctx, CtxShr Γ (Γ.reown x)
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, ?_, CtxShr.refl Γ⟩
      cases e with
      | loc t o => exact Shrinks.of_noRef fun r h => by simp [Entry.reown] at h
      | _ => exact Shrinks.refl _
    · exact ⟨rfl, Shrinks.refl e, CtxShr.reown x Γ⟩

theorem bnd_pushRefs (mt : Bool) {os : List Node} : ∀ (bs : List (String × Ty)) {Γ : Ctx},
    KW.Soundness.Ctx.Bnd Γ → KW.Soundness.OsBnd Γ.length os →
    KW.Soundness.Ctx.Bnd (pushRefs mt os bs Γ)
  | [], _, h, _ => h
  | b :: bs, Γ, h, ho => by
    show KW.Soundness.Ctx.Bnd (pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ))
    exact bnd_pushRefs mt bs (h.push (fun r hr => by simp only [Entry.ref.injEq] at hr; subst hr; exact ho)
      (fun i hi => nomatch hi)) (ho.mono (by simp))

/-- An arm's pushed binders are its pattern's, but `_`. -/
theorem armBinds_names {en : EnumDecl} {pat : Pat} {bs : List (String × Ty)}
    (h : armBinds en pat = some bs) :
    ∀ y, y ∈ bs.map (·.1) ↔ y ∈ (pat.binders.map (·.1)).filter (· != "_") := by
  simp only [armBinds] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vd _ hc
      simp only [Option.some.injEq] at h; subst h
      have hlen : pat.binders.length = vd.payload.length := by
        simp at hc; exact hc.1
      intro y
      simp only [List.mem_map, List.mem_filterMap, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨⟨z, t⟩, ⟨⟨⟨b, u⟩, t'⟩, hm, he⟩, rfl⟩
        split at he
        · cases he
        · rename_i hb
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨⟨(b, u), List.of_mem_zip hm |>.1, rfl⟩, hb⟩
      · rintro ⟨⟨⟨b, u⟩, hm, rfl⟩, hb⟩
        obtain ⟨i, hi1, hi2⟩ := List.getElem_of_mem hm
        have hi' : i < vd.payload.length := by rw [← hlen]; exact hi1
        have hb' : b ≠ "_" := hb
        refine ⟨(b, vd.payload[i]), ⟨((b, u), vd.payload[i]), ?_, by simp [hb']⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp only [List.length_zip]; omega, ?_⟩
        simp only [List.getElem_zip, hi2]

end basics

section places
variable {L M : Nat} {Γ0 : Ctx} {p : Program}

theorem vok_tyOs {t : Ty} {os : List Node} (h : ∀ o ∈ os, VOk L M Γ0 o) :
    ∀ o ∈ tyOs t os, VOk L M Γ0 o := by
  unfold tyOs; split
  · exact h
  · intro o ho; cases ho

/-- `&x` of a local: its level (a local's entry) and what that entry borrows. -/
theorem borrowPlace_var {Γ : Ctx} {x : String} {t : Ty} {os : List Node}
    (h : borrowPlace p Γ (.var x) = some (t, os)) : ∃ n a, Γ.lvl x = some n ∧ Γ.ent n = some a ∧
      locK a = true ∧ ∀ o ∈ os, o = .loc n ∨ ∃ r, a = .ref r ∧ o ∈ r.os := by
  simp only [borrowPlace] at h
  split at h
  · rename_i n _ _ hn hf
    split at h
    · cases h
      exact ⟨n, _, hn, KW.Soundness.Ctx.ent_of_find_lvl hf hn, rfl, fun o ho => .inl (by simpa using ho)⟩
    · contradiction
  · rename_i n _ hn hf
    split at h
    · contradiction
    · cases h
      exact ⟨n, _, hn, KW.Soundness.Ctx.ent_of_find_lvl hf hn, rfl, fun o ho => .inl (by simpa using ho)⟩
  · rename_i n r hn hf
    split at h
    · cases h
      refine ⟨n, _, hn, KW.Soundness.Ctx.ent_of_find_lvl hf hn, rfl, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .inl rfl
      · exact .inr ⟨r, rfl, ho⟩
    · contradiction
  · contradiction

/-- `match &x` of a local: its level (a local's entry), the local and its variant. -/
theorem matchPlace_var {Γ : Ctx} {mt : Bool} {y en : String} {sos : List Node} {nu : Bool}
    (h : matchPlace p Γ mt (.var y) = some (en, sos, nu)) : ∃ n a, Γ.lvl y = some n ∧
      Γ.ent n = some a ∧ locK a = true ∧ sos = [.loc n, .variant n none] := by
  simp only [matchPlace] at h
  split at h
  · rename_i n _ _ hn hf
    split at h
    · cases h; exact ⟨n, _, hn, KW.Soundness.Ctx.ent_of_find_lvl hf hn, rfl, rfl⟩
    · contradiction
  · rename_i n _ hn hf
    cases h; exact ⟨n, _, hn, KW.Soundness.Ctx.ent_of_find_lvl hf hn, rfl, rfl⟩
  · contradiction

/-- The value a place read `*…*x` reads is `VOk` where `x` resolves to no local in `[L, M)`. -/
theorem derefPlace_vok {Γ : Ctx} (hob : OBC L M Γ0 Γ) :
    ∀ {q : Place} {t : Ty} {os : List Node}, Hfv L M Γ [placeName q] →
      derefPlace p Γ q = some (t, os) → ∀ o ∈ os, VOk L M Γ0 o
  | .var x, t, os, hfv, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · cases h; exact vok_find hob hfv hf
      · contradiction
    · contradiction
  | .deref q, t, os, hfv, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i u os0 hq
      cases h
      exact vok_reach hob (derefPlace_vok hob (q := q) hfv hq)
    · contradiction
  | .selfField _, _, _, _, h | .field .., _, _, _, h => by simp [derefPlace] at h

end places

/-! ## The check -/

/-- Where `e` assigns: the context without dangling borrows, `B` naming its region's inner locals. -/
def AsgH (p : Program) (B : List String) (L : Nat) (Δ : Ctx) (e : Expr) : Prop :=
  asgs e = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧ W4.argsIn (W4.sigOf p) e = true)

/-- What a check keeps: its context, its value, its abort points' contexts. -/
def OBOut (L M : Nat) (Γ0 : Ctx) (o : Out) : Prop :=
  OBC L M Γ0 o.ctx ∧ (∀ n ∈ o.os, VOk L M Γ0 n) ∧ ∀ r ∈ o.arr, OBC L M Γ0 r.ctx

section chk
variable {p : Program} {C : Cert} {L M : Nat} {Γ0 : Ctx}

theorem AsgH.sub {B : List String} {Δ : Ctx} {e a : Expr} (h : AsgH p B L Δ e)
    (has : asgs e = [] → asgs a = []) (hA : W4.argsIn (W4.sigOf p) e = true →
      W4.argsIn (W4.sigOf p) a = true) : AsgH p B L Δ a :=
  h.imp has fun ⟨h1, h2, h3⟩ => ⟨h1, h2, hA h3⟩

/-- Past an earlier part `a`: the context it leaves, still without dangling borrows. -/
theorem AsgH.after (hf : KW.Soundness.Frag p) {B : List String} {Δ : Ctx} {e a b : Expr} {oa : Out}
    (hc : chk p C Δ a = some oa) (h : AsgH p B L Δ e) (has : asgs e = [] → asgs b = [])
    (hA : W4.argsIn (W4.sigOf p) e = true → W4.argsIn (W4.sigOf p) a = true ∧
      W4.argsIn (W4.sigOf p) b = true) : AsgH p B L oa.ctx b :=
  h.imp has fun ⟨h1, h2, h3⟩ =>
    ⟨(KW.Soundness.chk_bnd hf a hc (hA h3).1 h1).1,
      h2.pw (ClsPw.of_gle (KW.Soundness.chk_gle' a hc).1), (hA h3).2⟩

theorem ob_arrs_app {A B : List Arr} (ha : ∀ r ∈ A, OBC L M Γ0 r.ctx) (hb : ∀ r ∈ B, OBC L M Γ0 r.ctx) :
    ∀ r ∈ A ++ B, OBC L M Γ0 r.ctx :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem vok_app {A B : List Node} (ha : ∀ o ∈ A, VOk L M Γ0 o) (hb : ∀ o ∈ B, VOk L M Γ0 o) :
    ∀ o ∈ A ++ B, VOk L M Γ0 o :=
  fun o ho => (List.mem_append.mp ho).elim (ha o) (hb o)

/-- The facts a later part reads off an earlier part's check. -/
theorem ob_next {Δ : Ctx} {a : Expr} {oa : Out} {xs : List String} (hc : chk p C Δ a = some oa)
    (hM : M ≤ Δ.length) (hcl : ClsEq L Γ0 Δ) (hfv : Hfv L M Δ xs) :
    M ≤ oa.ctx.length ∧ ClsEq L Γ0 oa.ctx ∧ Hfv L M oa.ctx xs := by
  have hg := (KW.Soundness.chk_gle' a hc).1
  have hp := ClsPw.of_gle hg
  exact ⟨by rw [hg.length]; exact hM, hcl.pw hp, hfv.pw hp⟩

theorem joinOut_ob {a b j : Out} (ha : OBOut L M Γ0 a) (hb : OBOut L M Γ0 b)
    (h : W2.joinOut p a b = some j) : OBOut L M Γ0 j := by
  unfold W2.joinOut at h
  have harr := ob_arrs_app ha.2.2 hb.2.2
  split at h
  · cases h; exact ⟨hb.1, hb.2.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, ha.2.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hJ hb.1, vok_app ha.2.1 hb.2.1, harr⟩

theorem joinArms_ob : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, OBOut L M Γ0 x) → OBOut L M Γ0 j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_ob h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_ob (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem pushF_length {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) (Δ : Ctx),
    (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Δ).length = bs.length + Δ.length
  | [], _ => by simp
  | b :: bs, Δ => by
    simp only [List.foldl_cons, pushF_length bs, List.length_cons]; omega

theorem OBC.tail' : ∀ {Γ : Ctx}, OBC L M Γ0 Γ → OBC L M Γ0 Γ.tail
  | [], _ => trivial
  | (_, _) :: _, h => h.2

theorem vok_state (m : Nat) : VOk L M Γ0 (.state m) :=
  ⟨fun k h => (by rcases h with h | h <;> cases h), fun m h => (by cases h)⟩

theorem callBorrows_vok {C : Cert} {f : String} {caps : List String} {Γ : Ctx} :
    ∀ o ∈ W2.callBorrows C f caps Γ, VOk L M Γ0 o := by
  intro o ho
  simp only [W2.callBorrows, List.mem_flatMap] at ho
  obtain ⟨j, -, ho⟩ := ho
  split at ho
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vok_state m
  · cases ho

theorem opOrigins_vok {Γ : Ctx} {i : InstE} {l : Nat} {op : String} {k : Kind} :
    ∀ o ∈ W2.opOrigins Γ i l op k, VOk L M Γ0 o := by
  intro o ho
  unfold W2.opOrigins at ho
  split at ho
  · split at ho
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vok_state m
    · rcases List.mem_append.mp ho with ho | ho
      · split at ho
        · rw [List.mem_singleton.mp ho]; exact vok_state l
        · cases ho
      · split at ho
        · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vok_state m
        · cases ho
  · rw [List.mem_singleton.mp ho]; exact vok_state l

theorem chkArgs_nilE {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node}
    (h : chkArgs p C Γ done ts [] = some r) : r = (Γ, [], false, []) := by
  cases ts with
  | nil => simp only [chkArgs, Option.some.injEq] at h; exact h.symm
  | cons => simp [chkArgs] at h

theorem withEntry_kind {ce : HCert} {h : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hw : withEntry p ce h caps Γ = some we) : (∀ r, we ≠ .ref r) ∧ locK we = false := by
  unfold withEntry at hw
  split at hw
  · cases hw; exact ⟨(fun r h => nomatch h), rfl⟩
  · dsimp only at hw
    split at hw
    · cases hw
    · cases hw; exact ⟨(fun r h => nomatch h), rfl⟩

theorem OBC.finArrs {hd : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, OBC L M Γ0 r.ctx) →
      ∀ r ∈ rs', OBC L M Γ0 r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L' rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha r List.mem_cons_self).shr (CtxShr.finUse hL)
      · exact OBC.finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

/-- A `let`'s body: its local pushed and named inner. -/
theorem AsgH.let_ (hf : KW.Soundness.Frag p) {B : List String} {Δ : Ctx} {l : Nat} {x : String}
    {ann : Option Ty} {init body : Expr} {oi : Out} (hc : chk p C Δ init = some oi) (hL : L ≤ Δ.length)
    (h : AsgH p B L Δ (.let_ l x ann init body)) :
    AsgH p (x :: B) L ((x, bindE oi.ty oi.os) :: oi.ctx) body := by
  rcases h with h | ⟨hb, hB, hA⟩
  · exact .inl (by simp only [asgs, List.append_eq_nil_iff] at h; exact h.2)
  · simp only [W4.argsIn, Bool.and_eq_true] at hA
    have hg := (KW.Soundness.chk_gle' init hc).1
    have hb1 := KW.Soundness.chk_bnd hf init hc hA.1 hb
    refine .inr ⟨hb1.1.push (fun r hr => ?_) (fun i hi => ?_), (hB.pw (ClsPw.of_gle hg)).cons
      (by rw [hg.length]; exact hL) (fun _ => List.mem_cons_self) (fun y hy => List.mem_cons_of_mem _ hy)
      (fun y hy => by simpa using hy), hA.2⟩
    · unfold bindE at hr; split at hr
      · simp only [Entry.ref.injEq] at hr; subst hr; rw [hg.length]; exact hb1.2
      · cases hr
    · unfold bindE at hi; split at hi <;> cases hi

set_option maxHeartbeats 4000000 in
/-- Slice B stub: `chk_outerBnd` of a `with` with arguments (the handler's fields), given the
statement for its body (`ihb`) and for its arguments (`chkArgs_outerBnd`, `iha`). -/
theorem with_outerBnd_cons (hf : KW.Soundness.Frag p) {l : Nat} {c hn : String}
    {caps : List String} {a : Expr} {as : List Expr} {body : Expr} {B : List String} {L M : Nat}
    {Γ0 Δ : Ctx} {o : Out}
    (ihb : ∀ {B : List String} {L M : Nat} {Γ0 Δ : Ctx} {o : Out}, codeS1 body = true →
      outerAsg B body = true → AsgH p B L Δ body → L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ →
      OBC L M Γ0 Δ → Hfv L M Δ (fv body) → chk p C Δ body = some o → OBOut L M Γ0 o)
    (iha : ∀ {B : List String} {L M : Nat} {Γ0 Δ : Ctx} {done ts : List Ty}
      {r : Ctx × List Arr × Bool × List Node},
      codesS1 (a :: as) = true → asgsL (a :: as) = [] → outerAsgL B (a :: as) = true →
      L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ → OBC L M Γ0 Δ → Hfv L M Δ (fvs (a :: as)) →
      chkArgs p C Δ done ts (a :: as) = some r →
      OBC L M Γ0 r.1 ∧ (∀ n ∈ r.2.2.2, VOk L M Γ0 n) ∧ ∀ x ∈ r.2.1, OBC L M Γ0 x.ctx)
    (hw : codeS1 (.with_ l c hn caps (a :: as) body) = true)
    (ho : outerAsg B (.with_ l c hn caps (a :: as) body) = true)
    (hasg : AsgH p B L Δ (.with_ l c hn caps (a :: as) body)) (hLM : L ≤ M) (hM : M ≤ Δ.length)
    (hcl : ClsEq L Γ0 Δ) (hob : OBC L M Γ0 Δ) (hfv : Hfv L M Δ (fv (.with_ l c hn caps (a :: as) body)))
    (h : chk p C Δ (.with_ l c hn caps (a :: as) body) = some o) : OBOut L M Γ0 o := by
  obtain ⟨has, hasA, -, hwb, -⟩ := codeS1_with.mp hw
  simp only [outerAsg, Bool.and_eq_true] at ho
  simp only [chk] at h
  split at h
  · rename_i hdl sigs hhd _
    have hmem : hdl ∈ p.handlers := by
      unfold findHandler at hhd; exact List.mem_of_find?_eq_some hhd
    split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        rename_i Γa0 aarr adead aos hargs
        have hts : W4.argsOkTs (hdl.fields.map (·.ty)) (a :: as) = true :=
          W4.argsOkTs_of_last _ fun t ht => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.dropLast_subset _ ht)
            exact W4.isRefTy_of_tyW2' ((KW.Soundness.frag_handler hf hmem).1 q hq)
        obtain ⟨A1, -, A3⟩ := iha has hasA ho.1 hLM hM hcl hob
          (hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy) hargs
        have hg0 := KW.Soundness.chkArgs_gle (p := p) (C := C) _ hargs
        have hp0 := ClsPw.of_gle hg0
        have hM0 : M ≤ Γa0.length := by rw [hg0.length]; exact hM
        split at h
        · cases h; exact ⟨A1, by simp, A3⟩
        split at h
        · contradiction
        rename_i we hwe
        obtain ⟨hwr, hwk⟩ := withEntry_kind hwe
        split at h
        · rename_i T hd Γb arr bos hb
          have hasgb : AsgH p B L ((c, we) :: Γa0) body := by
            rcases hasg with h' | ⟨hbΔ, hB, hA⟩
            · exact .inl (by simp only [asgs, List.append_eq_nil_iff] at h'; exact h'.2)
            · simp only [W4.argsIn, Bool.and_eq_true] at hA
              have hb0 := (KW.Soundness.chkArgs_bnd hf _ hargs hts hA.1 hbΔ).1
              refine .inr ⟨hb0.pushI (fun r hr => absurd hr (hwr r))
                (KW.Soundness.withEntry_reach_lt hb0.2 hwe), (hB.pw hp0).cons (by omega)
                (fun h' => by rw [hwk] at h'; cases h') (fun y hy => hy) (fun y hy => .inr hy),
                hA.2⟩
          have Ib := ihb hwb ho.2 hasgb hLM (by simp only [List.length_cons]; omega)
            ((hcl.pw hp0).cons (by omega)) (A1.cons fun r hr => absurd hr (hwr r))
            ((hfv.pw hp0).cons hM0 fun z hz => by
              by_cases hzc : z = c
              · exact .inl hzc
              · exact .inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hz, by simpa using hzc⟩))) hb
          have hbt : OBC L M Γ0 Γb := Ib.1.tail'
          have hown : ∀ r ∈ arr, OBC L M Γ0 r.ctx.tail := fun r hr => (Ib.2.2 r hr).tail'
          have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, OBC L M Γ0 r.ctx :=
            fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
          have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, OBC L M Γ0 r.ctx :=
            fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
          split at h
          · contradiction
          · rename_i Γj hj
            have hΓj : OBC L M Γ0 Γj := by
              have ho' : ∀ L' ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), OBC L M Γ0 L' := by
                intro L' hL'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL'
                exact hown r (List.mem_filter.mp hr).1
              split at hj
              · split at hj
                · cases hj; exact hbt
                · rename_i L' Ls hLs
                  rw [hLs] at ho'
                  exact OBC.joinAll hj (ho' L' List.mem_cons_self)
                    (fun L'' h' => ho' L'' (List.mem_cons_of_mem _ h'))
              · exact OBC.joinAll hj hbt ho'
            split at h
            · rename_i Γa pe hfu hfa
              have ha : OBC L M Γ0 Γa := (hΓj.shr (CtxShr.prune _)).shr (CtxShr.finUse hfu)
              have hpe : ∀ r ∈ pe, OBC L M Γ0 r.ctx :=
                OBC.finArrs hfa (ob_arrs_app hpass (hesc _ _))
              have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, OBC L M Γ0 r.ctx :=
                fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
              have hv := vok_tyOs (t := T) Ib.2.1
              repeat' (split at h)
              all_goals first | contradiction | (cases h; first
                | exact ⟨ha, hv, ob_arrs_app (ob_arrs_app A3 hpe) (hfin _)⟩
                | exact ⟨ha, hv, ob_arrs_app (ob_arrs_app A3 hpe) (by simp)⟩)
            · contradiction
        · contradiction
      · contradiction
  · contradiction

set_option maxHeartbeats 4000000 in
mutual
/-- `chk_outerBnd`: `check₂` of code giving a local outside its region (the bottom `L` levels) only
values naming no local inside it (`outerAsg`, `B` the inner names so far) keeps the region's outer
borrows naming outer levels only, a variant of an outer level only of a local's, and (above `M`,
where the free names resolve outside `[L, M)`) no level in `[L, M)`: in the context after, the
value, and every abort point's context. -/
theorem chk_outerBnd (hf : KW.Soundness.Frag p) : ∀ (e : Expr) {B : List String} {L M : Nat}
    {Γ0 Δ : Ctx} {o : Out}, codeS1 e = true → outerAsg B e = true → AsgH p B L Δ e →
    L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ → OBC L M Γ0 Δ → Hfv L M Δ (fv e) →
    chk p C Δ e = some o → OBOut L M Γ0 o
  | .unit _, _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h
  | .int .., _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h
  | .bool .., _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h
  | .str .., _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h
  | .coin _, _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hob, by simp, by simp⟩
  | .read _ (.var x), _, _, _, _, Δ, _, _, _, _, _, _, _, hob, hfv, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp, by simp⟩
      split
      · exact hob
      · exact hob.shr (CtxShr.disown x Δ)
    · split at h
      · cases h; exact ⟨hob, by simp, by simp⟩
      · contradiction
    · rename_i r hfr
      split at h
      · cases h; exact ⟨hob, vok_find hob (by simpa only [W2.fv] using hfv) hfr, by simp⟩
      · contradiction
    · contradiction
  | .read _ (.deref q), _, _, _, _, _, _, _, _, _, _, _, _, hob, hfv, h => by
    obtain ⟨u, os, hd, -, rfl⟩ := chk_deref h
    exact ⟨hob, vok_tyOs (vok_reach hob (derefPlace_vok hob (q := q)
      (by simpa only [W2.fv, W2.placeName] using hfv) hd)),
      by simp⟩
  | .borrow _ (.var x), _, _, _, _, _, _, _, _, _, _, _, _, hob, hfv, h => by
    simp only [chk] at h
    split at h
    · rename_i t os hb
      cases h
      refine ⟨hob, fun o ho => ?_, by simp⟩
      obtain ⟨n, a, hn, he, hl, hos⟩ := borrowPlace_var hb
      have hband := lvl_band (by simpa only [W2.fv, placeName] using hfv) hn he hl
      rcases hos o ho with rfl | ⟨r, rfl, hr⟩
      · exact ⟨fun k hk => by rcases hk with hk | hk <;> cases hk; exact hband, fun m hm => by cases hm⟩
      · exact (hob.ent he o hr).vok hband
    · contradiction
  | .let_ _ x ann init body, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have I := chk_outerBnd hf init hw.1.1.2 ho.1
      (hasg.sub (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1)
        (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact h.1)) hLM hM hcl hob
      (hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy) hi
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        obtain ⟨hM1, hcl1, hfv1⟩ := ob_next hi hM hcl hfv
        have hobb : OBC L M Γ0 ((x, bindE oi.ty oi.os) :: oi.ctx) := I.1.cons fun r hr o hor => by
          unfold bindE at hr; split at hr
          · simp only [Entry.ref.injEq] at hr; subst hr; exact (I.2.1 o hor).nok hLM hM1
          · cases hr
        have Ib := chk_outerBnd hf body hw.1.2 ho.2 (AsgH.let_ hf hi (by omega) hasg) hLM
          (by simp only [List.length_cons]; omega) (hcl1.cons (by omega)) hobb
          (hfv1.cons hM1 fun z hz => by
            by_cases hzx : z = x
            · exact .inl hzx
            · have hm : z ∈ (fv body).filter (· != x) := List.mem_filter.mpr ⟨hz, by simpa using hzx⟩
              exact .inr (by simp only [W2.fv]; exact List.mem_append_right _ hm)) hb
        refine ⟨(Ib.1.tail).shr (CtxShr.prune _), vok_tyOs Ib.2.1, ob_arrs_app I.2.2 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r' hr').tail'
      · contradiction
    · contradiction
  | .seq _ a b, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_outerBnd hf a hw.1.1 ho.1
      (hasg.sub (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1)
        (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact h.1)) hLM hM hcl hob
      (hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy) ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨hM1, hcl1, hfv1⟩ := ob_next ha' hM hcl hfv
      have Ib := chk_outerBnd hf b hw.1.2 ho.2
        (hasg.after hf ha' (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.2)
          (fun h => by simpa only [W4.argsIn, Bool.and_eq_true] using h)) hLM hM1 hcl1 I.1
        (hfv1.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_right _ hy) hb
      cases h
      exact ⟨Ib.1, Ib.2.1, ob_arrs_app I.2.2 Ib.2.2⟩
  | .if_ _ c t e, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have I := chk_outerBnd hf c hw.1.1.1 ho.1.1
      (hasg.sub (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1.1)
        (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact h.1.1)) hLM hM hcl hob
      (hfv.sub fun y hy => by simp only [W2.fv, List.mem_append]; exact .inl (.inl hy)) hc
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    obtain ⟨hM1, hcl1, hfv1⟩ := ob_next hc hM hcl hfv
    split at h
    · rename_i ot oe hot hoe
      have It := chk_outerBnd hf t hw.1.1.2 ho.1.2
        (hasg.after hf hc (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1.2)
          (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2⟩))
        hLM hM1 hcl1 I.1
        (hfv1.sub fun y hy => by simp only [W2.fv, List.mem_append]; exact .inl (.inr hy)) hot
      have Ie := chk_outerBnd hf e hw.1.2 ho.2
        (hasg.after hf hc (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.2)
          (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact ⟨h.1.1, h.2⟩))
        hLM hM1 hcl1 I.1
        (hfv1.sub fun y hy => by simp only [W2.fv, List.mem_append]; exact .inr hy) hoe
      have ha := ob_arrs_app (ob_arrs_app I.2.2 It.2.2) Ie.2.2
      split at h
      · cases h; exact ⟨Ie.1, Ie.2.1, ha⟩
      split at h
      · cases h; exact ⟨It.1, It.2.1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨It.1.join hj Ie.1, vok_app It.2.1 Ie.2.1, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_outerBnd hf a hw.1.1 ho.1
      (hasg.sub (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1)
        (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact h.1)) hLM hM hcl hob
      (hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy) ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨hM1, hcl1, hfv1⟩ := ob_next ha' hM hcl hfv
    have Ib := chk_outerBnd hf b hw.1.2 ho.2
      (hasg.after hf ha' (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.2)
        (fun h => by simpa only [W4.argsIn, Bool.and_eq_true] using h)) hLM hM1 hcl1 I.1
      (hfv1.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_right _ hy) hb
    have hA := ob_arrs_app I.2.2 Ib.2.2
    split at h
    · cases h; exact ⟨Ib.1, by simp, hA⟩
    split at h
    · contradiction
    · cases h; exact ⟨Ib.1, by simp, hA⟩
  | .structLit .., _, _, _, _, _, _, _, _, _, _, _, _, hob, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .destroy _ x, _, _, _, _, Δ, _, _, _, _, _, _, _, hob, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hob
        · exact hob.shr (CtxShr.disown x Δ)
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .discard _ x, _, _, _, _, Δ, _, _, _, _, _, _, _, hob, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨hob.shr (CtxShr.disown x Δ), by simp, by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, _, _, _, _, Δ, _, _, _, _, _, _, _, hob, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hob
        · exact hob.shr (CtxShr.disown x Δ)
      · contradiction
    · cases h; exact ⟨hob, by simp, by simp⟩
    · cases h; exact ⟨hob, by simp, by simp⟩
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .event _ a, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1] at hw
    simp only [outerAsg] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_outerBnd hf a hw ho (hasg.sub (fun h => by simpa only [asgs] using h)
      (fun h => by simpa only [W4.argsIn] using h)) hLM hM hcl hob (by simpa only [W2.fv] using hfv) ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
  | .assign _ (.var x) e, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    rcases hasg with hn | ⟨hbΔ, hB, hA⟩
    · simp [asgs] at hn
    have hAe : W4.argsIn (W4.sigOf p) e = true := by simpa only [W4.argsIn] using hA
    have hfe : Hfv L M Δ (fv e) := hfv.sub fun y hy => by
      simp only [W2.fv, placeName]; exact List.mem_cons_of_mem _ hy
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oe he
    have I := chk_outerBnd hf e hw.1.1.2 ho.2 (.inr ⟨hbΔ, hB, hAe⟩) hLM hM hcl hob hfe he
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    have hg := (KW.Soundness.chk_gle' e he).1
    have hp := ClsPw.of_gle hg
    have hfx : Hfv L M oe.ctx [x] := (hfv.pw hp).sub fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; simp only [W2.fv, placeName]; exact List.mem_cons_self
    split at h
    · rename_i n r hl hfr
      split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨(I.1.shr (CtxShr.killIn _ _ hk)).setOs x (fun n' hn' o hor => ?_), by simp, I.2.2⟩
        rw [lvl_pw (KW.Soundness.Ctx.Pw.killLe _ _ hk) x] at hn'
        have hent := KW.Soundness.Ctx.ent_of_find_lvl hfr hn'
        rcases lvl_band hfx hn' hent rfl with hlt | hge
        · -- an outer local: its value names only outer levels (`outerAsg`)
          have hxB : B.contains x = false := by
            cases hc : B.contains x
            · rfl
            · obtain ⟨k, hk, hkL⟩ := hB.2 x (List.contains_iff_mem.mp hc)
              rw [← lvl_pw hp] at hk; rw [hk] at hn'; cases hn'; omega
          have hall : ∀ y ∈ W2.fv e, B.contains y = false := by
            have := ho.1; rw [hxB, Bool.false_or, List.all_eq_true] at this
            intro y hy; simpa using this y hy
          have hfe' : Hfv L Δ.length Δ (fv e) := by
            intro y hy k hk h1 h2 a ha
            cases hla : locK a
            · rfl
            · have := hB.1 y k hk h1 a ha hla
              exact absurd (List.contains_iff_mem.mpr this) (by rw [hall y hy]; simp)
          have I' := chk_outerBnd hf e hw.1.1.2 ho.2 (.inr ⟨hbΔ, hB, hAe⟩) (by omega) (Nat.le_refl _)
            hcl (hob.lift (Nat.le_refl _)) hfe' he
          have hbo := (KW.Soundness.chk_bnd hf e he hAe hbΔ).2
          have hv := I'.2.1 o hor
          refine ⟨fun k hk => ⟨fun _ => ?_, fun h' => by omega⟩, hv.2⟩
          have hkb : k < Δ.length := hbo o hor k (by rcases hk with rfl | rfl <;> rfl)
          rcases hv.1 k hk with h' | h'
          · exact h'
          · omega
        · exact (I.2.1 o hor).nok hLM hge
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Ctx.written, Ctx.kill] at hk
        exact ⟨I.1.shr (CtxShr.killIn _ _ hk), by simp, I.2.2⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Ctx.reinit, Ctx.kill] at hk
        obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(I.1.shr (CtxShr.killIn _ _ hK)).shr (CtxShr.reown _ _), by simp, I.2.2⟩
    · contradiction
  | .call _ f _ caps args, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    have has : asgsL args = [] := List.isEmpty_iff.mp hw.2
    simp only [outerAsg] at ho
    simp only [chk] at h
    generalize hF : findFn p f = F at h
    cases F with
    | none => split at h <;> contradiction
    | some fd =>
      split at h <;> try contradiction
      split at h
      · split at h
        · contradiction
        rename_i Γ' arr dead aos hargs
        obtain ⟨h1, h2, h3⟩ := chkArgs_outerBnd hf args hw.1.2 has ho hLM hM hcl hob
          (by simpa only [W2.fv] using hfv) hargs
        split at h
        · cases h; exact ⟨h1, by simp, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := h1.shr (CtxShr.callUse hk)
        split at h
        · cases h
          exact ⟨hk1, vok_tyOs (vok_app (vok_reach hk1 h2) callBorrows_vok),
            ob_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    have has : asgsL args = [] := List.isEmpty_iff.mp hw.2
    simp only [outerAsg] at ho
    have hfa : Hfv L M Δ (fvs args) := by simpa only [W2.fv] using hfv
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_outerBnd hf args hw.1 has ho hLM hM hcl hob hfa hargs
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, vok_tyOs (vok_reach h1 h2),
                ob_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, vok_tyOs (vok_reach h1 h2), h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_outerBnd hf args hw.1 has ho hLM hM hcl hob hfa hargs
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := h1.shr (CtxShr.use hk)
          split at h
          · split at h
            · cases h
              exact ⟨hk1, vok_tyOs (vok_app (vok_reach hk1 h2) opOrigins_vok),
                ob_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, vok_tyOs (vok_app (vok_reach hk1 h2) opOrigins_vok), h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, guardSide, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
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
        -- the guarded code, in the context holding the locals the guard names
        have hph := ClsPw.hold (W2.fv g) Δ
        have hlh : (Δ.hold (W2.fv g)).length = Δ.length := by simp [Ctx.hold]
        have hasx : AsgH p B L (Δ.hold (W2.fv g)) x := by
          rcases hasg with h' | ⟨hbΔ, hB, hA⟩
          · exact .inl (by simp only [asgs, List.append_eq_nil_iff] at h'; exact h'.1)
          · simp only [W4.argsIn, Bool.and_eq_true] at hA
            exact .inr ⟨hbΔ.hold _, hB.pw hph, hA.1⟩
        have Ix := chk_outerBnd hf x hw.1.1 ho.1 hasx hLM (by rw [hlh]; exact hM) (hcl.pw hph)
          (hob.shr (CtxShr.hold _ Δ))
          ((hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy).pw hph) hx
        refine ⟨Ix.1.shr ((CtxShr.refl _).restore Δ), Ix.2.1, fun r' hr' => ?_⟩
        -- each record crossing the guard: the guard's run on it, its locals given back
        obtain ⟨r, hr, og, hog, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        have hgr := (KW.Soundness.chk_gle' x hx).2 r hr
        have hpr : ClsPw Δ (Ctx.restore r.ctx Δ).prune :=
          ((hph.trans (ClsPw.of_gle hgr)).trans (ClsPw.restore r.ctx Δ)).trans (ClsPw.prune _)
        have hlr : (Ctx.restore r.ctx Δ).prune.length = Δ.length := by
          simp only [Ctx.prune, List.length_map, restore_length]; rw [hgr.length, hlh]
        have hasgG : AsgH p B L (Ctx.restore r.ctx Δ).prune g := by
          rcases hasg with h' | ⟨hbΔ, hB, hA⟩
          · exact .inl (by simp only [asgs, List.append_eq_nil_iff] at h'; exact h'.2)
          · simp only [W4.argsIn, Bool.and_eq_true] at hA
            exact .inr ⟨KW.Soundness.Ctx.Bnd.prune_of
              (KW.Soundness.Ctx.GLe.restore _ hgr)
              (KW.Soundness.Ctx.HeldLe.restore _ ((KW.Soundness.chk_held x hx).2 r hr)) hbΔ,
              hB.pw hpr, hA.2⟩
        exact (chk_outerBnd hf g hw.1.2 ho.2 hasgG hLM (by rw [hlr]; exact hM)
          (hcl.pw hpr) (((Ix.2.2 r hr).shr ((CtxShr.refl _).restore Δ)).shr (CtxShr.prune _))
          ((hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_right _ hy).pw hpr) hog).1
  | .with_ l c hn caps (a :: as) body, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h =>
    with_outerBnd_cons hf (chk_outerBnd hf body) (chkArgs_outerBnd hf (a :: as)) hw ho hasg hLM hM
      hcl hob hfv h
  | .with_ _ c hn caps [] body, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γa0 aarr adead aos hargs
          obtain ⟨hΓa0, rfl, rfl, rfl⟩ : Γa0 = Δ ∧ aarr = [] ∧ adead = false ∧ aos = [] := by
            have := chkArgs_nilE hargs; simp only [Prod.mk.injEq] at this; exact this
          subst Γa0
          split at h
          · contradiction
          split at h
          · contradiction
          rename_i we hwe
          obtain ⟨hwr, hwk⟩ := withEntry_kind hwe
          split at h
          · rename_i T hd Γb arr bos hb
            have hasgb : AsgH p B L ((c, we) :: Δ) body := by
              rcases hasg with h' | ⟨hbΔ, hB, hA⟩
              · exact .inl (by simpa [asgs, asgsL] using h')
              · refine .inr ⟨hbΔ.pushI (fun r hr => absurd hr (hwr r))
                  (KW.Soundness.withEntry_reach_lt hbΔ.2 hwe), hB.cons (by omega)
                  (fun h' => by rw [hwk] at h'; cases h') (fun y hy => hy) (fun y hy => .inr hy),
                  by simpa [W4.argsIn, W4.argsIns] using hA⟩
            have Ib := chk_outerBnd hf body hw.1.2 ho.2 hasgb hLM (by simp only [List.length_cons]; omega)
              (hcl.cons (by omega)) (hob.cons fun r hr => absurd hr (hwr r))
              (hfv.cons hM fun z hz => by
                by_cases hzc : z = c
                · exact .inl hzc
                · exact .inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hz, by simpa using hzc⟩))) hb
            have hbt : OBC L M Γ0 Γb := Ib.1.tail'
            have hown : ∀ r ∈ arr, OBC L M Γ0 r.ctx.tail := fun r hr => (Ib.2.2 r hr).tail'
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, OBC L M Γ0 r.ctx :=
              fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, OBC L M Γ0 r.ctx :=
              fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
                rw [W2.escArrs_ctx hr]
                exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : OBC L M Γ0 Γj := by
                have ho' : ∀ L' ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), OBC L M Γ0 L' := by
                  intro L' hL'
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL'
                  exact hown r (List.mem_filter.mp hr).1
                split at hj
                · split at hj
                  · cases hj; exact hbt
                  · rename_i L' Ls hLs
                    rw [hLs] at ho'
                    exact OBC.joinAll hj (ho' L' List.mem_cons_self)
                      (fun L'' h' => ho' L'' (List.mem_cons_of_mem _ h'))
                · exact OBC.joinAll hj hbt ho'
              split at h
              · rename_i Γa pe hfu hfa
                have ha : OBC L M Γ0 Γa := (hΓj.shr (CtxShr.prune _)).shr (CtxShr.finUse hfu)
                have hpe : ∀ r ∈ pe, OBC L M Γ0 r.ctx :=
                  OBC.finArrs hfa (ob_arrs_app hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, OBC L M Γ0 r.ctx :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                have hv := vok_tyOs (t := T) Ib.2.1
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, hv, ob_arrs_app (ob_arrs_app (by simp) hpe) (hfin _)⟩
                  | exact ⟨ha, hv, ob_arrs_app (ob_arrs_app (by simp) hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    have has : asgsL args = [] := List.isEmpty_iff.mp hw.2
    simp only [outerAsg] at ho
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    obtain ⟨h1, -, h3⟩ := chkArgs_outerBnd hf args hw.1 has ho hLM hM hcl hob
      (by simpa only [W2.fv] using hfv) hr
    exact ⟨h1, by simp, h3⟩
  | .match_ _ none x pats bodies, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have I := chk_outerBnd hf x hw.1.1.2 ho.1
      (hasg.sub (fun h => by simp only [asgs, List.append_eq_nil_iff] at h; exact h.1)
        (fun h => by simp only [W4.argsIn, Bool.and_eq_true] at h; exact h.1)) hLM hM hcl hob
      (hfv.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_left _ hy) hx
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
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
        | nil => simp only at h; cases h; exact ⟨I.1, by simp, I.2.2⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          obtain ⟨hM1, hcl1, hfv1⟩ := ob_next hx hM hcl hfv
          have hasgA : asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd ox.ctx ∧ HBn B L ox.ctx ∧
              W4.argsIns (W4.sigOf p) bodies = true) := by
            rcases hasg with h' | ⟨hbΔ, hB, hA'⟩
            · exact .inl (by simp only [asgs, List.append_eq_nil_iff] at h'; exact h'.2)
            · simp only [W4.argsIn, Bool.and_eq_true] at hA'
              exact .inr ⟨(KW.Soundness.chk_bnd hf x hx hA'.1 hbΔ).1,
                hB.pw (ClsPw.of_gle (KW.Soundness.chk_gle' x hx).1), hA'.2⟩
          have hj' := joinArms_ob hj (armOuts_outerBnd hf pats bodies hw.1.2 ho.2 hasgA hLM hM1 hcl1 I.1
            (hfv1.sub fun y hy => by simp only [W2.fv]; exact List.mem_append_right _ hy) hA)
          exact ⟨hj'.1, hj'.2.1, ob_arrs_app I.2.2 hj'.2.2⟩
    · contradiction
  | .abort _ x, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codeS1] at hw
    simp only [outerAsg] at ho
    have hax := hasg.sub (fun h => by simpa only [asgs] using h) (fun h => by simpa only [W4.argsIn] using h)
    have hfx : Hfv L M Δ (fv x) := by simpa only [W2.fv] using hfv
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      have I := chk_outerBnd hf x hw ho hax hLM hM hcl hob hfx hx
      split at h
      · cases h; exact ⟨I.1, by simp, I.2.2⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨I.1, by simp, ob_arrs_app I.2.2 fun r hr => by rw [List.mem_singleton.mp hr]; exact I.1⟩
      · contradiction
  | .assign _ (.selfField _) _, _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .assign _ (.field ..) _, _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .read _ (.field ..), _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .borrow _ (.selfField _), _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .borrow _ (.deref _), _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .borrow _ (.field ..), _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .resume .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .cancel .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .queue .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .push .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .pop .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .dropEmpty .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .destroyCaps .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .fieldLit .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .project .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _
  | .new .., _, _, _, _, _, _, hw, _, _, _, _, _, _, _, _ => by simp [codeS1] at hw
  | .read _ (.selfField f), _, _, _, _, Δ, _, _, _, _, _, _, _, hob, _, h => by
    obtain ⟨_, _, _, -, -, -, harr, hos, hc⟩ := chk_selfField h
    refine ⟨?_, by simp [hos], by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hob
    · exact OBC.shr (CtxShr.setField f false Δ) hob
  | .assign _ (.deref q) e, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [outerAsg] at ho
    have hae := hasg.sub (fun h => by simpa only [asgs] using h) (fun h => by simpa only [W4.argsIn] using h)
    have hfe : Hfv L M Δ (fv e) := hfv.sub fun y hy => by
      simp only [W2.fv, placeName]; exact List.mem_cons_of_mem _ hy
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oe hoe
    have I := chk_outerBnd hf e he ho hae hLM hM hcl hob hfe hoe
    repeat' (split at h)
    all_goals first | contradiction | (cases h; exact ⟨I.1, by simp, I.2.2⟩) | (
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨I.1.shr (CtxShr.killSharedIn _ _ hk), by simp, I.2.2⟩)
  | .match_ _ (some m) x pats bodies, B, L, M, Γ0, Δ, _, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [outerAsg, Bool.and_eq_true] at ho
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en sos nu hmp
    obtain ⟨n, a, hn, he, hl, rfl⟩ := matchPlace_var hmp
    have hband := lvl_band (hfv.sub fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz; simp only [W2.fv]
      exact List.mem_append_left _ List.mem_cons_self) hn he hl
    have hsos : ∀ o ∈ [Node.loc n, .variant n none], VOk L M Γ0 o := by
      intro o ho'
      refine ⟨fun k hk => ?_, fun m hm hmL => ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
        rcases ho' with rfl | rfl <;> rcases hk with hk | hk <;> cases hk <;> exact hband
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
        rcases ho' with rfl | rfl <;> cases hm
        obtain ⟨a0, ha0, hc0⟩ := hcl n hmL a he
        exact ⟨a0, ha0, hc0.trans hl⟩
    split at h
    · contradiction
    rename_i en' hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Δ en' m [Node.loc n, .variant n none] pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hob, by simp, by simp⟩
      | cons o os =>
        have hasgA : asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧
            W4.argsIns (W4.sigOf p) bodies = true) := by
          rcases hasg with h' | ⟨hbΔ, hB, hA'⟩
          · exact .inl (by simpa [asgs] using h')
          · exact .inr ⟨hbΔ, hB, by simpa [W4.argsIn] using hA'⟩
        exact joinArms_ob h (armRefs_outerBnd hf pats bodies hbw ho.2 hasgA hLM hM hcl hob
          (hfv.sub fun z hz => by simp only [W2.fv]; exact List.mem_append_right _ hz) hsos
          (fun o ho' m hm => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
            rcases ho' with rfl | rfl <;> cases hm <;> exact lvl_lt hn) hA)

theorem chkArgs_outerBnd (hf : KW.Soundness.Frag p) : ∀ (es : List Expr) {B : List String}
    {L M : Nat} {Γ0 Δ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
    codesS1 es = true → asgsL es = [] → outerAsgL B es = true →
    L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ → OBC L M Γ0 Δ → Hfv L M Δ (fvs es) →
    chkArgs p C Δ done ts es = some r →
    OBC L M Γ0 r.1 ∧ (∀ n ∈ r.2.2.2, VOk L M Γ0 n) ∧ ∀ a ∈ r.2.1, OBC L M Γ0 a.ctx
  | [], _, _, _, _, Δ, _, ts, _, _, _, _, _, _, _, hob, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hob, by simp, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, B, L, M, Γ0, Δ, done, ts, _, hw, ha, ho, hLM, hM, hcl, hob, hfv, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [asgsL, List.append_eq_nil_iff] at ha
    simp only [outerAsgL, Bool.and_eq_true] at ho
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o hoe
      have I := chk_outerBnd hf e hw.1 ho.1 (.inl ha.1) hLM hM hcl hob
        (hfv.sub fun y hy => by simp only [W2.fvs]; exact List.mem_append_left _ hy) hoe
      obtain ⟨hM1, hcl1, hfv1⟩ := ob_next hoe hM hcl hfv
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨I.1, by simp, I.2.2⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r' Γ' arr dead os hr
          have G := chkArgs_outerBnd hf es hw.2 ha.2 ho.2 hLM (by simp only [List.length_cons]; omega)
            (hcl1.cons (by omega)) (I.1.cons fun r hr o' ho' => by
              simp only [Entry.ref.injEq] at hr; subst hr; exact (I.2.1 o' ho').nok hLM hM1)
            (hfv1.cons hM1 fun z hz => .inr (by simp only [W2.fvs]; exact List.mem_append_right _ hz)) hr
          have hl := (KW.Soundness.chkArgs_gle es hr).length
          simp only [List.length_cons] at hl
          split at h
          · cases h
            refine ⟨G.1.tail, vok_app (fun o' ho' => (G.1.1 r' rfl o' ho').vok (.inr (by omega))) G.2.1,
              ob_arrs_app I.2.2 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact (G.2.2 x' hx').tail'
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have G := chkArgs_outerBnd hf es hw.2 ha.2 ho.2 hLM hM1 hcl1 I.1
            (hfv1.sub fun z hz => by simp only [W2.fvs]; exact List.mem_append_right _ hz) hr
          cases h
          exact ⟨G.1, G.2.1, ob_arrs_app I.2.2 G.2.2⟩

theorem armOuts_outerBnd (hf : KW.Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr)
    {B : List String} {L M : Nat} {Γ0 Δ : Ctx} {en : EnumDecl} {os : List Out},
    codesS1 bodies = true → outerAsgArms B pats bodies = true →
    (asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧ W4.argsIns (W4.sigOf p) bodies = true)) →
    L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ → OBC L M Γ0 Δ → Hfv L M Δ (armsFv pats bodies) →
    W2.armOuts p C Δ en pats bodies = some os → ∀ x ∈ os, OBOut L M Γ0 x
  | [], [], _, _, _, _, _, _, os, _, _, _, _, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h; subst h; intro x hx; simp at hx
  | pat :: pats, body :: bodies, B, L, M, Γ0, Δ, en, os, hw, ho, hasg, hLM, hM, hcl, hob, hfv, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [outerAsgArms, Bool.and_eq_true] at ho
    simp only [W2.armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob'
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hnames := armBinds_names hbs
    have hfvb : Hfv L M (pushBinds bs Δ) (fv body) := Hfv.pushF bs hM
      (hfv.sub fun y hy => by simp only [W2.armsFv]; exact List.mem_append_left _ hy) fun y hy => by
        by_cases hb : y ∈ bs.map (·.1)
        · exact .inl hb
        · refine .inr (List.mem_filter.mpr ⟨hy, ?_⟩)
          by_cases hu : y = "_"
          · simp [hu]
          · have : ¬ pat.binders.any (·.1 == y) = true := fun ha => hb ((hnames y).2
              (List.mem_filter.mpr ⟨by
                obtain ⟨b, hb', he⟩ := List.any_eq_true.mp ha
                exact List.mem_map.mpr ⟨b, hb', by simpa using he⟩, by simpa using hu⟩))
            simp [this]
    have hasgb : AsgH p ((pat.binders.map (·.1)).filter (· != "_") ++ B) L (pushBinds bs Δ) body := by
      rcases hasg with h' | ⟨hbΔ, hB, hA⟩
      · exact .inl (by simp only [asgsL, List.append_eq_nil_iff] at h'; exact h'.1)
      · simp only [W4.argsIns, Bool.and_eq_true] at hA
        exact .inr ⟨KW.Soundness.Ctx.Bnd.pushBinds bs hbΔ, HBn.pushF bs (by omega) hB fun y => by
          rw [List.mem_append, hnames y], hA.1⟩
    have Ib := chk_outerBnd hf body hw.1 ho.1 hasgb hLM (by unfold pushBinds; rw [pushF_length]; omega)
      (ClsEq.pushF bs (by omega) hcl) (OBC.pushBinds bs hob) hfvb hob'
    have hd := CtxShr.pushBinds_drop bs Δ
    have hasg' : asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧
        W4.argsIns (W4.sigOf p) bodies = true) :=
      hasg.imp (fun h' => by simp only [asgsL, List.append_eq_nil_iff] at h'; exact h'.2)
        fun ⟨a, b, c⟩ => ⟨a, b, by simp only [W4.argsIns, Bool.and_eq_true] at c; exact c.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, vok_tyOs Ib.2.1, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ', List.length_reverse]
        exact (Ib.1.drop bs.length).shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r0 hr0).drop bs.length
    · exact armOuts_outerBnd hf pats bodies hw.2 ho.2 hasg' hLM hM hcl hob
        (hfv.sub fun y hy => by simp only [W2.armsFv]; exact List.mem_append_right _ hy) hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_outerBnd (hf : KW.Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr)
    {B : List String} {L M : Nat} {Γ0 Δ : Ctx} {en : EnumDecl} {mt : Bool} {sos : List Node}
    {os : List Out},
    codesS1 bodies = true → outerAsgArms B pats bodies = true →
    (asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧ W4.argsIns (W4.sigOf p) bodies = true)) →
    L ≤ M → M ≤ Δ.length → ClsEq L Γ0 Δ → OBC L M Γ0 Δ → Hfv L M Δ (armsFv pats bodies) →
    (∀ o ∈ sos, VOk L M Γ0 o) → KW.Soundness.OsBnd Δ.length sos →
    W2.armRefs p C Δ en mt sos pats bodies = some os → ∀ x ∈ os, OBOut L M Γ0 x
  | [], [], _, _, _, _, _, _, _, _, os, _, _, _, _, _, _, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h; subst h; intro x hx; simp at hx
  | pat :: pats, body :: bodies, B, L, M, Γ0, Δ, en, mt, sos, os, hw, ho, hasg, hLM, hM, hcl, hob, hfv,
      hsos, hsb, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [outerAsgArms, Bool.and_eq_true] at ho
    simp only [W2.armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob'
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have hnames := armBinds_names hbs
    have hfvb : Hfv L M (pushRefs mt sos bs Δ) (fv body) := Hfv.pushF bs hM
      (hfv.sub fun y hy => by simp only [W2.armsFv]; exact List.mem_append_left _ hy) fun y hy => by
        by_cases hb : y ∈ bs.map (·.1)
        · exact .inl hb
        · refine .inr (List.mem_filter.mpr ⟨hy, ?_⟩)
          by_cases hu : y = "_"
          · simp [hu]
          · have : ¬ pat.binders.any (·.1 == y) = true := fun ha => hb ((hnames y).2
              (List.mem_filter.mpr ⟨by
                obtain ⟨b, hb', he⟩ := List.any_eq_true.mp ha
                exact List.mem_map.mpr ⟨b, hb', by simpa using he⟩, by simpa using hu⟩))
            simp [this]
    have hasgb : AsgH p ((pat.binders.map (·.1)).filter (· != "_") ++ B) L (pushRefs mt sos bs Δ) body := by
      rcases hasg with h' | ⟨hbΔ, hB, hA⟩
      · exact .inl (by simp only [asgsL, List.append_eq_nil_iff] at h'; exact h'.1)
      · simp only [W4.argsIns, Bool.and_eq_true] at hA
        exact .inr ⟨bnd_pushRefs mt bs hbΔ hsb, HBn.pushF bs (by omega) hB fun y => by
          rw [List.mem_append, hnames y], hA.1⟩
    have Ib := chk_outerBnd hf body hw.1 ho.1 hasgb hLM (by unfold pushRefs; rw [pushF_length]; omega)
      (ClsEq.pushF bs (by omega) hcl) (OBC.pushRefs mt bs hLM hM hsos hob) hfvb hob'
    have hd := CtxShr.pushRefs_drop mt sos bs Δ
    have hasg' : asgsL bodies = [] ∨ (KW.Soundness.Ctx.Bnd Δ ∧ HBn B L Δ ∧
        W4.argsIns (W4.sigOf p) bodies = true) :=
      hasg.imp (fun h' => by simp only [asgsL, List.append_eq_nil_iff] at h'; exact h'.2)
        fun ⟨a, b, c⟩ => ⟨a, b, by simp only [W4.argsIns, Bool.and_eq_true] at c; exact c.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, vok_tyOs Ib.2.1, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ', List.length_reverse]
        exact (Ib.1.drop bs.length).shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r0 hr0).drop bs.length
    · exact armRefs_outerBnd hf pats bodies hw.2 ho.2 hasg' hLM hM hcl hob
        (hfv.sub fun y hy => by simp only [W2.armsFv]; exact List.mem_append_right _ hy) hsos hsb hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

end chk

section read
variable {L M : Nat} {Γ0 : Ctx}

/-- `OBC` from what each borrow holds at its level. -/
theorem OBC.of_ent : ∀ {Γ : Ctx}, (∀ n r, Γ.ent n = some (.ref r) → ∀ o ∈ r.os, NOk L M Γ0 n o) →
    OBC L M Γ0 Γ
  | [], _ => trivial
  | (y, e) :: Γ, h => ⟨fun r hr o ho => h Γ.length r (by rw [ent_cons_top, hr]) o ho,
    OBC.of_ent fun n r hn o ho => h n r (by rw [ent_cons_lt (ent_lt hn)]; exact hn) o ho⟩

/-- In a context within the outer part, every borrow names outer levels only. -/
theorem OBC.mem_lt : ∀ {Γ : Ctx}, OBC L M Γ0 Γ → Γ.length ≤ L →
    ∀ y r, (y, Entry.ref r) ∈ Γ → ∀ k, LvIn k r.os → k < L
  | [], _, _ => fun _ _ h => by cases h
  | (z, e) :: Γ, ⟨h1, h2⟩, hl => fun y r hm k hk => by
    simp only [List.length_cons] at hl
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      rcases hk with hk | hk
      · exact ((h1 r rfl _ hk).1 k (.inl rfl)).1 (by omega)
      · exact ((h1 r rfl _ hk).1 k (.inr rfl)).1 (by omega)
    · exact OBC.mem_lt h2 (by omega) y r hm k hk

/-- Every borrow's variant of an outer level is of a local's entry there. -/
theorem OBC.mem_vl : ∀ {Γ : Ctx}, OBC L M Γ0 Γ → ∀ y r, (y, Entry.ref r) ∈ Γ → ∀ m,
    Node.variant m none ∈ r.os → m < L → ∃ a, Γ0.ent m = some a ∧ locK a = true
  | [], _ => fun _ _ h => by cases h
  | (z, e) :: Γ, ⟨h1, h2⟩ => fun y r hm m hv hlt => by
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact (h1 r rfl _ hv).2 m rfl hlt
    · exact OBC.mem_vl h2 y r hm m hv hlt

end read

/-! ## Variants stay locals' (G2 (c), `chk_varBnd`)

`check₂` keeps every borrow's variant of a level of a region's outer part one of a local's level,
whatever the code assigns: a `with` body may give an outer local a value naming an inner local
(G2 (c)), so its outer borrows may name inner levels, but `match &x` makes the only variant
nodes, of a local's level, and the outer levels keep their entries' classes (`ClsEq`). -/
/-- What a borrow may hold in a region whose outer part is the bottom `L` levels: a variant of an
outer level only of a local's (in `Γ0`, the region's outer part). -/
def VBN (L : Nat) (Γ0 : Ctx) (o : Node) : Prop :=
  ∀ m, o = .variant m none → m < L → ∃ a, Γ0.ent m = some a ∧ locK a = true

/-- Every borrow of the context holds `VBN` nodes. -/
def VBC (L : Nat) (Γ0 : Ctx) : Ctx → Prop
  | [] => True
  | (_, e) :: Γ => (∀ r, e = .ref r → ∀ o ∈ r.os, VBN L Γ0 o) ∧ VBC L Γ0 Γ

section basics
variable {L : Nat} {Γ0 : Ctx}

theorem VBN.of_notVar {o : Node} (h : ∀ m, o ≠ .variant m none) : VBN L Γ0 o :=
  fun m hm => absurd hm (h m)

theorem vbn_stale : VBN L Γ0 .stale := VBN.of_notVar fun _ h => by cases h

theorem vbn_loc (n : Nat) : VBN L Γ0 (.loc n) := VBN.of_notVar fun _ h => by cases h

theorem vbn_state (m : Nat) : VBN L Γ0 (.state m) := VBN.of_notVar fun _ h => by cases h

theorem VBC.tail {y : String} {e : Entry} {Γ : Ctx} (h : VBC L Γ0 ((y, e) :: Γ)) : VBC L Γ0 Γ :=
  h.2

theorem VBC.tail' : ∀ {Γ : Ctx}, VBC L Γ0 Γ → VBC L Γ0 Γ.tail
  | [], _ => trivial
  | (_, _) :: _, h => h.2

theorem VBC.cons {y : String} {e : Entry} {Γ : Ctx}
    (he : ∀ r, e = .ref r → ∀ o ∈ r.os, VBN L Γ0 o) (h : VBC L Γ0 Γ) :
    VBC L Γ0 ((y, e) :: Γ) := ⟨he, h⟩

theorem VBC.drop : ∀ (k : Nat) {Γ : Ctx}, VBC L Γ0 Γ → VBC L Γ0 (Γ.drop k)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, (_, _) :: _, h => VBC.drop k h.2

theorem VBC.ent : ∀ {Γ : Ctx}, VBC L Γ0 Γ → ∀ {n : Nat} {r : RefE}, Γ.ent n = some (.ref r) →
    ∀ o ∈ r.os, VBN L Γ0 o
  | [], _, n, r, hn => by simp [Ctx.ent] at hn
  | (y, e) :: Γ, ⟨h1, h2⟩, n, r, hn => by
    rw [KW.Soundness.Ctx.ent_cons] at hn
    split at hn
    · exact VBC.ent h2 hn
    · split at hn
      · cases hn; exact h1 r rfl
      · cases hn

/-- A context that only kills or keeps borrows keeps `VBC`. -/
theorem VBC.shr : ∀ {Γ Γ' : Ctx}, CtxShr Γ Γ' → VBC L Γ0 Γ → VBC L Γ0 Γ'
  | [], [], _, _ => trivial
  | (_, a) :: Γ, (_, b) :: Γ', ⟨_, hs, hp⟩, ⟨h1, h2⟩ => by
    refine ⟨fun r' hb o ho => ?_, VBC.shr hp h2⟩
    rcases hs r' hb o ho with rfl | ⟨r, rfl, hr⟩
    · exact vbn_stale
    · exact h1 r rfl o hr
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem VBC.join {p : Program} : ∀ {A B J : Ctx}, Ctx.join p A B = some J → VBC L Γ0 A →
    VBC L Γ0 B → VBC L Γ0 J
  | [], [], J, h, _, _ => by simp only [Ctx.join, Option.some.injEq] at h; subst h; trivial
  | (y, a) :: A, (z, b) :: B, J, h, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩ => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e J' he hJ
        cases h
        refine ⟨fun r' hr o ho => ?_, VBC.join hJ ha2 hb2⟩
        subst hr
        obtain ⟨ra, rb, rfl, rfl, hab⟩ := join_ref he
        rcases hab o ho with hm | hm
        · exact ha1 ra rfl o hm
        · exact hb1 rb rfl o hm
      · cases h
    · cases h
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [Ctx.join] at h

theorem VBC.joinAll {p : Program} : ∀ {Γ J : Ctx} {Ls : List Ctx}, joinAll p Γ Ls = some J →
    VBC L Γ0 Γ → (∀ L' ∈ Ls, VBC L Γ0 L') → VBC L Γ0 J
  | Γ, J, [], h, hΓ, _ => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, J, L' :: Ls, h, hΓ, hL => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact VBC.joinAll h (hΓ.join hJ' (hL L' List.mem_cons_self))
        (fun L'' h' => hL L'' (List.mem_cons_of_mem _ h'))
    · cases h

/-- An assignment's write keeps `VBC` when the value holds `VBN` nodes. -/
theorem VBC.setOs (x : String) {os : List Node} (hv : ∀ o ∈ os, VBN L Γ0 o) : ∀ {Γ : Ctx},
    VBC L Γ0 Γ → VBC L Γ0 (Γ.setOs x os)
  | [], _ => trivial
  | (y, e) :: Γ, ⟨h1, h2⟩ => by
    simp only [Ctx.setOs]
    split
    · refine ⟨fun r' hr o ho => ?_, h2⟩
      cases e with
      | ref r =>
        simp only [Entry.ref.injEq] at hr; subst hr
        exact hv o ho
      | _ => exact h1 r' hr o ho
    · exact ⟨h1, VBC.setOs x hv h2⟩

/-- Entries pushed on top by a fold of cons. -/
theorem VBC.pushF {f : String × Ty → Entry} : ∀ (bs : List (String × Ty)) {Γ : Ctx},
    (∀ b ∈ bs, ∀ r, f b = .ref r → ∀ o ∈ r.os, VBN L Γ0 o) →
    VBC L Γ0 Γ → VBC L Γ0 (bs.foldl (fun Γ b => (b.1, f b) :: Γ) Γ)
  | [], _, _, h => h
  | b :: bs, Γ, hf, h => by
    simp only [List.foldl_cons]
    exact VBC.pushF bs (fun b' hb' => hf b' (List.mem_cons_of_mem _ hb'))
      ⟨fun r hr o ho => hf b List.mem_cons_self r hr o ho, h⟩

theorem VBC.pushBinds (bs : List (String × Ty)) {Γ : Ctx} (h : VBC L Γ0 Γ) :
    VBC L Γ0 (pushBinds bs Γ) :=
  VBC.pushF (f := fun b => Entry.loc b.2 true) bs (fun _ _ _r hr => nomatch hr) h

theorem VBC.pushRefs (mt : Bool) {os : List Node} (bs : List (String × Ty)) {Γ : Ctx}
    (ho : ∀ o ∈ os, VBN L Γ0 o) (h : VBC L Γ0 Γ) : VBC L Γ0 (pushRefs mt os bs Γ) :=
  VBC.pushF (f := fun b => Entry.ref ⟨.ref b.2, os, mt, false⟩) bs
    (fun _ _ r hr o hm => by simp only [Entry.ref.injEq] at hr; subst hr; exact ho o hm) h

/-- What a value reaches through a context holding `VBC` borrows is `VBN` when the value is. -/
theorem vbn_reach {Γ : Ctx} {os : List Node} (h : VBC L Γ0 Γ) (ho : ∀ o ∈ os, VBN L Γ0 o) :
    ∀ o ∈ Γ.reach os, VBN L Γ0 o :=
  KW.Soundness.Ctx.reachF_ind (VBN L Γ0) (fun _ _ _ he o hor => h.ent he o hor) _ _ ho

/-- What a name's borrow holds is `VBN`. -/
theorem vbn_find {Δ : Ctx} {x : String} {r : RefE} (h : VBC L Γ0 Δ)
    (hf : Δ.find x = some (.ref r)) : ∀ o ∈ r.os, VBN L Γ0 o := by
  obtain ⟨k, -, he⟩ := find_lvl hf
  exact h.ent he
end basics

section places
variable {L : Nat} {Γ0 : Ctx} {p : Program}

theorem vbn_tyOs {t : Ty} {os : List Node} (h : ∀ o ∈ os, VBN L Γ0 o) :
    ∀ o ∈ tyOs t os, VBN L Γ0 o := by
  unfold tyOs; split
  · exact h
  · intro o ho; cases ho

/-- `&x` of a local: what it borrows is the local's level or what that entry borrows. -/
theorem derefPlace_vbn {Γ : Ctx} (hob : VBC L Γ0 Γ) :
    ∀ {q : Place} {t : Ty} {os : List Node}, derefPlace p Γ q = some (t, os) → ∀ o ∈ os, VBN L Γ0 o
  | .var x, t, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i r hf
      split at h
      · cases h; exact vbn_find hob hf
      · contradiction
    · contradiction
  | .deref q, t, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i u os0 hq
      cases h
      exact vbn_reach hob (derefPlace_vbn hob (q := q) hq)
    · contradiction
  | .selfField _, _, _, h | .field .., _, _, h => by simp [derefPlace] at h

end places
/-- What a check keeps: its context, its value, its abort points' contexts. -/
def VBOut (L : Nat) (Γ0 : Ctx) (o : Out) : Prop :=
  VBC L Γ0 o.ctx ∧ (∀ n ∈ o.os, VBN L Γ0 n) ∧ ∀ r ∈ o.arr, VBC L Γ0 r.ctx

section chk
variable {p : Program} {C : Cert} {L : Nat} {Γ0 : Ctx}

theorem vb_arrs_app {A B : List Arr} (ha : ∀ r ∈ A, VBC L Γ0 r.ctx) (hb : ∀ r ∈ B, VBC L Γ0 r.ctx) :
    ∀ r ∈ A ++ B, VBC L Γ0 r.ctx :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem vbn_app {A B : List Node} (ha : ∀ o ∈ A, VBN L Γ0 o) (hb : ∀ o ∈ B, VBN L Γ0 o) :
    ∀ o ∈ A ++ B, VBN L Γ0 o :=
  fun o ho => (List.mem_append.mp ho).elim (ha o) (hb o)

/-- The facts a later part reads off an earlier part's check. -/
theorem vb_next {Δ : Ctx} {a : Expr} {oa : Out} (hc : chk p C Δ a = some oa)
    (hL : L ≤ Δ.length) (hcl : ClsEq L Γ0 Δ) : L ≤ oa.ctx.length ∧ ClsEq L Γ0 oa.ctx := by
  have hg := (KW.Soundness.chk_gle' a hc).1
  exact ⟨by rw [hg.length]; exact hL, hcl.pw (ClsPw.of_gle hg)⟩

theorem joinOut_vb {a b j : Out} (ha : VBOut L Γ0 a) (hb : VBOut L Γ0 b)
    (h : W2.joinOut p a b = some j) : VBOut L Γ0 j := by
  unfold W2.joinOut at h
  have harr := vb_arrs_app ha.2.2 hb.2.2
  split at h
  · cases h; exact ⟨hb.1, hb.2.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, ha.2.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hJ hb.1, vbn_app ha.2.1 hb.2.1, harr⟩

theorem joinArms_vb : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, VBOut L Γ0 x) → VBOut L Γ0 j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_vb h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_vb (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem callBorrows_vbn {C : Cert} {f : String} {caps : List String} {Γ : Ctx} :
    ∀ o ∈ W2.callBorrows C f caps Γ, VBN L Γ0 o := by
  intro o ho
  simp only [W2.callBorrows, List.mem_flatMap] at ho
  obtain ⟨j, -, ho⟩ := ho
  split at ho
  · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vbn_state m
  · cases ho

theorem opOrigins_vbn {Γ : Ctx} {i : InstE} {l : Nat} {op : String} {k : Kind} :
    ∀ o ∈ W2.opOrigins Γ i l op k, VBN L Γ0 o := by
  intro o ho
  unfold W2.opOrigins at ho
  split at ho
  · split at ho
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vbn_state m
    · rcases List.mem_append.mp ho with ho | ho
      · split at ho
        · rw [List.mem_singleton.mp ho]; exact vbn_state l
        · cases ho
      · split at ho
        · obtain ⟨m, -, rfl⟩ := List.mem_map.mp ho; exact vbn_state m
        · cases ho
  · rw [List.mem_singleton.mp ho]; exact vbn_state l

theorem VBC.finArrs {hd : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, VBC L Γ0 r.ctx) →
      ∀ r ∈ rs', VBC L Γ0 r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L' rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha r List.mem_cons_self).shr (CtxShr.finUse hL)
      · exact VBC.finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

set_option maxHeartbeats 4000000 in
/-- Slice B stub: `chk_varBnd` of a `with` with arguments, given the statement for its body
(`ihb`) and for its arguments (`chkArgs_varBnd`, `iha`). -/
theorem with_varBnd_cons {l : Nat} {c hn : String} {caps : List String} {a : Expr}
    {as : List Expr} {body : Expr} {L : Nat} {Γ0 Δ : Ctx} {o : Out}
    (ihb : ∀ {L : Nat} {Γ0 Δ : Ctx} {o : Out}, codeS1 body = true → L ≤ Δ.length →
      ClsEq L Γ0 Δ → VBC L Γ0 Δ → chk p C Δ body = some o → VBOut L Γ0 o)
    (iha : ∀ {L : Nat} {Γ0 Δ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      codesS1 (a :: as) = true → L ≤ Δ.length → ClsEq L Γ0 Δ → VBC L Γ0 Δ →
      chkArgs p C Δ done ts (a :: as) = some r →
      VBC L Γ0 r.1 ∧ (∀ n ∈ r.2.2.2, VBN L Γ0 n) ∧ ∀ x ∈ r.2.1, VBC L Γ0 x.ctx)
    (hw : codeS1 (.with_ l c hn caps (a :: as) body) = true) (hL : L ≤ Δ.length)
    (hcl : ClsEq L Γ0 Δ) (hob : VBC L Γ0 Δ)
    (h : chk p C Δ (.with_ l c hn caps (a :: as) body) = some o) : VBOut L Γ0 o := by
  obtain ⟨has, -, -, hwb, -⟩ := codeS1_with.mp hw
  simp only [chk] at h
  split at h
  · split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        rename_i Γa0 aarr adead aos hargs
        obtain ⟨A1, -, A3⟩ := iha has hL hcl hob hargs
        have hg0 := KW.Soundness.chkArgs_gle (p := p) (C := C) _ hargs
        have hp0 := ClsPw.of_gle hg0
        have hL0 : L ≤ Γa0.length := by rw [hg0.length]; exact hL
        split at h
        · cases h; exact ⟨A1, by simp, A3⟩
        split at h
        · contradiction
        rename_i we hwe
        obtain ⟨hwr, -⟩ := withEntry_kind hwe
        split at h
        · rename_i T hd Γb arr bos hb
          have Ib := ihb hwb (by simp only [List.length_cons]; omega)
            ((hcl.pw hp0).cons hL0) (A1.cons fun r hr => absurd hr (hwr r)) hb
          have hbt : VBC L Γ0 Γb := Ib.1.tail'
          have hown : ∀ r ∈ arr, VBC L Γ0 r.ctx.tail := fun r hr => (Ib.2.2 r hr).tail'
          have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, VBC L Γ0 r.ctx :=
            fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
          have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, VBC L Γ0 r.ctx :=
            fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
          split at h
          · contradiction
          · rename_i Γj hj
            have hΓj : VBC L Γ0 Γj := by
              have ho' : ∀ L' ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), VBC L Γ0 L' := by
                intro L' hL'
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL'
                exact hown r (List.mem_filter.mp hr).1
              split at hj
              · split at hj
                · cases hj; exact hbt
                · rename_i L' Ls hLs
                  rw [hLs] at ho'
                  exact VBC.joinAll hj (ho' L' List.mem_cons_self)
                    (fun L'' h' => ho' L'' (List.mem_cons_of_mem _ h'))
              · exact VBC.joinAll hj hbt ho'
            split at h
            · rename_i Γa pe hfu hfa
              have ha : VBC L Γ0 Γa := (hΓj.shr (CtxShr.prune _)).shr (CtxShr.finUse hfu)
              have hpe : ∀ r ∈ pe, VBC L Γ0 r.ctx :=
                VBC.finArrs hfa (vb_arrs_app hpass (hesc _ _))
              have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, VBC L Γ0 r.ctx :=
                fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
              have hv := vbn_tyOs (t := T) Ib.2.1
              repeat' (split at h)
              all_goals first | contradiction | (cases h; first
                | exact ⟨ha, hv, vb_arrs_app (vb_arrs_app A3 hpe) (hfin _)⟩
                | exact ⟨ha, hv, vb_arrs_app (vb_arrs_app A3 hpe) (by simp)⟩)
            · contradiction
        · contradiction
      · contradiction
  · contradiction

set_option maxHeartbeats 4000000 in
mutual
/-- `chk_varBnd`: `check₂` keeps every borrow's variant of an outer level (below `L`, the region's
outer part `Γ0`) one of a local's level: in the context after, the value, and every abort point's
context. -/
theorem chk_varBnd : ∀ (e : Expr) {L : Nat} {Γ0 Δ : Ctx} {o : Out}, codeS1 e = true →
    L ≤ Δ.length → ClsEq L Γ0 Δ → VBC L Γ0 Δ → chk p C Δ e = some o → VBOut L Γ0 o
  | .unit _, _, _, _, _, _, _, _, hob, h
  | .int .., _, _, _, _, _, _, _, hob, h
  | .bool .., _, _, _, _, _, _, _, hob, h
  | .str .., _, _, _, _, _, _, _, hob, h
  | .coin _, _, _, _, _, _, _, _, hob, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hob, by simp, by simp⟩
  | .read _ (.var x), _, _, Δ, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp, by simp⟩
      split
      · exact hob
      · exact hob.shr (CtxShr.disown x Δ)
    · split at h
      · cases h; exact ⟨hob, by simp, by simp⟩
      · contradiction
    · rename_i r hfr
      split at h
      · cases h; exact ⟨hob, vbn_find hob hfr, by simp⟩
      · contradiction
    · contradiction
  | .read _ (.deref q), _, _, _, _, _, _, _, hob, h => by
    obtain ⟨u, os, hd, -, rfl⟩ := chk_deref h
    exact ⟨hob, vbn_tyOs (vbn_reach hob (derefPlace_vbn hob hd)), by simp⟩
  | .borrow _ (.var x), _, _, _, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · rename_i t os hb
      cases h
      refine ⟨hob, fun o ho => ?_, by simp⟩
      obtain ⟨n, a, -, he, -, hos⟩ := borrowPlace_var hb
      rcases hos o ho with rfl | ⟨r, rfl, hr⟩
      · exact vbn_loc n
      · exact hob.ent he o hr
    · contradiction
  | .let_ _ x ann init body, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have I := chk_varBnd init hw.1.1.2 hL hcl hob hi
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        obtain ⟨hL1, hcl1⟩ := vb_next hi hL hcl
        have hobb : VBC L Γ0 ((x, bindE oi.ty oi.os) :: oi.ctx) := I.1.cons fun r hr o hor => by
          unfold bindE at hr; split at hr
          · simp only [Entry.ref.injEq] at hr; subst hr; exact I.2.1 o hor
          · cases hr
        have Ib := chk_varBnd body hw.1.2 (by simp only [List.length_cons]; omega)
          (hcl1.cons hL1) hobb hb
        refine ⟨(Ib.1.tail).shr (CtxShr.prune _), vbn_tyOs Ib.2.1, vb_arrs_app I.2.2 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r' hr').tail'
      · contradiction
    · contradiction
  | .seq _ a b, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_varBnd a hw.1.1 hL hcl hob ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨hL1, hcl1⟩ := vb_next ha' hL hcl
      have Ib := chk_varBnd b hw.1.2 hL1 hcl1 I.1 hb
      cases h
      exact ⟨Ib.1, Ib.2.1, vb_arrs_app I.2.2 Ib.2.2⟩
  | .if_ _ c t e, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    have I := chk_varBnd c hw.1.1.1 hL hcl hob hc
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    obtain ⟨hL1, hcl1⟩ := vb_next hc hL hcl
    split at h
    · rename_i ot oe hot hoe
      have It := chk_varBnd t hw.1.1.2 hL1 hcl1 I.1 hot
      have Ie := chk_varBnd e hw.1.2 hL1 hcl1 I.1 hoe
      have ha := vb_arrs_app (vb_arrs_app I.2.2 It.2.2) Ie.2.2
      split at h
      · cases h; exact ⟨Ie.1, Ie.2.1, ha⟩
      split at h
      · cases h; exact ⟨It.1, It.2.1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨It.1.join hj Ie.1, vbn_app It.2.1 Ie.2.1, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_varBnd a hw.1.1 hL hcl hob ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨hL1, hcl1⟩ := vb_next ha' hL hcl
    have Ib := chk_varBnd b hw.1.2 hL1 hcl1 I.1 hb
    have hA := vb_arrs_app I.2.2 Ib.2.2
    split at h
    · cases h; exact ⟨Ib.1, by simp, hA⟩
    split at h
    · contradiction
    · cases h; exact ⟨Ib.1, by simp, hA⟩
  | .structLit .., _, _, _, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .destroy _ x, _, _, Δ, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hob
        · exact hob.shr (CtxShr.disown x Δ)
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .discard _ x, _, _, Δ, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨hob.shr (CtxShr.disown x Δ), by simp, by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, _, _, Δ, _, _, _, _, hob, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp, by simp⟩
        split
        · exact hob
        · exact hob.shr (CtxShr.disown x Δ)
      · contradiction
    · cases h; exact ⟨hob, by simp, by simp⟩
    · cases h; exact ⟨hob, by simp, by simp⟩
    · cases h; exact ⟨hob, by simp, by simp⟩
    · contradiction
  | .event _ a, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    have I := chk_varBnd a hw hL hcl hob ha'
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · contradiction
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
  | .assign _ (.var x) e, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oe he
    have I := chk_varBnd e hw.1.1.2 hL hcl hob he
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨(I.1.shr (CtxShr.killIn _ _ hk)).setOs x I.2.1, by simp, I.2.2⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Ctx.written, Ctx.kill] at hk
        exact ⟨I.1.shr (CtxShr.killIn _ _ hk), by simp, I.2.2⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Ctx.reinit, Ctx.kill] at hk
        obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(I.1.shr (CtxShr.killIn _ _ hK)).shr (CtxShr.reown _ _), by simp, I.2.2⟩
    · contradiction
  | .call _ f _ caps args, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    generalize hF : findFn p f = F at h
    cases F with
    | none => split at h <;> contradiction
    | some fd =>
      split at h <;> try contradiction
      split at h
      · split at h
        · contradiction
        rename_i Γ' arr dead aos hargs
        obtain ⟨h1, h2, h3⟩ := chkArgs_varBnd args hw.1.2 hL hcl hob hargs
        split at h
        · cases h; exact ⟨h1, by simp, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := h1.shr (CtxShr.callUse hk)
        split at h
        · cases h
          exact ⟨hk1, vbn_tyOs (vbn_app (vbn_reach hk1 h2) callBorrows_vbn),
            vb_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_varBnd args hw.1 hL hcl hob hargs
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, vbn_tyOs (vbn_reach h1 h2),
                vb_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, vbn_tyOs (vbn_reach h1 h2), h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_varBnd args hw.1 hL hcl hob hargs
          split at h
          · cases h; exact ⟨h1, by simp, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := h1.shr (CtxShr.use hk)
          split at h
          · split at h
            · cases h
              exact ⟨hk1, vbn_tyOs (vbn_app (vbn_reach hk1 h2) opOrigins_vbn),
                vb_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, vbn_tyOs (vbn_app (vbn_reach hk1 h2) opOrigins_vbn), h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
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
        -- the guarded code, in the context holding the locals the guard names
        have hph := ClsPw.hold (W2.fv g) Δ
        have hlh : (Δ.hold (W2.fv g)).length = Δ.length := by simp [Ctx.hold]
        have Ix := chk_varBnd x hw.1.1 (by rw [hlh]; exact hL) (hcl.pw hph)
          (hob.shr (CtxShr.hold _ Δ)) hx
        refine ⟨Ix.1.shr ((CtxShr.refl _).restore Δ), Ix.2.1, fun r' hr' => ?_⟩
        -- each record crossing the guard: the guard's run on it, its locals given back
        obtain ⟨r, hr, og, hog, -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        have hgr := (KW.Soundness.chk_gle' x hx).2 r hr
        have hpr : ClsPw Δ (Ctx.restore r.ctx Δ).prune :=
          ((hph.trans (ClsPw.of_gle hgr)).trans (ClsPw.restore r.ctx Δ)).trans (ClsPw.prune _)
        have hlr : (Ctx.restore r.ctx Δ).prune.length = Δ.length := by
          simp only [Ctx.prune, List.length_map, restore_length]; rw [hgr.length, hlh]
        exact (chk_varBnd g hw.1.2 (by rw [hlr]; exact hL) (hcl.pw hpr)
          (((Ix.2.2 r hr).shr ((CtxShr.refl _).restore Δ)).shr (CtxShr.prune _)) hog).1
  | .with_ l c hn caps (a :: as) body, L, Γ0, Δ, _, hw, hL, hcl, hob, h =>
    with_varBnd_cons (chk_varBnd body) (chkArgs_varBnd (a :: as)) hw hL hcl hob h
  | .with_ _ c hn caps [] body, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γa0 aarr adead aos hargs
          obtain ⟨hΓa0, rfl, rfl, rfl⟩ : Γa0 = Δ ∧ aarr = [] ∧ adead = false ∧ aos = [] := by
            have := chkArgs_nilE hargs; simp only [Prod.mk.injEq] at this; exact this
          subst Γa0
          split at h
          · contradiction
          split at h
          · contradiction
          rename_i we hwe
          obtain ⟨hwr, -⟩ := withEntry_kind hwe
          split at h
          · rename_i T hd Γb arr bos hb
            have Ib := chk_varBnd body hw.1.2 (by simp only [List.length_cons]; omega)
              (hcl.cons hL) (hob.cons fun r hr => absurd hr (hwr r)) hb
            have hbt : VBC L Γ0 Γb := Ib.1.tail'
            have hown : ∀ r ∈ arr, VBC L Γ0 r.ctx.tail := fun r hr => (Ib.2.2 r hr).tail'
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, VBC L Γ0 r.ctx :=
              fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, VBC L Γ0 r.ctx :=
              fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
                rw [W2.escArrs_ctx hr]
                exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : VBC L Γ0 Γj := by
                have ho' : ∀ L' ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), VBC L Γ0 L' := by
                  intro L' hL'
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL'
                  exact hown r (List.mem_filter.mp hr).1
                split at hj
                · split at hj
                  · cases hj; exact hbt
                  · rename_i L' Ls hLs
                    rw [hLs] at ho'
                    exact VBC.joinAll hj (ho' L' List.mem_cons_self)
                      (fun L'' h' => ho' L'' (List.mem_cons_of_mem _ h'))
                · exact VBC.joinAll hj hbt ho'
              split at h
              · rename_i Γa pe hfu hfa
                have ha : VBC L Γ0 Γa := (hΓj.shr (CtxShr.prune _)).shr (CtxShr.finUse hfu)
                have hpe : ∀ r ∈ pe, VBC L Γ0 r.ctx :=
                  VBC.finArrs hfa (vb_arrs_app hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, VBC L Γ0 r.ctx :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                have hv := vbn_tyOs (t := T) Ib.2.1
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, hv, vb_arrs_app (vb_arrs_app (by simp) hpe) (hfin _)⟩
                  | exact ⟨ha, hv, vb_arrs_app (vb_arrs_app (by simp) hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    obtain ⟨h1, -, h3⟩ := chkArgs_varBnd args hw.1 hL hcl hob hr
    exact ⟨h1, by simp, h3⟩
  | .match_ _ none x pats bodies, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    have I := chk_varBnd x hw.1.1.2 hL hcl hob hx
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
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
        | nil => simp only at h; cases h; exact ⟨I.1, by simp, I.2.2⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          obtain ⟨hL1, hcl1⟩ := vb_next hx hL hcl
          have hj' := joinArms_vb hj (armOuts_varBnd pats bodies hw.1.2 hL1 hcl1 I.1 hA)
          exact ⟨hj'.1, hj'.2.1, vb_arrs_app I.2.2 hj'.2.2⟩
    · contradiction
  | .abort _ x, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    simp only [codeS1] at hw
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      have I := chk_varBnd x hw hL hcl hob hx
      split at h
      · cases h; exact ⟨I.1, by simp, I.2.2⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨I.1, by simp, vb_arrs_app I.2.2 fun r hr => by rw [List.mem_singleton.mp hr]; exact I.1⟩
      · contradiction
  | .assign _ (.deref q) e, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    -- `*b = e` (S2b): the value's context, unchanged
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oe hoe
    have I := chk_varBnd e he hL hcl hob hoe
    split at h
    · cases h; exact ⟨I.1, by simp, I.2.2⟩
    repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨I.1, by simp, I.2.2⟩) | (
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨I.1.shr (CtxShr.killSharedIn _ _ hk), by simp, I.2.2⟩)
  | .assign _ (.selfField _) _, _, _, _, _, hw, _, _, _, _
  | .assign _ (.field ..) _, _, _, _, _, hw, _, _, _, _
  | .read _ (.field ..), _, _, _, _, hw, _, _, _, _
  | .borrow _ (.selfField _), _, _, _, _, hw, _, _, _, _
  | .borrow _ (.deref _), _, _, _, _, hw, _, _, _, _
  | .borrow _ (.field ..), _, _, _, _, hw, _, _, _, _
  | .resume .., _, _, _, _, hw, _, _, _, _
  | .cancel .., _, _, _, _, hw, _, _, _, _
  | .queue .., _, _, _, _, hw, _, _, _, _
  | .push .., _, _, _, _, hw, _, _, _, _
  | .pop .., _, _, _, _, hw, _, _, _, _
  | .dropEmpty .., _, _, _, _, hw, _, _, _, _
  | .destroyCaps .., _, _, _, _, hw, _, _, _, _
  | .fieldLit .., _, _, _, _, hw, _, _, _, _
  | .project .., _, _, _, _, hw, _, _, _, _
  | .new .., _, _, _, _, hw, _, _, _, _ => by simp [codeS1] at hw
  | .read _ (.selfField f), _, _, Δ, _, _, _, _, hob, h => by
    obtain ⟨_, _, _, -, -, -, harr, hos, hc⟩ := chk_selfField h
    refine ⟨?_, by simp [hos], by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hob
    · exact VBC.shr (CtxShr.setField f false Δ) hob
  | .match_ _ (some _) x pats bodies, L, Γ0, Δ, _, hw, hL, hcl, hob, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [chk] at h
    split at h
    · contradiction
    rename_i en sos nu hmp
    obtain ⟨n, a, -, he, hl, rfl⟩ := matchPlace_var hmp
    have hsos : ∀ o ∈ [Node.loc n, .variant n none], VBN L Γ0 o := by
      intro o ho' m hm hmL
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho'
      rcases ho' with rfl | rfl <;> cases hm
      obtain ⟨a0, ha0, hc0⟩ := hcl n hmL a he
      exact ⟨a0, ha0, hc0.trans hl⟩
    split at h
    · contradiction
    rename_i en' hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Δ en' _ [Node.loc n, .variant n none] pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hob, by simp, by simp⟩
      | cons o os =>
        exact joinArms_vb h (armRefs_varBnd pats bodies hbw hL hcl hob hsos hA)

theorem chkArgs_varBnd : ∀ (es : List Expr) {L : Nat} {Γ0 Δ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, codesS1 es = true →
    L ≤ Δ.length → ClsEq L Γ0 Δ → VBC L Γ0 Δ → chkArgs p C Δ done ts es = some r →
    VBC L Γ0 r.1 ∧ (∀ n ∈ r.2.2.2, VBN L Γ0 n) ∧ ∀ a ∈ r.2.1, VBC L Γ0 a.ctx
  | [], _, _, Δ, _, ts, _, _, _, _, hob, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hob, by simp, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, L, Γ0, Δ, done, ts, _, hw, hL, hcl, hob, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o hoe
      have I := chk_varBnd e hw.1 hL hcl hob hoe
      obtain ⟨hL1, hcl1⟩ := vb_next hoe hL hcl
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨I.1, by simp, I.2.2⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r' Γ' arr dead os hr
          have G := chkArgs_varBnd es hw.2 (by simp only [List.length_cons]; omega)
            (hcl1.cons hL1) (I.1.cons fun r hr o' ho' => by
              simp only [Entry.ref.injEq] at hr; subst hr; exact I.2.1 o' ho') hr
          split at h
          · cases h
            refine ⟨G.1.tail, vbn_app (fun o' ho' => G.1.1 r' rfl o' ho') G.2.1,
              vb_arrs_app I.2.2 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact (G.2.2 x' hx').tail'
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          have G := chkArgs_varBnd es hw.2 hL1 hcl1 I.1 hr
          cases h
          exact ⟨G.1, G.2.1, vb_arrs_app I.2.2 G.2.2⟩

theorem armOuts_varBnd : ∀ (pats : List Pat) (bodies : List Expr) {L : Nat} {Γ0 Δ : Ctx}
    {en : EnumDecl} {os : List Out}, codesS1 bodies = true →
    L ≤ Δ.length → ClsEq L Γ0 Δ → VBC L Γ0 Δ →
    W2.armOuts p C Δ en pats bodies = some os → ∀ x ∈ os, VBOut L Γ0 x
  | [], [], _, _, _, _, os, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h; subst h; intro x hx; simp at hx
  | pat :: pats, body :: bodies, L, Γ0, Δ, en, os, hw, hL, hcl, hob, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armOuts] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob'
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have Ib := chk_varBnd body hw.1 (by rw [pushF_length]; omega)
      (ClsEq.pushF bs hL hcl) (VBC.pushBinds bs hob) hob'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, vbn_tyOs Ib.2.1, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ', List.length_reverse]
        exact (Ib.1.drop bs.length).shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r0 hr0).drop bs.length
    · exact armOuts_varBnd pats bodies hw.2 hL hcl hob hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_varBnd : ∀ (pats : List Pat) (bodies : List Expr) {L : Nat} {Γ0 Δ : Ctx}
    {en : EnumDecl} {mt : Bool} {sos : List Node} {os : List Out}, codesS1 bodies = true →
    L ≤ Δ.length → ClsEq L Γ0 Δ → VBC L Γ0 Δ → (∀ o ∈ sos, VBN L Γ0 o) →
    W2.armRefs p C Δ en mt sos pats bodies = some os → ∀ x ∈ os, VBOut L Γ0 x
  | [], [], _, _, _, _, _, _, os, _, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h; subst h; intro x hx; simp at hx
  | pat :: pats, body :: bodies, L, Γ0, Δ, en, mt, sos, os, hw, hL, hcl, hob, hsos, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W2.armRefs] at h
    split at h
    · contradiction
    rename_i bs hbs
    split at h
    · contradiction
    rename_i ob hob'
    split at h
    · contradiction
    rename_i Γ' hΓ'
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i os' hos'
    cases h
    have Ib := chk_varBnd body hw.1 (by rw [pushF_length]; omega)
      (ClsEq.pushF bs hL hcl) (VBC.pushRefs mt bs hsos hob) hob'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, vbn_tyOs Ib.2.1, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ', List.length_reverse]
        exact (Ib.1.drop bs.length).shr (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        exact (Ib.2.2 r0 hr0).drop bs.length
    · exact armRefs_varBnd pats bodies hw.2 hL hcl hob hsos hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

end chk

section read
variable {L : Nat} {Γ0 : Ctx}

/-- `VBC` from what each borrow holds. -/
theorem VBC.of_ent : ∀ {Γ : Ctx}, (∀ n r, Γ.ent n = some (.ref r) → ∀ o ∈ r.os, VBN L Γ0 o) →
    VBC L Γ0 Γ
  | [], _ => trivial
  | (y, e) :: Γ, h => ⟨fun r hr o ho => h Γ.length r (by rw [ent_cons_top, hr]) o ho,
    VBC.of_ent fun n r hn o ho => h n r (by rw [ent_cons_lt (ent_lt hn)]; exact hn) o ho⟩

/-- Every borrow's variant of an outer level is of a local's entry there. -/
theorem VBC.mem_vl : ∀ {Γ : Ctx}, VBC L Γ0 Γ → ∀ y r, (y, Entry.ref r) ∈ Γ → ∀ m,
    Node.variant m none ∈ r.os → m < L → ∃ a, Γ0.ent m = some a ∧ locK a = true
  | [], _ => fun _ _ h => by cases h
  | (z, e) :: Γ, ⟨h1, h2⟩ => fun y r hm m hv hlt => by
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h1 r rfl _ hv m rfl hlt
    · exact VBC.mem_vl h2 y r hm m hv hlt

end read

end KW.Refine
