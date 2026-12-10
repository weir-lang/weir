/-
`check₂` of W₂ code only kills borrows (decision 2480): a borrow local's origins after it are some
of those it had, or dead (`Shrinks`), since a kill makes them `[.stale]` and a join unions two
such; W₂ code assigns none. So a borrow local of W₂ code that borrows nothing alive keeps borrowing
nothing alive (`chk_shrinks`), which `chk_tys` reads of a `raise` clause's body.
-/
module

public import KW.Soundness.Static
public import KW.Refine.S1Code

@[expose] public section

namespace KW.Refine
open KW.W2

/-- Entry `b`, later than `a`, borrows nothing `a` did not borrow, but what is dead. -/
def Shrinks (a b : Entry) : Prop :=
  ∀ r', b = .ref r' → ∀ n ∈ r'.os, n = .stale ∨ ∃ r, a = .ref r ∧ n ∈ r.os

/-- `Shrinks` entry by entry, the later context second. -/
abbrev CtxShr (Γ Γ' : Ctx) : Prop := KW.Soundness.Ctx.Pw Shrinks Γ Γ'

theorem Shrinks.refl (e : Entry) : Shrinks e e := fun r' h _ hn => .inr ⟨r', h, hn⟩

theorem Shrinks.trans {a b c : Entry} (hab : Shrinks a b) (hbc : Shrinks b c) : Shrinks a c := by
  intro r'' hc n hn
  rcases hbc r'' hc n hn with hs | ⟨r', hb, hn'⟩
  · exact .inl hs
  · exact hab r' hb n hn'

theorem Shrinks.kill (r : RefE) : Shrinks (.ref r) (.ref r.kill) := by
  intro r' h n hn
  cases h
  simp only [RefE.kill, List.mem_singleton] at hn
  exact .inl hn

/-- An entry that is no borrow borrows nothing. -/
theorem Shrinks.of_noRef {a b : Entry} (hb : ∀ r, b ≠ .ref r) : Shrinks a b :=
  fun r' h => absurd h (hb r')

theorem Shrinks.disown (e : Entry) : Shrinks e e.disown := by
  cases e with
  | ref r =>
    simp only [Entry.disown]
    split
    · exact Shrinks.refl _
    · exact Shrinks.kill r
  | selfS h own =>
    cases own with
    | none => exact Shrinks.refl _
    | some fs => exact Shrinks.of_noRef fun r h => by simp [Entry.disown] at h
  | loc t o => exact Shrinks.of_noRef fun r h => by simp [Entry.disown] at h
  | _ => exact Shrinks.refl _

theorem Shrinks.hold (e : Entry) : Shrinks e e.hold := by
  cases e with
  | loc t o =>
    cases o
    · exact Shrinks.refl _
    · exact Shrinks.of_noRef fun r h => by simp [Entry.hold] at h
  | _ => exact Shrinks.refl _

theorem Shrinks.restore {x a : Entry} (h : Shrinks x a) (b : Entry) : Shrinks x (a.restore b) := by
  cases a with
  | held t =>
    cases b with
    | loc u o => exact Shrinks.of_noRef fun r h => by simp [Entry.restore] at h
    | _ => exact h
  | _ => exact h

/-- A join is a borrow only of two borrows, and borrows what either does. -/
theorem join_ref {p : Program} {a b : Entry} {r' : RefE} (h : Entry.join p a b = some (.ref r')) :
    ∃ ra rb, a = .ref ra ∧ b = .ref rb ∧ ∀ n ∈ r'.os, n ∈ ra.os ∨ n ∈ rb.os := by
  unfold Entry.join at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (simp at h; done)
    | (cases h; exact ⟨_, _, rfl, rfl, fun n hn => by simpa [List.mem_eraseDups] using hn⟩)

theorem Shrinks.join {p : Program} {x a b e : Entry} (ha : Shrinks x a) (hb : Shrinks x b)
    (h : Entry.join p a b = some e) : Shrinks x e := by
  intro r' he n hn
  subst he
  obtain ⟨ra, rb, rfl, rfl, hab⟩ := join_ref h
  rcases hab n hn with hn | hn
  · exact ha ra rfl n hn
  · exact hb rb rfl n hn

namespace CtxShr

theorem refl (Γ : Ctx) : CtxShr Γ Γ := KW.Soundness.Ctx.Pw.refl Shrinks.refl Γ

theorem trans : ∀ {Γ Δ Θ : Ctx}, CtxShr Γ Δ → CtxShr Δ Θ → CtxShr Γ Θ
  | [], [], [], _, _ => trivial
  | (_, _) :: _, (_, _) :: _, (_, _) :: _, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩ =>
    ⟨h1.trans g1, h2.trans g2, trans h3 g3⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => absurd h id
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => absurd h id

theorem tail {x : String} {a : Entry} {Γ : Ctx} : ∀ {L : Ctx}, CtxShr ((x, a) :: Γ) L →
    CtxShr Γ L.tail
  | [], h => absurd h id
  | (_, _) :: _, h => h.2.2

theorem drop : ∀ (k : Nat) {Γ L : Ctx}, CtxShr Γ L → CtxShr (Γ.drop k) (L.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, (_, _) :: _, (_, _) :: _, h => drop k h.2.2
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => absurd h id

theorem map {F : String × Entry → String × Entry} (hF : ∀ y e, (F (y, e)).1 = y ∧ Shrinks e (F (y, e)).2)
    (Γ : Ctx) : CtxShr Γ (Γ.map F) :=
  KW.Soundness.Ctx.Pw.of_map hF Γ

theorem disown (x : String) : ∀ Γ : Ctx, CtxShr Γ (Γ.disown x)
  | [] => trivial
  | (y, e) :: Γ => by
    simp only [Ctx.disown]
    split
    · exact ⟨rfl, Shrinks.disown e, refl Γ⟩
    · exact ⟨rfl, Shrinks.refl e, disown x Γ⟩

theorem hold (H : List String) (Γ : Ctx) : CtxShr Γ (Γ.hold H) :=
  map (fun y e => ⟨rfl, by dsimp only; split; exact Shrinks.hold e; exact Shrinks.refl e⟩) Γ

/-- Moving a field of `finally`'s `self` changes no borrow (slice B). -/
theorem setField (f : String) (b : Bool) (Γ : Ctx) : CtxShr Γ (Γ.setField f b) := by
  unfold Ctx.setField
  refine map (fun y e => ?_) Γ
  cases e with
  | selfS h o => cases o <;> exact ⟨rfl, Shrinks.of_noRef fun r h => by cases h⟩
  | _ => exact ⟨rfl, Shrinks.refl _⟩

theorem prune (Γ : Ctx) : CtxShr Γ Γ.prune :=
  map (fun y e => by
    cases e with
    | ref r =>
      dsimp only
      split
      · exact ⟨rfl, Shrinks.kill r⟩
      · exact ⟨rfl, Shrinks.refl _⟩
    | _ => exact ⟨rfl, Shrinks.refl _⟩) Γ

theorem restore : ∀ {X A : Ctx}, CtxShr X A → ∀ Δ : Ctx, CtxShr X (Ctx.restore A Δ)
  | [], [], _, Δ => by cases Δ <;> trivial
  | _ :: _, (y, a) :: A, h, [] => by simp only [Ctx.restore]; exact h
  | (_, _) :: X, (y, a) :: A, ⟨h1, h2, h3⟩, (_, b) :: Δ =>
    ⟨h1, h2.restore b, restore h3 Δ⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => absurd h id

theorem join {p : Program} : ∀ {X A B J : Ctx}, CtxShr X A → CtxShr X B → Ctx.join p A B = some J →
    CtxShr X J
  | [], [], [], J, _, _, h => by simp only [Ctx.join, Option.some.injEq] at h; subst h; trivial
  | (_, _) :: X, (y, a) :: A, (z, b) :: B, J, ⟨ha1, ha2, ha3⟩, ⟨_, hb2, hb3⟩, h => by
    simp only [Ctx.join] at h
    split at h
    · split at h
      · rename_i e r he hr
        cases h
        exact ⟨ha1, ha2.join hb2 he, join ha3 hb3 hr⟩
      · cases h
    · cases h
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => absurd h id
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => absurd h id

theorem joinAll {p : Program} : ∀ {X Γ : Ctx} {Ls : List Ctx} {J : Ctx}, CtxShr X Γ →
    (∀ L ∈ Ls, CtxShr X L) → joinAll p Γ Ls = some J → CtxShr X J
  | X, Γ, [], J, hΓ, _, h => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | X, Γ, L :: Ls, J, hΓ, hL, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact joinAll (hΓ.join (hL L List.mem_cons_self) hJ')
        (fun L' h' => hL L' (List.mem_cons_of_mem _ h')) h
    · cases h

theorem killIn (Δ : Ctx) (bad : Node → Bool) : ∀ {Γ Γ' : Ctx}, Ctx.killIn Δ bad Γ = some Γ' →
    CtxShr Γ Γ'
  | [], Γ', h => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, Shrinks.kill r, killIn Δ bad hL⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Shrinks.refl _, killIn Δ bad hL⟩
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Shrinks.refl _, killIn Δ bad hL⟩

theorem killSharedIn (Δ : Ctx) (bad : Node → Bool) : ∀ {Γ Γ' : Ctx},
    Ctx.killSharedIn Δ bad Γ = some Γ' → CtxShr Γ Γ'
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, Shrinks.kill r, killSharedIn Δ bad hL⟩
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, Shrinks.refl _, killSharedIn Δ bad hL⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, Shrinks.refl _, killSharedIn Δ bad hL⟩

theorem use {p : Program} {Γ Γ' : Ctx} {E : List Nat} {hs : List Node}
    (h : Γ.use p E hs = some Γ') : CtxShr Γ Γ' := by
  unfold Ctx.use at h
  split at h
  · cases h
  · exact killIn Γ _ h

theorem callUse {p : Program} {C : Cert} {Γ Γ' : Ctx} {f : String} {caps : List String}
    {hs : List Node} (h : W2.callUse p C Γ f caps hs = some Γ') : CtxShr Γ Γ' := by
  dsimp only [W2.callUse] at h
  split at h
  · cases h
  · exact use h

theorem finUse {p : Program} {hd : HandlerDecl} {caps : List String} {Γ Γ' : Ctx}
    {hs : List Node} (h : W2.finUse p hd caps Γ hs = some Γ') : CtxShr Γ Γ' := by
  unfold W2.finUse at h
  split at h
  · cases h; exact refl Γ
  · exact use h

theorem finArrs {p : Program} {hd : HandlerDecl} {caps : List String} {X : Ctx} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, CtxShr X r.ctx) →
      ∀ r ∈ rs', CtxShr X r.ctx
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (ha r List.mem_cons_self).trans (finUse hL)
      · exact finArrs hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) x hx
    · cases hf

theorem pushBinds_drop : ∀ (bs : List (String × Ty)) (Γ : Ctx), (pushBinds bs Γ).drop bs.length = Γ
  | [], Γ => by simp [pushBinds]
  | b :: bs, Γ => by
    rw [show pushBinds (b :: bs) Γ = pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ) from rfl,
      List.length_cons, ← List.drop_drop, pushBinds_drop bs]
    rfl

theorem popBinds_drop {p : Program} {t : Ty} : ∀ (L : List (String × Ty)) {Δ Γ' : Ctx},
    popBinds p t L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', h => by simp only [popBinds, Option.some.injEq] at h; simp [h]
  | (y, u) :: L, Δ, Γ', h => by
    match Δ, h with
    | [], h => simp [popBinds] at h
    | (z, e) :: Δ, h =>
      cases e with
      | loc v own =>
        simp only [popBinds] at h
        split at h
        · simpa using popBinds_drop L h
        · contradiction
      | _ => simp [popBinds] at h

theorem pushRefs_drop (mt : Bool) (os : List Node) :
    ∀ (bs : List (String × Ty)) (Γ : Ctx), (pushRefs mt os bs Γ).drop bs.length = Γ
  | [], Γ => by simp [pushRefs]
  | b :: bs, Γ => by
    rw [show pushRefs mt os (b :: bs) Γ =
        pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ) from rfl,
      List.length_cons, ← List.drop_drop, pushRefs_drop mt os bs]
    rfl

theorem popRefs_drop : ∀ (L : List (String × Ty)) {Δ Γ' : Ctx},
    popRefs L Δ = some Γ' → Γ' = Δ.drop L.length
  | [], Δ, Γ', h => by simp only [popRefs, Option.some.injEq] at h; simp [h]
  | (y, u) :: L, Δ, Γ', h => by
    match Δ, h with
    | [], h => simp [popRefs] at h
    | (z, e) :: Δ, h =>
      cases e with
      | ref r =>
        simp only [popRefs] at h
        split at h
        · simpa using popRefs_drop L h
        · contradiction
      | _ => simp [popRefs] at h

end CtxShr

/-- `killSharedIn` turns borrow locals dead, nothing else (`Soundness.Ctx.Pw.killLe`'s copy). -/
theorem pw_killSharedLe (Δ : Ctx) (bad : Node → Bool) :
    ∀ {Γ Γ' : Ctx}, Ctx.killSharedIn Δ bad Γ = some Γ' → Soundness.Ctx.Pw Soundness.Entry.KillLe Γ Γ'
  | [], Γ', h => by simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; trivial
  | (y, e) :: Γ, Γ', h => by
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · contradiction
        · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨rfl, .inr ⟨r, rfl, rfl⟩, pw_killSharedLe Δ bad hR⟩
      · obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl, .inl rfl, pw_killSharedLe Δ bad hR⟩
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rfl, .inl rfl, pw_killSharedLe Δ bad hR⟩

theorem shr_arrs_app {X : Ctx} {A B : List Arr} (ha : ∀ r ∈ A, CtxShr X r.ctx)
    (hb : ∀ r ∈ B, CtxShr X r.ctx) : ∀ r ∈ A ++ B, CtxShr X r.ctx :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

/-- `match &y` of a local: its binders' origins are the local and its variant node. -/
theorem matchPlace_var_os {p : Program} {Γ : Ctx} {mt : Bool} {y en : String}
    {sos : List Node} {nu : Bool} (h : matchPlace p Γ mt (.var y) = some (en, sos, nu)) :
    ∃ n, Γ.lvl y = some n ∧ sos = [.loc n, .variant n none] := by
  simp only [matchPlace] at h
  split at h
  · split at h
    · cases h; exact ⟨_, ‹_›, rfl⟩
    · contradiction
  · cases h; exact ⟨_, ‹_›, rfl⟩
  · contradiction

/-- What an outcome keeps of `X`: its context and its abort points' contexts shrink from it. -/
def ShrOut (X : Ctx) (o : Out) : Prop := CtxShr X o.ctx ∧ ∀ r ∈ o.arr, CtxShr X r.ctx

theorem joinOut_shr {p : Program} {X : Ctx} {a b j : Out} (ha : ShrOut X a) (hb : ShrOut X b)
    (h : W2.joinOut p a b = some j) : ShrOut X j := by
  unfold W2.joinOut at h
  have harr := shr_arrs_app ha.2 hb.2
  split at h
  · cases h; exact ⟨hb.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hb.1 hJ, harr⟩

theorem joinArms_shr {p : Program} {X : Ctx} : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ x ∈ o :: os, ShrOut X x) → ShrOut X j
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine joinArms_shr h fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact joinOut_shr (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

section chk
variable {p : Program} {C : Cert}

-- The structural recursion over S6's grown `Expr` with slice B-a's arms outgrows the default.
set_option maxHeartbeats 1000000 in
mutual
/-- `check₂` of S1a code assigning nothing only kills borrows: its context after, and every abort
point's, shrinks from the one it started in (an assignment may give a borrow local new origins). -/
theorem chk_shrinks : ∀ (e : Expr) {Γ : Ctx} {o : Out}, codeS1 e = true → asgs e = [] →
    chk p C Γ e = some o → ShrOut Γ o
  | .unit _, Γ, _, _, _, h | .int .., Γ, _, _, _, h | .bool .., Γ, _, _, _, h
  | .str .., Γ, _, _, _, h | .coin _, Γ, _, _, _, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨CtxShr.refl Γ, by simp⟩
  | .read _ (.var x), Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp⟩
      split
      · exact CtxShr.refl Γ
      · exact CtxShr.disown x Γ
    · split at h
      · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
      · contradiction
    · split at h
      · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
      · contradiction
    · contradiction
  | .let_ _ x ann init body, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    obtain ⟨i1, i3⟩ := chk_shrinks init hw.1.1.2 ha.1 hi
    split at h
    · cases h; exact ⟨i1, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y e rest arr bos hb
      split at h
      · cases h
        obtain ⟨b1, b3⟩ := chk_shrinks body hw.1.2 ha.2 hb
        refine ⟨(i1.trans b1.tail).trans (CtxShr.prune _), shr_arrs_app i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact i1.trans (b3 r' hr').tail
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrinks a hw.1.1 ha.1 ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      obtain ⟨b1, b3⟩ := chk_shrinks b hw.1.2 ha.2 hb
      cases h
      exact ⟨a1.trans b1, shr_arrs_app a3 fun r hr => a1.trans (b3 r hr)⟩
  | .if_ _ c t e, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hc
    obtain ⟨c1, c3⟩ := chk_shrinks c hw.1.1.1 ha.1.1 hc
    split at h
    · cases h; exact ⟨c1, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨t1, t3⟩ := chk_shrinks t hw.1.1.2 ha.1.2 hot
      obtain ⟨e1, e3⟩ := chk_shrinks e hw.1.2 ha.2 hoe
      have ha := shr_arrs_app (shr_arrs_app c3 fun r hr => c1.trans (t3 r hr))
        fun r hr => c1.trans (e3 r hr)
      split at h
      · cases h; exact ⟨c1.trans e1, ha⟩
      split at h
      · cases h; exact ⟨c1.trans t1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨(c1.trans t1).join (c1.trans e1) hj, ha⟩
      · contradiction
    · contradiction
  | .bin _ op a b, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrinks a hw.1.1 ha.1 ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, b3⟩ := chk_shrinks b hw.1.2 ha.2 hb
    have hA := shr_arrs_app a3 fun r hr => a1.trans (b3 r hr)
    split at h
    · cases h; exact ⟨a1.trans b1, hA⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1.trans b1, hA⟩
  | .structLit .., Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · contradiction
  | .destroy _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · cases h
          refine ⟨?_, by simp⟩
          split
          · exact CtxShr.refl Γ
          · exact CtxShr.disown x Γ
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · contradiction
  | .discard _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨CtxShr.disown x Γ, by simp⟩
      · contradiction
    · contradiction
  | .forget _ x, Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp⟩
        split
        · exact CtxShr.refl Γ
        · exact CtxShr.disown x Γ
      · contradiction
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · contradiction
  | .event _ a, Γ, _, hw, ha, h => by
    simp only [codeS1] at hw
    simp only [asgs] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_shrinks a hw ha ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, a3⟩
  | .call _ f _ caps args, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [asgs] at ha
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
        obtain ⟨h1, h3⟩ := chkArgs_shrinks args hw ha hargs
        split at h
        · cases h; exact ⟨h1, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := h1.trans (CtxShr.callUse hk)
        split at h
        · cases h
          exact ⟨hk1, shr_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [asgs] at ha
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_shrinks args hw ha hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, shr_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_shrinks args hw ha hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := h1.trans (CtxShr.use hk)
          split at h
          · split at h
            · cases h
              exact ⟨hk1, shr_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, h3⟩
      · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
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
        obtain ⟨x1, x3⟩ := chk_shrinks x hw.1.1 ha.1 hx
        have hh := CtxShr.hold (W2.fv g) Γ
        refine ⟨(hh.trans x1).restore _, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        exact (((hh.trans (x3 r hr)).restore Γ).trans (CtxShr.prune _)).trans
          (chk_shrinks g hw.1.2 ha.2 hog').1
  | .with_ _ c hn caps args body, Γ, _, hw, ha, h => by
    obtain ⟨hargsw, -, -, hbw, -⟩ := codeS1_with.mp hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h
        · split at h
          · contradiction
          rename_i Γ0 aarr adead aos hargs
          obtain ⟨h0, a0⟩ := chkArgs_shrinks args hargsw ha.1 hargs
          split at h
          · cases h; exact ⟨h0, a0⟩
          split at h
          · contradiction
          rename_i we hwe
          split at h
          · rename_i T hd Γb arr bos hb
            obtain ⟨b1, b3⟩ := chk_shrinks body hbw ha.2 hb
            have hown : ∀ r ∈ arr, CtxShr Γ r.ctx.tail := fun r hr => h0.trans (b3 r hr).tail
            have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, CtxShr Γ r.ctx :=
              fun r hr => by
                obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                exact hown r' (List.mem_filter.mp hr').1
            have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, CtxShr Γ r.ctx :=
              fun _ _ r hr => by
                obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
                rw [W2.escArrs_ctx hr]
                exact hown r' hr'
            split at h
            · contradiction
            · rename_i Γj hj
              have hΓj : CtxShr Γ Γj := by
                have hbt : CtxShr Γ Γb := h0.trans b1.tail
                have ho : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), CtxShr Γ L := by
                  intro L hL
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                  exact hown r (List.mem_filter.mp hr).1
                split at hj
                · split at hj
                  · cases hj; exact hbt
                  · rename_i L Ls hLs
                    rw [hLs] at ho
                    exact CtxShr.joinAll (ho L List.mem_cons_self)
                      (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) hj
                · exact CtxShr.joinAll hbt ho hj
              split at h
              · rename_i Γa pe hfu hfa
                have ha : CtxShr Γ Γa := (hΓj.trans (CtxShr.prune _)).trans (CtxShr.finUse hfu)
                have hpe : ∀ r ∈ pe, CtxShr Γ r.ctx :=
                  CtxShr.finArrs hfa (shr_arrs_app hpass (hesc _ _))
                have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, CtxShr Γ r.ctx :=
                  fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
                repeat' (split at h)
                all_goals first | contradiction | (cases h; first
                  | exact ⟨ha, shr_arrs_app (shr_arrs_app a0 hpe) (hfin _)⟩
                  | exact ⟨ha, shr_arrs_app (shr_arrs_app a0 hpe) (by simp)⟩)
              · contradiction
          · contradiction
        · contradiction
    · contradiction
  | .variant _ v bare args, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [asgs] at ha
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact chkArgs_shrinks args hw ha hr
  | .match_ _ none x pats bodies, Γ, _, hw, ha, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    obtain ⟨x1, x3⟩ := chk_shrinks x hw.1.1.2 ha.1 hx
    split at h
    · cases h; exact ⟨x1, x3⟩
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
        | nil => simp only at h; cases h; exact ⟨x1, x3⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := joinArms_shr hj (armOuts_shrinks pats bodies hw.1.2 ha.2 hA)
          exact ⟨x1.trans hj'.1, shr_arrs_app x3 fun r hr => x1.trans (hj'.2 r hr)⟩
    · contradiction
  | .abort _ x, Γ, _, hw, ha, h => by
    simp only [codeS1] at hw
    simp only [asgs] at ha
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, x3⟩ := chk_shrinks x hw ha hx
      split at h
      · cases h; exact ⟨x1, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, shr_arrs_app x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .read _ (.deref _), Γ, _, _, _, h => by
    obtain ⟨_, _, _, _, rfl⟩ := chk_deref h; exact ⟨CtxShr.refl Γ, by simp⟩
  | .assign _ (.var _) _, _, _, _, ha, _ => by simp [asgs] at ha
  | .borrow _ (.var _), Γ, _, _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨CtxShr.refl Γ, by simp⟩
    · contradiction
  | .assign _ (.deref q) e, Γ, _, hw, ha, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [asgs] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i o ho
    obtain ⟨x1, x3⟩ := chk_shrinks e he ha ho
    repeat' (split at h)
    all_goals first
      | contradiction
      | (cases h; exact ⟨x1, x3⟩)
      | (obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
         exact ⟨x1.trans (CtxShr.killSharedIn _ _ hk), x3⟩)
  | .match_ _ (some m) x pats bodies, Γ, _, hw, ha, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [asgs, List.append_eq_nil_iff] at ha
    simp only [chk] at h
    split at h
    · contradiction
    rename_i n sos nu hmp
    split at h
    · contradiction
    rename_i en hen
    split at h
    · contradiction
    split at h
    · contradiction
    generalize hA : W2.armRefs p C Γ en m sos pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨CtxShr.refl Γ, by simp⟩
      | cons o os => exact joinArms_shr h (armRefs_shrinks pats bodies hbw ha.2 hA)
  | .read _ (.selfField _), Γ, _, _, _, h => by
    obtain ⟨hn, own, t, -, -, -, ha, -, hc⟩ := chk_selfField h
    unfold ShrOut; rw [ha]
    rcases hc with ⟨-, -, hc⟩ | ⟨-, fs, -, -, hc⟩
    · rw [hc]; exact ⟨CtxShr.refl Γ, by simp⟩
    · rw [hc]; exact ⟨CtxShr.setField _ false Γ, by simp⟩
  | .read _ (.field ..), _, _, hw, _, _
  | .assign _ (.selfField _) _, _, _, hw, _, _
  | .assign _ (.field ..) _, _, _, hw, _, _
  | .borrow _ (.selfField _), _, _, hw, _, _ | .borrow _ (.deref _), _, _, hw, _, _
  | .borrow _ (.field ..), _, _, hw, _, _
  | .resume .., _, _, hw, _, _
  | .cancel .., _, _, hw, _, _
  | .queue .., _, _, hw, _, _ | .push .., _, _, hw, _, _ | .pop .., _, _, hw, _, _
  | .dropEmpty .., _, _, hw, _, _ | .destroyCaps .., _, _, hw, _, _
  | .fieldLit .., _, _, hw, _, _
  | .project .., _, _, hw, _, _ | .new .., _, _, hw, _, _ => by simp [codeS1] at hw

theorem chkArgs_shrinks : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node}, codesS1 es = true → asgsL es = [] →
    chkArgs p C Γ done ts es = some r → CtxShr Γ r.1 ∧ ∀ a ∈ r.2.1, CtxShr Γ a.ctx
  | [], Γ, _, ts, _, _, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨CtxShr.refl Γ, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, hw, ha, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [asgsL, List.append_eq_nil_iff] at ha
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨h1, h3⟩ := chk_shrinks e hw.1 ha.1 ho
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_shrinks es hw.2 ha.2 hr
          split at h
          · cases h
            refine ⟨h1.trans g1.tail, shr_arrs_app h3 fun x hx => ?_⟩
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
            exact h1.trans (g3 x' hx').tail
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_shrinks es hw.2 ha.2 hr
          cases h
          exact ⟨h1.trans g1, shr_arrs_app h3 fun a ha => h1.trans (g3 a ha)⟩

theorem armOuts_shrinks : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out}, codesS1 bodies = true → asgsL bodies = [] →
    W2.armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ShrOut Γ x
  | [], [], Γ, en, os, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, hw, ha, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [asgsL, List.append_eq_nil_iff] at ha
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
    obtain ⟨b1, b3⟩ := chk_shrinks body hw.1 ha.1 hob
    have hd := CtxShr.pushBinds_drop bs Γ
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ', List.length_reverse]
        have := b1.drop bs.length
        rw [hd] at this
        exact this.trans (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        have := (b3 r0 hr0).drop bs.length
        rw [hd] at this
        exact this
    · exact armOuts_shrinks pats bodies hw.2 ha.2 hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [W2.armOuts] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [W2.armOuts] at h

theorem armRefs_shrinks : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out}, codesS1 bodies = true → asgsL bodies = [] →
    W2.armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, ShrOut Γ x
  | [], [], Γ, en, mt, sos, os, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, hw, ha, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [asgsL, List.append_eq_nil_iff] at ha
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
    obtain ⟨b1, b3⟩ := chk_shrinks body hw.1 ha.1 hob
    have hd := CtxShr.pushRefs_drop mt sos bs Γ
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ', List.length_reverse]
        have := b1.drop bs.length
        rw [hd] at this
        exact this.trans (CtxShr.prune _)
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        have := (b3 r0 hr0).drop bs.length
        rw [hd] at this
        exact this
    · exact armRefs_shrinks pats bodies hw.2 ha.2 hos' x hx
  | [], _ :: _, _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
  | _ :: _, [], _, _, _, _, _, _, _, h => by simp [W2.armRefs] at h
end

end chk

end KW.Refine
