/-
`check₂` moves no local a code assigns (S1a, `AsgOK`): its value is checked first, then the
write. check₂ re-initialises only a moved local that need not be destroyed (step 8.6), weir any;
S1a code consumes no name a later part of it writes (`codeS1`'s ordered restriction), so where the
simulation starts from a context moving no assigned name (a unit's start), every write meets an
owned local or a borrow. `chk_noMv`: a check moves no entry under a name the code does not
consume (`W4.consumes`, by name). Nor does a borrow come to hold a level named like a local a
code assigns (S1b, `NoBr`): S1b code borrows no name before it writes it, so weir's fresh
generation of an unowned written local (`asgGen`) cuts no borrow's origin. `chk_noBrO`: a check
makes no borrow hold a level named `x` where the code borrows no `x` (`borrowsOf`, by name).
-/
module

public import KW.Refine.SimDefs
public import KW.Soundness.Bnd

@[expose] public section

namespace KW.Refine
open KW.W2

section
variable {p : Program} {C : Cert}


/-! ## `NoMv` across check₂'s context operations -/

/-- An entry that is no moved local. -/
abbrev NmE (e : Entry) : Prop := ∀ t, e ≠ .loc t false

theorem NoMv.tail {L : Ctx} {x : String} (h : NoMv L x) : NoMv L.tail x :=
  fun y hy => h y (List.mem_of_mem_tail hy)

theorem NoMv.cons {y : String} {e : Entry} {Γ : Ctx} {x : String} (he : NmE e) (h : NoMv Γ x) :
    NoMv ((y, e) :: Γ) x := fun z hz hzx t => by
  rcases List.mem_cons.mp hz with rfl | hz
  · exact he t
  · exact h z hz hzx t

theorem NoMv.drop (k : Nat) {Γ : Ctx} {x : String} (h : NoMv Γ x) : NoMv (Γ.drop k) x :=
  fun y hy => h y (List.mem_of_mem_drop hy)

theorem NoMv.map {F : String × Entry → String × Entry} {Γ : Ctx} {x : String}
    (hF : ∀ y e, (F (y, e)).1 = y ∧ (NmE e → NmE (F (y, e)).2)) (h : NoMv Γ x) :
    NoMv (Γ.map F) x := by
  intro z hz hzx
  obtain ⟨⟨y, e⟩, hm, rfl⟩ := List.mem_map.mp hz
  exact (hF y e).2 (h _ hm (by rw [← (hF y e).1]; exact hzx))

theorem NmE.hold {e : Entry} (h : NmE e) : NmE e.hold := by
  intro t he
  cases e with
  | loc u o => cases o <;> simp [Entry.hold] at he; exact h u (by rw [he])
  | _ => exact h t he

theorem NmE.reown (e : Entry) : NmE e.reown := by
  intro t he
  cases e <;> simp [Entry.reown] at he

theorem NmE.restore {a : Entry} (h : NmE a) (b : Entry) : NmE (a.restore b) := by
  intro t he
  cases a with
  | held u => cases b <;> simp [Entry.restore] at he
  | _ => exact h t he

theorem NmE.join {p : Program} {a b e : Entry} (ha : NmE a) (hb : NmE b)
    (h : Entry.join p a b = some e) : NmE e := by
  intro t he
  subst he
  cases a <;> cases b <;> simp [Entry.join] at h
  rename_i u o v o'
  obtain ⟨-, -, h⟩ := h
  cases o
  · exact ha u rfl
  · cases o'
    · exact hb v rfl
    · simp at h

theorem NoMv.hold (H : List String) {Γ : Ctx} {x : String} (h : NoMv Γ x) : NoMv (Γ.hold H) x :=
  NoMv.map (fun y e => ⟨rfl, fun he => by dsimp only; split; exact he.hold; exact he⟩) h

theorem NoMv.prune {Γ : Ctx} {x : String} (h : NoMv Γ x) : NoMv Γ.prune x :=
  NoMv.map (fun y e => by
    cases e with
    | ref r =>
      dsimp only
      split
      · exact ⟨rfl, fun _ t he => by cases he⟩
      · exact ⟨rfl, fun he => he⟩
    | _ => exact ⟨rfl, fun he => he⟩) h

/-- Moving a field of `finally`'s `self` moves no local (slice B). -/
theorem NoMv.setField (f : String) (b : Bool) {Γ : Ctx} {x : String} (h : NoMv Γ x) :
    NoMv (Γ.setField f b) x :=
  NoMv.map (fun y e => by
    cases e with
    | selfS hn o => cases o <;> exact ⟨rfl, fun _ t he => by cases he⟩
    | _ => exact ⟨rfl, fun he => he⟩) h

theorem NoMv.disown {y x : String} (hyx : y ≠ x) : ∀ {Γ : Ctx}, NoMv Γ x → NoMv (Γ.disown y) x
  | [], _ => fun _ h => by cases h
  | (z, e) :: Γ, h => by
    simp only [Ctx.disown]
    split
    · rename_i hz
      have hz : z = y := by simpa using hz
      intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd (hz ▸ hwx) hyx
      · exact h w (List.mem_cons_of_mem _ hw) hwx
    · intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h _ List.mem_cons_self hwx
      · exact NoMv.disown hyx h.tail w hw hwx

theorem NoMv.reown (y : String) : ∀ {Γ : Ctx} {x : String}, NoMv Γ x → NoMv (Γ.reown y) x
  | [], _, _ => fun _ h => by cases h
  | (z, e) :: Γ, x, h => by
    simp only [Ctx.reown]
    split
    · intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact NmE.reown e
      · exact h w (List.mem_cons_of_mem _ hw) hwx
    · intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h _ List.mem_cons_self hwx
      · exact NoMv.reown y h.tail w hw hwx

theorem NoMv.setOs (y : String) (os : List Node) : ∀ {Γ : Ctx} {x : String}, NoMv Γ x →
    NoMv (Γ.setOs y os) x
  | [], _, _ => fun _ h => by cases h
  | (z, e) :: Γ, x, h => by
    simp only [Ctx.setOs]
    split
    · intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · intro t he
        cases e with
        | ref r => cases he
        | _ => exact h _ List.mem_cons_self hwx t he
      · exact h w (List.mem_cons_of_mem _ hw) hwx
    · intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h _ List.mem_cons_self hwx
      · exact NoMv.setOs y os h.tail w hw hwx

theorem NoMv.killIn (Δ : Ctx) (bad : Node → Bool) : ∀ {Γ Γ' : Ctx} {x : String},
    Ctx.killIn Δ bad Γ = some Γ' → NoMv Γ x → NoMv Γ' x
  | [], Γ', _, h, hm => by simp only [Ctx.killIn, Option.some.injEq] at h; subst h; exact hm
  | (y, e) :: Γ, Γ', x, h, hm => by
    cases e with
    | ref r =>
      simp only [Ctx.killIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact NoMv.cons (fun t he => by cases he) (NoMv.killIn Δ bad hL hm.tail)
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact NoMv.cons (fun t he => by cases he) (NoMv.killIn Δ bad hL hm.tail)
    | _ =>
      simp only [Ctx.killIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hm _ List.mem_cons_self hwx
      · exact NoMv.killIn Δ bad hL hm.tail w hw hwx

theorem NoMv.killSharedIn (Δ : Ctx) (bad : Node → Bool) {Γ Γ' : Ctx} {x : String}
    (h : Ctx.killSharedIn Δ bad Γ = some Γ') (hm : NoMv Γ x) : NoMv Γ' x := by
  induction Γ generalizing Γ' with
  | nil => simp only [Ctx.killSharedIn, Option.some.injEq] at h; subst h; exact hm
  | cons a Γ ih =>
    obtain ⟨y, e⟩ := a
    cases e with
    | ref r =>
      simp only [Ctx.killSharedIn] at h
      split at h
      · split at h
        · cases h
        · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
          exact NoMv.cons (fun t he => by cases he) (ih hL hm.tail)
      · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        exact NoMv.cons (fun t he => by cases he) (ih hL hm.tail)
    | _ =>
      simp only [Ctx.killSharedIn] at h
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
      intro w hw hwx
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hm _ List.mem_cons_self hwx
      · exact ih hL hm.tail w hw hwx

theorem NoMv.use {p : Program} {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} {x : String}
    (h : Γ.use p E hs = some Γ') (hm : NoMv Γ x) : NoMv Γ' x := by
  unfold Ctx.use at h
  split at h
  · cases h
  · exact NoMv.killIn Γ _ h hm

theorem NoMv.callUse {p : Program} {C : Cert} {Γ Γ' : Ctx} {f : String} {caps : List String}
    {hs : List Node} {x : String} (h : W2.callUse p C Γ f caps hs = some Γ') (hm : NoMv Γ x) :
    NoMv Γ' x := by
  dsimp only [W2.callUse] at h
  split at h
  · cases h
  · exact NoMv.use h hm

theorem NoMv.finUse {p : Program} {hd : HandlerDecl} {caps : List String} {Γ Γ' : Ctx}
    {hs : List Node} {x : String} (h : W2.finUse p hd caps Γ hs = some Γ') (hm : NoMv Γ x) :
    NoMv Γ' x := by
  unfold W2.finUse at h
  split at h
  · cases h; exact hm
  · exact NoMv.use h hm

theorem NoMv.join {p : Program} : ∀ {A B J : Ctx} {x : String}, NoMv A x → NoMv B x →
    Ctx.join p A B = some J → NoMv J x
  | [], [], J, _, _, _, h => by simp only [Ctx.join, Option.some.injEq] at h; subst h; exact fun _ h => by cases h
  | (y, a) :: A, (z, b) :: B, J, x, ha, hb, h => by
    simp only [Ctx.join] at h
    split at h
    next hyz =>
      have hyz : y = z := by simpa using hyz
      subst hyz
      split at h
      · rename_i e r he hr
        cases h
        intro w hw hwx
        rcases List.mem_cons.mp hw with rfl | hw
        · exact NmE.join (ha _ List.mem_cons_self hwx) (hb _ List.mem_cons_self hwx) he
        · exact NoMv.join ha.tail hb.tail hr w hw hwx
      · cases h
    next => cases h
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [Ctx.join] at h

theorem NoMv.joinAll {p : Program} : ∀ {Γ : Ctx} {Ls : List Ctx} {J : Ctx} {x : String},
    NoMv Γ x → (∀ L ∈ Ls, NoMv L x) → joinAll p Γ Ls = some J → NoMv J x
  | Γ, [], J, _, hΓ, _, h => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, L :: Ls, J, _, hΓ, hL, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact NoMv.joinAll (hΓ.join (hL L List.mem_cons_self) hJ')
        (fun L' h' => hL L' (List.mem_cons_of_mem _ h')) h
    · cases h

theorem NoMv.restore : ∀ {A : Ctx} (Δ : Ctx) {x : String}, NoMv A x → NoMv (Ctx.restore A Δ) x
  | [], Δ, _, h => by cases Δ <;> exact h
  | (y, a) :: A, [], _, h => by simp only [Ctx.restore]; exact h
  | (y, a) :: A, (_, b) :: Δ, _, h => by
    simp only [Ctx.restore]
    intro w hw hwx
    rcases List.mem_cons.mp hw with rfl | hw
    · exact NmE.restore (h _ List.mem_cons_self hwx) b
    · exact NoMv.restore Δ h.tail w hw hwx

theorem NoMv.pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx} {x : String}, NoMv Γ x →
    NoMv (W2.pushBinds bs Γ) x
  | [], _, _, h => h
  | b :: bs, Γ, _, h => by
    rw [show W2.pushBinds (b :: bs) Γ = W2.pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ) from rfl]
    exact NoMv.pushBinds bs (NoMv.cons (fun t he => by cases he) h)

theorem NoMv.pushRefs (mt : Bool) (os : List Node) : ∀ (bs : List (String × Ty)) {Γ : Ctx}
    {x : String}, NoMv Γ x → NoMv (W2.pushRefs mt os bs Γ) x
  | [], _, _, h => h
  | b :: bs, Γ, _, h => by
    rw [show W2.pushRefs mt os (b :: bs) Γ =
      W2.pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ) from rfl]
    exact NoMv.pushRefs mt os bs (NoMv.cons (fun t he => by cases he) h)

/-- `NoMv` of an outcome: its context and every abort point's. -/
def NoMvO (o : Out) (x : String) : Prop := NoMv o.ctx x ∧ ∀ r ∈ o.arr, NoMv r.ctx x

theorem nm_arrs_app {x : String} {A B : List Arr} (ha : ∀ r ∈ A, NoMv r.ctx x)
    (hb : ∀ r ∈ B, NoMv r.ctx x) : ∀ r ∈ A ++ B, NoMv r.ctx x :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem NoMv.finArrs {p : Program} {hd : HandlerDecl} {caps : List String} {x : String} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, NoMv r.ctx x) →
      ∀ r ∈ rs', NoMv r.ctx x
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact NoMv.finUse hL (ha r List.mem_cons_self)
      · exact NoMv.finArrs hr (fun y hy => ha y (List.mem_cons_of_mem _ hy)) y hy
    · cases hf

theorem NoMvO.joinOut {p : Program} {a b j : Out} {x : String} (ha : NoMvO a x)
    (hb : NoMvO b x) (h : W2.joinOut p a b = some j) : NoMvO j x := by
  unfold W2.joinOut at h
  have harr := nm_arrs_app ha.2 hb.2
  split at h
  · cases h; exact ⟨hb.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ha.1.join hb.1 hJ, harr⟩

theorem NoMvO.joinArms {p : Program} {x : String} : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ y ∈ o :: os, NoMvO y x) → NoMvO j x
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine NoMvO.joinArms h fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact NoMvO.joinOut (ho _ List.mem_cons_self) (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))

theorem contains_app_false {x : String} {A B : List String} (h : (A ++ B).contains x = false) :
    A.contains x = false ∧ B.contains x = false := by
  simpa [List.contains_append] using h

/-- `chk_noMvO`'s `with` case, given its parts'. -/
theorem with_noMvO {l : Nat} {c hn : String} {caps : List String} {args : List Expr} {body : Expr}
    {Γ : Ctx} {o : Out} {x : String}
    (hA : ∀ {ts : List Ty} {r : Ctx × List Arr × Bool × List Node}, chkArgs p C Γ [] ts args = some r →
      NoMv r.1 x ∧ ∀ a ∈ r.2.1, NoMv a.ctx x)
    (hB : ∀ {Γ' : Ctx} {o : Out}, NoMv Γ' x → chk p C Γ' body = some o → NoMvO o x)
    (h : chk p C Γ (.with_ l c hn caps args body) = some o) : NoMvO o x := by
  simp only [chk] at h
  split at h
  · split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        rename_i Γ0 aarr adead aos hargs
        obtain ⟨h0, a0⟩ := hA hargs
        split at h
        · cases h; exact ⟨h0, a0⟩
        split at h
        · contradiction
        rename_i we hwe
        have hwe' : NmE we := fun t he => by
          subst he; unfold withEntry at hwe; split at hwe
          · cases hwe
          · dsimp only at hwe; split at hwe <;> cases hwe
        split at h
        · rename_i T hd Γb arr bos hb
          obtain ⟨b1, b3⟩ := hB (NoMv.cons hwe' h0) hb
          have hown : ∀ r ∈ arr, NoMv r.ctx.tail x := fun r hr => (b3 r hr).tail
          have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, NoMv r.ctx x :=
            fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
          have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, NoMv r.ctx x :=
            fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
          split at h
          · contradiction
          · rename_i Γj hj
            have hΓj : NoMv Γj x := by
              have hbt : NoMv Γb x := b1.tail
              have ho : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), NoMv L x := by
                intro L hL
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact hown r (List.mem_filter.mp hr).1
              split at hj
              · split at hj
                · cases hj; exact hbt
                · rename_i L Ls hLs
                  rw [hLs] at ho
                  exact NoMv.joinAll (ho L List.mem_cons_self)
                    (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) hj
              · exact NoMv.joinAll hbt ho hj
            split at h
            · rename_i Γa pe hfu hfa
              have ha : NoMv Γa x := NoMv.finUse hfu hΓj.prune
              have hpe : ∀ r ∈ pe, NoMv r.ctx x :=
                NoMv.finArrs hfa (nm_arrs_app hpass (hesc _ _))
              have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, NoMv r.ctx x :=
                fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
              repeat' (split at h)
              all_goals first | contradiction | (cases h; first
                | exact ⟨ha, nm_arrs_app (nm_arrs_app a0 hpe) (hfin _)⟩
                | exact ⟨ha, nm_arrs_app (nm_arrs_app a0 hpe) (by simp)⟩)
            · contradiction
        · contradiction
      · contradiction
  · contradiction


mutual
/-- `chk_noMv` with the abort points' contexts. -/
theorem chk_noMvO : ∀ (e : Expr) {Γ : Ctx} {o : Out} {x : String}, codeS1 e = true →
    (W4.consumes e).contains x = false → NoMv Γ x → chk p C Γ e = some o → NoMvO o x
  | .unit _, Γ, _, _, _, _, hm, h | .int .., Γ, _, _, _, _, hm, h | .bool .., Γ, _, _, _, _, hm, h
  | .str .., Γ, _, _, _, _, hm, h | .coin _, Γ, _, _, _, _, hm, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hm, by simp⟩
  | .read _ (.var y), Γ, _, x, _, hc, hm, h => by
    have hyx : y ≠ x := by
      rintro rfl; change [y].contains y = false at hc; simp at hc
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, by simp⟩
      dsimp only
      split
      · exact hm
      · exact hm.disown hyx
    · split at h
      · cases h; exact ⟨hm, by simp⟩
      · contradiction
    · split at h
      · cases h; exact ⟨hm, by simp⟩
      · contradiction
    · contradiction
  | .let_ _ y ann init body, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    obtain ⟨i1, i3⟩ := chk_noMvO init hw.1.1.2 hc.1 hm hi
    split at h
    · cases h; exact ⟨i1, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y' e rest arr bos hb
      split at h
      · cases h
        have hbe : NmE (bindE oi.ty oi.os) := fun t he => by
          unfold bindE at he; split at he <;> cases he
        obtain ⟨b1, b3⟩ := chk_noMvO body hw.1.2 hc.2 (NoMv.cons hbe i1) hb
        refine ⟨b1.tail.prune, nm_arrs_app i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').tail
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, _, hw, hc, hm, h | .bin _ _ a b, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_noMvO a hw.1.1 hc.1 hm ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, b3⟩ := chk_noMvO b hw.1.2 hc.2 a1 hb
    repeat' split at h
    all_goals first | contradiction | (cases h; exact ⟨b1, nm_arrs_app a3 b3⟩)
  | .if_ _ c t e, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc' := contains_app_false hc
    have hc'' := contains_app_false hc'.1
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hoc
    obtain ⟨c1, c3⟩ := chk_noMvO c hw.1.1.1 hc''.1 hm hoc
    split at h
    · cases h; exact ⟨c1, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨t1, t3⟩ := chk_noMvO t hw.1.1.2 hc''.2 c1 hot
      obtain ⟨e1, e3⟩ := chk_noMvO e hw.1.2 hc'.2 c1 hoe
      have ha := nm_arrs_app (nm_arrs_app c3 t3) e3
      split at h
      · cases h; exact ⟨e1, ha⟩
      split at h
      · cases h; exact ⟨t1, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        exact ⟨t1.join e1 hj, ha⟩
      · contradiction
    · contradiction
  | .structLit .., Γ, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hm, by simp⟩
    · contradiction
  | .destroy _ y, Γ, _, x, _, hc, hm, h => by
    have hyx : y ≠ x := by
      rintro rfl; change [y].contains y = false at hc; simp at hc
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, by simp⟩
        dsimp only
        split
        · exact hm
        · exact hm.disown hyx
    · cases h; exact ⟨hm, by simp⟩
    · contradiction
  | .discard _ y, Γ, _, x, _, hc, hm, h => by
    have hyx : y ≠ x := by
      rintro rfl; change [y].contains y = false at hc; simp at hc
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨hm.disown hyx, by simp⟩
      · contradiction
    · contradiction
  | .forget _ y, Γ, _, x, _, hc, hm, h => by
    have hyx : y ≠ x := by
      rintro rfl; change [y].contains y = false at hc; simp at hc
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, by simp⟩
        dsimp only
        split
        · exact hm
        · exact hm.disown hyx
      · contradiction
    · cases h; exact ⟨hm, by simp⟩
    · cases h; exact ⟨hm, by simp⟩
    · cases h; exact ⟨hm, by simp⟩
    · contradiction
  | .event _ a, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1] at hw
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_noMvO a hw hc hm ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, a3⟩
  | .assign _ (.var y) a, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a3⟩ := chk_noMvO a hw.1.1.2 hc hm ha'
    split at h
    · cases h; exact ⟨a1, a3⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨(NoMv.killIn _ _ hk a1).setOs y _, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨NoMv.killIn _ _ hk a1, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨Γ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(NoMv.killIn _ _ h1 a1).reown y, a3⟩
    · contradiction
  | .call _ f _ caps args, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [W4.consumes] at hc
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
        obtain ⟨h1, h3⟩ := chkArgs_noMvO args hw hc hm hargs
        split at h
        · cases h; exact ⟨h1, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := NoMv.callUse hk h1
        split at h
        · cases h
          exact ⟨hk1, nm_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_noMvO args hw hc hm hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, nm_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h3⟩ := chkArgs_noMvO args hw hc hm hargs
          split at h
          · cases h; exact ⟨h1, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := NoMv.use hk h1
          split at h
          · split at h
            · cases h
              exact ⟨hk1, nm_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, h3⟩
      · contradiction
    · contradiction
  | .onAbort _ a g, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc := contains_app_false hc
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
        obtain ⟨x1, x3⟩ := chk_noMvO a hw.1.1 hc.1 (hm.hold _) hx
        refine ⟨NoMv.restore Γ x1, fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        exact (chk_noMvO g hw.1.2 hc.2 (NoMv.restore Γ (x3 r hr)).prune hog').1
  | .with_ _ c hn caps args body, Γ, _, x, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc := contains_app_false hc
    have hargsw : codesS1 args = true := hw.1.1.1.1
    exact with_noMvO (fun hr => chkArgs_noMvO args hargsw hc.1 hm hr)
      (fun hm' ho => chk_noMvO body hw.1.2 hc.2 hm' ho) h
  | .variant _ v bare args, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    exact chkArgs_noMvO args hw hc hm hr
  | .match_ _ none a pats bodies, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.consumes] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    obtain ⟨x1, x3⟩ := chk_noMvO a hw.1.1.2 hc.1 hm hx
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
          have hj' := NoMvO.joinArms hj (armOuts_noMvO pats bodies hw.1.2 hc.2 x1 hA)
          exact ⟨hj'.1, nm_arrs_app x3 hj'.2⟩
    · contradiction
  | .abort _ a, Γ, _, _, hw, hc, hm, h => by
    simp only [codeS1] at hw
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, x3⟩ := chk_noMvO a hw hc hm hx
      split at h
      · cases h; exact ⟨x1, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, nm_arrs_app x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .read _ (.deref _), Γ, _, _, _, _, hm, h => by
    obtain ⟨_, _, _, _, rfl⟩ := chk_deref h; exact ⟨hm, by simp⟩
  | .borrow _ (.var _), Γ, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hm, by simp⟩
    · contradiction
  | .assign _ (.deref q) e, Γ, _, x, hw, hc, hm, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [W4.consumes] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i o ho
    obtain ⟨x1, x3⟩ := chk_noMvO e he hc hm ho
    repeat' (split at h)
    all_goals first | contradiction | (cases h; exact ⟨x1, x3⟩) | (
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨NoMv.killSharedIn _ _ hk x1, x3⟩)
  | .match_ _ (some m) s pats bodies, Γ, _, x, hw, hc, hm, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [W4.consumes] at hc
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
    generalize hAR : W2.armRefs p C Γ en m sos pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hm, by simp⟩
      | cons o os => exact NoMvO.joinArms h (armRefs_noMvO pats bodies hbw hc hm hAR)
  | .read _ (.selfField f), Γ, _, x, _, _, hm, h => by
    obtain ⟨_, _, _, -, -, -, harr, -, hc⟩ := chk_selfField h
    refine ⟨?_, by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hm
    · exact hm.setField f false
  | .read _ (.field ..), _, _, _, hw, _, _, _
  | .assign _ (.selfField _) _, _, _, _, hw, _, _, _
  | .assign _ (.field ..) _, _, _, _, hw, _, _, _
  | .borrow _ (.selfField _), _, _, _, hw, _, _, _ | .borrow _ (.deref _), _, _, _, hw, _, _, _
  | .borrow _ (.field ..), _, _, _, hw, _, _, _
  | .resume .., _, _, _, hw, _, _, _
  | .cancel .., _, _, _, hw, _, _, _
  | .queue .., _, _, _, hw, _, _, _ | .push .., _, _, _, hw, _, _, _ | .pop .., _, _, _, hw, _, _, _
  | .dropEmpty .., _, _, _, hw, _, _, _ | .destroyCaps .., _, _, _, hw, _, _, _
  | .fieldLit .., _, _, _, hw, _, _, _
  | .project .., _, _, _, hw, _, _, _ | .new .., _, _, _, hw, _, _, _ => by simp [codeS1] at hw

/-- `chkArgs_noMv` with the abort points' contexts. -/
theorem chkArgs_noMvO : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node} {x : String}, codesS1 es = true →
    (W4.consumesL es).contains x = false → NoMv Γ x → chkArgs p C Γ done ts es = some r →
    NoMv r.1 x ∧ ∀ a ∈ r.2.1, NoMv a.ctx x
  | [], Γ, _, ts, _, _, _, _, hm, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hm, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, _, hw, hc, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.consumesL] at hc
    have hc := contains_app_false hc
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨h1, h3⟩ := chk_noMvO e hw.1 hc.1 hm ho
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_noMvO es hw.2 hc.2
            (NoMv.cons (fun t he => by cases he) h1) hr
          split at h
          · cases h
            refine ⟨g1.tail, nm_arrs_app h3 fun a ha => ?_⟩
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            exact (g3 a' ha').tail
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g3⟩ := chkArgs_noMvO es hw.2 hc.2 h1 hr
          cases h
          exact ⟨g1, nm_arrs_app h3 g3⟩

/-- `armOuts_noMv` with the abort points' contexts. -/
theorem armOuts_noMvO : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out} {x : String}, codesS1 bodies = true → (W4.consumesL bodies).contains x = false →
    NoMv Γ x → armOuts p C Γ en pats bodies = some os → ∀ o ∈ os, NoMvO o x
  | [], [], Γ, en, os, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro o ho
    simp at ho
  | pat :: pats, body :: bodies, Γ, en, os, _, hw, hc, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.consumesL] at hc
    have hc := contains_app_false hc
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
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨b1, b3⟩ := chk_noMvO body hw.1 hc.1 (hm.pushBinds bs) hob
      refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ']
        exact (b1.drop _).prune
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').drop _
    · exact armOuts_noMvO pats bodies hw.2 hc.2 hm hos' o ho
  | [], _ :: _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, h => by
    simp [W2.armOuts] at h

/-- `armOuts_noMvO` of a `match &q`'s arms. -/
theorem armRefs_noMvO : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {mt : Bool} {sos : List Node} {os : List Out} {x : String}, codesS1 bodies = true →
    (W4.consumesL bodies).contains x = false → NoMv Γ x →
    armRefs p C Γ en mt sos pats bodies = some os → ∀ o ∈ os, NoMvO o x
  | [], [], Γ, en, mt, sos, os, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro o ho
    simp at ho
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, _, hw, hc, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.consumesL] at hc
    have hc := contains_app_false hc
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
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨b1, b3⟩ := chk_noMvO body hw.1 hc.1 (hm.pushRefs mt sos bs) hob
      refine ⟨?_, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ']
        exact (b1.drop _).prune
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').drop _
    · exact armRefs_noMvO pats bodies hw.2 hc.2 hm hos' o ho
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by
    simp [W2.armRefs] at h
end

/-- A check moves no entry under a name the code does not consume. -/
theorem chk_noMv (e : Expr) {Γ : Ctx} {o : Out} {x : String} (hw : codeS1 e = true)
    (hc : (W4.consumes e).contains x = false) (hm : NoMv Γ x) (h : chk p C Γ e = some o) :
    NoMv o.ctx x :=
  (chk_noMvO e hw hc hm h).1

/-- `chk_noMv` of operands. -/
theorem chkArgs_noMv (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node} {x : String} (hw : codesS1 es = true)
    (hc : (W4.consumesL es).contains x = false) (hm : NoMv Γ x)
    (h : chkArgs p C Γ done ts es = some r) : NoMv r.1 x :=
  (chkArgs_noMvO es hw hc hm h).1

/-- `chk_noMv` of a `match`'s arms. -/
theorem armOuts_noMv (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl}
    {os : List Out} {x : String} (hw : codesS1 bodies = true)
    (hc : (W4.consumesL bodies).contains x = false) (hm : NoMv Γ x)
    (h : armOuts p C Γ en pats bodies = some os) : ∀ o ∈ os, NoMv o.ctx x :=
  fun o ho => (armOuts_noMvO pats bodies hw hc hm h o ho).1

/-! ## `NoBr` across check₂'s context operations (S1b)

A context's levels keep their names under every operation but a push and a pop (`Ctx.GLe.names`);
a push meets no borrow of the new level where no borrow dangles (`Ctx.Bnd`, `chk_bnd`), and a pop
leaves a dangling borrow naming no level at all. -/

theorem nameAt_cons_lt {y : String} {e : Entry} {Γ : Ctx} {n : Nat} (h : n < Γ.length) :
    nameAt ((y, e) :: Γ) n = nameAt Γ n := by
  unfold nameAt
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]

theorem nameAt_ge {Γ : Ctx} {n : Nat} (h : Γ.length ≤ n) : nameAt Γ n = none := by
  unfold nameAt
  rw [List.getElem?_eq_none (by simpa using h)]
  rfl

theorem nameAt_tail_ne {Γ : Ctx} {x : String} {n : Nat} (h : nameAt Γ n ≠ some x) :
    nameAt Γ.tail n ≠ some x := by
  cases Γ with
  | nil => exact h
  | cons a R =>
    obtain ⟨y, e⟩ := a
    rw [List.tail_cons]
    by_cases hn : n < R.length
    · rwa [nameAt_cons_lt hn] at h
    · rw [nameAt_ge (by omega)]; simp

theorem nb_lvl_lt {y : String} {Γ : Ctx} {n : Nat} (h : Γ.lvl y = some n) : n < Γ.length := by
  unfold Ctx.lvl at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  cases Γ with
  | nil => simp at hi
  | cons a R => simp; omega

theorem nameAt_of_lvl {y : String} : ∀ {Γ : Ctx} {n : Nat}, Γ.lvl y = some n → nameAt Γ n = some y
  | [], n, h => by simp [Ctx.lvl] at h
  | (z, e) :: Γ, n, h => by
    have h' := h
    rw [Soundness.Ctx.lvl_cons] at h'
    split at h'
    · rename_i hz
      cases h'; subst hz
      simp [nameAt]
    · rw [nameAt_cons_lt (nb_lvl_lt h')]; exact nameAt_of_lvl h'

theorem OsNoX.sub {Γ : Ctx} {x : String} {os os' : List Node} (h : OsNoX Γ x os)
    (hs : ∀ n, LvIn n os' → LvIn n os) : OsNoX Γ x os' := fun n hn => h n (hs n hn)

theorem OsNoX.nil {Γ : Ctx} {x : String} : OsNoX Γ x [] := fun _ h => by simp [LvIn] at h

theorem OsNoX.append {Γ : Ctx} {x : String} {a b : List Node} (ha : OsNoX Γ x a)
    (hb : OsNoX Γ x b) : OsNoX Γ x (a ++ b) := fun n hn =>
  hn.elim (fun hn => (List.mem_append.mp hn).elim (fun h => ha n (.inl h)) (fun h => hb n (.inl h)))
    (fun hn => (List.mem_append.mp hn).elim (fun h => ha n (.inr h)) (fun h => hb n (.inr h)))

theorem OsNoX.ty {Γ : Ctx} {x : String} {os : List Node} (t : Ty) (h : OsNoX Γ x os) :
    OsNoX Γ x (W2.tyOs t os) :=
  h.sub fun n hn => by unfold W2.tyOs at hn; split at hn; exact hn; simp [LvIn] at hn

theorem OsNoX.of_names {Γ Γ' : Ctx} {x : String} {os : List Node}
    (hn : Γ'.map Prod.fst = Γ.map Prod.fst) (h : OsNoX Γ x os) : OsNoX Γ' x os := fun n hm => by
  rw [nameAt_of_names hn]; exact h n hm

theorem OsNoX.tail {Γ : Ctx} {x : String} {os : List Node} (h : OsNoX Γ x os) :
    OsNoX Γ.tail x os := fun n hm => nameAt_tail_ne (h n hm)

theorem OsNoX.drop {Γ : Ctx} {x : String} {os : List Node} (h : OsNoX Γ x os) :
    ∀ k, OsNoX (Γ.drop k) x os
  | 0 => h
  | k + 1 => by rw [← List.tail_drop]; exact (OsNoX.drop h k).tail

theorem OsNoX.cons {Γ : Ctx} {x y : String} {e : Entry} {os : List Node}
    (hb : ∀ n, LvIn n os → n < Γ.length) (h : OsNoX Γ x os) : OsNoX ((y, e) :: Γ) x os :=
  fun n hm => by rw [nameAt_cons_lt (hb n hm)]; exact h n hm

theorem OsNoX.of_lvl {Γ : Ctx} {x y : String} {n : Nat} (hl : Γ.lvl y = some n) (hy : y ≠ x) :
    OsNoX Γ x [.loc n] := fun m hm => by
  simp only [LvIn, List.mem_singleton, Node.loc.injEq, reduceCtorEq, or_false] at hm; subst hm
  rw [nameAt_of_lvl hl]; exact fun e => hy (Option.some.inj e)

theorem osBnd_loc {L : Nat} {os : List Node} (h : Soundness.OsBnd L os) :
    ∀ n, LvIn n os → n < L := fun n hn => hn.elim (fun hn => h _ hn n rfl) (fun hn => h _ hn n rfl)

theorem NoBr.tail {Γ : Ctx} {x : String} (h : NoBr Γ x) : NoBr Γ.tail x :=
  fun y r hm => (h y r (List.mem_of_mem_tail hm)).tail

theorem NoBr.drop {Γ : Ctx} {x : String} (h : NoBr Γ x) : ∀ k, NoBr (Γ.drop k) x
  | 0 => h
  | k + 1 => by rw [← List.tail_drop]; exact (NoBr.drop h k).tail

/-- Every borrow of the second entry holds what one of the first does, or is dead. -/
def EntNG (a b : Entry) : Prop :=
  ∀ r', b = .ref r' → ∃ r, a = .ref r ∧ ∀ n, LvIn n r'.os → LvIn n r.os

theorem EntNG.refl (e : Entry) : EntNG e e := fun r' h => ⟨r', h, fun _ h => h⟩

theorem EntNG.killLe {a b : Entry} (h : Soundness.Entry.KillLe a b) : EntNG a b := by
  rcases h with rfl | ⟨r, rfl, rfl⟩
  · exact EntNG.refl _
  · intro r' h; cases h
    exact ⟨r, rfl, fun n hn => by simp [LvIn, RefE.kill] at hn⟩

theorem EntNG.disown (e : Entry) : EntNG e e.disown := by
  intro r' h
  cases e with
  | ref r =>
    simp only [Entry.disown] at h
    split at h
    · cases h; exact ⟨r', rfl, fun _ h => h⟩
    · cases h; exact ⟨r, rfl, fun n hn => by simp [LvIn, RefE.kill] at hn⟩
  | selfS hn o => cases o <;> simp [Entry.disown] at h
  | _ => simp [Entry.disown] at h

theorem pw_names {R : Entry → Entry → Prop} : ∀ {Γ Γ' : Ctx}, Soundness.Ctx.Pw R Γ Γ' →
    Γ'.map Prod.fst = Γ.map Prod.fst
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, ⟨h1, _, h3⟩ => by simp [h1, pw_names h3]
  | [], _ :: _, h | _ :: _, [], h => absurd h id

theorem pw_mem {R : Entry → Entry → Prop} : ∀ {Γ Γ' : Ctx}, Soundness.Ctx.Pw R Γ Γ' →
    ∀ {y : String} {b : Entry}, (y, b) ∈ Γ' → ∃ a, (y, a) ∈ Γ ∧ R a b
  | [], [], _, _, _, h => by cases h
  | (x, a) :: Γ, (z, b) :: Γ', ⟨h1, h2, h3⟩, y, b', h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; subst h1; exact ⟨a, List.mem_cons_self, h2⟩
    · obtain ⟨a', ha', hR⟩ := pw_mem h3 h
      exact ⟨a', List.mem_cons_of_mem _ ha', hR⟩
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => absurd h id

theorem NoBr.pw {Γ Γ' : Ctx} {x : String} (h : Soundness.Ctx.Pw EntNG Γ Γ') (hb : NoBr Γ x) :
    NoBr Γ' x := fun y r hm n hn => by
  obtain ⟨a, ha, hR⟩ := pw_mem h hm
  obtain ⟨r0, rfl, hs⟩ := hR r rfl
  rw [nameAt_of_names (pw_names h)]; exact hb y r0 ha n (hs n hn)

theorem NoBr.killIn {Γ Γ' : Ctx} {x : String} (Δ : Ctx) (bad : Node → Bool)
    (h : Ctx.killIn Δ bad Γ = some Γ') (hb : NoBr Γ x) : NoBr Γ' x :=
  hb.pw ((Soundness.Ctx.Pw.killLe Δ bad h).mono fun _ _ h => EntNG.killLe h)

theorem NoBr.killSharedIn {Γ Γ' : Ctx} {x : String} (Δ : Ctx) (bad : Node → Bool)
    (h : Ctx.killSharedIn Δ bad Γ = some Γ') (hb : NoBr Γ x) : NoBr Γ' x :=
  hb.pw ((pw_killSharedLe Δ bad h).mono fun _ _ h => EntNG.killLe h)

theorem NoBr.prune {Γ : Ctx} {x : String} (hb : NoBr Γ x) : NoBr Γ.prune x :=
  hb.pw ((Soundness.Ctx.Pw.pruneLe Γ).mono fun _ _ h => EntNG.killLe h)

theorem OsNoX.prune {Γ : Ctx} {x : String} {os : List Node} (h : OsNoX Γ x os) :
    OsNoX Γ.prune x os := h.of_names (pw_names (Soundness.Ctx.Pw.pruneLe Γ))

theorem NoBr.map {F : String × Entry → String × Entry} {Γ : Ctx} {x : String}
    (hF : ∀ y e, (F (y, e)).1 = y ∧ EntNG e (F (y, e)).2) (hb : NoBr Γ x) : NoBr (Γ.map F) x :=
  hb.pw (Soundness.Ctx.Pw.of_map hF Γ)

/-- Moving a field of `finally`'s `self` changes no borrow (slice B). -/
theorem NoBr.setField (f : String) (b : Bool) {Γ : Ctx} {x : String} (hb : NoBr Γ x) :
    NoBr (Γ.setField f b) x :=
  hb.map fun y e => by
    cases e with
    | selfS hn o => cases o <;> exact ⟨rfl, fun r' h => by cases h⟩
    | _ => exact ⟨rfl, EntNG.refl _⟩

theorem NoBr.hold (H : List String) {Γ : Ctx} {x : String} (hb : NoBr Γ x) : NoBr (Γ.hold H) x :=
  hb.map fun y e => ⟨rfl, by
    dsimp only; split
    · cases e with
      | loc t o => cases o <;> (intro r' h; cases h)
      | _ => exact EntNG.refl _
    · exact EntNG.refl _⟩

theorem pw_disown (y : String) : ∀ Γ : Ctx, Soundness.Ctx.Pw EntNG Γ (Γ.disown y)
  | [] => trivial
  | (z, e) :: Γ => by
    simp only [Ctx.disown]
    split
    · exact ⟨rfl, EntNG.disown e, Soundness.Ctx.Pw.refl EntNG.refl Γ⟩
    · exact ⟨rfl, EntNG.refl e, pw_disown y Γ⟩

theorem NoBr.disown (y : String) {Γ : Ctx} {x : String} (hb : NoBr Γ x) : NoBr (Γ.disown y) x :=
  hb.pw (pw_disown y Γ)

theorem pw_reown (y : String) : ∀ Γ : Ctx, Soundness.Ctx.Pw EntNG Γ (Γ.reown y)
  | [] => trivial
  | (z, e) :: Γ => by
    simp only [Ctx.reown]
    split
    · refine ⟨rfl, ?_, Soundness.Ctx.Pw.refl EntNG.refl Γ⟩
      cases e with
      | loc t o => intro r' h; cases h
      | _ => exact EntNG.refl _
    · exact ⟨rfl, EntNG.refl e, pw_reown y Γ⟩

theorem pw_restore : ∀ (Γ Δ : Ctx), Soundness.Ctx.Pw EntNG Γ (Ctx.restore Γ Δ)
  | [], Δ => by cases Δ <;> trivial
  | (y, a) :: Γ, [] => Soundness.Ctx.Pw.refl EntNG.refl _
  | (y, a) :: Γ, (_, b) :: Δ => by
    simp only [Ctx.restore]
    refine ⟨rfl, ?_, pw_restore Γ Δ⟩
    cases a with
    | held t => cases b <;> (first | (intro r' h; cases h) | exact EntNG.refl _)
    | _ => exact EntNG.refl _

theorem NoBr.use {Γ Γ' : Ctx} {E : List Nat} {hs : List Node} {x : String}
    (h : Γ.use p E hs = some Γ') (hb : NoBr Γ x) : NoBr Γ' x := by
  unfold Ctx.use at h
  split at h
  · cases h
  · exact hb.killIn _ _ h

theorem setOs_names (y : String) (os : List Node) :
    ∀ Γ : Ctx, (Γ.setOs y os).map Prod.fst = Γ.map Prod.fst
  | [] => rfl
  | (z, e) :: Γ => by
    simp only [Ctx.setOs]; split <;> simp [setOs_names y os Γ]

theorem NoBr.setOs (y : String) {os : List Node} {x : String} :
    ∀ {Γ : Ctx}, NoBr Γ x → OsNoX Γ x os → NoBr (Γ.setOs y os) x := by
  intro Γ hb hos
  have hn := setOs_names y os Γ
  have key : ∀ {Γ : Ctx} {z : String} {r' : RefE}, (z, Entry.ref r') ∈ Γ.setOs y os →
      (∃ r, (z, Entry.ref r) ∈ Γ ∧ r' = r) ∨ r'.os = os := by
    intro Γ
    induction Γ with
    | nil => intro _ _ h; cases h
    | cons a Γ ih =>
      obtain ⟨w, e⟩ := a
      intro z r' h
      simp only [Ctx.setOs] at h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · cases e with
          | ref r => cases h; exact .inr rfl
          | _ => cases h
        · exact .inl ⟨r', List.mem_cons_of_mem _ h, rfl⟩
      · rcases List.mem_cons.mp h with h | h
        · cases h; exact .inl ⟨r', List.mem_cons_self, rfl⟩
        · rcases ih h with ⟨r, hr, e⟩ | e
          · exact .inl ⟨r, List.mem_cons_of_mem _ hr, e⟩
          · exact .inr e
  intro z r' hm n hl
  rw [nameAt_of_names hn]
  rcases key hm with ⟨r, hr, e⟩ | e
  · rw [e] at hl; exact hb z r hr n hl
  · rw [e] at hl; exact hos n hl

theorem entry_join_ref {a b : Entry} {r : RefE} (h : Entry.join p a b = some (.ref r)) :
    ∃ ra rb, a = .ref ra ∧ b = .ref rb ∧ ∀ n, LvIn n r.os → LvIn n ra.os ∨ LvIn n rb.os := by
  cases a <;> cases b <;> simp only [Entry.join] at h <;> (try split at h) <;> (try simp at h)
  rename_i ra rb _
  subst h
  refine ⟨ra, rb, rfl, rfl, fun n hn => ?_⟩
  rcases hn with hn | hn <;> rcases List.mem_append.mp (List.mem_eraseDups.mp hn) with h' | h'
  · exact .inl (.inl h')
  · exact .inr (.inl h')
  · exact .inl (.inr h')
  · exact .inr (.inr h')

theorem join_names : ∀ {A B J : Ctx}, Ctx.join p A B = some J → A.map Prod.fst = B.map Prod.fst
  | [], [], _, _ => rfl
  | (y, a) :: A, (z, b) :: B, J, h => by
    simp only [Ctx.join] at h
    split at h
    · rename_i hyz
      split at h
      · rename_i e R _ hR
        simp only [beq_iff_eq] at hyz
        simp [hyz, join_names hR]
      · cases h
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Ctx.join] at h

theorem join_mem : ∀ {A B J : Ctx}, Ctx.join p A B = some J → ∀ {y : String} {e : Entry},
    (y, e) ∈ J → ∃ a b, (y, a) ∈ A ∧ (y, b) ∈ B ∧ Entry.join p a b = some e
  | [], [], J, h, _, _, hm => by simp only [Ctx.join, Option.some.injEq] at h; subst h; cases hm
  | (w, a) :: A, (z, b) :: B, J, h, y, e, hm => by
    simp only [Ctx.join] at h
    split at h
    · rename_i hyz
      simp only [beq_iff_eq] at hyz
      subst hyz
      split at h
      · rename_i e' R he hR
        cases h
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm; exact ⟨a, b, List.mem_cons_self, List.mem_cons_self, he⟩
        · obtain ⟨a', b', ha, hb, hj⟩ := join_mem hR hm
          exact ⟨a', b', List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hj⟩
      · cases h
    · cases h
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => by simp [Ctx.join] at h

theorem NoBr.join {A B J : Ctx} {x : String} (h : Ctx.join p A B = some J) (ha : NoBr A x)
    (hb : NoBr B x) : NoBr J x := fun y r hm n hn => by
  have hJ : J.map Prod.fst = A.map Prod.fst :=
    Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join h)
  rw [nameAt_of_names hJ]
  obtain ⟨a, b, ham, hbm, hj⟩ := join_mem h hm
  obtain ⟨ra, rb, rfl, rfl, hs⟩ := entry_join_ref hj
  rcases hs n hn with h1 | h1
  · exact ha y ra ham n h1
  · rw [nameAt_of_names (join_names h)]; exact hb y rb hbm n h1

theorem NoBr.joinAll : ∀ {Γ : Ctx} {Ls : List Ctx} {J : Ctx} {x : String},
    NoBr Γ x → (∀ L ∈ Ls, NoBr L x) → joinAll p Γ Ls = some J → NoBr J x
  | Γ, [], J, _, hΓ, _, h => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; exact hΓ
  | Γ, L :: Ls, J, _, hΓ, hL, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact NoBr.joinAll (NoBr.join hJ' hΓ (hL L List.mem_cons_self))
        (fun L' h' => hL L' (List.mem_cons_of_mem _ h')) h
    · cases h

theorem joinAll_names : ∀ {Γ : Ctx} {Ls : List Ctx} {J : Ctx}, joinAll p Γ Ls = some J →
    J.map Prod.fst = Γ.map Prod.fst
  | Γ, [], J, h => by simp only [W2.joinAll, Option.some.injEq] at h; subst h; rfl
  | Γ, L :: Ls, J, h => by
    simp only [W2.joinAll] at h
    split at h
    · rename_i J' hJ'
      exact (joinAll_names h).trans (Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join hJ'))
    · cases h

theorem nb_ent_of_mem {Γ : Ctx} {y : String} {e : Entry} (h : (y, e) ∈ Γ) :
    ∃ n, Γ.ent n = some e := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr h)
  exact ⟨n, by simp [Ctx.ent, hn]⟩

theorem NoBr.cons {Γ : Ctx} {x y : String} {e : Entry} (hb : Soundness.Ctx.Bnd Γ) (h : NoBr Γ x)
    (he : ∀ r, e = .ref r → OsNoX Γ x r.os ∧ ∀ n, LvIn n r.os → n < Γ.length) :
    NoBr ((y, e) :: Γ) x := fun z r hm => by
  rcases List.mem_cons.mp hm with hm | hm
  · cases hm
    obtain ⟨h1, h2⟩ := he r rfl
    exact h1.cons h2
  · obtain ⟨n, hn⟩ := nb_ent_of_mem hm
    exact (h z r hm).cons (osBnd_loc (hb.1 n r hn))

theorem NoBr.pushBinds : ∀ (bs : List (String × Ty)) {Γ : Ctx} {x : String}, Soundness.Ctx.Bnd Γ →
    NoBr Γ x → NoBr (W2.pushBinds bs Γ) x
  | [], _, _, _, h => h
  | b :: bs, Γ, _, hb, h => by
    rw [show W2.pushBinds (b :: bs) Γ = W2.pushBinds bs ((b.1, Entry.loc b.2 true) :: Γ) from rfl]
    exact NoBr.pushBinds bs (hb.push (fun r h => by cases h) fun i h => by cases h)
      (h.cons hb fun r h => by cases h)

theorem OsNoX.of_lvlV {Γ : Ctx} {x y : String} {n : Nat} (hl : Γ.lvl y = some n) (hy : y ≠ x) :
    OsNoX Γ x [.loc n, .variant n none] := fun m hm => by
  have hmn : m = n := by rcases hm with hm | hm <;> simp at hm <;> omega
  subst hmn
  rw [nameAt_of_lvl hl]; exact fun e => hy (Option.some.inj e)

/-- Binders of `match &q` whose origins `os` name no `x` and only levels below. -/
theorem NoBr.pushRefs (mt : Bool) {os : List Node} : ∀ (bs : List (String × Ty)) {Γ : Ctx}
    {x : String}, Soundness.Ctx.Bnd Γ → NoBr Γ x → OsNoX Γ x os → Soundness.OsBnd Γ.length os →
    Soundness.Ctx.Bnd (W2.pushRefs mt os bs Γ) ∧ NoBr (W2.pushRefs mt os bs Γ) x
  | [], _, _, hb, h, _, _ => ⟨hb, h⟩
  | b :: bs, Γ, _, hb, h, ho, hob => by
    rw [show W2.pushRefs mt os (b :: bs) Γ =
      W2.pushRefs mt os bs ((b.1, Entry.ref ⟨.ref b.2, os, mt, false⟩) :: Γ) from rfl]
    exact NoBr.pushRefs mt bs (hb.push (fun r he => by cases he; exact hob) fun i he => by cases he)
      (h.cons hb fun r he => by cases he; exact ⟨ho, osBnd_loc hob⟩) (ho.cons (osBnd_loc hob))
      (hob.mono (Nat.le_succ _))

theorem OsNoX.reach {Γ : Ctx} {x : String} {os : List Node} (hΓ : NoBr Γ x) (h : OsNoX Γ x os) :
    OsNoX Γ x (Γ.reach os) := fun n hn =>
  have key := Soundness.Ctx.reachF_ind (Γ := Γ)
    (fun o => ∀ n, (o = .loc n ∨ o = .variant n none) → nameAt Γ n ≠ some x)
    (fun m r _ he o ho n e => by
      obtain ⟨y, hy⟩ := Soundness.Ctx.ent_mem he
      exact hΓ y r hy n (e.elim (fun e => .inl (e ▸ ho)) (fun e => .inr (e ▸ ho))))
    Γ.length os (fun o ho n e => h n (e.elim (fun e => .inl (e ▸ ho)) (fun e => .inr (e ▸ ho))))
  hn.elim (fun hn => key _ hn n (.inl rfl)) (fun hn => key _ hn n (.inr rfl))

theorem OsNoX.ofDeref {Γ : Ctx} {x : String} (hΓ : NoBr Γ x) :
    ∀ {q : Place} {u : Ty} {os : List Node}, derefPlace p Γ q = some (u, os) → OsNoX Γ x os
  | .var y, u, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i r hr
      split at h
      · cases h; exact hΓ y r (ctx_find_mem hr)
      · cases h
    · cases h
  | .deref q, u, os, h => by
    simp only [derefPlace] at h
    split at h
    · rename_i u' os' hq
      cases h; exact (OsNoX.ofDeref hΓ hq).reach hΓ
    · cases h
  | .selfField _, _, _, h | .field .., _, _, h => by simp [derefPlace] at h

theorem OsNoX.ofBorrow {Γ : Ctx} {x y : String} {t : Ty} {os : List Node} (hΓ : NoBr Γ x)
    (hy : y ≠ x) (h : borrowPlace p Γ (.var y) = some (t, os)) : OsNoX Γ x os := by
  simp only [borrowPlace] at h
  split at h
  · rename_i n _ _ hl _
    split at h
    · cases h; exact OsNoX.of_lvl hl hy
    · cases h
  · rename_i n _ hl _
    split at h
    · cases h
    · cases h; exact OsNoX.of_lvl hl hy
  · rename_i n r hl hr
    split at h
    · cases h
      exact OsNoX.append (OsNoX.of_lvl hl hy) (hΓ y r (ctx_find_mem hr))
    · cases h
  · cases h

/-- `NoBr` of an outcome: its context, its value's origins, every abort point's context. -/
def NoBrO (o : Out) (x : String) : Prop :=
  NoBr o.ctx x ∧ OsNoX o.ctx x o.os ∧ ∀ r ∈ o.arr, NoBr r.ctx x

/-- `AsgOK` of a part: fewer names assigned. -/
theorem AsgOK.sub {Γ : Ctx} {e e' : Expr} (h : AsgOK Γ e) (hs : ∀ x ∈ asgs e', x ∈ asgs e) :
    AsgOK Γ e' :=
  fun x hx => h x (hs x hx)

/-- Code assigning nothing asks nothing. -/
theorem AsgOK.of_nil {Γ : Ctx} {e : Expr} (h : asgs e = []) : AsgOK Γ e :=
  fun x hx => by rw [h] at hx; cases hx

/-- `AsgOK` on a guard's view, the block assigning only names it names free (G2 (b)): the view
keeps every entry of a name in `H ⊇ G` as it is and only kills other borrows. -/
theorem AsgOK.view {Γ : Ctx} {g : Expr} {G : List String} (h : AsgOK Γ g)
    (hs : ∀ y ∈ asgs g, y ∈ G) : AsgOK (Γ.view (W2.guardNames Γ G)) g := by
  intro x hx
  refine ⟨fun z hz hzx t => ?_, (h x hx).2.map fun y e => ⟨rfl, by
    dsimp only; split
    · exact EntNG.refl _
    · exact EntNG.disown e⟩⟩
  obtain ⟨⟨y, e⟩, he, rfl⟩ := List.mem_map.mp hz
  dsimp only at hzx; subst hzx
  have hc : (W2.guardNames Γ G).contains y = true := by
    simp only [W2.guardNames, List.contains_iff_mem]; exact List.mem_append_left _ (hs y hx)
  show (if (W2.guardNames Γ G).contains y then e else e.disown) ≠ _
  simp only [hc, ↓reduceIte]
  exact (h y hx).1 (y, e) he rfl t

/-- `AsgOK` at a guard's run on a record's install part (G2 (b)): `restore` only owns held
entries again, `prune` only kills borrows. -/
theorem AsgOK.cut {A : Ctx} {g : Expr} (h : AsgOK A g) (Γ0 : Ctx) :
    AsgOK (W2.Ctx.restore A Γ0).prune g := by
  intro x hx
  exact ⟨(NoMv.restore Γ0 (h x hx).1).prune, ((h x hx).2.pw (pw_restore A Γ0)).prune⟩

theorem nb_arrs_app {x : String} {A B : List Arr} (ha : ∀ r ∈ A, NoBr r.ctx x)
    (hb : ∀ r ∈ B, NoBr r.ctx x) : ∀ r ∈ A ++ B, NoBr r.ctx x :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem NoBr.callUse {Γ Γ' : Ctx} {f : String} {caps : List String} {hs : List Node} {x : String}
    (h : W2.callUse p C Γ f caps hs = some Γ') (hb : NoBr Γ x) : NoBr Γ' x := by
  dsimp only [W2.callUse] at h
  split at h
  · cases h
  · exact hb.use h

theorem NoBr.finUse {hd : HandlerDecl} {caps : List String} {Γ Γ' : Ctx} {hs : List Node}
    {x : String} (h : W2.finUse p hd caps Γ hs = some Γ') (hb : NoBr Γ x) : NoBr Γ' x := by
  unfold W2.finUse at h
  split at h
  · cases h; exact hb
  · exact hb.use h

theorem NoBr.reown (y : String) {Γ : Ctx} {x : String} (hb : NoBr Γ x) : NoBr (Γ.reown y) x :=
  hb.pw (pw_reown y Γ)

theorem NoBr.restore {Γ : Ctx} (Δ : Ctx) {x : String} (hb : NoBr Γ x) :
    NoBr (Ctx.restore Γ Δ) x :=
  hb.pw (pw_restore Γ Δ)

theorem OsNoX.gle {Γ Γ' : Ctx} {x : String} {os : List Node} (hg : Soundness.Ctx.GLe p Γ' Γ)
    (h : OsNoX Γ x os) : OsNoX Γ' x os :=
  h.of_names (Soundness.Ctx.GLe.names hg)

theorem OsNoX.callBorrows {Γ : Ctx} {x f : String} {caps : List String} :
    OsNoX Γ x (W2.callBorrows C f caps Γ) := fun n hn => by
  rcases hn with hn | hn <;>
  · simp only [W2.callBorrows, List.mem_flatMap] at hn
    obtain ⟨j, -, hj⟩ := hn
    split at hj
    · simp at hj
    · cases hj

theorem OsNoX.opOrigins {Γ : Ctx} {x : String} {i : InstE} {l : Nat} {op : String} {k : Kind} :
    OsNoX Γ x (W2.opOrigins Γ i l op k) := fun n hn => by
  rcases hn with hn | hn <;>
  · unfold W2.opOrigins at hn
    split at hn
    · split at hn
      · simp at hn
      · simp only [List.mem_append] at hn
        rcases hn with hn | hn <;> split at hn <;> simp at hn
    · simp at hn

theorem NoBr.finArrs {hd : HandlerDecl} {caps : List String} {x : String} :
    ∀ {rs rs' : List Arr}, W2.finArrs p hd caps rs = some rs' → (∀ r ∈ rs, NoBr r.ctx x) →
      ∀ r ∈ rs', NoBr r.ctx x
  | [], rs', hf, _ => by
    simp only [W2.finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [W2.finArrs] at hf
    split at hf
    · rename_i L rs'' hL hr
      cases hf
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact NoBr.finUse hL (ha r List.mem_cons_self)
      · exact NoBr.finArrs hr (fun y hy => ha y (List.mem_cons_of_mem _ hy)) y hy
    · cases hf

theorem NoBrO.joinOut {a b j : Out} {x : String} (ha : NoBrO a x) (hb : NoBrO b x)
    (h : W2.joinOut p a b = some j) : NoBrO j x := by
  unfold W2.joinOut at h
  have harr := nb_arrs_app ha.2.2 hb.2.2
  split at h
  · cases h; exact ⟨hb.1, hb.2.1, harr⟩
  split at h
  · cases h; exact ⟨ha.1, ha.2.1, harr⟩
  split at h
  · cases h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hn : J.map Prod.fst = a.ctx.map Prod.fst :=
    Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join hJ)
  exact ⟨NoBr.join hJ ha.1 hb.1,
    OsNoX.append (ha.2.1.of_names hn) (hb.2.1.of_names (hn.trans (join_names hJ))), harr⟩

theorem NoBrO.joinArms {x : String} : ∀ {o : Out} {os : List Out} {j : Out},
    W2.joinArms p o os = some j → (∀ y ∈ o :: os, NoBrO y x) → NoBrO j x
  | o, [], j, h, ho => by
    simp only [W2.joinArms, Option.some.injEq] at h; subst h; exact ho _ List.mem_cons_self
  | o, o' :: os, j, h, ho => by
    simp only [W2.joinArms] at h
    obtain ⟨j', hj', h⟩ := Option.bind_eq_some_iff.mp h
    refine NoBrO.joinArms h fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact NoBrO.joinOut (ho _ List.mem_cons_self)
        (ho _ (List.mem_cons_of_mem _ List.mem_cons_self)) hj'
    · exact ho y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))

theorem chkArgs_nil' {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node}
    (h : chkArgs p C Γ done ts [] = some r) : r = (Γ, [], false, []) := by
  cases ts with
  | nil => simp only [chkArgs, Option.some.injEq] at h; exact h.symm
  | cons => simp [chkArgs] at h

theorem with_entry_nref {ce : HCert} {hd : HandlerDecl} {caps : List String} {Γ : Ctx} {we : Entry}
    (hwe : withEntry p ce hd caps Γ = some we) (r : RefE) : we ≠ .ref r := fun he => by
  subst he; unfold withEntry at hwe; split at hwe
  · cases hwe
  · dsimp only at hwe; split at hwe <;> cases hwe

/-- `chk_noBrO`'s `with` case (no operands, S1), given its body's. -/
theorem with_noBrO {l : Nat} {c hn : String} {caps : List String} {body : Expr}
    {Γ : Ctx} {o : Out} {x : String} (hbn : Soundness.Ctx.Bnd Γ) (hm : NoBr Γ x)
    (hB : ∀ {Γ' : Ctx} {o : Out}, Soundness.Ctx.Bnd Γ' → NoBr Γ' x → chk p C Γ' body = some o →
      NoBrO o x)
    (h : chk p C Γ (.with_ l c hn caps [] body) = some o) : NoBrO o x := by
  simp only [chk] at h
  split at h
  · split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        rename_i Γ0 aarr adead aos hargs
        have h0 := chkArgs_nil' hargs
        simp only [Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
        split at h
        · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
        split at h
        · contradiction
        rename_i we hwe
        split at h
        · rename_i T hd Γb arr bos hb
          obtain ⟨b1, b2, b3⟩ := hB
            (Soundness.Ctx.Bnd.pushI hbn (fun r he => absurd he (with_entry_nref hwe r))
              (Soundness.withEntry_reach_lt hbn.2 hwe))
            (NoBr.cons hbn hm fun r he => absurd he (with_entry_nref hwe r)) hb
          have hown : ∀ r ∈ arr, NoBr r.ctx.tail x := fun r hr => (b3 r hr).tail
          have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, NoBr r.ctx x :=
            fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
          have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, NoBr r.ctx x :=
            fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
          split at h
          · contradiction
          · rename_i Γj hj
            have hbt : NoBr Γb x := b1.tail
            have hΓj : NoBr Γj x := by
              have ho : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), NoBr L x := by
                intro L hL
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact hown r (List.mem_filter.mp hr).1
              split at hj
              · split at hj
                · cases hj; exact hbt
                · rename_i L Ls hLs
                  rw [hLs] at ho
                  exact NoBr.joinAll (ho L List.mem_cons_self)
                    (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) hj
              · exact NoBr.joinAll hbt ho hj
            split at h
            · rename_i Γa pe hfu hfa
              have ha : NoBr Γa x := NoBr.finUse hfu hΓj.prune
              have hos : OsNoX Γa x (W2.tyOs T bos) := by
                by_cases hT : T = .never
                · subst hT; exact fun n hn => by simp [LvIn, W2.tyOs, isRefTy] at hn
                · simp only [hT, ↓reduceIte] at hj
                  refine ((OsNoX.ty T b2.tail).of_names (joinAll_names hj)).prune.gle
                    (Soundness.Ctx.GLe.finUse hfu)
              have hpe : ∀ r ∈ pe, NoBr r.ctx x :=
                NoBr.finArrs hfa (nb_arrs_app hpass (hesc _ _))
              have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, NoBr r.ctx x :=
                fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
              repeat' (split at h)
              all_goals first | contradiction | (cases h; first
                | exact ⟨ha, hos, nb_arrs_app (nb_arrs_app (by simp) hpe) (hfin _)⟩
                | exact ⟨ha, hos, nb_arrs_app (nb_arrs_app (by simp) hpe) (by simp)⟩)
            · contradiction
        · contradiction
      · contradiction
  · contradiction

/-- Slice B stub: `chk_noBrO` of a `with` with arguments (the handler's fields), given the
statement for its body (`hB`) and for its arguments (`chkArgs_noBrO`, `hA'`). -/
theorem with_noBrO_cons (hf : Soundness.Frag p) {l : Nat} {c hn : String} {caps : List String}
    {a : Expr} {as : List Expr} {body : Expr} {Γ : Ctx} {o : Out} {x : String}
    (hB : ∀ {Γ' : Ctx} {o : Out}, Soundness.Ctx.Bnd Γ' → NoBr Γ' x → chk p C Γ' body = some o →
      NoBrO o x)
    (hA' : ∀ {Γ' : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      Soundness.Ctx.Bnd Γ' → NoBr Γ' x → chkArgs p C Γ' done ts (a :: as) = some r →
      NoBr r.1 x ∧ OsNoX r.1 x r.2.2.2 ∧ ∀ a ∈ r.2.1, NoBr a.ctx x)
    (_hw : codeS1 (.with_ l c hn caps (a :: as) body) = true)
    (hA : W4.argsIn (W4.sigOf p) (.with_ l c hn caps (a :: as) body) = true)
    (_hc : (borrowsOf (.with_ l c hn caps (a :: as) body)).contains x = false)
    (hbn : Soundness.Ctx.Bnd Γ) (hm : NoBr Γ x)
    (h : chk p C Γ (.with_ l c hn caps (a :: as) body) = some o) : NoBrO o x := by
  simp only [W4.argsIn, Bool.and_eq_true] at hA
  simp only [chk] at h
  split at h
  · rename_i hd sigs hhd _
    have hmem : hd ∈ p.handlers := by
      unfold findHandler at hhd; exact List.mem_of_find?_eq_some hhd
    split at h
    · contradiction
    · split at h
      · split at h
        · contradiction
        rename_i Γ0 aarr adead aos hargs
        have hts : W4.argsOkTs (hd.fields.map (·.ty)) (a :: as) = true :=
          W4.argsOkTs_of_last _ fun t ht => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.dropLast_subset _ ht)
            exact W4.isRefTy_of_tyW2' ((Soundness.frag_handler hf hmem).1 q hq)
        have hbn0 : Soundness.Ctx.Bnd Γ0 := (Soundness.chkArgs_bnd hf _ hargs hts hA.1 hbn).1
        obtain ⟨hm0, -, harr0⟩ := hA' hbn hm hargs
        split at h
        · cases h; exact ⟨hm0, OsNoX.nil, harr0⟩
        split at h
        · contradiction
        rename_i we hwe
        split at h
        · rename_i T hd' Γb arr bos hb
          obtain ⟨b1, b2, b3⟩ := hB
            (Soundness.Ctx.Bnd.pushI hbn0 (fun r he => absurd he (with_entry_nref hwe r))
              (Soundness.withEntry_reach_lt hbn0.2 hwe))
            (NoBr.cons hbn0 hm0 fun r he => absurd he (with_entry_nref hwe r)) hb
          have hown : ∀ r ∈ arr, NoBr r.ctx.tail x := fun r hr => (b3 r hr).tail
          have hpass : ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, NoBr r.ctx x :=
            fun r hr => by
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact hown r' (List.mem_filter.mp hr').1
          have hesc : ∀ hd' ce', ∀ r ∈ W2.withEscs hd' ce' caps c arr, NoBr r.ctx x :=
            fun _ _ r hr => by
              obtain ⟨r', hr', -, hr⟩ := W2.withEscs_mem hr
              rw [W2.escArrs_ctx hr]
              exact hown r' hr'
          split at h
          · contradiction
          · rename_i Γj hj
            have hbt : NoBr Γb x := b1.tail
            have hΓj : NoBr Γj x := by
              have ho : ∀ L ∈ (arr.filter (·.cap == c)).map (·.ctx.tail), NoBr L x := by
                intro L hL
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
                exact hown r (List.mem_filter.mp hr).1
              split at hj
              · split at hj
                · cases hj; exact hbt
                · rename_i L Ls hLs
                  rw [hLs] at ho
                  exact NoBr.joinAll (ho L List.mem_cons_self)
                    (fun L' h' => ho L' (List.mem_cons_of_mem _ h')) hj
              · exact NoBr.joinAll hbt ho hj
            split at h
            · rename_i Γa pe hfu hfa
              have ha : NoBr Γa x := NoBr.finUse hfu hΓj.prune
              have hos : OsNoX Γa x (W2.tyOs T bos) := by
                by_cases hT : T = .never
                · subst hT; exact fun n hn => by simp [LvIn, W2.tyOs, isRefTy] at hn
                · simp only [hT, ↓reduceIte] at hj
                  refine ((OsNoX.ty T b2.tail).of_names (joinAll_names hj)).prune.gle
                    (Soundness.Ctx.GLe.finUse hfu)
              have hpe : ∀ r ∈ pe, NoBr r.ctx x :=
                NoBr.finArrs hfa (nb_arrs_app hpass (hesc _ _))
              have hfin : ∀ (E : Nat → List String), ∀ r ∈ W2.escArrs E caps Γa, NoBr r.ctx x :=
                fun E r hr => by rw [W2.escArrs_ctx hr]; exact ha
              repeat' (split at h)
              all_goals first | contradiction | (cases h; first
                | exact ⟨ha, hos, nb_arrs_app (nb_arrs_app harr0 hpe) (hfin _)⟩
                | exact ⟨ha, hos, nb_arrs_app (nb_arrs_app harr0 hpe) (by simp)⟩)
            · contradiction
        · contradiction
      · contradiction
  · contradiction

mutual
/-- No borrow comes to hold a level named `x` in a check of code that borrows no `x` (S1b): every
operation keeps the names at each level (`Ctx.GLe.names`), and a push meets no dangling borrow
(`Ctx.Bnd`, `chk_bnd`). -/
theorem chk_noBrO (hf : Soundness.Frag p) : ∀ (e : Expr) {Γ : Ctx} {o : Out} {x : String},
    codeS1 e = true → W4.argsIn (W4.sigOf p) e = true → (borrowsOf e).contains x = false →
    Soundness.Ctx.Bnd Γ → NoBr Γ x → chk p C Γ e = some o → NoBrO o x
  | .unit _, Γ, _, _, _, _, _, _, hm, h | .int .., Γ, _, _, _, _, _, _, hm, h
  | .bool .., Γ, _, _, _, _, _, _, hm, h | .str .., Γ, _, _, _, _, _, _, hm, h
  | .coin _, Γ, _, _, _, _, _, _, hm, h => by
    simp only [chk, Option.some.injEq] at h; subst h; exact ⟨hm, OsNoX.nil, by simp⟩
  | .read _ (.var y), Γ, _, x, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      cases h
      refine ⟨?_, OsNoX.nil, by simp⟩
      dsimp only
      split
      · exact hm
      · exact hm.disown y
    · split at h
      · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
      · contradiction
    · rename_i r hr
      split at h
      · cases h; exact ⟨hm, hm y r (ctx_find_mem hr), by simp⟩
      · contradiction
    · contradiction
  | .let_ _ y ann init body, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [borrowsOf] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    obtain ⟨i1, i2, i3⟩ := chk_noBrO hf init hw.1.1.2 hA.1 hc.1 hbn hm hi
    obtain ⟨ib, io⟩ := Soundness.chk_bnd hf init hi hA.1 hbn
    have io' : Soundness.OsBnd oi.ctx.length oi.os := (Soundness.chk_gle init hi).length ▸ io
    split at h
    · cases h; exact ⟨i1, OsNoX.nil, i3⟩
    split at h
    · contradiction
    split at h
    · rename_i t y' e rest arr bos hb
      split at h
      · cases h
        have hbe : ∀ r, bindE oi.ty oi.os = .ref r → oi.os = r.os := fun r he => by
          unfold bindE at he; split at he <;> cases he; rfl
        obtain ⟨b1, b2, b3⟩ := chk_noBrO hf body hw.1.2 hA.2 hc.2
          (ib.push (fun r he => hbe r he ▸ io') fun i he => by
            unfold bindE at he; split at he <;> cases he)
          (NoBr.cons ib i1 fun r he => hbe r he ▸ ⟨i2, osBnd_loc io'⟩) hb
        refine ⟨b1.tail.prune, (OsNoX.ty t b2.tail).prune, nb_arrs_app i3 fun r hr => ?_⟩
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').tail
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, _, hw, hA, hc, hbn, hm, h | .bin _ _ a b, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [borrowsOf] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a2, a3⟩ := chk_noBrO hf a hw.1.1 hA.1 hc.1 hbn hm ha'
    split at h
    · cases h; exact ⟨a1, OsNoX.nil, a3⟩
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    obtain ⟨b1, b2, b3⟩ := chk_noBrO hf b hw.1.2 hA.2 hc.2
      (Soundness.chk_bnd hf a ha' hA.1 hbn).1 a1 hb
    repeat' split at h
    all_goals first | contradiction | (cases h; first
      | exact ⟨b1, b2, nb_arrs_app a3 b3⟩ | exact ⟨b1, OsNoX.nil, nb_arrs_app a3 b3⟩)
  | .if_ _ c t e, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [borrowsOf] at hc
    have hc' := contains_app_false hc
    have hc'' := contains_app_false hc'.1
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hoc
    obtain ⟨c1, c2, c3⟩ := chk_noBrO hf c hw.1.1.1 hA.1.1 hc''.1 hbn hm hoc
    have cb := (Soundness.chk_bnd hf c hoc hA.1.1 hbn).1
    split at h
    · cases h; exact ⟨c1, OsNoX.nil, c3⟩
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      obtain ⟨t1, t2, t3⟩ := chk_noBrO hf t hw.1.1.2 hA.1.2 hc''.2 cb c1 hot
      obtain ⟨e1, e2, e3⟩ := chk_noBrO hf e hw.1.2 hA.2 hc'.2 cb c1 hoe
      have ha := nb_arrs_app (nb_arrs_app c3 t3) e3
      split at h
      · cases h; exact ⟨e1, e2, ha⟩
      split at h
      · cases h; exact ⟨t1, t2, ha⟩
      split at h
      · contradiction
      split at h
      · rename_i j hj
        cases h
        have hn : j.map Prod.fst = ot.ctx.map Prod.fst :=
          Soundness.Ctx.GLe.names (Soundness.Ctx.GLe.join hj)
        exact ⟨NoBr.join hj t1 e1,
          OsNoX.append (t2.of_names hn) (e2.of_names (hn.trans (join_names hj))), ha⟩
      · contradiction
    · contradiction
  | .structLit .., Γ, _, _, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
    · contradiction
  | .destroy _ y, Γ, _, x, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      · split at h <;> try contradiction
        cases h
        refine ⟨?_, OsNoX.nil, by simp⟩
        dsimp only
        split
        · exact hm
        · exact hm.disown y
    · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
    · contradiction
  | .discard _ y, Γ, _, x, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h; exact ⟨hm.disown y, OsNoX.nil, by simp⟩
      · contradiction
    · contradiction
  | .forget _ y, Γ, _, x, _, _, _, _, hm, h => by
    simp only [chk] at h
    split at h
    · split at h
      · cases h
        refine ⟨?_, OsNoX.nil, by simp⟩
        dsimp only
        split
        · exact hm
        · exact hm.disown y
      · contradiction
    · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
    · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
    · cases h; exact ⟨hm, OsNoX.nil, by simp⟩
    · contradiction
  | .event _ a, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1] at hw
    simp only [W4.argsIn] at hA
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, -, a3⟩ := chk_noBrO hf a hw hA hc hbn hm ha'
    split at h
    · cases h; exact ⟨a1, OsNoX.nil, a3⟩
    split at h
    · contradiction
    · cases h; exact ⟨a1, OsNoX.nil, a3⟩
  | .assign _ (.var y) a, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn] at hA
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, a2, a3⟩ := chk_noBrO hf a hw.1.1.2 hA hc hbn hm ha'
    split at h
    · cases h; exact ⟨a1, OsNoX.nil, a3⟩
    split at h
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨(NoBr.killIn _ _ hk a1).setOs y
          (a2.of_names (pw_names (Soundness.Ctx.Pw.killLe _ _ hk))), OsNoX.nil, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨NoBr.killIn _ _ hk a1, OsNoX.nil, a3⟩
    · split at h
      · contradiction
      · obtain ⟨Γk, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨Γ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hk
        exact ⟨(NoBr.killIn _ _ h1 a1).reown y, OsNoX.nil, a3⟩
    · contradiction
  | .call _ f _ caps args, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1.2
    simp only [W4.argsIn, Bool.and_eq_true] at hA; replace hA := hA.2
    simp only [borrowsOf] at hc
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
        obtain ⟨h1, h2, h3⟩ := chkArgs_noBrO hf args hw hA hc hbn hm hargs
        split at h
        · cases h; exact ⟨h1, OsNoX.nil, h3⟩
        split at h
        · contradiction
        rename_i Γk hk
        have hk1 := NoBr.callUse hk h1
        split at h
        · cases h
          refine ⟨hk1, OsNoX.ty _ (OsNoX.append ((h2.gle (Soundness.Ctx.GLe.callUse hk)).reach hk1)
            OsNoX.callBorrows), nb_arrs_app h3 fun r hr => by rw [W2.callArrs_ctx hr]; exact hk1⟩
        · contradiction
      · contradiction
  | .perform _ c op args, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [W4.argsIn, Bool.and_eq_true] at hA; replace hA := hA.2
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_noBrO hf args hw hA hc hbn hm hargs
          have hR := fun t => OsNoX.ty t (h2.reach h1)
          split at h
          · cases h; exact ⟨h1, OsNoX.nil, h3⟩
          split at h
          · split at h
            · cases h
              exact ⟨h1, hR _, nb_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact h1⟩
            · contradiction
          · cases h; exact ⟨h1, hR _, h3⟩
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i Γ' arr dead aos hargs
          obtain ⟨h1, h2, h3⟩ := chkArgs_noBrO hf args hw hA hc hbn hm hargs
          split at h
          · cases h; exact ⟨h1, OsNoX.nil, h3⟩
          split at h
          · contradiction
          rename_i Γk hk
          have hk1 := NoBr.use hk h1
          have hR := (h2.gle (Soundness.Ctx.GLe.use hk)).reach hk1
          split at h
          · split at h
            · cases h
              exact ⟨hk1, OsNoX.ty _ (hR.append OsNoX.opOrigins),
                nb_arrs_app h3 fun r hr => by rw [List.mem_singleton.mp hr]; exact hk1⟩
            · contradiction
          · cases h; exact ⟨hk1, OsNoX.ty _ (hR.append OsNoX.opOrigins), h3⟩
      · contradiction
    · contradiction
  | .onAbort _ a g, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [borrowsOf] at hc
    have hc := contains_app_false hc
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
        obtain ⟨x1, x2, x3⟩ := chk_noBrO hf a hw.1.1 hA.1 hc.1
          (Soundness.Ctx.Bnd.hold _ hbn) (hm.hold _) hx
        refine ⟨x1.restore Γ, x2.of_names (pw_names (pw_restore _ _)), fun r' hr' => ?_⟩
        obtain ⟨r, hr, og', hog', -, rfl⟩ := W2.guardArrs_mem harr r' hr'
        exact (chk_noBrO hf g hw.1.2 hA.2 hc.2
          (Soundness.Ctx.Bnd.prune_of
            (Soundness.Ctx.GLe.restore _ ((Soundness.chk_gle' a hx).2 r hr))
            (Soundness.Ctx.HeldLe.restore _ ((Soundness.chk_held a hx).2 r hr)) hbn)
          ((x3 r hr).restore Γ).prune hog').1
  | .with_ l c hn caps (a :: as) body, Γ, _, x, hw, hA, hc, hbn, hm, h =>
    with_noBrO_cons hf (fun hb' hm' ho => chk_noBrO hf body (codeS1_with.mp hw).2.2.2.1
      (by simp only [W4.argsIn, Bool.and_eq_true] at hA; exact hA.2)
      (by simp only [borrowsOf] at hc; exact (contains_app_false hc).2) hb' hm' ho)
      (fun hb' hm' hr => chkArgs_noBrO hf (a :: as) (codeS1_with.mp hw).1
        (by simp only [W4.argsIn, Bool.and_eq_true] at hA; exact hA.1)
        (by simp only [borrowsOf] at hc; exact (contains_app_false hc).1) hb' hm' hr)
      hw hA hc hbn hm h
  | .with_ _ c hn caps [] body, Γ, _, x, hw, hA, hc, hbn, hm, h => by
    replace hw := codeS1_with_nil.mp hw
    simp only [W4.argsIn, W4.argsIns, Bool.true_and] at hA
    simp only [borrowsOf, borrowsOfL, List.nil_append] at hc
    exact with_noBrO hbn hm (fun hb' hm' ho => chk_noBrO hf body hw.1 hA hc hb' hm' ho) h
  | .variant _ v bare args, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw; replace hw := hw.1
    simp only [W4.argsIn] at hA
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i Γ' arr dead aos hr
    cases h
    obtain ⟨h1, -, h3⟩ := chkArgs_noBrO hf args hw hA hc hbn hm hr
    exact ⟨h1, OsNoX.nil, h3⟩
  | .match_ _ none a pats bodies, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1, Bool.and_eq_true] at hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    simp only [borrowsOf] at hc
    have hc := contains_app_false hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hx
    obtain ⟨x1, -, x3⟩ := chk_noBrO hf a hw.1.1.2 hA.1 hc.1 hbn hm hx
    split at h
    · cases h; exact ⟨x1, OsNoX.nil, x3⟩
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hAO : W2.armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => simp only at h; cases h; exact ⟨x1, OsNoX.nil, x3⟩
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          have hj' := NoBrO.joinArms hj (armOuts_noBrO hf pats bodies hw.1.2 hA.2 hc.2
            (Soundness.chk_bnd hf a hx hA.1 hbn).1 x1 hAO)
          exact ⟨hj'.1, hj'.2.1, nb_arrs_app x3 hj'.2.2⟩
    · contradiction
  | .abort _ a, Γ, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codeS1] at hw
    simp only [W4.argsIn] at hA
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h <;> try contradiction
    all_goals
      split at h
      · contradiction
      rename_i ox hx
      obtain ⟨x1, -, x3⟩ := chk_noBrO hf a hw hA hc hbn hm hx
      split at h
      · cases h; exact ⟨x1, OsNoX.nil, x3⟩
      split at h
      · contradiction
      split at h
      · cases h
        exact ⟨x1, OsNoX.nil, nb_arrs_app x3 fun r hr => by rw [List.mem_singleton.mp hr]; exact x1⟩
      · contradiction
  | .read _ (.deref _), Γ, _, _, _, _, _, _, hm, h => by
    obtain ⟨_, _, hq, _, rfl⟩ := chk_deref h
    exact ⟨hm, OsNoX.ty _ ((OsNoX.ofDeref hm hq).reach hm), by simp⟩
  | .borrow _ (.var y), Γ, _, x, _, _, hc, _, hm, h => by
    have hyx : y ≠ x := by
      rintro rfl; simp [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · rename_i t os hq
      cases h; exact ⟨hm, OsNoX.ofBorrow hm hyx hq, by simp⟩
    · contradiction
  | .assign _ (.deref q) e, Γ, _, x, hw, hA, hc, hbn, hm, h => by
    obtain ⟨b, rfl, -, he⟩ := codeS1_asgDeref hw
    simp only [W4.argsIn] at hA
    simp only [borrowsOf] at hc
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha'
    obtain ⟨a1, -, a3⟩ := chk_noBrO hf e he hA hc hbn hm ha'
    repeat' (split at h)
    all_goals first | contradiction | (cases h; exact ⟨a1, OsNoX.nil, a3⟩) | (
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨NoBr.killSharedIn _ _ hk a1, OsNoX.nil, a3⟩)
  | .match_ _ (some m) s pats bodies, Γ, _, x, hw, hA, hc, hbn, hm, h => by
    obtain ⟨-, lx, y, rfl, -, -, hbw, -⟩ := codeS1_matchSome hw
    simp only [W4.argsIn, Bool.and_eq_true] at hA
    have hyx : y ≠ x := by rintro rfl; simp [borrowsOf] at hc
    have hc' : (borrowsOfL bodies).contains x = false := by
      simp only [borrowsOf] at hc; exact (contains_app_false (A := [y]) hc).2
    simp only [chk] at h
    split at h
    · contradiction
    rename_i n sos nu hmp
    obtain ⟨k, hk, rfl⟩ := matchPlace_var_os hmp
    split at h
    · contradiction
    rename_i en hen
    split at h
    · contradiction
    split at h
    · contradiction
    have hob : Soundness.OsBnd Γ.length [.loc k, .variant k none] := fun o ho m hm => by
      have := nb_lvl_lt hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp [Node.lvl] at hm <;> omega
    generalize hAR : W2.armRefs p C Γ en m [.loc k, .variant k none] pats bodies = A at h
    cases A with
    | none => contradiction
    | some l =>
      cases l with
      | nil => simp only at h; cases h; exact ⟨hm, OsNoX.nil, by simp⟩
      | cons o os =>
        exact NoBrO.joinArms h (armRefs_noBrO hf pats bodies hbw hA.2 hc' hbn hm
          (OsNoX.of_lvlV hk hyx) hob hAR)
  | .read _ (.selfField f), Γ, _, x, _, _, _, _, hm, h => by
    obtain ⟨_, _, _, -, -, -, harr, hos, hc⟩ := chk_selfField h
    refine ⟨?_, by rw [hos]; exact OsNoX.nil, by simp [harr]⟩
    rcases hc with ⟨-, -, hc⟩ | ⟨-, -, -, -, hc⟩ <;> rw [hc]
    · exact hm
    · exact hm.setField f false
  | .read _ (.field ..), _, _, _, hw, _, _, _, _, _
  | .assign _ (.selfField _) _, _, _, _, hw, _, _, _, _, _
  | .assign _ (.field ..) _, _, _, _, hw, _, _, _, _, _
  | .borrow _ (.selfField _), _, _, _, hw, _, _, _, _, _
  | .borrow _ (.deref _), _, _, _, hw, _, _, _, _, _
  | .borrow _ (.field ..), _, _, _, hw, _, _, _, _, _
  | .resume .., _, _, _, hw, _, _, _, _, _
  | .cancel .., _, _, _, hw, _, _, _, _, _
  | .queue .., _, _, _, hw, _, _, _, _, _ | .push .., _, _, _, hw, _, _, _, _, _
  | .pop .., _, _, _, hw, _, _, _, _, _
  | .dropEmpty .., _, _, _, hw, _, _, _, _, _ | .destroyCaps .., _, _, _, hw, _, _, _, _, _
  | .fieldLit .., _, _, _, hw, _, _, _, _, _
  | .project .., _, _, _, hw, _, _, _, _, _ | .new .., _, _, _, hw, _, _, _, _, _ => by
    simp [codeS1] at hw

/-- `chk_noBrO` of operands; their origins too. -/
theorem chkArgs_noBrO (hf : Soundness.Frag p) : ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty}
    {r : Ctx × List Arr × Bool × List Node} {x : String}, codesS1 es = true →
    W4.argsIns (W4.sigOf p) es = true → (borrowsOfL es).contains x = false →
    Soundness.Ctx.Bnd Γ → NoBr Γ x → chkArgs p C Γ done ts es = some r →
    NoBr r.1 x ∧ OsNoX r.1 x r.2.2.2 ∧ ∀ a ∈ r.2.1, NoBr a.ctx x
  | [], Γ, _, ts, _, _, _, _, _, _, hm, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; exact ⟨hm, OsNoX.nil, by simp⟩
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, _, hw, hA, hc, hbn, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.argsIns, Bool.and_eq_true] at hA
    simp only [borrowsOfL] at hc
    have hc := contains_app_false hc
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      obtain ⟨h1, h2, h3⟩ := chk_noBrO hf e hw.1 hA.1 hc.1 hbn hm ho
      obtain ⟨ob, oo⟩ := Soundness.chk_bnd hf e ho hA.1 hbn
      have oo' : Soundness.OsBnd o.ctx.length o.os := (Soundness.chk_gle e ho).length ▸ oo
      split at h
      · contradiction
      split at h
      · cases h; exact ⟨h1, OsNoX.nil, h3⟩
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i y r Γ' arr dead os hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_noBrO hf es hw.2 hA.2 hc.2
            (ob.push (fun r he => by cases he; exact oo') fun i he => by cases he)
            (NoBr.cons ob h1 fun r he => by cases he; exact ⟨h2, osBnd_loc oo'⟩) hr
          split at h
          · cases h
            refine ⟨g1.tail, OsNoX.append (g1 _ r List.mem_cons_self).tail g2.tail,
              nb_arrs_app h3 fun a ha => ?_⟩
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            exact (g3 a' ha').tail
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i Γ' ab dead os hr
          obtain ⟨g1, g2, g3⟩ := chkArgs_noBrO hf es hw.2 hA.2 hc.2 ob h1 hr
          cases h
          exact ⟨g1, g2, nb_arrs_app h3 g3⟩

/-- `chk_noBrO` of a `match`'s arms. -/
theorem armOuts_noBrO (hf : Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx}
    {en : EnumDecl} {os : List Out} {x : String}, codesS1 bodies = true →
    W4.argsIns (W4.sigOf p) bodies = true → (borrowsOfL bodies).contains x = false →
    Soundness.Ctx.Bnd Γ → NoBr Γ x → armOuts p C Γ en pats bodies = some os → ∀ o ∈ os, NoBrO o x
  | [], [], Γ, en, os, _, _, _, _, _, _, h => by
    simp only [W2.armOuts, Option.some.injEq] at h
    subst h
    intro o ho
    simp at ho
  | pat :: pats, body :: bodies, Γ, en, os, _, hw, hA, hc, hbn, hm, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.argsIns, Bool.and_eq_true] at hA
    simp only [borrowsOfL] at hc
    have hc := contains_app_false hc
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
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨b1, b2, b3⟩ := chk_noBrO hf body hw.1 hA.1 hc.1 (hbn.pushBinds bs)
        (NoBr.pushBinds bs hbn hm) hob
      refine ⟨?_, ?_, fun r hr => ?_⟩
      · rw [CtxShr.popBinds_drop _ hΓ']
        exact (b1.drop _).prune
      · rw [CtxShr.popBinds_drop _ hΓ']
        exact ((OsNoX.ty _ b2).drop _).prune
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').drop _
    · exact armOuts_noBrO hf pats bodies hw.2 hA.2 hc.2 hbn hm hos' o ho
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by
    simp [W2.armOuts] at h

/-- `armOuts_noBrO` of a `match &q`'s arms, whose binders' origins `sos` name no `x`. -/
theorem armRefs_noBrO (hf : Soundness.Frag p) : ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx}
    {en : EnumDecl} {mt : Bool} {sos : List Node} {os : List Out} {x : String},
    codesS1 bodies = true → W4.argsIns (W4.sigOf p) bodies = true →
    (borrowsOfL bodies).contains x = false → Soundness.Ctx.Bnd Γ → NoBr Γ x → OsNoX Γ x sos →
    Soundness.OsBnd Γ.length sos → armRefs p C Γ en mt sos pats bodies = some os →
    ∀ o ∈ os, NoBrO o x
  | [], [], Γ, en, mt, sos, os, _, _, _, _, _, _, _, _, h => by
    simp only [W2.armRefs, Option.some.injEq] at h
    subst h
    intro o ho
    simp at ho
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, _, hw, hA, hc, hbn, hm, hso, hob, h => by
    simp only [codesS1, Bool.and_eq_true] at hw
    simp only [W4.argsIns, Bool.and_eq_true] at hA
    simp only [borrowsOfL] at hc
    have hc := contains_app_false hc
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
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · obtain ⟨hb', hm'⟩ := NoBr.pushRefs mt bs hbn hm hso hob
      obtain ⟨b1, b2, b3⟩ := chk_noBrO hf body hw.1 hA.1 hc.1 hb' hm' hob'
      refine ⟨?_, ?_, fun r hr => ?_⟩
      · rw [CtxShr.popRefs_drop _ hΓ']
        exact (b1.drop _).prune
      · rw [CtxShr.popRefs_drop _ hΓ']
        exact ((OsNoX.ty _ b2).drop _).prune
      · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact (b3 r' hr').drop _
    · exact armRefs_noBrO hf pats bodies hw.2 hA.2 hc.2 hbn hm hso hob hos' o ho
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    simp [W2.armRefs] at h
end

/-- `AsgOK` of a later part `e'` after an earlier part `a` that consumes and borrows no name `e'`
assigns. -/
theorem AsgOK.later (hf : Soundness.Frag p) {Γ : Ctx} {a e' : Expr} {oa : Out}
    (hc : chk p C Γ a = some oa) (hw : codeS1 a = true) (hA : W4.argsIn (W4.sigOf p) a = true)
    (hb : Soundness.Ctx.Bnd Γ) (hd : disj (asgs e') (W4.consumes a ++ borrowsOf a) = true)
    (h : AsgOK Γ e') : AsgOK oa.ctx e' := fun x hx => by
  simp only [disj, List.all_eq_true, Bool.not_eq_true'] at hd
  have hd := contains_app_false (hd x hx)
  exact ⟨chk_noMv a hw hd.1 (h x hx).1 hc, (chk_noBrO hf a hw hA hd.2 hb (h x hx).2 hc).1⟩

/-- `AsgOK.later` in a `let`'s body, its binder pushed. -/
theorem AsgOK.let_ (hf : Soundness.Frag p) {Γ : Ctx} {a e' : Expr} {oa : Out} (y : String)
    (hc : chk p C Γ a = some oa) (hw : codeS1 a = true) (hA : W4.argsIn (W4.sigOf p) a = true)
    (hb : Soundness.Ctx.Bnd Γ) (hd : disj (asgs e') (W4.consumes a ++ borrowsOf a) = true)
    (h : AsgOK Γ e') : AsgOK ((y, bindE oa.ty oa.os) :: oa.ctx) e' := fun x hx => by
  simp only [disj, List.all_eq_true, Bool.not_eq_true'] at hd
  have hd := contains_app_false (hd x hx)
  obtain ⟨b1, b2, -⟩ := chk_noBrO hf a hw hA hd.2 hb (h x hx).2 hc
  obtain ⟨ib, io⟩ := Soundness.chk_bnd hf a hc hA hb
  have io' : Soundness.OsBnd oa.ctx.length oa.os := (Soundness.chk_gle a hc).length ▸ io
  have hbe : ∀ r, bindE oa.ty oa.os = .ref r → oa.os = r.os := fun r he => by
    unfold bindE at he; split at he <;> cases he; rfl
  refine ⟨NoMv.cons (fun t he => ?_) (chk_noMv a hw hd.1 (h x hx).1 hc),
    NoBr.cons ib b1 fun r he => hbe r he ▸ ⟨b2, osBnd_loc io'⟩⟩
  unfold bindE at he; split at he <;> cases he

/-- A pattern's binders, owned, keep `AsgOK`. -/
theorem AsgOK.pushBinds (bs : List (String × Ty)) {Γ : Ctx} {e : Expr} (hb : Soundness.Ctx.Bnd Γ)
    (h : AsgOK Γ e) : AsgOK (W2.pushBinds bs Γ) e :=
  fun x hx => ⟨NoMv.pushBinds bs (h x hx).1, NoBr.pushBinds bs hb (h x hx).2⟩

/-- A context moving no local and holding no borrow of a local (a unit's start) asks nothing of
the code. -/
theorem asgOK_owned {Γ : Ctx} {e : Expr} (h : ∀ y ∈ Γ, ∀ t, y.2 ≠ .loc t false)
    (hr : ∀ y r, (y, Entry.ref r) ∈ Γ → ∀ n, ¬ LvIn n r.os) : AsgOK Γ e :=
  fun _ _ => ⟨fun y hy _ t => h y hy t, fun y r hy n hn => absurd hn (hr y r hy n)⟩

end

end KW.Refine
