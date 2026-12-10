/-
W₂ facts the clauses at a `with` site need of `chk` alone: an abort point not to `self` carries no
value.
-/
module

public import KW.Refine.SimDefs
public import KW.Soundness.Static

@[expose] public section

namespace KW.Refine
open KW.W2

/-- An abort point to `self`, or one of no value. -/
def SiteArr (r : Arr) : Prop :=
  r.cap = "self" ∨ r.val = .never

theorem site_mem3 {α} {P : α → Prop} {A B D : List α} (ha : ∀ r ∈ A, P r) (hb : ∀ r ∈ B, P r)
    (hd : ∀ r ∈ D, P r) : ∀ r ∈ A ++ B ++ D, P r := fun r hr => by
  simp only [List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact ha r hr
  · exact hb r hr
  · exact hd r hr

theorem site_app {α} {P : α → Prop} {A B : List α} (ha : ∀ r ∈ A, P r) (hb : ∀ r ∈ B, P r) :
    ∀ r ∈ A ++ B, P r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r hr
  · exact hb r hr

theorem site_escArrs {caps : List String} {E : Nat → List String} {L : Ctx} {r : Arr}
    (hr : r ∈ escArrs E caps L) : SiteArr r :=
  .inr (escArrs_val hr)

section
variable {p : Program} {C : Cert}

/-- Each outcome in a joined arm sequence has its arrs in one of the joined arms. -/
theorem joinArms_mem : ∀ (os : List Out) (o j : Out), joinArms p o os = some j →
    ∀ r ∈ j.arr, ∃ ob ∈ o :: os, r ∈ ob.arr
  | [], o, j, h, r, hr => by
    simp only [joinArms, Option.some.injEq] at h
    subst h
    exact ⟨o, by simp, hr⟩
  | o' :: os, o, j, h, r, hr => by
    simp only [joinArms] at h
    cases hm : joinOut p o o' with
    | none => simp [hm] at h
    | some j1 =>
      have h' : joinArms p j1 os = some j := by simpa [joinArms, hm] using h
      obtain ⟨ob, hob, hr'⟩ := joinArms_mem os j1 j h' r hr
      rcases List.mem_cons.mp hob with rfl | hob
      · rw [Soundness.joinOut_arr hm, List.mem_append] at hr'
        rcases hr' with h1 | h1
        · exact ⟨o, by simp, h1⟩
        · exact ⟨o', by simp, h1⟩
      · exact ⟨ob, by simp [hob], hr'⟩

theorem site_finArrs {h : HandlerDecl} {caps : List String} :
    ∀ {rs rs' : List Arr}, finArrs p h caps rs = some rs' → (∀ r ∈ rs, SiteArr r) → ∀ r ∈ rs', SiteArr r
  | [], rs', hf, _ => by
    simp only [finArrs, Option.some.injEq] at hf; subst hf; intro r hr; cases hr
  | r :: rs, rs', hf, ha => by
    simp only [finArrs] at hf
    split at hf
    · rename_i L rs0 _ hrs
      cases hf
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha r (List.mem_cons_self ..)
      · exact site_finArrs hrs (fun y hy => ha y (List.mem_cons_of_mem _ hy)) x hx
    · cases hf

mutual
theorem site_arr_chk :
    ∀ (e : Expr) {Γ : Ctx} {o : Out}, chk p C Γ e = some o → ∀ r ∈ o.arr, SiteArr r
  | .unit _, _, _, h | .int .., _, _, h | .bool .., _, _, h | .str .., _, _, h
  | .coin _, _, _, h => by simp only [chk, Option.some.injEq] at h; subst h; intro r hr; cases hr
  | .read _ q, Γ, _, h => by
    cases q with
    | var x =>
      simp only [chk] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; intro r hr; cases hr)
    | selfField f =>
      simp only [chk] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; intro r hr; cases hr)
    | deref q =>
      simp only [chk] at h
      repeat' split at h
      all_goals first | contradiction | (cases h; intro r hr; cases hr)
    | field q f =>
      simp only [chk, Option.map_eq_some_iff] at h
      obtain ⟨_, -, rfl⟩ := h; intro r hr; cases hr
    | gen _ _ => simp [chk] at h
  | .borrow _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first | contradiction | (cases h; intro r hr; cases hr)
  | .borrowMut _ q, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first
      | contradiction
      | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; intro r hr; cases hr)
      | simp at h
  | .assign _ q a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := site_arr_chk a ha
    repeat' split at h
    all_goals first
      | contradiction
      | (cases h; exact aa)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact aa)
  | .let_ _ x ann init body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oi hi
    have ai := site_arr_chk init hi
    split at h
    · cases h; exact ai
    split at h
    · contradiction
    split at h
    · rename_i hb
      split at h
      · cases h
        have ab' := site_arr_chk body hb
        refine site_app ai fun r hr => ?_
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
        exact ab' r' hr'
      · contradiction
    · contradiction
  | .seq _ a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := site_arr_chk a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    split at h
    · contradiction
    · rename_i ob hb
      cases h
      exact site_app aa (site_arr_chk b hb)
  | .if_ _ c t e, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oc hcc
    have ac := site_arr_chk c hcc
    split at h
    · cases h; exact ac
    split at h
    · contradiction
    split at h
    · rename_i ot oe hot hoe
      have ha := site_mem3 ac (site_arr_chk t hot) (site_arr_chk e hoe)
      repeat' (split at h)
      all_goals first | contradiction | (cases h; exact ha)
    · contradiction
  | .bin _ op a b, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := site_arr_chk a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i ob hb
    have hab := site_app aa (site_arr_chk b hb)
    split at h
    · cases h; exact hab
    split at h
    · contradiction
    · cases h; exact hab
  | .structLit .., _, _, h => by
    simp only [chk] at h
    split at h
    · cases h; intro r hr; cases hr
    · contradiction
  | .destroy _ x, _, _, h | .discard _ x, _, _, h | .forget _ x, _, _, h => by
    simp only [chk] at h
    repeat' (split at h)
    all_goals first | contradiction | (cases h; intro r hr; cases hr)
  | .event _ a, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i oa ha
    have aa := site_arr_chk a ha
    split at h
    · cases h; exact aa
    split at h
    · contradiction
    · cases h; exact aa
  | .call _ f _ caps args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    split at h
    · split at h
      · contradiction
      rename_i hargs
      have aa := site_arr_args args hargs
      split at h
      · cases h; exact aa
      split at h
      · contradiction
      split at h
      · cases h
        refine site_app aa fun r hr => ?_
        exact .inr (callArrs_val hr)
      · contradiction
    · contradiction
  | .variant _ v bare args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i hargs
    cases h
    exact site_arr_args args hargs
  | .perform _ c op args, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · split at h
        · contradiction
        · rename_i hargs
          have aa := site_arr_args args hargs
          split at h
          · cases h; exact aa
          split at h
          · split at h
            · cases h
              refine site_app aa fun r hr => ?_
              simp only [List.mem_singleton] at hr
              subst hr
              exact .inr rfl
            · contradiction
          · cases h; exact aa
      · contradiction
    · split at h
      · split at h
        · contradiction
        · rename_i hargs
          have aa := site_arr_args args hargs
          split at h
          · cases h; exact aa
          split at h
          · contradiction
          split at h
          · split at h
            · cases h
              refine site_app aa fun r hr => ?_
              simp only [List.mem_singleton] at hr
              subst hr
              exact .inr rfl
            · contradiction
          · cases h; exact aa
      · contradiction
    · contradiction
  | .with_ _ c hn caps args body, Γ, _, h => by
    simp only [chk] at h
    split at h
    · rename_i hd' sigs hfh hsigs
      split at h
      · contradiction
      · rename_i ce hce
        split at h
        · split at h
          · contradiction
          rename_i hA
          have aA := site_arr_args args hA
          split at h
          · cases h; exact aA
          split at h
          · contradiction
          split at h
          · rename_i hb
            have ab := site_arr_chk body hb
            have hpass : ∀ arr : List Arr, (∀ r ∈ arr, SiteArr r) →
                ∀ r ∈ (arr.filter (·.cap != c)).map Arr.tail, SiteArr r := by
              intro arr ha r hr
              obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
              exact ha r' (List.mem_filter.mp hr').1
            have hescA : ∀ A : List Arr, ∀ r ∈ withEscs hd' ce caps c A, SiteArr r :=
              fun A r hr => by
                obtain ⟨_, -, -, hr⟩ := withEscs_mem hr
                exact site_escArrs hr
            have hfin : ∀ L r, r ∈ escArrs (finOps ce.finEscs) caps L → SiteArr r := fun L r hr =>
              site_escArrs hr
            have hpe : ∀ (rs pe : List Arr), finArrs p hd' caps rs = some pe →
                (∀ r ∈ rs, SiteArr r) → ∀ r ∈ pe, SiteArr r := fun _ _ hf ha => site_finArrs hf ha
            repeat' (split at h)
            all_goals first | contradiction | (cases h; first
              | exact site_mem3 aA (hpe _ _ (by assumption) (site_app (hpass _ ab) (hescA _))) (hfin _)
              | exact site_mem3 aA (hpe _ _ (by assumption) (site_app (hpass _ ab) (hescA _)))
                  (fun _ h => nomatch h))
          · contradiction
        · contradiction
    · contradiction
  | .onAbort _ x g, Γ, _, h => by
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
      have ax := site_arr_chk x hx
      split at h
      · contradiction
      · rename_i arr harr
        cases h
        intro r' hr'
        obtain ⟨r, hr, -, -, -, rfl⟩ := guardArrs_mem harr r' hr'
        exact ax r hr
  | .abort _ x, Γ, _, h => by
    simp only [chk] at h
    split at h
    all_goals first
      | contradiction
      | (split at h
         · contradiction
         rename_i ox hx
         have ax := site_arr_chk x hx
         split at h
         · cases h; exact ax
         split at h
         · contradiction
         split at h
         · cases h
           refine site_app ax fun r hr => ?_
           simp only [List.mem_singleton] at hr; subst hr; exact .inl rfl
         · contradiction)
  | .resume _ k v, Γ, _, h => by
    simp only [chk] at h
    split at h
    · split at h
      · contradiction
      rename_i ov hv
      have av := site_arr_chk v hv
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact av)
    · contradiction
  | .cancel _ k, Γ, _, h => by
    simp only [chk] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; intro r hr; cases hr)
  | .destroyCaps .., _, _, h
  | .queue .., _, _, h | .push .., _, _, h
  | .pop .., _, _, h | .dropEmpty .., _, _, h => by simp [chk] at h
  -- WR stub group S2: `check₂`'s WR arms record only their operands' abort points
  | .fieldLit _ _ _ args, _, _, h => by
    obtain ⟨_, _, _, -, hc, -, -⟩ := chk_fieldLit_eq h
    exact site_arr_args args hc
  | .new _ _ lit, _, _, h => by
    obtain ⟨_, _, -, hl, rfl⟩ := chk_new_eq h
    exact fun r hr => site_arr_chk lit hl r hr
  | .arena .., _, _, h => by
    obtain ⟨-, rfl⟩ := chk_arena_eq h
    intro r hr; cases hr
  | .activate _ _ body, _, _, h => by
    obtain ⟨_, _, -, -, hb, ha⟩ := chk_activate_eq h
    obtain ⟨_, _, -, rfl⟩ := actOut_eq ha
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact site_arr_chk body hb r' hr'
  | .allocRef _ _ _ e, _, _, h => by
    obtain ⟨_, _, -, he, hr⟩ := chk_allocRef_eq h
    rw [(refOut_eq hr).2.1]
    exact site_arr_chk e he
  | .match_ _ none x pats bodies, Γ, _, h => by
    simp only [chk] at h
    split at h
    · contradiction
    rename_i ox hox
    have ax := site_arr_chk x hox
    split at h
    · cases h; exact ax
    split at h
    · rename_i n
      split at h
      · contradiction
      rename_i en hen
      split at h
      · contradiction
      generalize hA : armOuts p C ox.ctx en pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => cases h; exact ax
        | cons o os =>
          simp only at h
          split at h
          · contradiction
          rename_i j hj
          cases h
          refine site_app ax fun r hr => ?_
          obtain ⟨ob, hob, hr'⟩ := joinArms_mem os o j hj r hr
          exact site_arr_arms pats bodies hA ob hob r hr'
    · contradiction
  | .match_ _ (some mt) sc pats bodies, Γ, _, h => by
    cases sc with
    | read _ q =>
      simp only [chk] at h
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      generalize hA : armRefs p C Γ _ mt _ pats bodies = A at h
      cases A with
      | none => contradiction
      | some l =>
        cases l with
        | nil => cases h; intro r hr; cases hr
        | cons o os =>
          simp only at h
          intro r hr
          obtain ⟨ob, hob, hr'⟩ := joinArms_mem os o _ h r hr
          exact site_arr_refs pats bodies hA ob hob r hr'
    | _ => simp [chk] at h

theorem site_arr_args :
    ∀ (es : List Expr) {Γ : Ctx} {done ts : List Ty} {r : Ctx × List Arr × Bool × List Node},
      chkArgs p C Γ done ts es = some r → ∀ a ∈ r.2.1, SiteArr a
  | [], Γ, _, ts, _, h => by
    cases ts with
    | nil => simp only [chkArgs, Option.some.injEq] at h; subst h; intro a ha; cases ha
    | cons => simp [chkArgs] at h
  | e :: es, Γ, _, ts, _, h => by
    cases ts with
    | nil => simp [chkArgs] at h
    | cons t ts =>
      simp only [chkArgs] at h
      split at h
      · contradiction
      rename_i o ho
      have ae := site_arr_chk e ho
      split at h
      · contradiction
      split at h
      · cases h; exact ae
      split at h
      · contradiction
      split at h
      · split at h
        · rename_i hr
          split at h
          · cases h
            refine site_app ae fun a ha => ?_
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            exact site_arr_args es hr a' ha'
          · contradiction
        · contradiction
      · split at h
        · contradiction
        · rename_i hr
          cases h
          exact site_app ae (site_arr_args es hr)

theorem site_arr_arms :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {os : List Out},
      armOuts p C Γ en pats bodies = some os → ∀ x ∈ os, ∀ r ∈ x.arr, SiteArr r
  | [], [], Γ, en, os, h => by
    simp only [armOuts, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, os, h => by
    simp only [armOuts] at h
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
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact site_arr_chk body hob r0 hr0
    · exact site_arr_arms pats bodies hos' x hx
  | [], _ :: _, _, _, _, h => by simp [armOuts] at h
  | _ :: _, [], _, _, _, h => by simp [armOuts] at h

theorem site_arr_refs :
    ∀ (pats : List Pat) (bodies : List Expr) {Γ : Ctx} {en : EnumDecl} {mt : Bool} {sos : List Node}
      {os : List Out}, armRefs p C Γ en mt sos pats bodies = some os → ∀ x ∈ os, ∀ r ∈ x.arr, SiteArr r
  | [], [], Γ, en, mt, sos, os, h => by
    simp only [armRefs, Option.some.injEq] at h
    subst h
    intro x hx
    simp at hx
  | pat :: pats, body :: bodies, Γ, en, mt, sos, os, h => by
    simp only [armRefs] at h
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
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact site_arr_chk body hob r0 hr0
    · exact site_arr_refs pats bodies hos' x hx
  | [], _ :: _, _, _, _, _, _, h => by simp [armRefs] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [armRefs] at h
end

end

/-- An abort point not to `self` carries no value. -/
theorem site_val {p : Program} {C : Cert} {Γ : Ctx} {e : Expr} {o : Out} (h : chk p C Γ e = some o) :
    ∀ a ∈ o.arr, a.cap ≠ "self" → a.val = .never := fun a ha hs =>
  (site_arr_chk e h a ha).resolve_left hs

end KW.Refine
