/-
What origins reach (step 5a, decisions W4g-2): `Ctx.reach` follows borrow locals' origins with
the context's length as fuel; it is closed under following one more (`Ctx.reach_closed`), so
reaching twice reaches nothing new (`Ctx.reach_reach`). Origins naming only levels a context has
(`OsBnd`) and live origins (`OsLive`).
-/
module

public import KW.Soundness.Static

@[expose] public section

namespace KW.Soundness

open KW.W2

variable {p : Program}

/-! ## Hop paths: what `reachF` reaches, and why the context's length is fuel enough -/

/-- A chain of borrow locals from `os` to `x`; the list holds the levels hopped through. -/
private inductive RPath (Γ : Ctx) : List Node → List Nat → Node → Prop
  | nil {os : List Node} {x : Node} : x ∈ os → RPath Γ os [] x
  | cons {os : List Node} {n : Nat} {r : RefE} {ns : List Nat} {x : Node} :
      Node.loc n ∈ os → Γ.ent n = some (.ref r) → RPath Γ r.os ns x → RPath Γ os (n :: ns) x

private theorem RPath.reachF {Γ : Ctx} {os : List Node} {ns : List Nat} {x : Node}
    (h : RPath Γ os ns x) : ∀ k, ns.length ≤ k → x ∈ Γ.reachF k os := by
  induction h with
  | nil hx => exact fun k _ => Ctx.reachF_self Γ k _ hx
  | @cons os n r ns x hn he _ ih =>
    intro k hk
    match k, hk with
    | k + 1, hk =>
      simp only [Ctx.reachF]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨.loc n, hn, ?_⟩)
      simp only [he]
      exact ih k (Nat.le_of_succ_le_succ hk)

private theorem RPath.of_reachF {Γ : Ctx} :
    ∀ (k : Nat) (os : List Node) (x : Node), x ∈ Γ.reachF k os → ∃ ns, RPath Γ os ns x
  | 0, _, _, hx => ⟨[], .nil hx⟩
  | k + 1, os, x, hx => by
    simp only [Ctx.reachF] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨[], .nil hx⟩
    · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp hx
      split at hx
      · rename_i n
        split at hx
        · rename_i r he
          obtain ⟨ns, hp⟩ := RPath.of_reachF k r.os x hx
          exact ⟨n :: ns, .cons ho he hp⟩
        · simp at hx
      · simp at hx

private theorem RPath.snoc {Γ : Ctx} {os : List Node} {ns : List Nat} {m : Nat} {r : RefE}
    {x : Node} (h : RPath Γ os ns (.loc m)) (hm : Γ.ent m = some (.ref r)) (hx : x ∈ r.os) :
    RPath Γ os (ns ++ [m]) x := by
  generalize hy : Node.loc m = y at h
  induction h with
  | nil hx' => subst hy; exact .cons hx' hm (.nil hx)
  | cons hn he _ ih => exact .cons hn he (ih hy)

private theorem RPath.lt {Γ : Ctx} {os : List Node} {ns : List Nat} {x : Node}
    (h : RPath Γ os ns x) : ∀ n ∈ ns, n < Γ.length := by
  induction h with
  | nil _ => intro n hn; cases hn
  | cons _ he _ ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact Ctx.ent_lt he
    · exact ih n hn

private theorem RPath.suffix {Γ : Ctx} {os : List Node} {ns : List Nat} {x : Node}
    (h : RPath Γ os ns x) : ∀ n ∈ ns,
      ∃ r ns₂, Γ.ent n = some (.ref r) ∧ RPath Γ r.os ns₂ x ∧ (n :: ns₂).Sublist ns := by
  induction h with
  | nil _ => intro n hn; cases hn
  | @cons os m r ns x _ he hp ih =>
    intro n hn
    by_cases hnm : n = m
    · subst hnm; exact ⟨r, ns, he, hp, List.Sublist.refl _⟩
    · have hn' : n ∈ ns := by
        rcases List.mem_cons.mp hn with h | h
        · exact absurd h hnm
        · exact h
      obtain ⟨r', ns₂, he', hp', hs⟩ := ih n hn'
      exact ⟨r', ns₂, he', hp', hs.cons m⟩

private theorem RPath.nodup {Γ : Ctx} {os : List Node} {ns : List Nat} {x : Node}
    (h : RPath Γ os ns x) : ∃ ns', RPath Γ os ns' x ∧ ns'.Nodup := by
  induction h with
  | nil hx => exact ⟨[], .nil hx, List.nodup_nil⟩
  | @cons os n r ns x hn he _ ih =>
    obtain ⟨ns', hp, hd⟩ := ih
    by_cases hm : n ∈ ns'
    · obtain ⟨r', ns₂, he', hp', hs⟩ := hp.suffix n hm
      rw [he] at he'
      cases he'
      exact ⟨n :: ns₂, .cons hn he hp', hd.sublist hs⟩
    · exact ⟨n :: ns', .cons hn he hp, List.nodup_cons.mpr ⟨hm, hd⟩⟩

private theorem nodup_length_le : ∀ (L : Nat) (l : List Nat), l.Nodup → (∀ n ∈ l, n < L) →
    l.length ≤ L
  | 0, [], _, _ => Nat.le_refl _
  | 0, n :: _, _, h => absurd (h n (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | L + 1, l, hd, h => by
    by_cases hL : L ∈ l
    · have hd' : (l.erase L).Nodup := hd.sublist List.erase_sublist
      have hlt : ∀ n ∈ l.erase L, n < L := by
        intro n hn
        obtain ⟨hne, hn⟩ := (List.Nodup.mem_erase_iff hd).mp hn
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h n hn)) hne
      have := nodup_length_le L _ hd' hlt
      rw [List.length_erase_of_mem hL] at this
      omega
    · have hlt : ∀ n ∈ l, n < L := by
        intro n hn
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h n hn)) (fun he => hL (he ▸ hn))
      exact Nat.le_succ_of_le (nodup_length_le L l hd hlt)

/-- Whatever a predicate closed under following borrow locals holds of the origins, it holds of
all they reach. -/
theorem Ctx.reachF_ind {Γ : Ctx} (P : Node → Prop)
    (hP : ∀ m r, P (.loc m) → Γ.ent m = some (.ref r) → ∀ o ∈ r.os, P o) :
    ∀ (k : Nat) (os : List Node), (∀ o ∈ os, P o) → ∀ o ∈ Γ.reachF k os, P o := by
  intro k os hos o ho
  obtain ⟨ns, hp⟩ := RPath.of_reachF k os o ho
  clear ho
  induction hp with
  | nil hx => exact hos _ hx
  | cons hn he _ ih => exact ih (fun o' ho' => hP _ _ (hos _ hn) he o' ho')

/-- `reach` is closed: the origins of a borrow local it reaches are reached. -/
theorem Ctx.reach_closed {Γ : Ctx} {os : List Node} {m : Nat} {r : RefE}
    (h : Node.loc m ∈ Γ.reach os) (hm : Γ.ent m = some (.ref r)) : r.os ⊆ Γ.reach os := by
  intro x hx
  obtain ⟨ns, hp⟩ := RPath.of_reachF _ _ _ h
  obtain ⟨ns', hp', hd⟩ := (hp.snoc hm hx).nodup
  exact hp'.reachF _ (nodup_length_le _ _ hd hp'.lt)

theorem Ctx.reach_mono {Γ : Ctx} {os os' : List Node} (h : os ⊆ os') :
    Γ.reach os ⊆ Γ.reach os' := by
  intro o ho
  exact Ctx.reachF_ind (· ∈ Γ.reach os') (fun _ _ hm he => Ctx.reach_closed hm he) _ _
    (fun o ho => Ctx.reachF_self _ _ _ (h ho)) o ho

/-- Reaching what origins reach reaches nothing new. -/
theorem Ctx.reach_reach {Γ : Ctx} {os : List Node} : Γ.reach (Γ.reach os) ⊆ Γ.reach os := by
  intro o ho
  exact Ctx.reachF_ind (· ∈ Γ.reach os) (fun _ _ hm he => Ctx.reach_closed hm he) _ _
    (fun _ h => h) o ho

theorem Ctx.alive_sub {Γ : Ctx} {os os' : List Node} (hs : os ⊆ os')
    (h : Γ.alive p os' = true) : Γ.alive p os = true := by
  unfold Ctx.alive at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun o ho => h o (Ctx.reach_mono hs ho)

theorem Ctx.alive_reach {Γ : Ctx} {os : List Node} (h : Γ.alive p os = true) :
    Γ.alive p (Γ.reach os) = true := by
  unfold Ctx.alive at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun o ho => h o (Ctx.reach_reach ho)

/-- Along a weakening (a use's kills, a scope end, a join), what origins reach in the stronger
context they reach in the weaker one, unless a borrow local they pass through died there (5c-res:
a call's operands reach in the context they leave what the result's origins hold). -/
theorem Ctx.reach_weaker {Γ Δ : Ctx} (h : Ctx.Pw (Entry.Weaker p) Γ Δ) {os : List Node}
    (hs : Node.stale ∉ Δ.reach os) : Γ.reach os ⊆ Δ.reach os := by
  intro o ho
  obtain ⟨ns, hp⟩ := RPath.of_reachF _ _ _ ho
  clear ho
  have key : ∀ {os' : List Node} {ns : List Nat} {x : Node}, RPath Γ os' ns x →
      (∀ o ∈ os', o ∈ Δ.reach os) → x ∈ Δ.reach os := by
    intro os' ns x hp
    induction hp with
    | nil hx => exact fun hsub => hsub _ hx
    | @cons os' n r ns x hn he _ ih =>
      intro hsub
      obtain ⟨b, hb, hab⟩ := (h.ent).1 _ he
      obtain ⟨r', rfl, -, hle, -⟩ := hab.1 r rfl
      have hcl := Ctx.reach_closed (hsub _ hn) hb
      rcases hle with hle | hle
      · exact ih fun o ho => hcl (hle o ho)
      · exact absurd (hcl hle) hs
  exact key hp fun o ho => Ctx.reachF_self _ _ _ ho

/-! ## Origins naming only levels the context has -/

theorem OsBnd.mono {L L' : Nat} {os : List Node} (h : L ≤ L') (hb : OsBnd L os) : OsBnd L' os :=
  fun o ho m hm => Nat.lt_of_lt_of_le (hb o ho m hm) h

theorem OsBnd.sub {L : Nat} {os os' : List Node} (hs : os ⊆ os') (hb : OsBnd L os') : OsBnd L os :=
  fun o ho => hb o (hs ho)

/-- What origins naming levels of a context without dangling borrows reach names its levels. -/
theorem OsBnd.reach {Γ : Ctx} {os : List Node} (hb : Ctx.Bnd Γ) (ho : OsBnd Γ.length os) :
    OsBnd Γ.length (Γ.reach os) :=
  Ctx.reachF_ind (fun o => ∀ m, o.lvl = some m → m < Γ.length)
    (fun n r _ he o ho => hb.1 n r he o ho) _ _ ho

theorem OsLive.sub {L : Nat} {os os' : List Node} (hs : os ⊆ os') (h : OsLive L os') :
    OsLive L os :=
  ⟨fun hm => h.1 (hs hm), h.2.sub hs⟩

/-- A borrow rooted with some origins is rooted with more. -/
theorem ValRooted.mono_os {σ : Store} {Γ : Ctx} {env : Env} {v : Value} {t : Ty}
    {os os' : List Node} (hs : os ⊆ os') (h : ValRooted p σ Γ env v t os) :
    ValRooted p σ Γ env v t os' := by
  intro l ep u wr hv ht hl
  rcases h l ep u hv ht (hl.sub hs) with (⟨m, c, hm, h1, h2, h3, h4⟩ |
    ⟨m, i, hn, own, f, hm, h1, h2, h3, h4, h5⟩ | ⟨m, j, f, hm, h1, h2, h3, h4⟩ | hpr) |
    ⟨hx, c, hc⟩ | hop
  · exact .inl (.inl ⟨m, c, hs hm, h1, h2, h3, h4⟩)
  · exact .inl (.inr (.inl ⟨m, i, hn, own, f, ⟨hs hm.1, hs hm.2⟩, h1, h2, h3, h4, h5⟩))
  · exact .inl (.inr (.inr (.inl ⟨m, j, f, hs hm, h1, h2, h3, h4⟩)))
  · exact .inl (.inr (.inr (.inr (hpr.imp (·.mono_os hs) (·.mono_os hs)))))
  · exact .inr (.inl ⟨hx.mono hs, c, hc⟩)
  · exact .inr (.inr (hop.mono_os hs))

/-- `ThenK` for fewer operand origins (5c-res): the result holds what they reach. -/
theorem ThenK.mono_aos {C : Cert} {σ : Store} {U : Nat → Ctx → Prop} {th : Then} {Γf : Ctx}
    {env : Env} {R : Ty} {ab2 : Bool} {Γk : Ctx} {T2 : Ty} {os2 aos aos' : List Node}
    (hs : aos' ⊆ aos) (h : ThenK p C σ U th Γf env R ab2 Γk T2 os2 aos) :
    ThenK p C σ U th Γf env R ab2 Γk T2 os2 aos' := by
  cases th with
  | with_ => exact h
  | _ =>
    obtain ⟨Γu, hle, hkill, hab, hR⟩ := h
    refine ⟨Γu, hle, hkill, hab, fun hn => ⟨(hR hn).1, (hR hn).2.1, fun o ho => (hR hn).2.2.1 ?_,
      (hR hn).2.2.2⟩⟩
    unfold tyOs at ho ⊢
    split at ho
    · rw [ite_eq_left ‹_›]; exact Ctx.reach_mono hs ho
    · cases ho

/-! ## Pending pseudo-locals on top (5c-res-b)

`chkArgs` holds an evaluated borrow operand as a pseudo-local pushed on the context. Origins naming
only levels of a context without dangling borrows reach the same with entries pushed on top, and
are alive there exactly when they are below. -/

theorem Ctx.ent_pend {Γ : Ctx} (pend : Ctx) {n : Nat} (hn : n < Γ.length) :
    (pend ++ Γ).ent n = Γ.ent n := by
  unfold Ctx.ent
  rw [List.reverse_append, List.getElem?_append_left (by simpa using hn)]

theorem Ctx.reach_pend {Γ : Ctx} (pend : Ctx) (hb : Ctx.Bnd Γ) {os : List Node}
    (ho : OsBnd Γ.length os) {x : Node} : x ∈ (pend ++ Γ).reach os ↔ x ∈ Γ.reach os := by
  constructor
  · intro hx
    obtain ⟨ns, hp⟩ := RPath.of_reachF _ _ _ hx
    clear hx
    have key : ∀ {os' : List Node} {ns : List Nat}, RPath (pend ++ Γ) os' ns x →
        OsBnd Γ.length os' → ∃ ns', RPath Γ os' ns' x := by
      intro os' ns hp'
      clear hp
      induction hp' with
      | nil hx' => exact fun _ => ⟨[], .nil hx'⟩
      | @cons os' n r ns x hn he _ ih =>
        intro hb'
        have hlt : n < Γ.length := hb' _ hn n rfl
        rw [Ctx.ent_pend pend hlt] at he
        obtain ⟨ns', hp'⟩ := ih (hb.1 n r he)
        exact ⟨n :: ns', .cons hn he hp'⟩
    obtain ⟨ns', hp'⟩ := key hp ho
    obtain ⟨ns'', hp'', hd⟩ := hp'.nodup
    exact hp''.reachF _ (nodup_length_le _ _ hd hp''.lt)
  · intro hx
    obtain ⟨ns, hp⟩ := RPath.of_reachF _ _ _ hx
    obtain ⟨ns', hp', hd⟩ := hp.nodup
    clear hx hp
    have key : ∀ {os' : List Node} {ns : List Nat}, RPath Γ os' ns x → RPath (pend ++ Γ) os' ns x := by
      intro os' ns hq
      clear hp'
      induction hq with
      | nil hx' => exact .nil hx'
      | cons hn he _ ih => exact .cons hn (by rw [Ctx.ent_pend pend (Ctx.ent_lt he)]; exact he) ih
    refine (key hp').reachF _ (Nat.le_trans (nodup_length_le _ _ hd hp'.lt) ?_)
    simp

theorem Ctx.nodeOk_pend {Γ : Ctx} (pend : Ctx) {o : Node} (ho : ∀ m, o.lvl = some m → m < Γ.length) :
    (pend ++ Γ).nodeOk p o = Γ.nodeOk p o := by
  cases o with
  | loc n => simp only [Ctx.nodeOk, Ctx.ent_pend pend (ho n rfl)]
  | state n => simp only [Ctx.nodeOk, Ctx.ent_pend pend (ho n rfl)]
  | field n f => simp only [Ctx.nodeOk, Ctx.ent_pend pend (ho n rfl)]
  | variant n v =>
    have := ho n rfl
    simp only [Ctx.nodeOk, List.length_append, decide_eq_decide]
    omega
  | _ => rfl

theorem Ctx.alive_pend {Γ : Ctx} (pend : Ctx) (hb : Ctx.Bnd Γ) {os : List Node}
    (ho : OsBnd Γ.length os) : (pend ++ Γ).alive p os = Γ.alive p os := by
  have hr := OsBnd.reach hb ho
  unfold Ctx.alive
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h x hx
    rw [← Ctx.nodeOk_pend pend (hr x hx)]
    exact h x ((Ctx.reach_pend pend hb ho).mpr hx)
  · intro h x hx
    have hx' := (Ctx.reach_pend pend hb ho).mp hx
    rw [Ctx.nodeOk_pend pend (hr x hx')]
    exact h x hx'

theorem Ctx.reach_append_mem {Γ : Ctx} {a b : List Node} {x : Node} (hx : x ∈ Γ.reach (a ++ b)) :
    x ∈ Γ.reach a ∨ x ∈ Γ.reach b := by
  obtain ⟨ns, hp⟩ := RPath.of_reachF _ _ _ hx
  clear hx
  cases hp with
  | nil h =>
    rcases List.mem_append.mp h with h | h
    · exact .inl (Ctx.reachF_self _ _ _ h)
    · exact .inr (Ctx.reachF_self _ _ _ h)
  | cons hn he hp' =>
    obtain ⟨ns', hp'', hd⟩ := hp'.nodup
    have hx' := hp''.reachF _ (nodup_length_le _ _ hd hp''.lt)
    rcases List.mem_append.mp hn with h | h
    · exact .inl (Ctx.reach_reach (Ctx.reach_mono (Ctx.reach_closed (Ctx.reachF_self _ _ _ h) he) hx'))
    · exact .inr (Ctx.reach_reach (Ctx.reach_mono (Ctx.reach_closed (Ctx.reachF_self _ _ _ h) he) hx'))

/-- Origins alive in parts are alive together (5c-res-b: pending operands' origins). -/
theorem Ctx.alive_append {Γ : Ctx} {a b : List Node} (ha : Γ.alive p a = true)
    (hb : Γ.alive p b = true) : Γ.alive p (a ++ b) = true := by
  unfold Ctx.alive at ha hb ⊢
  rw [List.all_eq_true] at ha hb ⊢
  intro x hx
  rcases Ctx.reach_append_mem hx with h | h
  · exact ha x h
  · exact hb x h

end KW.Soundness
