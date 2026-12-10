module

public import KW.Refine.SimCommon
public import KW.Refine.Deref

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

/-- `checkVar` as `qs_checkVar`, with what its quiet `checkDeps` leaves: no dead node among what the
local's origins reach (S1b). -/
theorem qs_checkVar_ok {x : String} {l : Nat} {s : St} {P : Check.Info → St → Prop} (hm : s.mute = 0)
    (hmove : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      ¬(x == "self") = true → (!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      ¬(!s.flow.get id) = true →
      P ⟨(s.ctx.locals.getD id default).ty, {}, s.flow.orig id, (s.flow.owner id).ofRead⟩
        { s with flow := s.flow.set id false })
    (hcopy : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) →
      ¬(x == "self") = true → ¬(!Check.isCopy s.prog (s.ctx.locals.getD id default).ty) = true →
      P ⟨(s.ctx.locals.getD id default).ty, {}, s.flow.orig id, (s.flow.owner id).ofRead⟩ s) :
    QS (Check.checkVar x l) s P := by
  by_cases hF : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
      ∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false
  · exact qs_checkVar hm (fun id hb => hmove id hb (hF id hb)) (fun id hb => hcopy id hb (hF id hb))
  · -- a dead dependency: `checkDeps` reports
    have hF' : ∀ id, ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id) →
        (∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF s.prog s s.flow o = false) → False :=
      fun id hb h => hF fun id' hb' => by
        rw [hb] at hb'; simp only [Option.some.injEq, Binding.loc.injEq] at hb'; subst hb'; exact h
    unfold Check.checkVar
    split
    · qs_tac
    qs_bindc; apply qs_lookup; intro _ _
    split
    · rename_i id hb
      qs_bindc; apply qs_local; intro _ _
      qs_bindc; apply qs_origins; intro _ _
      qs_bindc
      exact qs_mono (qs_checkDeps_ok hm) fun _ _ ⟨_, h⟩ => (hF' id hb h).elim
    · qs_tac
    · qs_tac

/-- A related borrow's origins with no dead one are a value's (S1b). -/
theorem RefOK.valNode {r : W2.RefE} (h : RefOK r) (hs : W2.Node.stale ∉ r.os) :
    ∀ n ∈ r.os, ValNode n := fun n hn => by
  have := h.1 n hn
  cases n with
  | variant _ o => cases o <;> simp_all [LocNode, ValNode]
  | _ => simp_all [LocNode, ValNode]

set_option maxHeartbeats 4000000 in
theorem sim_read {p : Program} {C : W2.Cert} {n l : Nat} {x : String} {s : St} {Γ : W2.Ctx}
    {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) (hv : Vis Γ mk (.read l (.var x)))
    (hgi : GImm s Γ mk (hasGuard (.read l (.var x))) (bfree (.read l (.var x))) (Check.takesPayload (.read l (.var x)))) :
    QS (Check.chkKind (n + 1) (.read l (.var x))) s fun i s' =>
      ∃ o, W2.chk p C Γ (.read l (.var x)) = some o ∧ Post p C s Γ cm mk o i s' := by
  simp only [Check.chkKind]
  qs_bindc
  apply qs_prog
  intro _ _
  have hx : x ∈ W2.fv (.read l (.var x)) := by simp [W2.fv]
  obtain ⟨hmask, hnh, hncv, hmuv⟩ := hv x hx
  have hmu : ∀ r, Γ.find x = some (.ref r) → r.mu = false :=
    hmuv (by simp [Check.nonDerefNames, Check.placeVar])
  have hns : ¬(x == "self") = true → x ≠ "self" := fun h e => h (by simp [e])
  qs_bindc
  refine qs_checkVar_ok hi.mute ?_ ?_
  · intro id hb _ hself hncp hown _ _
    refine qs_footTail hi.winv.mutFree (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    simp only [Check.useEndsReborrows_free (hi.winv.prog ▸ hi.winv.mutFree.prog),
      Check.copyReborrow_free (hi.winv.prog ▸ hi.winv.mutFree.prog), pure_bind]
    split
    · exact absurd ‹_› (by
        rcases corr_find_vis hi.corr (hns hself) hb hmask hnh hncv with
          ⟨t, hl, hw, -⟩ | ⟨r, hf, hl, -, -, -⟩
        · rw [(LocOK.getD hl).1]; exact of_ne_refMut (W4.tyW4_of_tyW2 hw)
        · have hl := hl.ok (hmu r hf)
          have htw : W4.tyW4 r.ty = true := by obtain ⟨-, -, -, -, -, h⟩ := hl; exact h
          rw [(RefLocOK.getD hl).1]; exact of_ne_refMut htw)
    refine qs_pure ?_
    rcases corr_find_vis hi.corr (hns hself) hb hmask hnh hncv with
      ⟨t, hl, hw, o, hf, ho, hg, hco⟩ | ⟨r, hf, hl, -, -, -⟩
    · obtain ⟨hlt, hlk⟩ := LocOK.getD hl
      have hcp : W2.copyTy p t = false := by
        rw [copy_of p t (Exists.choose_spec hl).2.2.2, ← hi.prog, ← hlt]; simpa using hncp
      have hot : o = true := ho.1 (by simpa using hown)
      subst hot
      refine ⟨⟨t, W2.Ctx.disown Γ x, [], []⟩, by simp [W2.chk, hf, hcp, W2.isCont_of_tyW2 hw], ?_⟩
      have hid := find_loc_mem hb
      refine ⟨Ctl.setLoc hi.winv hid, WInv.setLoc hi.winv hid,
        fun _ => ⟨?_, hi.live, hlt, ⟨W4.tyW4_of_tyW2 hw, by simp⟩, PhiVal.nil⟩,
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
      have h1 := corr_disown hi.corr hi.nodup (hns hself) hb hmask hf hcp
      exact CorrN.X_mono (X := DeadH p s (s.flow.set id false))
        (fun _ d => .inr (d.of_get fun _ _ h => h)) (corr_ctx (s := s) rfl rfl rfl (corr_G (fun _ h => h) h1))
    · -- a borrow is copied (`isCopy` of a borrow type)
      have hl := hl.ok (hmu r hf)
      obtain ⟨hlt, -⟩ := RefLocOK.getD hl
      obtain ⟨-, -, -, -, hrt, -⟩ := hl
      rw [hlt] at hncp
      cases hr : r.ty <;> simp_all [W2.isRefTy, CTy.of, Check.isCopy]
  · intro id hb hdep hself hcp _ _
    refine qs_footTail hi.winv.mutFree (fun _ => by fr_tac) (fun _ => by fr_tac) ?_
    simp only [Check.useEndsReborrows_free (hi.winv.prog ▸ hi.winv.mutFree.prog),
      Check.copyReborrow_free (hi.winv.prog ▸ hi.winv.mutFree.prog), pure_bind]
    split
    · exact absurd ‹_› (by
        rcases corr_find_vis hi.corr (hns hself) hb hmask hnh hncv with
          ⟨t, hl, hw, -⟩ | ⟨r, hf, hl, -, -, -⟩
        · rw [(LocOK.getD hl).1]; exact of_ne_refMut (W4.tyW4_of_tyW2 hw)
        · have hl := hl.ok (hmu r hf)
          have htw : W4.tyW4 r.ty = true := by obtain ⟨-, -, -, -, -, h⟩ := hl; exact h
          rw [(RefLocOK.getD hl).1]; exact of_ne_refMut htw)
    refine qs_pure ?_
    rcases corr_find_vis hi.corr (hns hself) hb hmask hnh hncv with
      ⟨t, hl, hw, o, hf, ho, hg, hco⟩ | ⟨r, hf, hl, hr, hφ⟩
    · obtain ⟨hlt, hlk⟩ := LocOK.getD hl
      have hc : W2.copyTy p t = true := by
        rw [copy_of p t (Exists.choose_spec hl).2.2.2, ← hi.prog, ← hlt]; simpa using hcp
      have hot : o = true := hco hc
      subst hot
      refine ⟨⟨t, Γ, [], []⟩, by simp [W2.chk, hf, hc, W2.isCont_of_tyW2 hw], ?_⟩
      exact ⟨Ctl.refl p s, hi.winv,
        fun _ => ⟨hi.corr.X_mono fun _ d => .inr d, hi.live, hlt, ⟨W4.tyW4_of_tyW2 hw, by simp⟩,
          PhiVal.nil⟩,
        fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩
    · -- a borrow is read by copy while its origins are alive (decision 1162; S1b: weir's quiet
      -- `checkDeps`, `corr_alive`)
      have hm := hmu r hf
      have hl := hl.ok hm
      obtain ⟨hlt, -⟩ := RefLocOK.getD hl
      have htw : W4.tyW4 r.ty = true := by obtain ⟨-, -, -, -, -, h⟩ := hl; exact h
      have hq : ∀ o ∈ s.flow.reach (s.flow.orig id), o ≠ id → DeadF p s s.flow o = false := by
        rw [← hi.prog]; exact hdep
      have hal : Γ.alive p r.os = true :=
        corr_alive hi.corr hi.noself (hns hself) hb hf hmask hgi.1 hq (locIds_of_find hb)
      have hst : W2.Node.stale ∉ r.os := fun hs => (hφ.2.2.2.1 rfl hs).not_quiet hq
      refine ⟨⟨r.ty, Γ, [], r.os⟩, by simp [W2.chk, hf, hm, hal], ?_⟩
      exact ⟨Ctl.refl p s, hi.winv,
        fun _ => ⟨hi.corr.X_mono fun _ d => .inr d, hi.live, hlt, ⟨htw, RefOK.valNode hr hst⟩,
          PhiVal.of_phiRef hφ⟩,
        fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
        fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩

theorem read_arr {p : Program} {C : W2.Cert} {Γ : W2.Ctx} {l : Nat} {x : String} {o : W2.Out}
    (h : W2.chk p C Γ (.read l (.var x)) = some o) : o.arr = [] := by
  simp only [W2.chk] at h
  split at h <;> (try split at h) <;> cases h <;> rfl

theorem simK_read {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l x, 3 * wd (.read l (.var x)) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.read l (.var x)) (n + 1 + 1 - 3 * wd (.read l (.var x))) := by
  intro l x _ s Γ cm mk _ _ _ hv _ hgi hi hgh
  exact qs_mono (sim_read hi hv hgi) fun _ _ ⟨o, h1, h2⟩ => ⟨o, h1, h2, fun _ r hr => absurd hr (by rw [read_arr h1]; simp)⟩

/-- What origins reach is among them or among a reached borrow local's origins. -/
theorem reach_via {Γ : W2.Ctx} {os : List W2.Node} {x : W2.Node} (hx : x ∈ Γ.reach os) :
    x ∈ os ∨ ∃ m r, W2.Node.loc m ∈ Γ.reach os ∧ Γ.ent m = some (.ref r) ∧ x ∈ r.os :=
  Soundness.Ctx.reachF_ind (Γ := Γ)
    (fun x => x ∈ os ∨ ∃ m r, W2.Node.loc m ∈ Γ.reach os ∧ Γ.ent m = some (.ref r) ∧ x ∈ r.os)
    (fun m r hm he o ho => .inr ⟨m, r, by
      rcases hm with h | ⟨m', r', hm', he', h⟩
      · exact Soundness.Ctx.reachF_self _ _ _ h
      · exact Soundness.Ctx.reach_closed hm' he' h, he, ho⟩)
    Γ.length os (fun _ h => .inl h) x hx

theorem read_find_mem : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ y, (y, e) ∈ Γ
  | [], _, _, h => nomatch h
  | (y, e') :: Γ, x, e, h => by
    simp only [W2.Ctx.find] at h
    split at h
    · cases h; exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨z, hz⟩ := read_find_mem h; exact ⟨z, List.mem_cons_of_mem _ hz⟩

/-- What a related borrow's alive origins reach are a value's nodes (S1b). -/
theorem valNode_reach {p : Program} {Γ : W2.Ctx} {os : List W2.Node} (hΓ : ImmCtxP LocNode Γ)
    (ho : ∀ n ∈ os, LocNode n) (hal : Γ.alive p os = true) : ∀ n ∈ Γ.reach os, ValNode n := by
  intro n hn
  have hl := reach_loc hΓ ho n hn
  have hk : Γ.nodeOk p n = true := by
    unfold W2.Ctx.alive at hal; exact List.all_eq_true.mp hal n hn
  cases n with
  | variant _ o => cases o <;> simp_all [LocNode, ValNode, W2.Ctx.nodeOk]
  | _ => simp_all [LocNode, ValNode, W2.Ctx.nodeOk]

/-- A name `find` sees has a level. -/
theorem read_lvl_of_find : ∀ {Γ : W2.Ctx} {x : String} {e : W2.Entry}, Γ.find x = some e →
    ∃ n, Γ.lvl x = some n
  | [], _, _, h => by simp [W2.Ctx.find] at h
  | (y, e') :: Γ, x, e, h => by
    rw [KW.Soundness.Ctx.lvl_cons]
    by_cases hyx : y = x
    · exact ⟨Γ.length, by simp [hyx]⟩
    · simp only [hyx, ↓reduceIte]
      exact read_lvl_of_find (by simpa [W2.Ctx.find, hyx] using h)

/-- φ of what a related borrow's origins reach (S1b): `x`'s weir origins reach what it maps to,
through the borrow locals on the way (`corr_reach`, `corr_ent`, `Flow.reach_closed`). `x` is
unmasked, so what it reaches is (`MaskCl`, G2 (a)). -/
theorem phiVal_reach {p : Program} {s : St} {f : Flow} {G : Nat → Prop} {cm : Int}
    {bs : List (String × Binding)} {Γ : W2.Ctx} {mk : List Bool} {x : String} {id : Nat}
    {r : W2.RefE} (hc : Corr p s f G cm bs Γ mk) (hns : ∀ b ∈ bs, b.1 ≠ "self")
    (hf : Γ.find x = some (.ref r))
    (hφ : PhiRef s f (DeadH p s f) (nuOf bs Γ) id false r.os)
    (hmc : MaskCl Γ mk) (hm : maskOf Γ mk x = false) (t : Ty) :
    PhiVal s (nuOf bs Γ) (f.reach (f.orig id)) t (Γ.reach r.os) := by
  -- G2 (a): `x`'s level is unmasked (`maskOf_maskAt`), so its origins are (`MaskCl`)
  have hos0 : ValCl mk r.os := by
    obtain ⟨n, hn⟩ := read_lvl_of_find hf
    have hmn : maskAt mk n = false := by rw [← maskOf_maskAt (CorrN.len hc) hn]; exact hm
    exact hmc n r (KW.Soundness.Ctx.ent_of_find_lvl hf hn) hmn
  have hloc : ∀ m, W2.Node.loc m ∈ Γ.reach r.os →
      ∃ j, nuOf bs Γ m = some j ∧ j ∈ f.reach (f.orig id) :=
    corr_reach hc hns hmc hos0 fun n hn => hφ.2.2.1 n (.inl hn)
  -- a reached borrow local's φ
  have hvia : ∀ m r', W2.Node.loc m ∈ Γ.reach r.os → Γ.ent m = some (.ref r') →
      ∃ j, j ∈ f.reach (f.orig id) ∧ PhiRef s f (DeadH p s f) (nuOf bs Γ) j false r'.os := by
    intro m r' hm he
    obtain ⟨j, hj, hjr⟩ := hloc m hm
    rcases corr_ent hc hns he hj (maskCl_reach hmc hos0 m hm) with ⟨_, _, h, -⟩ | ⟨_, h, -⟩ |
      ⟨r'', h, -, -, hφ'⟩
    · cases h
    · cases h
    · cases h; exact ⟨j, hjr, hφ'⟩
  have hlv : ∀ m, LvIn m (Γ.reach r.os) → ∃ j, nuOf bs Γ m = some j ∧ j ∈ f.reach (f.orig id) := by
    rintro m (hm | hm)
    · exact hloc m hm
    · rcases reach_via hm with h | ⟨m', r', hm', he, h⟩
      · obtain ⟨j, hj, ho⟩ := hφ.2.2.1 m (.inr h); exact ⟨j, hj, Flow.reach_start ho⟩
      · obtain ⟨j', hjr, hφ'⟩ := hvia m' r' hm' he
        obtain ⟨j, hj, ho⟩ := hφ'.2.2.1 m (.inr h); exact ⟨j, hj, Flow.reach_closed hjr ho⟩
  refine ⟨fun hm => ?_, fun hm => ?_, fun n hn => hlv n (hn.sub fun _ h => tyOs_sub h), fun hm => ?_⟩
  · rcases reach_via (tyOs_sub hm) with h | ⟨m, r', hm', he, h⟩
    · obtain ⟨fr, h1, h2⟩ := hφ.1 h; exact ⟨fr, h1, Flow.reach_start h2⟩
    · obtain ⟨j, hjr, hφ'⟩ := hvia m r' hm' he
      obtain ⟨fr, h1, h2⟩ := hφ'.1 h; exact ⟨fr, h1, Flow.reach_closed hjr h2⟩
  · rcases reach_via (tyOs_sub hm) with h | ⟨m, r', hm', he, h⟩
    · exact hφ.2.1 h
    · obtain ⟨j, -, hφ'⟩ := hvia m r' hm' he; exact hφ'.2.1 h
  · rcases reach_via (tyOs_sub hm) with h | ⟨m, r', hm', he, h⟩
    · exact hφ.2.2.2.2 h
    · obtain ⟨j, -, hφ'⟩ := hvia m r' hm' he; exact hφ'.2.2.2.2 h

set_option maxHeartbeats 4000000 in
/-- The read `*…*x` (decision 3400): through a borrow local whose origins outlive the unit, weir's
chain of `placeTy` steps meets `check₂`'s `derefPlace`; its origins are what `x`'s reach, among
which the frame node where `check₂`'s hold `.frame`. A W₂ local `x` has no referent (W-Type). -/
theorem sim_deref {p : Program} {C : W2.Cert} {n l : Nat} {q : Place} {s : St} {Γ : W2.Ctx}
    {cm : Int} {mk : List Bool} (hi : Inv p C s Γ cm mk) (hv : Vis Γ mk (.read l (.deref q)))
    (hd : derefVar q = true)
    (hgi : GImm s Γ mk (hasGuard (.read l (.deref q))) (bfree (.read l (.deref q))) (Check.takesPayload (.read l (.deref q)))) :
    QS (Check.chkKind (n + 1) (.read l (.deref q))) s fun i s' =>
      ∃ o, W2.chk p C Γ (.read l (.deref q)) = some o ∧ Post p C s Γ cm mk o i s' ∧ o.arr = [] := by
  have hns := (derefVar_root hd).2.2
  have hx : W2.placeName q ∈ W2.fv (.read l (.deref q)) := by simp [W2.fv, W2.placeName]
  obtain ⟨hmask, hnh, hncv, -⟩ := hv _ hx
  have hm := hi.mute
  have hmc : MaskCl Γ mk := hgi.1
  simp only [Check.chkKind]
  qs_bindc; apply qs_prog; intro _ _
  have hprog : Check.usesMut s.prog = false := hi.winv.prog ▸ hi.winv.mutFree.prog
  simp only [hprog, Bool.false_eq_true, ↓reduceIte, Check.noteMutRead_free hprog]
  by_cases hb : ∃ id, ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id)
  rotate_left
  · -- no local: `placeTy` reports W-Name
    refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac)
      (qs_mono (qs_placeTy_chain (R := fun _ => False) hm (fun id h => hb ⟨id, h⟩)
        (fun _ h => h.elim) (.deref q) hd rfl) fun _ _ h => h.2.elim)
  obtain ⟨id, hb⟩ := hb
  have hid : ∀ id', ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id') →
      id' = id := fun id' h => by
    rw [hb] at h; simp only [Option.some.injEq, Binding.loc.injEq] at h; exact h.symm
  rcases corr_find_vis hi.corr hns hb hmask hnh hncv with
    ⟨t, hl, hw, -⟩ | ⟨r, hf, hl, hr, hφ⟩
  · -- a W₂ local has no referent: W-Type
    have hT := (LocOK.getD hl).1
    have hk : ∀ P : CTy → Prop, (∀ u, CTy.of t = .ref u ∨ CTy.of t = .refMut u ∨
        CTy.of t = .box u ∨ (∃ g, CTy.of t = .rbox g u) ∨ (∃ g, CTy.of t = .rref g u) → P u) ∧
        (CTy.of t = .never → P .never) ∧ (CTy.of t = .err → P .err) :=
      fun P => by cases t <;> simp_all [W2.tyW2, CTy.of]
    refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_mono (qs_placeTy_deref
      (P := fun _ _ => False) hm (qs_mono (qs_placeTy_chain (R := fun u => u = CTy.of t) hm
        (fun id' h => by rw [hid id' h]; exact hT) (fun _ h => by subst h; exact hk _) q hd rfl)
        fun res _ ⟨_, hr⟩ _ => by rw [hr]; exact hk _)) fun _ _ h => h.elim)
  · -- a borrow local: `check₂`'s `derefPlace` follows the same chain; a `match &mut` binder
    -- (`RefLocM`'s `mu` case, S2b) is weir's `&mut` of the pointee, which `placeTy` derefs alike
    have hT : ∀ id', ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id') →
        (s.ctx.locals.getD id' default).ty = CTy.of r.ty ∨
          ∃ u, r.ty = .ref u ∧ (s.ctx.locals.getD id' default).ty = .refMut (CTy.of u) :=
      fun id' h => by
        rw [hid id' h]
        obtain ⟨l0, hl0, -, hty⟩ := hl.local
        simpa [Array.getD_eq_getD_getElem?, hl0] using hty
    have htw : W4.tyW4 r.ty = true := hl.isRef.2
    have hal : ∀ id', ((binds s.ctx).find? (·.1 == W2.placeName q)).map (·.2) = some (.loc id') →
        (∀ o ∈ s.flow.reach (s.flow.orig id'), o ≠ id' → DeadF s.prog s s.flow o = false) →
        Γ.alive p r.os = true := fun id' h hdp => by
      rw [hid id' h, hi.prog] at hdp
      exact corr_alive hi.corr hi.noself hns hb hf hmask hmc hdp (locIds_of_find hb)
    refine qs_bind' (fr_placeTy _ _) (fun _ => by fr_tac) (qs_mono (qs_placeTy_refM_deref (p := p)
      (Γ := Γ) hm hT hf htw hal q hd rfl)
      fun res s1 ⟨hs1, hal', T, os', hdq, ht, htw', hsub⟩ _ _ => ?_)
    subst s1
    simp only [W2.derefPlace] at hdq
    split at hdq
    rotate_left
    · cases hdq
    rename_i u os hq
    simp only [Option.some.injEq, Prod.mk.injEq] at hdq
    obtain ⟨rfl, rfl⟩ := hdq
    obtain ⟨t', b⟩ := res
    dsimp only at ht ⊢
    subst ht
    split
    · qs_bindc; exact qs_err hm
    rename_i hcp
    have hc : (W2.copyTy p u || W2.isRefTy u) = true := by
      cases hr : W2.isRefTy u
      · have h2 : W2.tyW2 u = true := by cases u <;> simp_all [W2.isRefTy, W4.tyW4]
        rw [Bool.or_false, copy_of p u (.inl h2), ← hi.prog]; simpa using hcp
      · simp
    qs_bindc; refine qs_frozenCopy ?_; intro _ _
    qs_bindc; refine qs_readOrigins hd hprog hb ?_; intro _ _
    refine qs_pure ⟨⟨u, Γ, [], W2.tyOs u (Γ.reach os)⟩, by simp only [W2.chk, hq, hc, ite_true],
      ?_, rfl⟩
    exact ⟨Ctl.refl p s, hi.winv,
      fun _ => ⟨hi.corr.X_mono fun _ d => .inr d, hi.live, rfl, ⟨htw', fun n hn => valNode_reach hi.corr.locCtx hr.1
          hal' n (hsub n (tyOs_sub hn))⟩,
        (phiVal_reach hi.corr hi.noself hf hφ hmc hmask u).of_sub fun n hn => hsub n (tyOs_sub hn)⟩,
      fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr), fun r hr => (nomatch hr),
      fun r hr => (nomatch hr), fun r hr => (nomatch hr)⟩

theorem simK_deref {p : Program} {C : W2.Cert} {n : Nat} :
    ∀ l q, 3 * wd (.read l (.deref q)) < n + 2 → SimAt p C (Check.chkKind (n + 1)) (.read l (.deref q)) (n + 1 + 1 - 3 * wd (.read l (.deref q))) := by
  intro l q _ s Γ cm mk hc _ _ hv _ hgi hi _
  have hd : derefVar q = true := by simpa [codeS1] using hc
  exact qs_mono (sim_deref hi hv hd hgi) fun _ _ ⟨o, h1, h2, h3⟩ =>
    ⟨o, h1, h2, fun _ r hr => absurd hr (by rw [h3]; simp)⟩

end KW.Refine
