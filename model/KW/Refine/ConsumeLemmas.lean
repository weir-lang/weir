/-
Relation lemmas for the consumption cases: a consumed local that need not be destroyed may stay
owned in W₂, and weir's destruction kinds of W₂ types are W₂'s.
-/
module

public import KW.Refine.SimCommon

@[expose] public section

namespace KW.Refine
open KW.Check (St Binding CapInfo CapSig Local LKind Flow CTy)

theorem cons_destr_of (p : Program) :
    ∀ t : Ty, W2.tyW2 t = true → Check.destr p (CTy.of t) = W2.destrTy p t
  | .unit, _ | .int, _ | .bool, _ | .str, _ => rfl
  | .struct n, _ => by simp only [Check.destr, CTy.of, W2.destrTy, Check.structDecl, findStruct]
  | .enum _, _ => rfl
  | .never, h | .ref _, h | .cont .., h | .queue .., h => by simp [W2.tyW2] at h

/-- A W₂ type weir sees as linear is a linear struct (W₂'s enums are `forget`). -/
theorem cons_linear_struct {p : Program} {t : Ty} (hp : FragW4R p) (hw : W2.tyW2 t = true)
    (h : Check.isLinear p (CTy.of t) = true) : ∃ n, t = .struct n ∧ isLinear p n = true := by
  unfold Check.isLinear at h
  rw [cons_destr_of p t hw] at h
  cases t with
  | struct n =>
    refine ⟨n, rfl, ?_⟩
    simp only [W2.destrTy] at h
    simp only [isLinear]
    cases hf : findStruct p n with
    | none => simp [hf] at h
    | some sd =>
      simp only [hf, Option.map_some, Option.getD_some] at h
      simp only [Option.any_some]
      revert h; cases sd.destr <;> decide
  | enum n =>
    exfalso
    simp only [W2.destrTy, Check.destr, Check.enumDecl] at h
    cases he : p.enums.find? (·.name == n) with
    | none => simp [he] at h
    | some e =>
      have := frag_enums hp e (List.mem_of_find?_eq_some he)
      simp [he, this] at h
  | _ => simp [W2.destrTy] at h <;> contradiction

theorem cons_name_ne_self {bs : List (String × Binding)} {x : String} {b : Binding}
    (hn : ∀ e ∈ bs, e.1 ≠ "self") (h : (bs.find? (·.1 == x)).map (·.2) = some b) : x ≠ "self" := by
  cases hf : bs.find? (·.1 == x) with
  | none => simp [hf] at h
  | some e =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp at h1
    rw [← h1]
    exact hn e h2

theorem cons_get_set_ne {f : Flow} {i j : Nat} {b : Bool} (h : j ≠ i) : (f.set i b).get j = f.get j := by
  rw [Flow.get_set]; simp [h]

/-! ## What consuming a local establishes -/

theorem cons_post {p : Program} {C : W2.Cert} {s s' : St} {Γ Γ' : W2.Ctx} {cm : Int}
    {mk : List Bool} {id : Nat} {t : Ty} {x : String} {i : Check.Info} (hi : Inv p C s Γ cm mk)
    (_hl : LocOK s id t) (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hs : SameJ { s with flow := s.flow.set id false } s')
    (hc : Corr p s (s.flow.set id false) (Guarded s) cm (binds s.ctx) Γ' mk) (hty : i.ty = .unit) :
    Post p C s Γ cm mk ⟨.unit, Γ', [], []⟩ i s' := by
  have hctx : s'.ctx = s.ctx := hs.ctx
  have hid := find_loc_mem hb
  refine ⟨(Ctl.setLoc hi.winv hid).trans (Ctl.of_sameJ hs), WInv.of_sameJ (WInv.setLoc hi.winv hid) hs,
    fun _ => ⟨?_, by rw [hs.flow.dead]; exact hi.live, by rw [hty]; rfl, ⟨rfl, by simp⟩, PhiVal.nil⟩,
    (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr)⟩
  · refine corr_flow_other (f := s.flow.set id false) ?_ (fun j _ => hs.flow.get j) (OKeep.of_join hs.flow)
      (fun _ _ h => h.flow fun j _ _ _ => hs.flow.get j)
    refine corr_ctx (s := s) (by rw [hctx]) (by rw [hctx]) (by rw [hctx])
      ((corr_G (fun j hj => ?_) hc).X_mono_lt fun _ hi' hd => .inr <|
        (hd.okeep hi' (OKeep.of_join hs.flow) fun j _ h0 => by rw [hs.flow.get]; exact h0).of_get
          (by rw [hctx]; exact fun _ _ h => h)) (by rw [hctx]; exact HdrEq.refl _)
    obtain ⟨g, hg, hj⟩ := hj
    exact ⟨g, by rw [← hctx]; exact hg, hj⟩

/-- Consuming a copy value takes a copy: the local stays owned, W₂ keeps it, the state is as it was. -/
theorem cons_post_same {p : Program} {C : W2.Cert} {s s' : St} {Γ : W2.Ctx} {cm : Int}
    {mk : List Bool} {i : Check.Info} (hi : Inv p C s Γ cm mk) (hs : SameJ s s')
    (hty : i.ty = .unit) : Post p C s Γ cm mk ⟨.unit, Γ, [], []⟩ i s' := by
  have hctx : s'.ctx = s.ctx := hs.ctx
  refine ⟨Ctl.of_sameJ hs, WInv.of_sameJ hi.winv hs,
    fun _ => ⟨?_, by rw [hs.flow.dead]; exact hi.live, by rw [hty]; rfl, ⟨rfl, by simp⟩, PhiVal.nil⟩,
    (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr), (fun r hr => nomatch hr),
    (fun r hr => nomatch hr), (fun r hr => nomatch hr)⟩
  refine corr_flow_other (f := s.flow) ?_ (fun j _ => hs.flow.get j) (OKeep.of_join hs.flow)
    (fun _ _ h => h.flow fun j _ _ _ => hs.flow.get j)
  refine corr_ctx (s := s) (by rw [hctx]) (by rw [hctx]) (by rw [hctx])
    ((corr_G (fun j hj => ?_) hi.corr).X_mono_lt fun _ hi' hd => .inr <|
      (hd.okeep hi' (OKeep.of_join hs.flow) fun j _ h0 => by rw [hs.flow.get]; exact h0).of_get
        (by rw [hctx]; exact fun _ _ h => h)) (by rw [hctx]; exact HdrEq.refl _)
  obtain ⟨g, hg, hj⟩ := hj
  exact ⟨g, by rw [← hctx]; exact hg, hj⟩

/-- A borrow local is a copy value for weir (`isCopy` of a `.ref`): `destroy`/`forget` of one takes
a copy and keeps the local owned, as `check₂`'s no-op arms do (decision 1720). -/
theorem cons_ref_copy {s : St} {id : Nat} {t : Ty} (hl : RefLocOK s id t) :
    Check.isCopy s.prog (s.ctx.locals.getD id default).ty = true := by
  obtain ⟨hlt, -⟩ := RefLocOK.getD hl
  obtain ⟨-, -, -, -, hrt, -⟩ := hl
  rw [hlt]
  cases t <;> simp_all [W2.isRefTy, CTy.of, Check.isCopy]

/-- What a consuming form keeps of the frame: the local it names is the only one it unowns. -/
theorem cons_ctl {p : Program} {s s' : St} {id : Nat} {x : String} (hw : WInv p s)
    (hb : ((binds s.ctx).find? (·.1 == x)).map (·.2) = some (.loc id))
    (hs : SameJ { s with flow := s.flow.set id false } s') :
    Ctl p s s' ∧ WInv p s' ∧ Keep [x] s s' := by
  have hid := find_loc_mem hb
  refine ⟨(Ctl.setLoc hw hid).trans (Ctl.of_sameJ hs), WInv.of_sameJ (WInv.setLoc hw hid) hs,
    ⟨fun id' _ hn hown => ?_, fun u F hF hn => ?_, fun u F F' hF hF' _ _ _ _ _ _ hFi => ?_⟩⟩
  · have hne : id' ≠ id := fun e => hn x (by simp) (e ▸ hb)
    rw [hs.flow.get, cons_get_set_ne hne]; exact hown
  · rw [hs.aborted] at hF; rw [hF] at hn; cases hn
  · rw [hs.aborted] at hF'; rw [hF] at hF'; cases hF'; exact hFi

theorem cons_keep_refl {names : List String} {s s' : St} (h : s'.flow = s.flow)
    (ha : s'.aborted = s.aborted) : Keep names s s' := by
  refine ⟨fun _ _ _ hown => by rw [h]; exact hown, fun u F hF hn => ?_,
    fun u F F' hF hF' _ _ _ _ _ _ hFi => ?_⟩
  · rw [ha, hn] at hF; cases hF
  · rw [ha, hF] at hF'; cases hF'; exact hFi

end KW.Refine
